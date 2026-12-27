import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 6510092321) (lf 1135020368882270286) (lf 6510092321) (lf 6510092321)) (node (lf 4899512329) (lf 8855337980866691924032) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3309923) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 8265042144118633463824) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787605) (lf 8265105228598277226574) (lf 14832787605) (lf 14832787605)) (node (lf 8121131123) (lf 111061815083046) (lf 8121131123) (lf 8121131123))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023607) (lf 8265123213309972791320) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 8707709970787567370278) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 981884785264377910) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 1135017065582231596) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 990900782491205702) (lf 7315693637) (lf 7315693637)) (lf 8658034785))) (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 6936777489418304241676) (lf 1957999) (lf 1957999))) (node (node (lf 85771370446980) (lf 3252619) (lf 85771370446980) (lf 85771370446980)) (node (lf 92487031319406406267060242) (lf 9298122862643030704144) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12618104422856248672278) (lf 9298167939321234718810) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 134151828045866) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 107212853051420) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 7379535384781250838556) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 139103053766813) (lf 12819333180) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 8707709980683172020280) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 12885426211) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197728441) (lf 9298059828740921819182) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 828739301008310280) (lf 16577798375) (lf 16577798375)) (lf 3162371))) (node (node (node (lf 107762072780933) (lf 3244363) (lf 107762072780933) (lf 107762072780933)) (node (lf 1400875) (lf 7084252365015470014480) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 8265069196502723313736) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 9002857861673805905932) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3441023) (lf 13892968591) (lf 13892968591)) (node (lf 7852204053) (lf 100065759117336) (lf 7852204053) (lf 7852204053)) (node (lf 15101255833) (lf 76972189384712) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 134152767569976) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345582600) (lf 1116999920441557020) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 117658213859356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8657838173) (lf 14967079004) (lf 8657838173) (lf 8657838173)) (node (lf 1056887) (lf 8707746011679214305340) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 927851485340483656) (lf 270351) (lf 270351)) (node (lf 1459205866317692932) (lf 8265042165009354391606) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282196226605860028488) (lf 15570108424) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3326221))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59927477723149) (lf 7379517363785671557136) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271053890682896) (lf 138552290541646) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7986896947) (lf 127553281785876) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 927848735286345744) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 8265042148516679974936) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978131) (lf 12818939916) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249018041) (lf 134153707094086) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 136350381572140) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 900822184887795756) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 1044940129259290680) (lf 1876131) (lf 1876131)) (lf 2056431)) (node (node (lf 1237135) (lf 15033720928) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 105565599039546) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 990895278289027080) (lf 1925227) (lf 1925227)) (lf 3490079)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 1117010368419266646) (lf 15100813469) (lf 15100813469)) (node (lf 15638012103) (lf 117660629778496) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144620) (lf 101164465455116) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740152582155) (lf 3228009) (lf 24740152582155) (lf 24740152582155)) (node (lf 1581231) (lf 113259361976336) (lf 1581231) (lf 1581231)) (node (lf 1810581) (lf 9150593980134220103758) (lf 1810581) (lf 1810581)) (node (lf 139104933028083) (lf 129753513033766) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345173) (lf 13087473688) (lf 10537345173) (lf 10537345173)) (node (lf 8120639513) (lf 9150666008041444212760) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 945837291984273428) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 8117396148228301717546) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 1080971125167358006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 15033172012) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1044946171204460618) (lf 15638241477) (lf 15638241477)) (lf 8657838145))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1135039058432458864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 7305739392490930634764) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 9150593946049359642640) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134423) (lf 9298276029010826690656) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 108863597101106) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 105563585773596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 14966882372) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 8560172056890246201400) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386137229) (lf 927847087293972544) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559289) (lf 131953073193006) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 9932275720) (lf 16040911015) (lf 16040911015)) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 8264843985735028801552) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302198289) (lf 9298140907827865796680) (lf 5302198289) (lf 5302198289)) (node (lf 13577380161132323242088) (lf 8707854071681992327180) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973581) (lf 878287698908119056) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950966112276) (lf 9150404799263056248856) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2040033) (lf 1826824) (lf 2040033) (lf 2040033)) (node (lf 136905775554793) (lf 115461338054716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715631349909) (lf 107214597963820) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026781) (lf 136349911810076) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821409) (lf 15839256684) (lf 17248821409) (lf 17248821409)) (node (lf 1007727) (lf 9003056046445689634876) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 1008916280780783688) (lf 188431) (lf 188431)) (node (lf 15369576645) (lf 113261912113206) (lf 15369576645) (lf 15369576645)) (node (lf 16712016103) (lf 846770192460890120) (lf 16712016103) (lf 16712016103)) (lf 3375385))) (node (node (node (lf 9740205143287027277828) (lf 3342685) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1351139265865949196) (lf 7896044212248988041232) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12470512451469747699730) (lf 136353804124246) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 6567806583544469602324) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 113259898847256) (lf 135801968418967) (lf 135801968418967)) (node (lf 50033349713947) (lf 1004406080392364044) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 120960372670546) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 12885426220) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 1062972120223285308) (lf 1892515) (lf 1892515)) (lf 2023647)) (node (node (lf 1826959) (lf 16107462768) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 8855337977568157040698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266891) (lf 891820483057057800) (lf 8255266891) (lf 8255266891)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 1080983768276009050) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 136352327729216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091627) (lf 120955675049996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652990688889487364) (lf 3244397) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174817455) (lf 131951059927056) (lf 16174817455) (lf 16174817455)) (node (lf 16443482309) (lf 8265123247394833252438) (lf 16443482309) (lf 16443482309)) (node (lf 16980582645) (lf 103365502009386) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 900805692213264412) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567305453124927516) (lf 14966636582) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329235005) (lf 8560136020396645777450) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 864793393975787578) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 1135020364117164076) (lf 1564847) (lf 1564847)) (node (lf 1099008067021611204) (lf 1099000918718709842) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 17249050817))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 5756068777307456864272) (lf 15503581351) (lf 15503581351)) (node (lf 100949364644899552838074382) (lf 9298239982621621616704) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 8707691942095406694412) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 4094107699) (lf 85772107743256) (lf 4094107699) (lf 4094107699)) (node (lf 135804116066455) (lf 1826879) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 134152364916786) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 9298023790048298139676) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 13557555274) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 8117477220718175928376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6936696433977169445004) (lf 1080971125838446656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 11408850952) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3227987) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 864770297587662864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7584096329) (lf 9150666034429723279432) (lf 7584096329) (lf 7584096329)) (node (lf 141303419347177) (lf 97866467393556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214731789) (lf 878304191582781456) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 7600923333064909127704) (lf 31339772796967) (lf 31339772796967)) (node (lf 2039961) (lf 122609103093768) (lf 2039961) (lf 2039961)) (node (lf 16712130745) (lf 134153036005436) (lf 16712130745) (lf 16712130745))) (node (node (lf 828750302635278484) (lf 1335340) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8389107771) (lf 9298239962830412316700) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 16375513183) (lf 876647) (lf 876647)) (node (lf 909407) (lf 8707908145663846449220) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 1135017070347386952) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 131953610063926) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145189) (lf 846777889042399240) (lf 16175145189) (lf 16175145189)) (lf 3375389))) (node (node (node (lf 5033517067) (lf 3440993) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 7896071233846752313360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 16577880275) (lf 8707709960891962720276) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 1134996725959720976) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 131951596797976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 1004413776973873164) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 134155183489116) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698373275) (lf 1135014320159031342) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1135012667535654956) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 990899676537126980) (lf 1990851) (lf 1990851)) (lf 1827007)) (node (node (lf 2214830097) (lf 16644333688) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 131953878499386) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1044943972181000200) (lf 16846266603) (lf 16846266603)) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 1135026965952036954) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 9150512907644345892928) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 6936723446222775697420) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 702640716170477700) (lf 3457393) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1974417) (lf 8855364976076177129488) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 115460130095146) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 95667980976156) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 14966734898) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 8707854092572713254962) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 1116994973108994106) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 1135030259721961516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (lf 17248952545))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 1515687) (lf 7895891089861657165840) (lf 1515687) (lf 1515687)) (node (lf 131405532684431) (lf 123158724870216) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 7453331359479384997900) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 7852236851) (lf 1008889885857513496) (lf 7852236851) (lf 7852236851)) (node (lf 2040023) (lf 122609640030271) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 111063023042616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759285257) (lf 1008913529384468508) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 8855337961075482624028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 14093639762) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 9003074058645175894072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 13422362659) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 8855301946572114755638) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 13153894408) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293449))) (node (node (node (lf 891803995751956615) (lf 3359063) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 1008885487811002384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890732104) (lf 119860592590926) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1153054011731837160) (lf 108861583835156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170764) (lf 900827137522073616) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 109961363914776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711753881) (lf 127550328922120) (lf 16711753881) (lf 16711753881)) (node (lf 16712114409) (lf 134153572876356) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959660571) (lf 119859854393388) (lf 3959660571) (lf 3959660571)) (node (lf 4362575917) (lf 900819985864507436) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 9003074078436385194076) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 13826023502) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081641) (lf 1044936275599491080) (lf 16712081641) (lf 16712081641)) (lf 3359007))) (node (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 9298023783451228373008) (lf 16040452267) (lf 16040452267)) (node (lf 1728709) (lf 138553498501216) (lf 1728709) (lf 1728709)) (node (lf 16309182643) (lf 101166210285606) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 107212584615960) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 8855364980474223640600) (lf 4362543159) (lf 4362543159)) (node (lf 138003407790235) (lf 12819005460) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 6936741474914936373286) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 900819991971561526) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898730652) (lf 981894675969933356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (lf 8658067569)) (node (node (lf 4362346521) (lf 1008919577168183374) (lf 4362346521) (lf 4362346521)) (node (lf 7047028807) (lf 109964048269376) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 81373255860236) (lf 16040943787) (lf 16040943787)) (lf 3408175))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 90117) (lf 90117)) (node (lf 10805813401) (lf 981902379597906006) (lf 10805813401) (lf 10805813401)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 91268860657676) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 8855337954478412857360) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443400341) (lf 9298122896727891165262) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 115459861659686) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 8855446045267516456984) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 891817739512496148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 9003074048749571244070) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 981891933365026870) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 13825065004) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 990900776048754758) (lf 7852564549) (lf 7852564549)) (lf 8658034753))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 8855419045659984740416) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 9002812825677532119052) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 3375481) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816619585683) (lf 8265123208911926280208) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 9298239996915272777818) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 101167015591986) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 819744752848519196) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 102265050841116) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 14966816828) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 9002857885863061717048) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 12886237248) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559201) (lf 113261375242286) (lf 12953559201) (lf 12953559201)) (node (lf 15638257863) (lf 846753699786227720) (lf 15638257863) (lf 15638257863)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3490127) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 7379400270195359711248) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 8855365006862502707272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 8560181039900245147660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236821) (lf 7600878297068635340824) (lf 7852236821) (lf 7852236821)) (node (lf 16711868617) (lf 122605478772744) (lf 16711868617) (lf 16711868617)) (node (lf 13872496543863466164280) (lf 107764756545596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715094462613) (lf 1134996726765027356) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 119857237147676) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 15570821224) (lf 6510321697) (lf 6510321697)) (node (lf 1056879) (lf 8560181066288524214332) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 927851487487967304) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 8855337975369133785142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 15838576648) (lf 136905372803303) (lf 136905372803303)) (lf 3440913))) (node (node (node (lf 9740205138888510980100) (lf 3178845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351112876580225036) (lf 100065222246416) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1728595) (lf 119861129461846) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 129752305074196) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 8855337958876459368472) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278171) (lf 9396019212) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712016057) (lf 120959835799626) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361547) (lf 136352529055788) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 12482723884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1098983324787834936) (lf 1925351) (lf 1925351)) (lf 2056415)) (node (node (lf 1564823) (lf 15033172035) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1044938474622779400) (lf 7315742795) (lf 7315742795)) (lf 3522847)))) (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1135024766928781398) (lf 10805780625) (lf 10805780625)) (node (lf 15638012101) (lf 119859653066816) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314407980) (lf 103363488743436) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 24740957888523) (lf 3309929) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433745) (lf 117657408552976) (lf 1433745) (lf 1433745)) (node (lf 2007237) (lf 9298167932724164952142) (lf 2007237) (lf 2007237)) (node (lf 16712114419) (lf 134151559610406) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 9298239960631389061144) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 8707691958588081111082) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280076) (lf 1116992774085738550) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 16107044908) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 1099000918181838922) (lf 16443613413) (lf 16443613413)) (lf 17249050873))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1135039060579942512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 9150593972437638709312) (lf 5302214727) (lf 5302214727)) (node (lf 7449927727) (lf 7453313345080875483148) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723147) (lf 3473785) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 9298167898639304491024) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577650887) (lf 9298276037806919712880) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 120958225186866) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 10469269532) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8265006121918684200988) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 13289119814) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653501) (lf 8707746009480191049784) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572181645) (lf 927848738507571264) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 136351119769646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 846758097832804360) (lf 16577781959) (lf 16577781959)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 3260753) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 9150287701274697891856) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096335) (lf 8855446071655795523656) (lf 7584096335) (lf 7584096335)) (node (lf 132507192107241) (lf 9003001976861882023948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973577) (lf 89619861700624) (lf 1140973577) (lf 1140973577)) (node (lf 1387172460663029780) (lf 102264782405656) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1843353) (lf 107764957872136) (lf 1843353) (lf 1843353)) (node (lf 16712130805) (lf 120958896275516) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805780629) (lf 102265520603180) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311931) (lf 138548935098396) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 15838576735) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007711) (lf 9003074060844199149628) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 1080973872671359048) (lf 778263) (lf 778263)) (node (lf 13490495621) (lf 117659958689846) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 882798990016725000) (lf 15638257865) (lf 15638257865)) (lf 3408153))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 7379562399781945344016) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 138552827412566) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 6936804515414115024916) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 1080953530431176720) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 117657945423896) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694811) (lf 882810539720867852) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615723) (lf 129756465823826) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 11678277678) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 927847081589604396) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 891820484734795844) (lf 1990891) (lf 1990891)) (lf 2023615)) (node (node (lf 8191210140627507527822) (lf 16107044931) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 9298059835337991585850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 990899676335603720) (lf 7181262891) (lf 7181262891)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 1080983770423492698) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 138551351017536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091621) (lf 127552744914956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3342701) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174669969) (lf 136349106503696) (lf 16174669969) (lf 16174669969)) (node (lf 14832672917) (lf 8855419057754612645974) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 107763548586026) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 1080953530968047640) (lf 1677910035) (lf 1677910035)) (node (lf 12416639129) (lf 10469343260) (lf 12416639129) (lf 12416639129)) (node (lf 1567320846287716380) (lf 12819185706) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68726792364093) (lf 8707709972986590625834) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 12483584058) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 1008923970718318636) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1044956072647655516) (lf 1892455) (lf 1892455)) (lf 17249018097))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 6715299469142098378768) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 113263120072776) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 9002839847275296391180) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 3825623061) (lf 8264843990133075312664) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 1564767) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 103366441533496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 981874339434151964) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 109961632350236) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 13556768842) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 8560280143281303289912) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117288054694580748428) (lf 1116998271643877440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 11945787400) (lf 1908841) (lf 1908841)) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3277139) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 900799095143497744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510157841) (lf 9298239987019668127816) (lf 6510157841) (lf 6510157841)) (node (lf 16175177961) (lf 101165002326036) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035172900632860393480) (lf 864780748316999696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 8265006119719660945432) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950537) (lf 115455096930312) (lf 16711950537) (lf 16711950537)) (node (lf 141303956283625) (lf 108864805060676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 548908) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 900815587817930796) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 16376389748) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8707908146763358076998) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 13825064995) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 136351656640566) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016101) (lf 882806686598234120) (lf 16712016101) (lf 16712016101)) (lf 3391773))) (node (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 8265006115321614434320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 138553095848026) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 8707854076080038838292) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 1135014318145765392) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 136349643374616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1004418175020449804) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 129757942218856) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 13422362668) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819)) (lf 9445859000902036996286)) (node (node (lf 4362346525) (lf 16643981379) (lf 4362346525) (lf 4362346525)) (node (lf 4899528773) (lf 136351925076026) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 1062958370958917640) (lf 15906726091) (lf 15906726091)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 9298086860234290741312) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 6789167508031340363788) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 702640716170477700) (lf 3482023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 9150512881256066826256) (lf 131954281660560) (lf 131954281660560)) (node (lf 65426781003847) (lf 9298239994716249522262) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 120957688315946) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 1134996726496591896) (lf 5838659603) (lf 5838659603)) (node (lf 16711688377) (lf 7379517370382741323804) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 12348547128) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 7231970454783723536440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 1135009371618508858) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601568) (lf 105564793733166) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 666609712007053320) (lf 7986798631) (lf 7986798631)) (lf 17248952513))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 1908903) (lf 8264825971336519286800) (lf 1908903) (lf 1908903)) (node (lf 1071978770998051014) (lf 131954818023496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 8117414146134136815628) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 95667712540696) (lf 7852154901) (lf 7852154901)) (node (lf 1761433) (lf 115461539487826) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 120958627840056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598996) (lf 1080953531236483100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 9150485866255372320796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 14966997074) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 7305793462074738245692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615890572) (lf 13423108168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 9150449851752004452406) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 13288128520) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326217))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898317) (lf 1134986279256424464) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513262256589701136) (lf 123159127523406) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 1990771) (lf 111060607123476) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 10939924496) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 7600959361861928157208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867253129368) (lf 129749620613128) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 136905641238713) (lf 120959567364166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 123156241842220) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 12214255660) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1004406082942500914) (lf 1925349) (lf 1925349)) (lf 2105567)) (node (node (lf 1269903) (lf 14362632278) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 9150593966940080570422) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145161) (lf 1062950674377408520) (lf 16175145161) (lf 16175145161)) (lf 3408159))) (node (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 109960827043856) (lf 11745419407) (lf 11745419407)) (node (lf 2007251) (lf 136355548954736) (lf 2007251) (lf 2007251)) (node (lf 9224480056519836713138) (lf 103365233573926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 819744752580083736) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655833) (lf 9150512885654113337368) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675210) (lf 14966489108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 6936804525309719674918) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521677) (lf 900827140072210486) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730652) (lf 1008916274136809516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 945864786217418822) (lf 7852597349) (lf 7852597349)) (lf 8658067553)) (node (node (lf 6509830169) (lf 1008919579315667022) (lf 6509830169) (lf 6509830169)) (node (lf 4899528713) (lf 7600959383852160712768) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (lf 3440943))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 1008923977362178134) (lf 10805813393) (lf 10805813393)) (node (lf 7047028745) (lf 9298059838636526469184) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 93467883945996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 9150485859658302554128) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810629) (lf 8265123242996786741326) (lf 1810629) (lf 1810629)) (node (lf 8389599349) (lf 120957419880486) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537312403) (lf 900827138058944536) (lf 10537312403) (lf 10537312403)) (node (lf 4362543129) (lf 9150593950447406153752) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1004411578487455764) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 6936777505910978658346) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 1008913531129298998) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 14362001452) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 1004423676470984774) (lf 15906709733) (lf 15906709733)) (lf 8657969249))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 9150566950839874437184) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 6936804511016068513804) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 9298140877041540218896) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 9150666047623862812768) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 103366038880306) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 878301993364799516) (lf 14429659287) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 9297996768450533867548) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101304989) (lf 13154902084) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 7305793459875714990136) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682637) (lf 12885450816) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559293) (lf 119858445107246) (lf 17248559293) (lf 17248559293)) (node (lf 15638257831) (lf 990868890009567240) (lf 15638257831) (lf 15638257831)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 58827026554891) (lf 85771570872336) (lf 58827026554891) (lf 58827026554891)) (node (lf 6510207049) (lf 8043744296414825070664) (lf 6510207049) (lf 6510207049)) (node (lf 7584211049) (lf 8560199054298754662412) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 1387141674337452052) (lf 8264961083723387158552) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 14430052505) (lf 1564680) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710259417144) (lf 108864268189756) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893333) (lf 1135014318951071772) (lf 10268893333) (lf 10268893333)) (node (lf 4362575931) (lf 123155772080156) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450695200) (lf 15570108511) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 8560280145480326545468) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 963880284506996808) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 9150485880549023481910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 16375513096) (lf 132506789404873) (lf 132506789404873)) (lf 3490065))) (node (node (node (lf 9740205143286557491204) (lf 3244381) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351139265865949226) (lf 9150404794865009737744) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 50033618214931) (lf 123159664394326) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 134150351650836) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 9150485864056349065240) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 14966423564) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 127556905664586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 138549404860460) (lf 12550643867) (lf 12550643867)) (node (lf 4094009373) (lf 1135009369000722476) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 1004411581171810364) (lf 1990887) (lf 1990887)) (lf 2056383)) (node (node (lf 1826967) (lf 15033983072) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 109963645616186) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 1062952873400696840) (lf 7315742763) (lf 7315742763)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 1008926174237950042) (lf 12953329817) (lf 12953329817)) (node (lf 127556839325892) (lf 123158187999296) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429788191944845590572) (lf 107761535320076) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3391851) (lf 24740957921293) (lf 24740957921293)) (node (lf 1974447) (lf 119856431841296) (lf 1974447) (lf 1974447)) (node (lf 1613973) (lf 9150666037728258162766) (lf 1613973) (lf 1613973)) (node (lf 16980549875) (lf 97867943788586) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 963859940656201752) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 837755296490553372) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 1099000914557960212) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 9002839863767970807850) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 1135007172595253302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 16643981356) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1044950575089516626) (lf 15906676933) (lf 15906676933)) (lf 17249050865))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1135043456478969976) (lf 12282355879) (lf 12282355879)) (node (lf 5302181903) (lf 9298167925027583557696) (lf 5302181903) (lf 5302181903)) (node (lf 7449731119) (lf 8117396131735627300876) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376418857106) (lf 9150666003643397701648) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430036119) (lf 122604942254092) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 127555295051826) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 10940022812) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 8855301932278463594524) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 13288333382) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8117459206319666413624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730837) (lf 981890282822516800) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 990873288056143880) (lf 16577781927) (lf 16577781927)) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3162451) (lf 4765048839) (lf 4765048839)) (node (lf 129204361715851) (lf 9297861653864642740240) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510206993) (lf 9150593976835685220424) (lf 6510206993) (lf 6510206993)) (node (lf 16175194349) (lf 91269397528596) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143082815497) (lf 107212047745040) (lf 18143082815497) (lf 18143082815497)) (node (lf 1387172460931514388) (lf 7379562404179991855128) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 2040009) (lf 107758515421192) (lf 2040009) (lf 2040009)) (node (lf 136905775554745) (lf 127555966140476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393365) (lf 107214866432044) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 8855419025868775440412) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 15839518828) (lf 843877) (lf 843877)) (node (lf 974959) (lf 8560181070686570725444) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 1080973874818842696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 119858981978166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 1044928579017981960) (lf 136905372803301) (lf 136905372803301)) (lf 3424537))) (node (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 105562780467216) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 123159932829786) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 8117396136133673811988) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 119856968712216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 891817738975625228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615707) (lf 127558113624156) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187741) (lf 1008911876090232876) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 909834883244310596) (lf 1925315) (lf 1925315)) (lf 1958111)) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 119859250413626) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133265261412394) (lf 1044942872669356040) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 1117012567442522202) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 8265069192104676802624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 129751768203276) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3285391) (lf 86321394720907) (lf 86321394720907)) (node (lf 1581201) (lf 138548129792016) (lf 1581201) (lf 1581201)) (node (lf 16443285653) (lf 9150566962934502342742) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 108863060230186) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 1080971123154092056) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 1008892084880769052) (lf 16711622839) (lf 16711622839)) (node (lf 1567320846489067548) (lf 14966669354) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658419772) (lf 8560172049193664806954) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 1008908582051905594) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 1008926169741606956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 1044956066809110620) (lf 7449944167) (lf 7449944167)) (lf 17249018081))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 7084234350616960499728) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 117661166649416) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 7231970430594467725324) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 7852204083) (lf 900803493190008856) (lf 7852204083) (lf 7852204083)) (node (lf 1843415) (lf 107764958093380) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 107764488110136) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 981891931620196380) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 8043681221830785957916) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 14966931530) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 8707854095871248138296) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615939732) (lf 1116999922857476160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 7600923349557583544374) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 12348489736) (lf 66527500738633) (lf 66527500738633)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3293523) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 9664036880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583899665) (lf 9298276015816687157320) (lf 7583899665) (lf 7583899665)) (node (lf 17248952557) (lf 103364025614356) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 878307490117713936) (lf 9731956877) (lf 9731956877)) (node (lf 65424633159703) (lf 8855301930079440338968) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101141145) (lf 122609640030216) (lf 15101141145) (lf 15101141145)) (node (lf 17249018101) (lf 127556503011396) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378259) (lf 1597484) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 11677319212) (lf 68723570860077) (lf 68723570860077)) (node (lf 876579) (lf 1004413778718703654) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 8707908158857985982556) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 13825761358) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 8265069186607118663734) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241481) (lf 891813885987192840) (lf 15638241481) (lf 15638241481)) (lf 3490077))) (node (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 11745452199) (lf 8855301925681393827856) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 131956428636256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 93469628776486) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 734172511369134104) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 138548666662936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1062972117002059788) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 134155988795496) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 878304194132918326) (lf 1286173) (lf 1286173)) (node (lf 105565801365660) (lf 927851479636181036) (lf 105565801365660) (lf 105565801365660)) (node (lf 8929278100447367282850) (lf 1044942872669577284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2105473)) (node (node (lf 6509830173) (lf 16644595832) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 138550948364346) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1098999263142838280) (lf 15906726059) (lf 15906726059)) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 8043744292016778559552) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 6936741460621285212172) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79174300680324) (lf 3539313) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 8043744265628499492880) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 127554758180906) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184537) (lf 100066027552796) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353243) (lf 12819300408) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 8117414170323392626744) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521223348365) (lf 1135014320964337722) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 109962840309806) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 9395339272) (lf 6912794663) (lf 6912794663)) (lf 17248821441))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 1908921) (lf 9150269686876188377104) (lf 1908921) (lf 1908921)) (node (lf 999912930287337614) (lf 136352864600136) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 8560136003903971360780) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 4094107669) (lf 7084369463003828371480) (lf 4094107669) (lf 4094107669)) (node (lf 15101255881) (lf 127556167467103) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515496) (lf 127555697705016) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428896601853558792) (lf 1080971123422527516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 9298059818845317169180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 14765514844) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 8117450201319434911804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270363) (lf 13422362691) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 13556596744) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178765))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723179) (lf 95667175669776) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271052682723344) (lf 131955220676686) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 7852679251) (lf 115458653700116) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 13087408144) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 7896107267041817853976) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 129757338238984) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 127556637229126) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 123158389325868) (lf 6107127819) (lf 6107127819)) (node (lf 8389140541) (lf 1116992771199516716) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 891817741928415288) (lf 1990885) (lf 1990885)) (lf 2105535)) (node (node (lf 1564827) (lf 14362894422) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016073) (lf 882808885621522440) (lf 16712016073) (lf 16712016073)) (lf 3440927))) (node (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 7600959357463881646096) (lf 16040452263) (lf 16040452263)) (node (lf 1728661) (lf 138554572243056) (lf 1728661) (lf 1728661)) (node (lf 2007157) (lf 107763280150566) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 878301993096364056) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 9298086838244058185752) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 1004393986301149204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 8707691956389057855526) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 12215148598) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198940) (lf 1080973869248479276) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 945864779774967878) (lf 7047258181) (lf 7047258181)) (lf 8658067521)) (node (node (lf 4362346513) (lf 1080977171206242382) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 8043681241621995257920) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155)) (lf 3457327))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 12953329821) (lf 1080981571400237142) (lf 12953329821) (lf 12953329821)) (node (lf 13490512069) (lf 113262583201856) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 97865930522636) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 9298059812248247402512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007261) (lf 8855446074954330406990) (lf 2007261) (lf 2007261)) (node (lf 13724936103172250681444) (lf 127554489745446) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321931657349) (lf 10939990040) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 9298167903037351002136) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 1004413777510744084) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 6936804527508742930474) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 1080963977066709046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 14630469676) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1004418179181199434) (lf 16443580645) (lf 16443580645)) (lf 8657969217))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1117024659922944112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 9298140903429819285568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 7231952416195958210572) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 8855446040869469945872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650899) (lf 9298240000213807661152) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 107764085456946) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 7379562406379015110684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 13154115652) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 8117450199120411656248) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719763613) (lf 13087801408) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526433) (lf 123156980039726) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 1044912086343319560) (lf 16040911047) (lf 16040911047)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 90068884532266470469812234) (lf 8043483056850111528976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583948873) (lf 8265123239698251857992) (lf 7583948873) (lf 7583948873)) (node (lf 7584194665) (lf 8560280119092047478796) (lf 7584194665) (lf 7584194665))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 9346855575561) (lf 9346855575561)) (node (lf 1387172460931514418) (lf 8855256894083166552088) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1843401) (lf 778248) (lf 1843401) (lf 1843401)) (node (lf 13872528070710125199416) (lf 111063291478076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393367) (lf 100066497314860) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026797) (lf 131951865233436) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304993) (lf 15571083368) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 8707854098070271393852) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 1008916278633300040) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 9298059833138968330294) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 846767993437601800) (lf 16175145191) (lf 16175145191)) (lf 3326229))) (node (node (node (lf 9740205143287027277830) (lf 3277149) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11068532865973856059404) (lf 102264245534736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512453668972421186) (lf 131955757547606) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 6936723450620822208532) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 1008895936393117712) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 9298059816646293913624) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 1004400582834143244) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 129755928952906) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 138551552344108) (lf 14698127515) (lf 14698127515)) (node (lf 8389107757) (lf 900825483422728236) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1004413780195098684) (lf 1892547) (lf 1892547)) (lf 2023663)) (node (node (lf 1564815) (lf 16107044899) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 8265042167208377647162) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960523) (lf 1098981670956531720) (lf 7449960523) (lf 7449960523)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 1008926176385433690) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 108861046964236) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953444497) (lf 123154966773776) (lf 12953444497) (lf 12953444497)) (node (lf 2007189) (lf 9298276019115222040654) (lf 2007189) (lf 2007189)) (node (lf 139104933028069) (lf 101166478721066) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 963877532842246168) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288719513) (lf 864776894657429532) (lf 106115288719513) (lf 106115288719513)) (node (lf 1567320846489067610) (lf 12819152934) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366077) (lf 7231970447087142141994) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 1135014320695902262) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 16912449580) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 1044950569250971730) (lf 16443547845) (lf 16443547845)) (lf 17249050849))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 8560117989505461846028) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 7084252369413516525592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650839) (lf 105013293342740) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 129754318340146) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 10469531676) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 9150449837458353291292) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 14966898758) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 8707755016679445807160) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730829) (lf 1008911880586788928) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 11140382728) (lf 15503777959) (lf 15503777959)) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3195219) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 837748699420786704) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583948817) (lf 9298167929425630068808) (lf 7583948817) (lf 7583948817)) (node (lf 16175194345) (lf 93468420816916) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140957193) (lf 878301992559493136) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 1646745) (lf 122608700391432) (lf 1646745) (lf 1646745)) (node (lf 16712130793) (lf 129754989428796) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416458905) (lf 105564055535660) (lf 12416458905) (lf 12416458905)) (node (lf 4094124061) (lf 9150666010240467468316) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 16376127604) (lf 876645) (lf 876645)) (node (lf 974943) (lf 8560280149878373056580) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 1117002669690388552) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1062942977795899400) (lf 132506789388489) (lf 132506789388489)) (lf 3490073))) (node (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 7600923328666862616592) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 131956025983066) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 8560117993903508357140) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 1116982327450206224) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 123155503644696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 909804096918732812) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 129757136912476) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 1080971124630487086) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 1116998268757737516) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 945863680263340100) (lf 1925283) (lf 1925283)) (lf 1958079)) (node (node (lf 2214830105) (lf 16643981347) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 123157785346106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1062957271447273480) (lf 16040960235) (lf 16040960235)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 1135026963804553306) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328519691862294538) (lf 8855365002464456196160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 134149814779916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974465) (lf 8265069165716397735952) (lf 1974465) (lf 1974465)) (node (lf 1098999269451923604) (lf 8855446079352376918102) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1135043461982863588) (lf 111062083518506) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 1116982327987077144) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 1134992876326191132) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 12819251250) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 6936804531906789441586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 1080966176089964602) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 1117015860944044076) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 1099000919389798492) (lf 7047274567) (lf 7047274567)) (lf 17249018049))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 83572547584016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 119860189937736) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 7305757406889440149516) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 4094058517) (lf 10200907800) (lf 4094058517) (lf 4094058517)) (node (lf 1761481) (lf 122609103093823) (lf 1761481) (lf 1761481)) (node (lf 66528440393833) (lf 108863999754296) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143619751945) (lf 1008895937198424092) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 8265042150715703230492) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 14094426194) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 9003002001051137835064) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615939724) (lf 1135012670153392192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 12616957960) (lf 66528037642313) (lf 66528037642313)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3342675) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 981863889644126224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096273) (lf 117661569302606) (lf 7584096273) (lf 7584096273)) (node (lf 17248952553) (lf 107762072190996) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 900809545336029200) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 9150449835259330035736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950489) (lf 122610311200776) (lf 16711950489) (lf 16711950489)) (node (lf 141303956283577) (lf 129755526299716) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378251) (lf 119857706909740) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 864791188308672556) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1004418176765280294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 9003056064037875679324) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 13825065027) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 9150512902146787754038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 990893079265738760) (lf 136905372803273) (lf 136905372803273)) (lf 3522845))) (node (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 9150449830861283524624) (lf 11745452175) (lf 11745452175)) (node (lf 1810643) (lf 136354475212896) (lf 1810643) (lf 1810643)) (node (lf 16846315699) (lf 97867675353126) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 89620398571544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8265069170114444247064) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1099000914021089292) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 134156257230956) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 864791194952532022) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551351550138) (lf 963880277192015916) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876069) (lf 1062957271447494724) (lf 1876069) (lf 1876069)) (lf 8658067577)) (node (node (lf 2214797329) (lf 963883583041880142) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 8855446063959214129210) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 1062977062656868360) (lf 16040943819) (lf 16040943819)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 1117015863829921888) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 8265105220901695832128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168868) (lf 8117333081340843999244) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798154) (lf 3277173) (lf 85771571798154) (lf 85771571798154)) (node (lf 3959873587) (lf 9150548910053085855760) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 9150593986731289870426) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 129753781469226) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 89620667007004) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 7084387479601361141788) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 14966784056) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 8560136028093227171896) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638229) (lf 900825489529700416) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559225) (lf 7600959373956556062766) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 765688905285599240) (lf 16040927463) (lf 16040927463)) (lf 9482761497348356702400))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 15570763942) (lf 9297843639466133225488) (lf 15570763942) (lf 15570763942)) (node (lf 1071978770998050958) (lf 138551887888456) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 8707709956493916209164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 7852236857) (lf 7379517368183718068248) (lf 7852236857) (lf 7852236857)) (node (lf 16711950551) (lf 105012755791880) (lf 16711950551) (lf 16711950551)) (node (lf 113643749955258445950943288) (lf 129754720993336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598984) (lf 1116982328255512604) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150619963546) (lf 113260167282716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 14764728412) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 8560172059089269456956) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270359) (lf 13423370312) (lf 270359) (lf 270359)) (node (lf 1459221259681833026) (lf 7896107283534492270646) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13282196226605860044872) (lf 14764703752) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3244301))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 7084369458605781860368) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890732048) (lf 136353267253326) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7852679219) (lf 120956211920916) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570224147) (lf 927831143100301328) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669491) (lf 8043681219631762702360) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 134155384815624) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 129755660517446) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 131952334995500) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 864793387331960876) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163)) (lf 2056439)) (node (node (lf 1826971) (lf 15033172003) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 7379562422871689527354) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063176) (lf 891816085010481160) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473695))) (node (node (node (lf 11476885643) (lf 3260771) (lf 11476885643) (lf 11476885643)) (node (lf 16040452239) (lf 7896107262643771342864) (lf 16040452239) (lf 16040452239)) (node (lf 16443482323) (lf 138555109113976) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867123) (lf 108862791794726) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182728842672787832836) (lf 837759151089598488) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 8043744270026546003992) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 860288693830090772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 7305757421183091310630) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351550108) (lf 1117002666804314156) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (lf 8658034801)) (node (node (lf 6509830161) (lf 1080977173353726030) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 8265042170506912530496) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 8117234002149041668108) (lf 15772246187) (lf 15772246187)) (lf 3506479))))))
set_option maxRecDepth 524288 in
private def p33829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128629984a0894714cc25144318a6a10c2209c3b10825105e1d8841688230ec4208446b876611aa2a2c52f0a894136110904ca08f14e482350438402410a81ec38d20793e2e29c8f8aa0530e2c8145035844240d2815c38d20553f163c48fc49fbf0ee47ef4fe187723f827f4c6791fd13f361dc8fcc9f3b0eb47ce4f9b84463e6a7e0c3851f813f3e1dc8fce9f670ebc7d94fb9876a3ee27cac3b51f293f2e29c8fca9eef14847bb428787220a1a221c53d08850946110825084ab088412a42538442094a1e6c3b5079913ee29c84fa884f0ee421344218772108220fc3b9083d2b5e1118ad6887b14f421e443b8a7a10ea220c53d08810bbe1c782ee85e70e3c17942f5871e0bd21a0c38d06810cee1c6833a86730e3419c4237843e08da12bc22104ad3dd603d8f74854f088c15342ab84460aaa23ac3bb08e90fb61db83ec896714ec25942ed871e0bb2178c38f05e10abe11182ae8553088c15442ad84460ab212cc22104b10fbe1db83ee87d70edc1f543e7876e0f9a1f4c3b707d1108e1dc8422884b0ee421243ab87160eaa281c5390a0513fe29c84fe89fb14e427e45018a7214027b7c3b91edd152e29b854aa08b0edc822501b8442406a7dac2231f693e7e1c78f9ea0af161c34b505590e21f3645487cc8fb71f6c0e6505380720f12828c5650d2d413e405885d90ea2172404c8a91011413613b807b04a9412e2d685a50dc9412630886130ae9411e0b78f8aa08b015c2d783ee817b02f405c802a878b0eb41e250438a5e1e242a250418df2148439c47d790461f5a81bc201206d40fe1058150a07b1bec19d462f8c6218bc2ba4dad871e048c1764dab90e2229e45488a69b3736ac6d681810306366a6d6cdad02fa36926d5cdab1b4605fc6f0503b84ea094a81cc7570ebe1cd281bc52f0f1215147e38bbaa06b0ee42ff85748dbf00ec36f433d871a0cf2819c1cf03b20542818d02d040607640da502f8b5a16a43b9502d84060542815c6fb06793ef63c68fbca0531e441d550278b2e012c2de902580ca408e44587b990d61ee2810c0a704e50cfe1c6833ea03f0e3437d833ea03b05940db501b8bfe020c12b50198eee1a1438b50178afa16f280ac63b0c6e15d2809c21b00da091a808ca7b166602345b947a384be1e8a807c4030afa0f12806cc6f18fa141c63a500b806e0f1e2c083c68f4716042f283ad043601b401b87a2905b21ac41650098cae193c3b950078b161cbc34b5005905e1f1e40a87c6a007156c2ae8706887f14dc05b843ea0030e2c3ce821507553ffe3ce854a9ffb1e4439d4ffb8c4a0e24053827087371dec1c1820106c20e6a7fcc77d07310f0e1d6858107853fde0678a8e9f5301b47d44ff59fa61e2c3b94ff3876e14f429d83ee9fe30a1c03e80c10845200645888009fdf2e243028c789fdb02dc06c4feb9dae15fc76c4fe981ea11d216bc38705ad3f9e3da88269f8b0e0c7e24fe580660f0a7f1c3b700a203041f74fe180f210827efc16702c610827eec53b025200ac0b081ea9fb7115c2258a889fb3205c3fbc8bd0fed3f5e0ea81e701b13f5643787d3916e1f4a7e9c6f70dea15d27e8cb130a122e1a051c5f70c7d027e04f801101453f3e03c84229f1314f40608f889f9b01e42124fcb8dfa11bc27f4fc98b0a17cc30c4fc7903e21ce43a88729f8b08041ce4fc3807603940154fc18de6057c1934fbf871a1c0c7dec62f0ee53eee29c838d0e0a1dca7dcc03f07993ede34887389f6b19e407a82aa8377137c63141b98372073c0dd4fb38b3a01341ec47b591661ed27d8c6fb0ee53ebe3c687349f5b216445e87c89f571c343064fa9805e033c04843bf875a0efa7d3c3ad078d3e9604c8191033a07aa7d1c33103d53e864148891914222423f6c203041a0dd23d1c2470fda1e8c41283c69f3f1ac409782f0907b20f445888249f3b160c01c83c68ca3194432587729f3719dc38282ac9f3307d40e685450fb222f44364f978766197406e846a9f2b00f41e64f9382321a6c7c8c13f1f1f1b147c6c7cf10ea22b27c5c6f909fd1b7e03b80988c1f1b3c36f87728c170ee47c5454f8c1e153c3054f8b8bfe020c2114f7f80ee09d412a40e7821e008407280d70131039607380e503d51f967bf87e49f1318f421f473f8a7a18f4221473d8e7a1d5439f4f8780aa00aa7b9c2231ee51fae29e843e8f631ec43f54f858fd220e643588389f0722c441e48318f4620c2002c005000216641144f8190623dfe45888849efb17942f18e9690a722c43f64833906620fa3d5c7ab10a5221e2cb83d68f4f1e9c44348338f4e20ca7bdc841114221423f3c8b30fcd187e45887e4825b081404b81b2825304a4096802a8c37187c2ad861a9ef304ac093802a823f048408f802a9eef1be40b384fe97770e0c1cd4ad781d20aaa564c08d01a52af65648ad706120bf455e4ad795922eec17d8ad695930c1c17c830515913dd610f828104a13dce074866f05553dc60e881d9036d3dbe0b1816708493db60e981db036d3dae16d83209ed3087c2b282a5046d3d9e7b38f691ed63b427b3cf67057e0ac47584f6b856a3a927b4ceb31ecf3b0415c8ea29e3f3c7c3238f209ecb30e422b8a7a9ec711442238c5a9ec30c1418389189ebf013c02981ea87830eb41e04f5d9eba3d7c0178df89ebf36a47aec031006a36727adc2010731) (ReplayFast.packedGroup 6 0x453e35782f485b31a7c08e82d8a29b14340c5514b82321a6c2505149901e22328a3c50718e13f0e03b82211f8545160fa815b0a123f567ea8544a2870c0c08b869d05b13fbe7f78c7488ff11fc2815141825e12ca89fc1fb027d03ce34d86c081df03cc07781eaa24706dc80e816304ad43460fc835d0efa0c141cc50c9871a05940f550bd817e18cc864506982ca0cfa7dbc05f217d3da67b490bc97e71e1430286ed0a0e1c62554c5271f6e2aa488d4bab845a0a1a554caa9016e0a2c14a912d2246021c04a8bab18222e341008c8d21762fcc121834720d220643f98262991b095431a90d09553149c63b8aa9155b112c62f4aa99f6e31ea54dca9b194a2ab42268c8c95372a6c22b844f19112a6e554844b153544f631e80c1088144ee1a38243211144e62ef823ea26f067c0725135a1fa3d9a899c329225e2eea898c20104860d1c379815f20d20ca4897c80f1031447e63d911f18ed44b61028feca25701dc894506ba0d6099a894c5f504a9449e31283470486099c3f887f50fee207413881c120dd3ede14c8fb6a1770dc485d5125840241a27dbca9322460a5c14681ff089a449430186110c9a2eac62f8c11171a3edc5f98243068e41a456488189f6f1bec1b88fb6a24b448c22684530f1a30f484b8c5e9f6f059480f91131f6e0952890c243068e099c3f887f50fee207489051238a4e31da890c2710e862eea88fc4511879446e88d8a92a23b0594815511b98ee115c63d511985f2299288bc2092039445640b839ca227076c826833ea1d31bcc874480b823a1a7c0e6880b05ad040e081810b00554406880816b054d44462c58696a21f0124115510d80be04fa880cfb522020aa2885c5fd04ad442607e81ef0311441e3768718a20b1f3c405510398ee14345a451018cee13fa2cdc59b045543fe14f8fc0a1fb03a415350fb88ea125a87cc46d0ebe13fa87bc3bb077213f2874c2431ff643a419450f582ca06d2879c01b021d417682e8184a1e31d543ac90ef8a0243b60ed87eaa1d71f5c0c550e9901e1fe2873c7cd0fb1439614e82f0a1c70244870c7c1105d437e3d38826a1bb3db406c50db8a0e410a86cc209214d42be1c690aea1af0f6c21d50d58f9a434e40d839ca1a317fc3f550cf87be10f2866c21320bf1e3c82f50cb8532186a864c3df0881431e14b861aa0fb08243cc907ca18b2eec0c590c38faa207a7eec0971fb943060b08163005542fe08b813ea17b0b9415550bb82ca407a85cc161020a06d285bc7570ebe1cea85ac7c1112542ce8208483036942c63548772a15f1bfc19e86738ce61dca856c62d04e142ae103901ca1531c0c19f507f86c641fa853c7990a9542962fa8252a1471df4850cbbb213f1c6484ec89f1031426e08381010055426612183288a4f1e3c29350978bb63e6284ac1e102a1424e1cc9059027d42463828502a11f1a7c08e84a2a11b048c178508b8076026a3edc7d30fb51f5e3eb88b8a113057c3798328a10f1a3439a508582460bca830c79920c1420e82d8bbaa103046409f507f8efa2eea83ec5250a9541ee0b38500a0f316bc1f6507783b6036283ac203021206ca839c1710e0a1402838c1f320df1e1c5dd505b8f8a207a293c52720b541b65dd826920d71fd440e50698f122eea7eacfd50315419e03c80a0a0cb1be4280489d90422272831c2130a954186109905f8a46152a82ec7d30f95416e104854aa0b31f3c40f503b835e152a813c5250365408625a83eca01f18b41394fff8f5620aa7fcc89f11193fc61cf837e9fcb0fbc2064fbd80f63ede04187ea9f571eb43f04fa9839a220a7d2c63308813e6631986589eff14342a24f5b81ea19e41564ac98fe60992073c03b01cd231601d8fa4918714bc7cc48c187fa409a45fc3b91fe122f62bf8faa917707c456448b78066403a45ac6f71f7922ce10f903a91630e2481048a98a6e3ffa450c3831ff10f1e1d683c691370eb47f2488784be3ea243ac3af110d21ae3c58fb690c308847bf439d87060e72138c38904e1091e10d824687ab0ebc1ea43d9875e0f6216cc38705b108ae10c822a8453086411442278432089a139c38904e510561d8841484df0e2413742a1843a0a82411c3831eb50e661c18398872f0e0c1cb439587060e52234c3b308d10f5e1d783d688cf0ecc23347dd90461f72410c8231041204e4118812839b21d40e647d590ea1f52421c8751085205643a88608f8b21d43e247cf90ea1f3a006c81500191f0640a87c08f7720543dd47ad90d61eb242ac86b10a9226644d88988ffb226c3fe47f591361fd2402c8a91009216e454885a8bdb22dc2f6489f916e22d2407c8b7101d200e45b88028fe722dc3f9487f917a21fa3d7c8bd0f5d216645e8858901b22f44064807917a201a44ac895113d219e44a886690cb2284432484991422122420c8a110811efe45087be908f22cc4234879916221e23d0c8b10f412136458884c8ea723143a9488d917e1d4a441c8c30ea52206460875290ff22ec3a945ed911a17b22abc87f0aad21f643e855690f721ec2ab487990f2155a3f1c8830aad1f864408556839b1f840e647df8fbe07323eec7e303991f663ee81cc8f5f1f640e6400d8f5e00323d6c7ad00191ea63d4800c8f4b1e9400647a18f420032192c38506490c9e1c2832686530e1419444ed8a6213b224fc533093d)) (q (ReplayFast.packedGroup 6 0x178432e8dbd202621444208855233701bc8cd501388d6137c42a47ad801e004c016803f07961eb242ac4851b7d1eb63d687ef9b660aec6d447ad8bfe17cc2b585630cba0ecc15682ab064636a46e18db101ba0b0410d806d202636d43f782db10aa1eb46d78469009a12641f68dbaa3df168c1f551ed8ad6095a8f5c32b203547a606e8dbd1b7e01bc0bf84df08d6215c42887c1108221940478413089a14428f3c7670cb14796234800907b1478e1cf8376a3c31be427d51df8bea18728eec5f50c31476e13a9128a3b31ab42ba51d78be6108a8eac5ff0849474e0a7814703d547462cc80490451473e19582aca39b165c1fe804b07ad465e235919710e9404e2f2825f2025472e37d8736a393166488751c78b2e0ff42de51c5880a191c2dd51c38102020c19f51c18d6245028dfc783073246f668b86c0a36341fc8bbc7af102d43160f990c4a2e31cbc8b840e381c6199c23551718b1634762f9861c9a2f20844574cf9a302345c8bb8d1d19f20adc6904d1da30246c48bb8d1d1a2e348415c91711a9d46ee3c186c1237322bc410839ca36f1e0c1ce51b586c62d928bbd1811a2e34948d88d1d19c20e341c591b522ee33e28dad1b50576353a8dac03901b60e341c7838b06ee0dd48da8175105e1f1c07f813322dd46d639783c71a9146ce26f846aa363345c8d88ce119f20e341c582b122ee34828d8c2b31a2d1ec63d8882ea303460467051af8092413a8c0d181071a0e3c87e82a90cde46bc1c6838b06ea06bc24b51af9a9e33e41618d20a35b187c11451ab90563e728d4c013004202728d3c5e50c11469600c809ca347004c01080a0a3430e441c586530535467e1c6838f21f946762ae856b0c3922f62f288bca337137c20b4d61880a165c0258d60a3330ff433251878b2e191c8c3518d87220e2c14d5189819e018a8c3c3f90b7545ae2cb83fd0096191c8b0c06319d7408c2dd4ccb885601bc20a4cbf997e00cc0178cea997f332c01b8cbe9a1f165c2dd48339066105210ecd0f047608728a1cbb10606300a88ac6d90bbd413e01983c51fce018a41cc4770a011f8641c87e09b2700cc41788270f761e9c0328303202d36362b1861c8fff0e341c783910c87094c8c38250843b1ffc10e8d430afa349210ec7ff1a1e190c10e4d818ac618526bdc5590ac618626afc11901e634ae7c6813a99ff17cc7e7466580960192330c56b0d2d190e6928643231a0e3c1c58d431a56345c1fa86611a3a3314019804b0cca353c32f82b91a4245ac38483c5105e20ac3dd889500ca1a1c659c13322cd19963218d170cc234748b88cf9056e3484397916a8cc30e341c582b50562353c8b08d20843b087468b8643871a0e3c1c882a9054e159400d8236843b08746a14381905a226a048c06d01210876662918d1a560e046928cb31a9208743218d30843b00cc2cb83fd00960ebc10e85e3078a20944178827106221e43dd8cfe8c8700cc659859707fa012c1d7821d0702357c68985e51af6222c3f085bb0b7a199c33286610efe190c441885d078a209441788310f760f648a580649af700cc1fe8d63905a0f126b0c87500c6113c2dd4d5f871a0e44681c5ff0106096267fc7a710ea0f6433386650cc201942dd85bd0c46452c3bf8ced90ba220a3ffcd0f0ffe163c1c8838f0ab208dc1c6855d00360abc6a78d17091a0aec67c4bcd801e0f323ffc7ff19892f262f584148fff343c8c6876f03ce11048c487ff19fe343c8c6838f08f21214267918f099a131c6988bc91b0235ec26f8aed18e22f3408c91430d36413a5e4cd0f231a079c3b7844108560e3c1c58c0718b62f2462f8ae903f61e041809143100e44523ffccff1a1e46341c6876f03ce0e040ea81dd071e0e441c58fb91f2a0f34007801108f212148c782370366158c2d28425088634c46768d0317f22f945ce8bbd186e2ccc619811d02be07cc31680af232a1ffc1394ced83aa07740d98d811af633b46aec4df1685340e1e883fd18b2363426f8d9299ff343c8c681d503ba33fc2678fb91f2a12148c784bb099606cc6318c3518ca08ec5a08ced0a120ff46c94cff9a1e46340f1838f0ed60e2c23c848d091612cc6048bcb15d60bfc11d823919fd33b66768d0302fe360267fcd611abe33fc6ae8d6307fa165c06e804b0cba0f6423491978f5620da8cac535015e0732519ca33060228d28c9c83110e94646242854aa31346248c7c76503ba11e424284fea31b0e3c1c8918b8b5e015c11b5189871e0e4420f8421230f158c00c8236a30b17cc7e643d58b2e0f528c1c4ef1f992d7e03885eb082d0d5e1ab8b5ea3030e341c780f50cf20aba8bfc58908163e528becc2f06062ee28bdc38d072245a28bcc38d072242928bbc1a906e945d633782a8a2e701b40495171871e0e2c0a6916f8dba0c828b6c1b306e945ae1c6838b06ed45a603b8250a2cf1ad4190516587fa165c02583d8a2c7168c1f651618e5e0dda827d04f0945310e1ae88a095070d441ae8bde94fb2a0c53e8c41089e2a0253ec457089629f2541ca831886113462546738cee19ca8afc68d0d2a40528aec7ab0aad456e34d811909454566024803322af01947f383c09f0f07ac0778f86a2ab1a6c08c878103f604ec3e487cf10b222b425186c5079e16cc206515382e21c1427f5151816202cc015505ba0b60e72454c2151151) (q (ReplayFast.packedGroup 6 0x20ac43380e10a7216f42dd86b50c8233548c2858b19a2328c33786970e121cb465b4cd581be0fd42be8039078a358466e4cb79a6a350465b84df0a2533462c590070e5e15ac30b4cb98f02451265bcd410302348a651cd19056e348a5c8c0df07ea15f42478cfb00720f1441387a7230d2d46195837c916f00840098098911b112c2dc40df8a7614f406f4861880e136a421c69106fd20f6414880b9122181a3d1c7330a551bc630f87b281c314ec29e80e08d7301dc12a46b78bea2182306c7bb107517b62c68f948bd31904384861a8bcf0aac1a0455580ee02822a9c30509cb04ec82c8398893b12745a843ad8532027a049c2990c2d002600491f90125038e2268b90812733ec6a680091a8e487468a84891a82024c2468d288127179412f806d0af20eb401b84e51aa611f469d900b0f4620944178829064621343e088912436024c3068d190a16038a273d0df202d13961d688bd1f42402a271c021021d12766518509194d119614d8239050d10c6074810e885f10ac91243d3a1be0f120bdc403113502b60d687331fe1002600484890159046e2fa825681c316642cb80df9a22411469740d184021e241ce8fc7208502b60048d471a0e02b42428d010afa00dc1fa83c5104a20c421591cd198503360248d58815b02b400440c78fa621bc2a240ad9a8e14f429d8d05208a33f466184851a0202b42438d0c815b15ec024802f08060f1441787bb2311002667d848d19ae48b469480091a6a00dc6a3857d075a11f429d852d0a7a01bc06f8cb91b22031c20188b7015a209441788271062187c7c187bb0f821e9c20b8415019a13940688d7f208a355c2cc8049239208a48ac85bd0b761a7431281170d72139a068c597009610bc06883d881bf00dc8cd883d1f4d031e23e8cd48013335c9168d291a8e11f42a880091b0e364403785e70bd2335423e80cf018d03462de80650d6e1ae4676914a818f02b401b857d1f4e20bc3e080cd0806209c3d38cb90a5a023c0bc8d97209e1adc35c80471f5102b6201857d008a031a004c5530aa2335c9168d29006e351c2be853b0a5a14f47d38825109a046c65b8d8b19a2100c05680e308ce11ac005800901c2034406f8d55208a0f4a063c0c7209d033601b817b019a023a1e9c08703d2075c06780d9081a29ea06fc403104a187c01b91c9045235cc6c980af1015034629c853d18b102b62018cb7006e15f47d388270f4e209430f88310aa214ec296853d0de2138c05691cd1af241146aa8049239208a48ac85bd209e16ec34e8625022e1ae406380cd1f5102b627186f1080632dc01b857d1f4e209c4238825105e15541d685370a5a10c406f920108ca0f4c056806d01a10f4e29d853d08ca0f4c0068d79009241146aa40d18c4e32dc29b852d1872133463b86b70d72220c44681cd0bda0344323846081bf21342a980df08d2046461c84cf15dd10c631384e30de200dc2be8fa71056225441787c1104a213441885530a0e1a1c35b86b91106210c66f843123ca12747fb4cdf8156337a8f2c54303993fde2a9855123c90f4e23283d30f41337e01b8509089a023a08dccd7245a34a401b8d470afa3e9c412884d0aa6154403784df08ce11ac004811b19be209c3d3882f0f7600dc2be84031b2e16ec6b980650efe0c246af4d978afa100c2de411b99ae34a46a384df0a72046c6648403186d046e66b8d29006e351c2be8fa7104a213441387a70aa20fc42de8d470d721adc2a98cb10bce14b42f4888310ba137c233846b0236128c6c2c3cf081935ce0bd80cd0f6f1edc04744e789ce13947d44d59819e413a075c53b0a7203aa66bc537245a351c6cb8d85091a021c6b9857b1f4e209c3d3922f1ab207a40eb853d19ae16ec06c8fdb1fed48be2018cd69b0b00dc2468d729ab314ec29e85990b2e35648228d84a45b123c67d522b89be038a914c0e90559489e397858b23bd473e33791ce878f097c8b990e1078d1af635e88a711011ede3db8062a44b01342ce83d68f531eac3d45223881a136a6d5c1fb0f0215146d586c4a443178c42887ab108220ac20b8003078d36362ac8d8c917b097c45e521f8a7614e429e8421083e00842b58474a43b14e429e80830bfe109a90dc0e9243319bc156521788962bc2056c0ab015a1e8290ac32b06ed484e29d85391fd148461958374a41f0bd4190520d95da1424558520b8a0e2bd251fc44d147d482605790aca40f14ec29c8c630a0e31aa802d00501fd48160d5809ea40714ec545853b0a7a48042268c56a40314dc29d8c648f7f112c62b47b78f7e1eda8a4c6f3229243fa8ffc787072d47f610087890dda141c1ae8c4323f7427438b40eb81d611d27f4c3bb1fd1358641387a7105e1eec41288311ac147e629c853d23ef17cc20f471b8ef61c6a8fac69b02321e0c185839d10361f3442d88a7027e47ce25183fd0d8947c63828171067d42863be86ed214141e602b90789f631e347d851e9a1be16ea83bc1cf20ed1eb601e803f0026004423183cb1b8a19743d68da901ba1fbc1618db7090a36fc0bf91f1055a19dc8f48dbd0846109426e84ff08d6073c7b7885110ca3fb45228b3308a614428f4c03f1b52121432e802d081e47a28f8cdbf08c60cac8a98db1084a36f426f85eb08d63dec8cd5013809a08a242ac28d04a91eb601f87ad01ba36a23d6cdc50f5a) (ReplayFast.packedGroup 6 0x1f343ea92ae831306243eb9018961b0d6c1a28b0ca64305b412a531f8ef603f4286930ea63b4c6c17a51bd8616434434291bca61b1ddc0fa930ca63707641a0531981fa4bca98bc03b021d4c562f78616a627087c11182eea62317e435c530d86d24c32987c1ef0a8a21c443787cd0fa64abe957813aa61b1434342930ba5fe1512984c59f0bbd4c1e2f786189b2f18e46cb5305860a139292fc369161d258e237923c89cb07e427246c78b6e1b1a272c0fd06b613924aec46f09f519e611183bb0cf215d247cc8f711f215d24adc96112c615d23a0c95b12ba15d2363c30124bd1b0e36387410d854c0e06181eaa60307d452052ff90e221bc453889f0d821d1c80c52fd80f6095297dcc3f088a3182883c11921253fe67fc9106a5c7229c44f868525c54bde97b84daa5f311e425952f788da4702935c69524d54bd6290907aa5e734ac36051498a624522978cba7089a2e8a977c44917054bb609782f4a5d74b8475483fd0fdd4ba608e84a0a5cf1ccc4545149870e4522970ce6125c23bd2972c04b22ca18363068062a5c71c543a386c08e37227c38d52e185763ab296fc36f05594b7618582ff17b94b6e10291b29f5b3eb409f52d98a1a0d8c7e352d7888e2e0a96ac1d905e94b4e08b82d6a5a3045c07e905ca59f1a6c25148a5913e229282ec1ef20ba04ea966c5190a014b2e822840ca593012c9368d0ea58f039409852c5888e3052961c76f0eda1d9c17a833503d54b0634e83030d89439e873813aa57f03c40f552bd816e01d403c91b3251610f279bc7130e1e3cda95dc46d09b54ae61ad8fc6a56f1e047c6c13f1f1a1b0295ac8850c3e404a959c12f05e54ac61b8873aa0271674809528981e24a22946c3631141063e0ad90eb220d06369468500828306340de818e827b05040df813ca55f07140c452ad95b22fe41858c3ca557136c23b84b2a5530bf452f52a7835e0dfa952c7832125308e56a8309185d2cb65968cb918454a8e7798dc308063b5a849c1f921254a8615d8e4e9d533b8472c82bb1d514a7e3028c12a53b181461f529b82e20d027f3cfe700d13e3e34e8f8f1f6d4a662cc91d10fcb1f942dd47ef8fde371294bc4d309aa0c8294acc17089a30a2949c1f925230e64947cd170d8949ae3b0875924d54a360b8816706f94a2e02a84ad07d94a2619682aca50f1f3440488a705ae04ec15d86c0a50b1ecc0314fa98eee1a143604b5d8d3a045c7d44b5796ae2d7417c8b6ea4f73ad493d8db4a5071ec466f52678076499a940c075032e028293fc21703d549f66e283f71dc149ee1fb8eb6a4f300c46dc52778662095a5abc2fd060e2d5a93ac13b038a0612939c1af013d49c6072810ea4df14a404f4fc7a0863f1c411526da046018a935c5230e6949a6025904ea4cf06a408780210131499690882f4a4c703bc23a5261845a0bca92fc69d0d890a0e141863e96cb0d741a28b64a4bb01dc04e525b971e2d8c1a58b68a4b303b41555257867e41a40b680a0a4ab01248e886f18de2018a929c205036100162cc83ff0b762214445861f105a00141e25251a3d20f12927c5f7084937c60fe8df0a38b15e48e24f6980a63da28a6c1f522993ede0fb8fb6a077082481d48bf872222fa91ac59f246947e607891f8921f07d44874d558a12355266fc57d19bd3ec61c68fb0a30f15e48c35195871246527a6c12b1e9945063589140a49b0d7c838507f83e641fa411c78910453dde29c8f76a497088c110924986ee491e1bf8165068149162be817aa48700f483350dd840a4372920c59f0b421dca91fc5891f292a5e28f8a9685af1a7416b451b8a36436254bc46d247929f654b8a7ca47b059c27f523b8582371291cc7670ec219ec31752378ace157c2ef4c8780aa0fa254cc1d903a206ca54bca99152e112422a8c86952f2a6454b8447154d109e2fb8426a46b17bc2c285749533114c2288445153148ce02881eaa46348c4547844918b548c62298445151148be917845308a22a42917ca8f08aa31d27a6c23305e537c61ca8fd9116137b610280b303d537a67a68de91be20fe46f64de99bd23d362008f4c9bd337c46f4520187f63b72114c59904513d3620283fb1e9937c61ff83f31be147e60ef81dd23cb19cc15651b38a7a02dc0f5518983f204ea8a0c47b2281243e2848544921b24344878574a2b307cc0fe81f91461405e26f922b0a26402e43288509fef17fc04185210849365e31a85749b27152c0e781d30a021d843f54d87810213cc2124d7980ee095a6b9c7590ec21cd26b0c159069e1e040fa85090a8a21c4436886f114e20343e986c71f820aec0c44d59840e0eaa6aac15b1aa9355e0fa81889aab07d40c54d0d86020bfc5824cfd8f0203ca676c2bb1a31337e1fa905299bb14ec29c850918c5335e29d8b4099ab03748d94b918a7614e433684748fbb0d0c0d84135826a122c6944135a45a04d466a8b9101be0fd42be80e1007203741e2882f104e1f1c3d385bd0fba0c2407f47dd890e33940bf8d40826b2e4467280df07ea03842be85b3001200d41e288270f4e16f42dd877f105e1eec412884d1062335406e867d0a5a32c4664804b239a19941ec904f0c4604d409b849b01e602a445188af0fba21fc275866308d5335623d8d3a996f03cc651c85911452e4623d8d3b245a2e4401c80df07ea15f41e288270f4e)))) (q (q (ReplayFast.packedGroup 6 0x343c7c088748d4716142ef46a18d461a842ba53ff83fa0bfc86a8fb69af317d46bc53fd8f26412435086890dc94fee34d86c4a7f3078422053f790363f129fad13f20b23f129f9c29b27d3030431e93e91f1144360fb910ca3731e0418391b919f94fc620d8442a7df1e2c39a462d87b644f2275c30b1f89128631683890a62206c40f881710b6465443f84eb09414a869508e8ca4a70814929873303654fb6011842480d306cc033c08719f10006034800100cd4f862d58772973f49042ef4a8395064f82083c6230c4a2e7a080c10702020e4405e81eb02c6426a9f5c21f050d4fa680d8286a7cf08e40a853e580a20fa29f1c1fd17754f86602834517d54f7e0918150a7bb07f49c15139843e15a42b09138a10707f484180d2a7b74f3421d53d98b6e1b129ebcd17072d4f569ea8b6706ba2e029eac35906ce30129e9c109036936062ac8d80a7a3097476653cf8d661dca9e6c3ed00a21faa947d28f073947ee0f8836b011a063a899c35d0efa47ec86845cf8a521cf22e6c7610eaa19622e2c5c50b9e3f4a2e1c23905e907062e685c31fa506f61a382430f0e18940de82710382071c89941bd8ff21fdc4078817065206f483753cb8b8e17447e94135826a351a9abc7850ef630c27b4c0ed1ed10a0e2fc8282a5eb180c9ab52bf8f024afa520c1f7148145163bf9144a59b1be496652d386064b4a4b1c6fd12c54ace37c92f4a23b1ac49594f8786e24472713c3b71f0d0fd67178e2907ea389a7d9cfb31e5d4f263c08544a78f3e841df53c5a77a3b3a9e1ce0d04be3a4a9dfcb831712112c5c553bda77e4ef29e0cb0d16d14efe130825d1c094ef69d78e0aa773191c7664f63a7723d8c2228c5ca77707e49d553b99ec631d209fc13f20b20e529cad39516654ede701825b1ce94ec69d88ebea76b084c7f653b38d3a1afa9d5d3ab1e292f6608b811917b116a623c867a850716a414153b19d1e097c70446f1805e1bc29d7c25f04c23a429d6cd9d04be36c29d5c89d27214d369a6930695c72b6c57151f583f247d2614cc2918752f260388bc8a7533a4c12d8e0ca74f411c8eb53a584b636c29d1c58d260d4e86036817f011d4e7e08f903ea73b160c77a539b8092012c73f53998b0215f47795361937637364f0845113d1372e31a8fcd252130066008dcb07fe3732600c40518013cfe79f8de307fe377279fc40508023cfa561c3011585028e21980a29fcf226c0198fe68edb088c3b653578b023faa5efd36117be2c9a559cab326ad4e5e1858aeea72b2d1c2238b3ea6c34d841af834916c14d86588834716412ed61818bb4a5f34be426d5357a6c24d5a9c1c78327060e729aac35317c1343634d8c24958b005401180a0955b3434556830b1589355e0ad85091aad4b1602593549e2b1e1c1ce4c29889630ca60bc21f047d30062008f1497f730a4600845108962fea600cc01088a305a614cc29258a2ffa9c9cc0d181e11445fc53918f0e19229c7c7870c9222748375321a07a4c84815538d83a2078406c449f8d36127a9c5c5b70c912ace9b081f903e62aca556cd0d17b50c9e5568c7a85af0b5c0e28326a713147439a53878d0a4e0c86853858a3a421a9c1cd170d854e0668b8fa884570134115537f80be04f27bfc7771efd4df62918738a57f1e0c95f418986d20622935c52324d6421c31752a98d0a1ddc0fe83071886345c0794a4183f207bc520476d8eda00aa51eca3d14ee0c2451a4a3d860a0c1c51e5119a2324aa453b5119860e44629bdd23114f5299634e83011849297e22b8c0e94672994519830b0606297a532ca77147a0bfc5325379839e152a93ac1ef01fa49d2986d30d18a54dde0f9835b18494dd61ef8058a10f1d843ac9086a6e706dc24481b0a69727949a589d8a57f1ddc6164adba57e2b6c57052bf88a2111c57b4bdf869e2f7a3b6c76f0eda03b495f537182220bca9afc07f26bd4dbe14f8bcea56f07ec95b536d8f060e629b5c50918154da62d383ee907320e428153679cc60aec75753658cde0aaa948c0b7087945163c08783185130963c19290965f2cbc8a28c24a5bb2b1c1808ad4a2fb4b748be52938f064a4a9b1cc7d0a1a2d1a9b0c20103ea07ec557535f8bf209629aec0fd0f0a4c3a9adc5a707cd4d66059812b00b14d362ac934c9ec3007400c800f04663de402c4bbf900620624dac119022e2efa481cf61136a0c24481535795a607bc59544e5823213929aac57d209d4d4e1838bc4a6a31e1c628534f981e30342258c06a69b156c31f534b888a26fa9a4c50b18d94d1e34a8d72a68b160482750c383e60d6c99190c303094cce3b787610eda1d6499953438bee108a9a0c07500e607aa7d1c76f0eda4cb497e8fa2a67f03c419682a6a67b01441f5533b88c6128299cc5f904a94cde20684c507dd4cd603f81eaa66740bc11b533183220282997c2ad05e94c2e0078019014119e633c8496a3e70c2c8f941898dda142c0ad8188a29b1a143c0930a918714240ad88c2818f1434063914ca65b17e4129532b90ba207a994c69b023234ae69586c495b7112c56d49638a3e258a993c30303f61e0494383591036208a943c1170d3a4a1a992c505092d4c8e0f9835b07314ae618392b8a55f15942b5863e8faf03f41ad87d6a3e7046434d81f90f060d8c45090931036216c45391f28faf07bc1cc881b103e) (ReplayFast.packedGroup 6 0x6f666384b5198e117c1ea85310a5e06f463684bb097211b465d41bd87aa06f43a584791b1d1d2e29a852f08be0f540de8d9518b614c4636841913c232f466383b90bd23544296900b19b636620deccc708be17a43a585310a5e31b4666840b0f5a30e425d847915de454c02f8bef151e0a6414a828b171231d460681bd174d3336663852f08be0f5466684bb097232ee24b8aef18ee03e41848cba999b14bc2988c6d08da331e297853318ca0f5422f88a9196b1d3c0e187450a66302426484cb18d232d45754cc18a6a14cc62b4cbb8e9e070c0e587451a5532d6185928e995f12dc623484b8e9e070c3a2830b0d8a345c78a483f816e110241bc5330a5e319222fc45f0a6214cc2978c650a2e318a354c081084913ce279829706163082279c74f0386072c3a28f9088cf1d9c21984b288bf119c25a845e89df100466c445f906a35442f48837109613cc27883b90a6a14b42978489097612e428f84b709de50c442787ab108e20ac41f86411976330465789e108be1aa465a4cc19096354427794310f5646aa65dcd5109de50c43d5882b09120f5465d884a907f0f542f48d510a5e330441f8cbb9f3a342a41fc5df26121aa441f44ef896e147c25c84bb091220d46a8884b0b0613cc27884ef106e0ee41ea85e91b1e342401c8ccd1976177c984883f8b4620fa65dc3b9199a32ec2968cc7196b031465a4ccd8a5e12ac3548d7d07e6271a65ac633107e32d43b94cc78c8214d42978fa7280e117a660cdcd138d212e25a84b70a5e212c61c4cb58f3612b421a927e9097354427784f1096a12146b79431109e211c65a83d51aea147425d8837077217a4296852f13c2212c6bb86150ca21aa62d086a90ae9212e2978aef0a6a212c320845f00be3332425c52f1fdd20fe9fc92aa906f119c20c88358a6a14bc25a8c5a88cf14c429784b518d90f5641a846707aa35446608d27106e35b441f8845109a331c2528ce2907f349c32385350a5e50cc22c48379a4e191ca19883e906b1214233c4671a7e33043238d510a6a14bc41a8405109520d66a88cc12016334a233cd511982349c23343d59aa2330469386470a6a14bc41b8d4b1ad620d41ea4d4b906e33043238d510a6a14bc23c8d4b284120de41b8d511982349c1fc8d6b1b06402ca1348379aa23304693883707f2435a41bcd511982349c41b90d7890a35aa41bccc11aa2349c1ea88370f5611dc2428cc69a4f15ec1ff918299c714c429984ef18c533066608d2719c5352e418884d07aa50c46be4d458be217cc27d4d2d8be615d2693c5e90a6614bc69383cd098e12dc6324d278a5e3ffc1e584b51871338e6608d2719c6352a677c64d0ee5338e2f48d510a6a14cc2978d2d19c6351422d8459018a190430c93070bc217cc8ec809f19de02348088b3f21ae2d028ecc5310a5e149c9598c6c99df15ec29a853119de10447c194389a8b15eca1a4ce39aa215ec29a852f0c3619046714d39897a0fba66dc6190c3a18cc3c686f90ee61aa48ec4cc187fe17a41f88405199a1eb61e68f9519821eb466945e99aa217a42c4858d1a8a34e46cc840519b5509e23c8d7c99a711e46694d39890a11e469f900b1a7135162f494271a8920fe29a852f28521164423883ea85f1e4c32c4835906a212422c54278b1a16246a58647079214d42979426a843211422c4d71886a4cf26a2c5e90b123512696c5330a5e2e145b984bd1711331ea188d6e8bd3331c693446788ce3542287c03b2841119ea178d711a5a35dc29a85310a6614bc2f48d6f0cba119c4278851108e219428745e9a85e35c46968d770a6a14c42978fff094a35ac1ea8837106a219c424850f8a1e17a422c543b80f250de01d809ca85b01e404e4d2d8a6a14bc323884b88b2212c433942c998f35446968cc6a30750d429a852f0c8e1162696d42f0aee0efc412883107aa34b2699c5310a6614bc8c14d2d9a5a15dca1794371a6634e2a1bc4a51ffd460e62284c719213ffe299852f186a131c6324d33a8621eac41583be99c750d422c4cc79aa250bca1e943b198e209c42388251f06156c2bb85350a5e00cc7ff94372852116c0678ce31a72460c699543d8aee226c663543b9056219ca1b942d1a7d50e641283bea86f50dc6a24fff878a3ffca1854378b0a352aa1ad407077d50ce2028ccca8631974298853308cd402e29885330cba50b48058466a85b14c4297942ca85f349c2008cc6a85b1c34287541f819e507aa15c07300f21faaa14c5350a62178c20843d58a6a14cc1ea5427987630cc61c94258f323e62a11c825113550860d49066882f178c20b541f805e018a7dec6331f7a44a29bdd37b18721134619541da65a506e68187eaa83314644545417871e1a9c3b951d581064752a08c057282150563cc86330a96074c2205413802a008c04e4f5f9ebe08daa08c5af07d5503e5c0868516fd442e199910aa81b395c15d8ea68ceb19cc15446718cea19c43b9540b8b1a0f32a04c1ef03e228daa03c8491051501633586690ee5500e0f8836b011a062a9fac6fb0681465e1b08bbaa01f041408680bc94d32a841a58a68815f02bc80746638f1208041ce881b114e1a6c362811927ea16dc185869b0f120804297838308961914068839d1036205c3e6885b10fe46248ad914b0cc6138406e804b232d4fd618593f4a803206c42d915b089a)) (q (ReplayFast.packedGroup 6 0x107620e87ea9b33384c0bf8e609b2b04647d6915a9b2718cc9b44d8f8d624bb2273c40309ce49126c4c3db107d360e10693de99433ce46508e329afb1c0c1a04d778b5e08e47cf82369aeb408c2de4d6f8bf613c42124d6d810617fc12a4d6b8aca15742ef4d518d364f620c7c50b031d352e31983e508810c763cb831c9a7f094405d941c9a670bfc85f4d2d853246a2695c53b21610abe33982ae8c2b157430a432582b20c92693c12f0d6208b417a416b82d611c427e44b189620fba685c21300f210fc3b786392579338e10281b499b745f45844cd995de485c5744cd38efa056c28590c4998318148fd4cbd8df63ff265ac049195f15f4201904e9943097c78642d786a20b5a188c797062132760b392b30a4206d4a1d81b6992b19f439c4c9384a201ec99a4c91934e268c01549099212241c0154c89860e0c145794c85827a32060fc90d4988b17cc2124bb3959e0bec5d94c418b92174c2ba4c21a58e07aa60ec56f0ac218725fac037078a2f56870808e972b09847044b6596ca0d841a38bf4960315f49ce4aff8ab20fb257bcb69171a0c2c55b4a9f8ac6156c2ef4a9d84424faa53fc30706ba1a141644a69a7863b5a51cd059027522ae2cc85ba844f187c11348a183f207f451d483788a6206c453885b0f9a0c2c22b878122b604649fd8cfd227e15ec02594008e9f086c03687a08e8b438c44d46938b0a194c30b468b8efa0c1c450881b25c62062335c65d08d50b5e17e829f0d3a1bbc16b88a31f510b5e403880d05ad163e1cf87368a6b0dbc81544ef8d261a2c2ba4467872218ec3b941cb83ea3f520e1c5a307cd06f60de84b508ce33020dec4670a6a14bc2998c81096e06f20b7c16f197906f60e1858f0a6614bc29a8467190206f46208837094a12ac24384b909de14d4298852f190a27ec4fc852d0b461bf42ef84ff03ba40220e1c52f08ce14d42998c81097614bc23385350cd631042998c81037a19f43a781c303961d1457b88ab1912122c8a08cdb19b22f52455c52f08ce14d429984b9190119ae29784670a6a19aa41bc48b03791d46397861c8d7f342c38a458f88ce163c29a852f0cd714cc25b8c808bd343ac38b458f837a161c2c784670a6a14bc2778c4088cf06f423386d50d7e19ac3aa874f0386072c3a285330a5e319433e84bb152e17a235fc4670f3a1e643ca8533096a32d47ff8c690b6e319a335c4670cd61afc3a8879d096a132c69347518a5e14c433586bf0a66324425d830916011afe29885330a5e20dc6488caf106e19ac23385310a5e1d444558ca10f221e3461086bf193922ae3a8866b14d222bc41088370a62070c29788ab18863082455c4670a6214bc3cd8c9d0c0a2e523a8c66b14d222ac44c883708ce1d4429881c30e8a14bc51c938b193928e63c6879b194228e46104a69837a19f43a787450d8128e64578821188520de33584670ea214c40e185330f321e7425a8c1d19261afc2638c450b6e4eaa35fc1bd0cfa1d3c0e187450c8e1afa335c4670cd614c4299852f19221e5464a466b896a119c0de85310a5e1b5464f45e9968a2bbc63b8309263113ce2f4844088cf29a451c852f0a6231b441b846708da13ca233c8371472119c0ed843721f2338a233c419106e28e40de852f199a119c3b0866b08820f6c4f083b9037a14bc2ba858f0b0e13bc61c4467906e14b423684ff03b20774233877309561102188c3111ab129c637e85750832140241bc837147328e4534c487037928e625a854b041e22a483181bd0cfa1d3c29881c303961d142998a39153a307457f8d330992017c5348c949473152c10781cf1152418c0de867d0e9e070c0e587450a6628e47ff8c0915d6017c2648c6914d30c2c7c64a39915206f433e874f0386072c3a2853314e228e426384c908f629fc54f8f8b22a60c2c5348cd29a4f14c42998c1d06162bfa336c66b0cda48f268bc1710e0a0cf218ec31d041a0eaa685c8b910422eea684c58b0b0e196266dc40107f635aa277ccdb09de35d235fc39d1a2e1afa671c0b703ce0784296877319c60edc1f183db037a14bc4f086fd0b16161c32c922f1871338e25984f50875336e1ff943299b30c0c7c64cd39f1a10149494ccd8c720f8c2204cc78772162c6964cbd82d600aa645c3031f1d288e84f839890974fb42ba483587ba18e4220474b887610f43b385e983c212ca279c4fb09fa1d8487643d582e242420deccbd037a14d4299852f106a0f542798c81191611b428e91e089e7331c25d84b90bd206f465e84b707aa20d429792bb09e61fac21d81db076e13f43a5851d144513ce1ea8cbd257620d40de852f0ec213ec28e8c7887ab32f40de83d50a6a14c4299852f1922321425b84bb0972311c5808c9f09e61fac3198c9d08aa212c5518295184120d665e8d510a6214bc663883509721a1464f44f38a5e14c429a8c85016e2a8c22a805f09e6327241accc7106a17a40de8cbd198e14bc666843b076e27843a54ccd8bd206f466384b70e120f546a885310a5a1d643b0876f0c6612e42368b9f09f636246c78485286235d498a92211b31331e299852f197a31923d6c78f0f5932f625a8cbd0a2e14c42998c62997b12d4298853318c606f465e90f11b2532f625a8cc09977193c98447ad8a324de4966474b88761fac25283e303b6140c37ec6fd0e0215d222fc6330fd5) (q (ReplayFast.packedGroup 6 0x29c3ed940292ab0d0c4aa82fb03de476400f898f130625a428584b90a62056c4bf910902321f4414a87af014e233a4aac2fb124925361b68d5891a3007c4d38797051e00942b686fb06de0eac0e7887b84aa0cfa375c3b9077623941ea88d08dd31bac374887a928b1a7418086c092631d7c39c49218efe322a48ec1f91e29243e25786b291fb3e048e348e38a4622a200fc01f13e91d2e07e8d56859b25ec02f88ce803f0b3425b83b7059a0ee41dd874b003e4d2a166c2cd13b9007e166801f096a131c4e288fd20c224d4471844913ed23f616684b5098e271491b88dd876a0edc6f442cd859a237426589e491bb23f4487845311b9246618c8eaa921f23f416684cf120723642268457138624d44e648fd859a132c1db83b9099e4a449a548038a52125a3e5c78f20c51c5e3c0890e89d324e44b688e902b64b1c3d74399a0aa4f22166d30902320c2434d801f059a269c3c181f909ca0e6486983090f9a229c09d82c30d810e660fc878306120ed41dd83990aa6206c40f80f9114e21cc360867d092e14142948523208624e2166c01f004a005c166852906e613a40dc8295013913a600f82cd0a52123c2b683730e7a157c14b8618859b007c27482cd03de24c2166c69b0612046400b8029021e1c5c38483b5077604ec3e487cb10b2200c8a588fd092e19f472f895507720b2c1668e5b06ca405a47ec52313c91c5e1da83bb0f0207ec979813b0cfa1f3424b88710a0a4f22274c0fd1261007e38b89670e2e28bc47e891d0612282c2b8855f0d2e0ed41dd801f134e1e0c50781f906b225141cc8553103e03e443984970a0a14948218a24803f157c38b8a2f11fa247418485710d2e00a400f80250ada0ed42b383bb07260a3c12a8903061a263c15582371242125c282891909d2393c07e89450a4a28943c093c9250e21c2274c0250ada0e4c147825512e2282c1dc83bb048626741ea8a190a6225044a280fd09d12486012856d07260a3c12a8971002e00a408790f114322484121899d12830db4946492187720eec74c8e970912137c74d44e987120ee41dd8e5b1c9a3974274826d21cd24660fd81ef144a14944a249038e2e24644818a2492331c5c51788fd123a0c2414a88f3098e274402f8db491fb1c5c47e4903852e28ac22b930291fb132c50047178e2e25344d3877d120624842af85710d2e23f448c90d11036207c3e68873141e250450490f11442436c50a4a0f80520ed400b83bb02ea1f5c087932494130ed41dd92bd092e12d407c8a09121b04648c448fd8efa283c47e93d71f5123f62b8855f0ada159c1db83bb0d361a7448691c111f9283e342877d076a0eec86891bd10361d1c40291330a0a125c07c82cc940b0e7c9e2494d940a157c38b85710d2e25344fa8029003e009400b8309121125364a68ec0940b0e7c2af89210ae21a5c768894d8d0a27d2490c35d134e00942b6828f04aa0d0c2b8802906d20d9c1a88921129a05948348339114b1d54155830d1ab11c5e38b835d134e0da41b38a0512411c5e38b89a7076a0edc26788a52395281608484cf114a0c644d3828f003e159c6c18a03846e08fa452c55f0ace0a5c2ef4717872615c42af8697099600a41dc83bb0e2e0f5487882ad06f23d9c4528505206e2792452c3b50776053424b47178ae2157c34b83b507761c5c28288d50212125a38bd0371442283c50183070d0a1c5c4528fa89403133c4e889e5076e0ee4222845326322802501c3b707761a6c34e8a048a6714cc2988a02991716dc6455319a52223ca963c0a9014e4b1a984c029003e009400b8908927b115c14b893c94170edc1dd8119022e282a981c29511e54b7e96f9028a5db115c46c83b70772112c94889c2a5c70d8c66952cd8c4210ea4b6c38307120a3c4b652c793f644bc4b652bd8a4a250238bc6ed0efa1c5a955c1df0ee54a3e35382eea51b059419c4f9b9f3613ea93fc77b1185031e3bd80c6979310a45e4522180be237286fc57d248a437c6875217835202625afc4df16bd08ae2ce822aa3f71b943af87369417263c8e08a0a93b3113449a89d8a3d30a544d351d9870e0e244b449b1876e0ee494849a7803e005c0148025192124d61db83b921ed235649a89b112890a3e46a828f134d43c628f90f0a39737a44df51ab822e0e1c3ed9108998328745128a0f0ef233028c1c3b70776045c08c8a05930a4704502513f86124552755c20706e640a246ac28911a926c65128509143126ae7788eab056a3aea49ac9350a16143450749359272141c49a48d5851a235489789ab089e26c2897c63d076e0ee40608442a1f307640e881b4a1ef18cc21d50f182ce43da39fc0c10e7d43ae8978fc09eb348647ad80f11f153c667398f1905763d62871c203219143862c58618a1af1b543cf50d5a1aa399415c8e50a1ab0adc1618eb0a17f1ca43908772a163501c22e509f894a125a848c7231b19416627a8496a017503476c471b8a1a4a341b1871b10313ffe2f785f10ee52b569a093028cc3156c3304ac7958e0bec56a441d817610727fed3991dae15e476a4fd58d121a3c2ba4ad585f22b527d6c79123952b1e563830517713e7612a82510bfa0cf27c8c3bf0b3247a2352c5ab0d4a0fba7c7c0370789153e9e3854e9d5b398415b8eac9f1b02dc0588422800b15f40024f0d806e38ce2be859924a1) (ReplayFast.packedGroup 6 0x235418e89b704460884168824313360ed419c835102ca285c0a9898d128614c40f982f9126a207c1ca42d1863a26dc111821f04423be47828f0705a226344928dad145a0c2c48d493b91aa254418e8221136e24ec4cd8347127b090c748493b863a26dc0fe88d5014e03144a883890446008c10f8221002a0ed419c835102ca285c0a9898d0132250c298835f011a386471082d105a645dc1ca493992e624944cc493591aa0e24111821f04420be478b8efb1e0e0b4c13681cc924f0a7c4be48c78efa4f8c83f88c6924b088c10f8315251d244e0b3851f20e9202610193d28ff700dc8b943518446087c110833b06721d7c96a431d852a235411185610ade088440487fb063a0a5c4c38351128225cc30b89470c0a0d541218f1286a31fec18e8809052e248c2b080230ade088400a86170132251c1b593c4863b244c14b857304461584011856f044200547b386970f2e0c746ac83ab039e0ce430b809906a24f1475982fb11ed244e18c831b0ac215cc34b8223004e088400a891321aa043c4a0835092271fec18c831b0ac215cc34b89130c82088c2b78221124a250449382d70d0a185c4a586051e95249e46a82230442266414f8f0504862582492c027002a043c7688685127e245c48fc0fd1ca9244e14b88eb11aa029c1118221052e244c51381f705ae265c1da89410672284449d81530a62142c1b491aa8ff72024478898d123e0c643fd82971451247e48f85730446158434b8f669013088c10f830d05de0bb43ab81d107551fee48d81f7123e28b446a80a71012266c3fd896490131dfc46a86250712088c11083b506760ce450b86e702a614c45ae47fb9236247c51688d504863fec3fd8809053e4b4a48fc223004e087c110801506361e5c18e8d5907564a3c48d8943021e073c4c680fd06720bec1a88e6a922b0834814490b9216252c1b2892692170d341a7891e86a3242c1a883671295242e4b2834d1335237673182b31d5d23564b588dd0516242c46a844d051a23aa46ac8d5051a27f246ec8dd12d60a3450d828b121524469fa8374921723744b588d51216240e48188e6921723744b588d5120b115c22789f89207112c46f489da72222748ff48f391e624ec5148cd3142123ce3c388f31286285c0ad90c491e7181448f8cd312ad23b64a789b706aa2642474c44908aa27f2470c34b27c523764b5828b12d6131c46d88d511b3275422489ba91ab030431e8a9c91a31bcc0af81f70efe2d72467c2990c3123362b0856f0c3123262eb8f98918712ac1f643b582e20ed231bc637050d229610490268fa30a8c1a04741802e41dc04b90c0864f0c9c63b46eb894a41e236ac33d067217f435c457182ca250419f8677114915b69fd8ca322b5159e36586d50ee5157e2a8883c89d3313c59b850b188d0f461b881b4877300e480283c4876f07d40f981f114e50ed611182210e0a0d02012c1f303e2234a00fc50d0e31005e00f84c9002e0ed4012801e802f0ed400b801f099a4bb21dac01f0992005c22889e4804b13344e44017803e005c2ec88dd0049005e2748025003e0ed41db83b9002e017c6f488ed0dc64a442af89ff07a212e45034017802e0092299c20526e513a600f84d1004a24542748911088a24d448540258a6626fa00bc017003e0ed41db8de90dc600922afc017076a0edc2008f24804b374c1f98dd4802f13a42af8025002e159c47688e9126a11144704567853226c40128017143a11144ff455f89d200944f689d913c9009600b8455002e13a4012845111d1005e2998017120a134400f4017802e0c148f4428f8f2617643724025876e0ee42238451252227ea00bc533002e0094897828d051e23b422388e0851f44bc224845513fd009689788d913860a3422789cc802f005c46c84e90fa2272200bc01705ee007c46e823b251e15c41478024859b4eb46e140298ec21ce2012c0290559005e17b828f0ace269c17d80250ada096400b8975059a233c4b4855f124a02644a48243011a367a2afc55f0ada3aac4c782971292185c4c482430c0a373a2b3c01f076a0edc17f88cf12f611546f485d9131114ce266801e851f0c1414744e98992007a1ddc38302b646c2147c3bb07720f5419182f7003e0a3c4d3879711a225342749001075623540f682110a661d042b388c311e61bac474896d052e21bc46688ed113e0dac5f948c3a002029c963829708ae25ba3a0c01f0f2e0eac10881d1129a04cc0148025002e1a9c472810f04761b9404c8487099a366c91089be8acf0bdc14789a711a2007c3cb894d09d20eec1dc83d52002235429983ab042215c42af856d0ace47644648117118623a414b8cc10e81230e00f8797075608441dd83b907aa0c8c48189391432230c14b8785145524e693f829708ae284a481c8f324fe1baa464c8c91309239635382f29193007c4c7898324fe12e408c897e8fa3114c4814533803e1e5c1d582111192400429944e985ee269c00f8797129a13a400f829511921324299c93d127113a61dd83b907aa0edc14789a705ee234400f8797129a25548e08533002e00940998029021e0d0c0f780fd052a0264472815b09d2282c4b8896711e60e24053808d0f5e1f440c248e591ca25640468df889d307bc00f815b0a1644243e887d310de25b427484c9230513a600f84c909d125b63bd85448fb7))))) (q (q (q (ReplayFast.packedGroup 6 0x267e46982b31cca23ac70b499b84423a824bcc223043e251c6d688f691cf2354135801f11ae239a481c7a723920b3c50548ef8232154a475c01f0046005490b48e791ce007c1118023002a3a8c15d8e5311d6485c70448eb91b623a60678db491cf234c76048df803e25341b9899a91af0e7c14d48d391a6237c26484cd11ad237e4698027003e1e4c2ec8f990e5e3072469c67d004e007c2b98223003a158410f85690442401c34b871f0e4e237c46989e111d2236a46bc8d71396286c22988ea91a718cc32c85b30bb60a5c11e89031b1e239c47788d308a6267a477c01f06861e24892881b114e23bc4e78979060e4eca477c20108a623bc88c938291cf239c50f89af03fa0c1c9c149038a7a0fb422081e103ce0bb49e748e988ae27a246fc7310a4e417c45481cf1221236621287ea91af2364473845111ad236622a8457138d009e46d890311be23a446c8297004d236626388d89207236c46f890311d327f447489cb089a131c50d49039382236c83e89029383236c11082230726007c1bf837527ea073c82f890393aa11344f048df9206270446f8447098e235a4e0c455089e131c4e04a0b8b7a32cc0324905852e0dd2481c905120501a60ee81d500d1282602a92328e2b1de434283070e2a42748ff4a07934e06ca1e8c16507a128060b2837119c527fe8c284250bf61cea4fdc225205e169409a49f980963eaa4fbced105763a924fac2070f220dcc0b38f770a4242ca4f6c0bf0055279604a8097023d277628f8167101127667c49410919f01e401e809d0b1a17cc46747e18fc20f5a235c0dd08d5274603a9330939b1d9c3ac86e48b8311c401545bf8b8215342df49c98b4e4f824e2cf852025270e11d8286937f0c1c9c08c42802f005c7ea49b7802e3102277c01709dd212e00b884a9363005c53846fd802e1bf20b7c01702dd26b600b900e9353005c7ee49a7802e43024cec0172795070600b81c0932b005c9fe46a1802e1a82080c0170201171600b85c49323005c9cf476d802e1db24c7c01724d5263600b8f609313005c6cb4985802e48e24c1c0172469260600b915e92ff005c8a8497d802e426a081c017020525ee00b8fc292eb005c80a4971802e4122317c0170c5d25be00b8ff492d7005c7e94969802e3de208fc017023d04a600b81288057005c0154575802e15d218ec223043e0c744bb48c98f2623224b3d2011b8125967c5837892b3007c4b9898706de25624afce0304be39d24acc605131904fe0fc813e92af08849d84955806e0f024a7c64d0caa252e0ee92aa818f07d406348e18efa23824a4c0571aed250e3bf8d5092831be49c4493fa4624dea272c78309c923e613c88f8927b492c00f47d182d21f42258c5ab096124ee05f8d4a926f0c3c6c148a18402228249ac78926ad24ce03b910a883b18d420e40bd802e09ac46a80bc92531ddc97f492785fa4a1a48dc2fb25a1242e6e5883e89cb0c2c27248f98bf23e8a47ac30b252523ce18393768d8f1e0c36348f18efa46f23ebc3050fad23b61b4931e91a30ff497248cb86164a9236dc1ef1efd0b461818fb684db02fc9ba40938db61a5a00fc093003e0a6446d409391aa0b444a88243044209b406294131c3a033c6e4401f92a209b411088d505a2090c1118f05124e024c00f85290ade15840498619003e1cf410f8223216e0bd424790f8918f057c874426d8446088400f903d12a209b41a3899284db268c14a826c9173278422589d48e3302dc3f5426d8e320d1413689a28e33088c110801f207a09b438c899084db0a5c1118221003e40f413689928fb7115c4ca426d8126007c13682071d5632741a688d5071215cc2b0856f0ad20c6c18c830d1196257c4ab895b11f2251c05386250a62234238cc35912950d464d9892512ed0c766d6890085a744947ec82728127254404988d504860b461118221003e40f44c9426d91aa09ac14d40938446088400f903d121608847484027935e234c22689a8803f23544a8801f048609b41108c1d278a3c4c0139412803f007c4c9402792a2009c3028025853227a200fc26d004e25441118221076a0ce41a88165004a007c4c0892303e6142c66993af2141007e00f822304420cec3aa833902ca0ed401380930a0a418c169850d05a1024e1118221067205940498087003e0094013877d02a60cec37383b504da431418e829911e50c763be90a30e3208040fc88b9126e23d441084d7072e0c0449f40938126007e4a88025004e1df411182210672073c19d87550dce05941da826d0046005404c88c7277a206444f87190a0a152c00f82d39266141c49b401f8e32007c168c50b1419009611182210672054c0b28351076a09b40138951063a23541c48023043e00544d68977125214c428582d111a60264012808d0fb638641698e2085a3024c111822106720594562409384da25442b0856f0442024c9e2426d804e254418e822304420d841b588ed251a24a2013c951063a088c11089b7004e0d1c1af899b251a250a013c95111aa0884013893d1335009e1108e9105a20bdc18e89b711aa088c110833902ca250c0f98395102e207c1da8a170a620d444c6815306761b9c49d88f10712009c18f8a2d0f061a7443f8625053228a2013c31d136e250c0f988d50712009c10f80151236043c08b80fd039a09b473342d192a2) (ReplayFast.packedGroup 6 0x14dc29e8813853224fa270d14718fd07a660585071825061629b853d127d03ce14b8b2881d7133c59940098a7203cc004817512ae265c07589610a6e31d407c8b8906ca188c0c284d118ee1dfc29d8c650d3605d40f484e1052a027a270c5370a7231b40f2852d0ed233a4656836f17de1bcc8a48753179e204c18790e51f8107a629b8087011a2a3c0f481d701b1061629b853918da056c63a8b8903d2075c606924d03e6207c3ea8185010e023406c8a8e81d703cc07c853701d62e2463a84e113363032270c53701d600240ba8b89132e03cc07c853715de13841b2853b0a6e319408c853918da056c82e808d052a2a3a270c1e50eb614dc3b482f706120bec63b8bcf0d220bcc11d86e481d700240ba8978801303cc07c85370a72138443580eb201a04240048947126a1af490381190a7214f44b981fb0a0e0d9c2a98c0a8013186c07c85370a7a2e2462d8c0d1fde31e4577862306c207e46b4938f035216cc0048cf481d703cc247850501e6138408287090ec61d6c29c853d0e6a1ce48fb895b06e203ac1568d3b1a32405c69a499b8a6e2bbc0fc853b18ca04643c383590aa521ae29b886b133e186c4cd499f81e603e428287630eb60dcc916873890d703cc07c85050ec61d6c29d85390a7a267c4d787850896315c62c8ae90a0e07ec63083731d561ce443582f70cfa357c62f49af933e03cc07c85050ec61d6c29b853b0a7214f48068c6715e20dcc75581fb0e7221ac17b867d064e15046af499f821203ca35ed20b15d9138629b853912ae25845a240f38a0a075c0ef853901e606cc4ab89610a0a077c0eb80f30366265c67d85370a7214f46368b45030205fc67484e123ee1cbc6788cf709be33cc90982bb19cd138667d850503be075c07981b30a6e2d140bf895718ea188c4cb87630eb61cd467a869118ee1dfc27086471a8d138629d853718ca14140ef81d70366265c3488c770d3619f4656853918da14b42d9847b0d7a138467949978a6e14e44c5c98718f231b42858b44930f26645a58507168525e629c898a81e703cc2828537130e265c4bc899b9fde35324bcc5370a7214140798987132e403429c853d1336141c4bc499b8a7a25ca4ccc5090a1a31ca4cbc7630eb611ec39a49878a7214f47f089871a69262e4b08956930f34ec29b85390a7a137c6378c6d12f3112c62c49779fa22e224b9c44b18c1251e5c38507171d03ce29c853b128e06ec7f480f2837733ec6768d5281e7186c3b1875b0a0a251c39c897306e235e41b983430a7214f47f08537092e16342f6840b099a133c30c8d4719f60c9c66c85e101c223ec9a7914503f232249b6881b114e03cc3408d351a76345466a83b104364572079c53b0a72362c6c880f3037525ce4a38505234614e429d895b08ea125c2f684cf12ae14f429b8cfb19b2258407e8b4492c3112c5a3850918dd256e2b5855d0c31251e30d85390a0a14ec0eb81df0b161cbc30c81b50ac615ac8d1930b08ea3fcc28281d703be06d429c853d1fc2251c4ad8d051aca35fc0c08d5c92b714140eb81df036a10ac4abc5370a7214f462c8c5b0a122cfa4a3c1df0a0a075c0da85370a7a341c6b3818112732d1459f844b168d245e2c686189203012447fc04b01bd23f600791a491f715ec6a948f799ba335a475c0a9215923a6278905891cf0c249c345198a32418a46fd3b71cf5236e34f92e891b3195467747db817602fc081435191fa459218ec1710e0a47c419e8d6d1f6a0f5204cc2710e924262013c0990446087c01382f7052e0d4446c87db063a0c1c48b8dad13151f6e16782fd0fb523661a8892509a223fa1a8c30905f60c141a848d387da37a2013c9510132236446980270c66007c2b0856f11b60dc4a09861d12ae08f432c48db91aa236c121899291b7026446c88db2826088470248d98f36236246dc099052e236c04c802711be18cc32c823d11d1237e4698c1d0c06149c4d189e1003e0dc446a8343224a20643f989511326090c13248d98eaa1e3449e48d3803e026414b837f06ea15bc0118027076a088411193f503b618cc46c40998132239a26bce5305763a8a04cc8df0ae6088c2b0856f043e15a411082f701320b3c94782ef05da289c3af81d9068224e44ad94131201026646f801f0ac2008c2b7801509ae0bec1828977128e234c49c836d06de026430b88ea91a7135c17d8947130e04cc469801f11aa088c11082431202266c93382b5058239a226bc8df09ae25cc26888d50446088447b896111f525ce46a8573044615842b785690442262c4ad8961853e090c746490191b6007c1a188d5048623ac7fd860315921fe247fc90105f223ea3edc98b05f226ca26bc4d711be258426888f689af0bdc46f88db11aa09ac00f829b074a1f6c4a684d68fb72354135829b11be236c00f8561004615bc00a809911d6185c1b784d79332265c47f84d70fb523ae111822111d60ad470389599d1a097c75748eb91a6266c475892384be3bda475c8d30446267c71148df91b6007c46a82230442239c17b830705fa0c2418e83a512f2256434282b505823a34728824311d6270446f8e07011a248a4acc8e705ee0bf41848307063a25e400f88d311aa15842b7899b048627044ac897306de185c4d78dc29383088c10f822105de36b4176875f263623fa4d7c8e711a6236c11180cf1d62)) (q (ReplayFast.packedGroup 6 0x38e42158e36943f0b047684a1d8d0e02724cac415046d0a4e3c986fb0c261a8411482930c62265250dc0e90055286606b80d503d517a60ad86ed0bd1285e70a85791c25285617e8bb6942705bc27f4a1181da04c2507d17d25ba336a43ecc1905fe2f5a3ded1531a050246048874f0f791eae29e82aa8aaf1bf428043b19eb641cc7f4400b8afe178c1d884df0cba21f42ab88410f56002a506ce0f1dbe097c74a4a0b9d36384412f8eee941314342838b3493fb194498549fb92fe03624fbc1d3212927a61c7812303d52756923833a939f081429b4101824a080c08081509393033c6f349c7841602d40f549c193ee39524dfc32b1eb502f605e8286936709d46b649af80a6013c0f5499f83b63f7c7b786350881266e02583fd027200c40324997866a07aa4bdd14f024e11d24bcc19103d525be37d836f0e7125860608fa492af01fc0f54947840e05941b681b0920b2dcc480d29d1875108621184210bf613fa47fc1eb134e23da004c009141123ee00489c891b3002446c45678012159a33ac0090ce923de004927091e3002456a48c580123ffa45ac00921c5225600490be8ee70024610460f8012183a3b4c00923a51d8e0048c92855f002415744678012119a3adc00923c91b8e0048b9e82030024080468780124d02338c0090ce119ce00494048cd700247af46638012505a328c0091bd9191600492408b730024804459d80123ec229ec0090ce514ee0048e268a73002489b453780124322296c00912f503be00480ee89430024857449b80122312235c00911691056004902e877300244b7429380121942122c0091f7d039600480e481cf0024073422980121dca0f5c00903d506ee004867124c5061601880cf274103866b6907281bf154420a406b8616198a030cc5f1526113463b40098012350424487630ed20d0c3ad81bb00d6354c67d80610d6a1b8c6a388fb01c20374658829307f2037c6948cdf104a20ac413884d112a1e9c23584690d0e16e424d87790dda002429686450c8e3fe2030c06119f601ac3b4875b001235041cf82391a2206140998321090a08f41678d291a8e4a0c115418580d6167410c8cfb199200c41f88763037603746a9829307661da406f8d290b060f141dc882502ea21e429c84a11a9901863b18d5300d600246a085370a76136c24281330cd634a4664858300960fdc1e2882f0f760184062818481bf00242428d4080d71d8c0dd83b3001235046a982931a5e037c67d853d01ba351c66488fb120200c40358825248a1214694406b84321e8403580e10432187c43c87a104521284122826b1a9a44a468a47698ec6354c69182c30ed233ea3adc75b1a3d23be144825090c7008412b47a3905625523b8c00f21e514e60048d410a6e14e43d1475b801235043b184890eb51da600484891a811d8e00484871a811d6e6a982c119f519ae33580390066330a335cd010062333a32fcadf15c2141c573441785f62eda0ddc5390a7606ec7f48d3a8017105c005866a8a7b14ec29e840903850a4e32e865f052634ea250c5e30bca34d490e8d148527484c68c41e5804211d20efca4d148e141c52441d783f223ba09ac2010d3626fa049c2ff179d002629c853b00123fa4049853703c9002604985370a720a4c6368b890a7a002409a84a11fc21d6a09ac009243e1282004c0090a0a075c0ef81350ec6120c5c88d2d03651d8e04985370a7207961498c6d171207943adcce511e248746a6825f1a29079629b8539052631b429e8fe111e104d64cb876301261d6c282873b0012077c0f28135243a0d0448241e5852614dc5a284831722468c672817f19f504d629b853911ed024e149800910c6162c47f8947026a024c2b5868d0c39024e29b89e10126255c5e741358ec6077c7c391df0681024e2c587710ec607943ad876905e20bd411289fb026a25c404949578a6e2e245f7834d053e356c397829706ed251e47f88630a6e0a4c4f08b8900121dc43b181e50eb6077c3b48997168a1a34397897106ca356c19e89fb17de0bd49b748ff8a7214ec7f4853d23ee14dc47bc29318da23c669a84df1a75218e29c853d23ee128629b85390526128463648238d3623c2250cd3509be34ec909847d03750a4e29c88630012255c47b8947241a0a4c14b886a852707ec08c85390f120c149828b1316860d6422684451046291459984cd16920a4c34d84a1163121ae9b58b2890c7251c004853910c621ac35e8539060a0a5c0f4486b90c60bdc4a38eab10d6232e6448c1106122b3a435c50510c60bdc00487630eb61da434888ff0e69218e29e886b1196141c97d886b0a72218c26684e0919721ac29c886309c214f462c8445099a30da435c0091196133443548ff8ca61b92465caa910c7002414b89470f02002429c853d1196218c90386bd03d21a6c08c81fb06b223c44118c7318c212841468960919714f45c1844d10d30a6452a48638e1214ec3c081750a7214f44bc8c6318b22bb42898c0b0d3604640fd886310d20d6499388cb0aa6187c3dd8445184a113401891c911fe018a4bcc28d0a0a1d8c3ad81d712f2266c5679131159642ec1b8901d22561cea4cdc53d0532480c4cd8c07089a29b24cdc1190d3607ec3c08fc5106e128454449798a7a2e8c226829914b925ce54a8507151925865d685071749251e00484cf10d7) (q (ReplayFast.packedGroup 6 0x9624aec50512ba261a80bcb67060e2dfa695c78d0e76121c57249718c261e344b8896b1a552f163c68225043a087c5e245bf8b7e08a2473cab516fe2e044738b66962f2c5c92f8b70a02b07e4345c35d0d152dee5888b8116f64b645b3500f865e0aa2804c095012e00aa6bbc1671aed273e1bf89cf06ed0d261a491b4a00f1bec57250058df208a27ffc7610e7535de0ee894b02ca35da7fdc58d0c3a0f3437c801118892c5e1ae835b162d3fe63c18396969b12245a6491192220dfa7fac3fb1da53fce26d86b125f12c3e67485b083973f1c0e58b0e9df708148bf8efa9fc34d1c7f04415843a10527f0d0870c5d3f762b18fcc9fb3065c50c4fd591f635027e9cb8116ce2c449718b78884f19647cc84269fa3081477dd0771df528962b18c8d07dd28262bd8a2489d313a45048b3d0a1231227e1c21301b105be0b784fc97ab384412d8e9a810b0764042896892ab00dc5ea89548e83007c3a081b4868f0d1c1af8b229f83025404b8faa9f7f50ac1f74fb79ea62eb25ebc6130c22195432986a117ae1c7446c4fb191d246120b4c33f02d21eac19d48398e0a20e27d5c38f12d200ac0f580f105e93ea60b786a89f4714a40dc4f7fa0ee34d209fc117027d3dee15592489ef341dc7eb8fed1ab53d8635e8aee9ebf3ef4894801907dd3d4e4e890769e9700e46fc46ad8d5a16c26a8d0371aa2304a7a1c38d03d53cee34893ee9e5306a41bf4f258eba1dbc32c47e58b321f948e44dd39ba610142008f289bb31d5c8f34dd39ba60ffc6ec4f178ac60fba789cdb104ba36da785d3d11d393c160cb832d06f53c0e245840c9d8b4f1470a825b1d3d39d670d825d1c4937de2028dba87f30fe41fd8dc09be737dc7a984051be537de1fc83fb1bed2f8e85883c2964b3b1c762842f8bd610ba419ce7504ba39ea217c071085620cc2174b1f87e629a21aacbe3164a2c7c1aa8b309dff012c0248efe9df712140d94ec99c26097c74e4eaf9d5e098412d8f0a9d5f3c8412f8f06932f0e3c09789971f3d2f361f383e90ab22f3274ccc3d0d0a30fa74bc5a10d652c961a3836116492f865b28be106aa304a5f1c35f06d60d4c5f14bc5846a3a32572c78d0e6d0c065e28ae5157e0c045664e9586b20d941b38b309d1b1844309896b1a3d39a639185f10c39399e61b8b9d18722fe48988be4978b450c17f830b178933ae112821d046e42444ca400199d6000272ecc35187e2fe461e81351871396e0f087ea9c7301fc93b4e2789761acc678c67319e1388e2538d9e9c4307540f181509c33161430c4e058efe1b12653c7810eee329a6f6c58325ea3bda6efc5870ce61a5a6eacea920161fbc9348ea920160fdc3f74dd186563ed421086009b9f03f47364d818b0a1a8c6c0872b0e461b8a4e8c03b13a12d362479038893b127428685071699372e37f8703136d31ce6398dda9b3f0e341148cf7848a33da6cdd42b0141360e3af8d82996332c43b14d97918a185a6c8d04b0dca1a9c11b49a9812a26a26c5cd6d0e31355e2fe8d569b0718046744d7f8e0a4a6a6bbc8c50e0d129e25384da99bf068c66f4d698b16198430b4d678d0e02826b2c16903d603b41a04d5f8ce64442667c019199d3576580900a9ab700241f7418981fa06226abc33304a5354e3428c2a9aa32b3c6088d4d83f64532626cbe7189a2f026a5c5590cd5351e21a88f09a8300241f64d3ba6ce3c0a69ac205036534be3af832f05e934b620a866a9a53133426783209a4718443c686130e46347e67482289a331d7c19782f09a2b0ddc15289d489af135c7604d1180120fa2683c0410055047e13588d5032e025c08f4d058f16198a596cb2d185d34068d19316882f105c5694cfb8be233de37f85748b7f34ac356857487a74b8480583d30b7d285650a8c2a894f129c24b4cf5889a301a644c1ff22992ede5db8c891855313616b8c4c99e707ec51a4cf18ce2125a677c01713990d462bd86bb06a133b61c888fb1fc5151e0d38547042d33a635786ab0ae9339e255904499cb12dc3594cdfa3520274098868699bb17ec1144cdb8f2a152a66bc017090a35ca66ad00b0fde100c9704cd38bea15d2667c02102613326399837e945f08a41a0853d0d6514e629c819f032628ba661c53d15ad3306198837499670cc403f811a99630cc40f54cad8e461cac1144ca38ed20c84649c6d10dc208a2601cc031bbe0fcc6ee4c0387f6100479d49c797620bf4601411f8722047c4e34c8b933a1cea644c30315a531ce2008f2a988737442008f1a988301ec0614c21a23a136a60ec203036130660d28209213e136a444c61d0dea15d2405c80b1111302e60c8c0b1bc5306660583fb1e85302e1fc84051bbd2f5e35086e4975b05140a581ea974b1ce43af85b112d52e7e46288950c392e46256840c96bf01dc36a825096bb089410e853d05ce23142ba4b43844a08740f589690cd52cde3c58736966b12e483c4ae183b62b560e981b495931d7c3aa86e4958b2a746dc84051da92a761ff8a71880237022d6c1a5033207aa26cc4af0b5a0bac09884d90d65153601980490a99126e03b849b211529361fe92c88a9b018c82787b30a9a46b2523c21703d5126e03b849b033a014c2964a2f826207aa516c7250ce528ae01e809c94533a447658ec71d4a3b245af8f7b2455289e2be9250944b01242cc91609443) (ReplayFast.packedGroup 6 0x48ae52a8453171145b6074875a87ab35fc6b683d4a1b712ac8e5505d871a454c8584189831208fa686c4bf07d1062632985d90311322e14c802719150c065b4830b1719070e4ce8fae83130a5c2ed905d060241f43cc864f051a12d446581890a9607b40e981c28313145c291818906fe426462141c38b6634340e18d6d27622e145b48ab723ea2e320e1c7eb038649ea686cb3316e62fe461e8c3506be3432588cb67162223cc5bf505d86020a6483e809e97af006c0619058976307548b64acd97ae1a4486d42fba0ba2b3417d8bb0a41b3ed424b4301860208fa79cc09f19bf027400c8cde9e6f3cdc79c87111e691afe3be86be947f28fc57e50fb866e48327d9cf131b850c062ec83009d2f12e467890fa938b27149124e23a85624fa610c07d0849239e534840105990c06473923905320a5c6108a33082e114c18048e7847e48e414c864f0cae194c473828d0ba2171c26d8e23276234aa711c299004e35b449f843b1d2e34fa695cb8914aa114c5b948e7a472193c32b86530ba2171c47382970532136c24c8087004e190467c8d2b0e1226742dc85bf095617846da8eb5006610041e08825106248ac7d94d2b8532499c01392a71bbe388c1bb48e78b8e174414b86530cae193c2d9923924d63abc69588e718862c5c919925aa4d7171c2e8828d0cae193c91c8299004e45a46b68d9f09b612ac934c43b127d3e867d083c4810b0784042526380fa07aa92fca2d0e3a23ec3a25251851a35b2925c5051aa2303463b8c79151e4aa4632524789121cf2920cc0d272e31da5c1cb891706113452a52398bb608fa5f0cbe124b548de0828191001200aa91ac4712479157e1e2855f144d48ce14c80271b3e1d7c8344a3b83e228ea518c1ff03ea28c2918c0331b6948b607e9154885f3adc7478e79085e3ae2757cebf1d5e3aca915c581107a0f0a7d9cfb31df948860ed8058a04b40942dd521f8d1a1a542ba4ea79d4e0ad476c4db39b8a0ad46d9521da79a070a90bc2ad1381484e396861aa41b17f4383520b816a3f0a1f3d41107cd481e82c82aaa407148c39e52018f363e628f4c3a51aae08a28f3c5a31a81093612682869b7b36f42178db099db41146768636990f19142ba43e7a23a0f9c64385ab05e547968ee9307050d476631e91d381820a1a854d0a90ae9472e11488fb0d653a8667482ee9247385c4918ea09d5f09747474e759d5e39d47184b95972a3afa7bad29f181d190e1d283a31aae190c9968f7504520bac6584b95972a3aca8dec1a91a01039e06a80e6a37301dc8dac279267146c64c487189547142c55151ad86b240da6aac08d1aa946ae3cd8d58a34b41641565183876235b48f8517d9d8a45de49f8d6d0fd545ce57c842309ee10dc0f55165931210ea8b0cf15073a45146524a4785c6291a1bcd15306f1457e62b8c5f15d247d4603515d987e2fe41b18b32a2a330e40688bf8a29b30145ff850717f92c967488b251cf5451e32c8f99268543ce45090f2a2874bc452e43bb82320eea762d3bd1d890cce1998376a26f364c32c513385ba0cb40f550d58c8e3b5215cced905723a9a4e0d0d5138144be392871d1a3d442631e9368a20f47547c4418f8eee063a5b5c44d16d51ffe0ec87fea1e70e7406888170fee23ae5478ba711d6316a878cf892089069e0d3819b03d543a60d1819703d5360e3b38d82a0a3156482850e5855a4abc3ad505981da4162871d09f0c3523fe10f82e111fd436e3b5875d0dc943460b390d0a1a74a8475050d18a3e34d230bc58b118a1c7430b50b195f2107a802d0731eb53d0e07880ed1e860aa27edcaf908490de691e837899bb1e2c3724b038f22401257cc5f719b92b8e7ed90b095b71214212847909fd11165718adb15f21114581413d81fa04f2864c989107d23b663a8c7d11da2d1a7edcfdb1522113462e4c299ec630a2277c4ef13990ee61dc8cad003d1a963b387190d49430651b8af10daf115c57746cd8dae1b32859d0b31ad942fe3c587389a3f0e3c68f50b3a27a182a7a5c0371e9542c65478c5b089e31d2813c165204d30a66148c38a15f262422050ad8ec21102851cb47181e31d496c8c7ca13f162c39288c50c31426e3c1909a8c2b15ac30a509d9716295422b8b888d9b1b3446284ee8fff07440d8449d8a7e127226cc05309b1126e3ff849aa1370c2c88343bb83e60eea586c3591619426674a8b169ff717cc7fd411f812a047a4a2c7831289270e31e89c2878f00dc1e3500f8cee403a653c77f194d25be3c8896e8a331e3c28c44b180aa12c23a2c6130c220a640138574882b089420a453180661d121ddc5310775154e0fc855292531a14494457186da15c238dc1f50e35425610091b8a1231134574507594da418667a8c0c831330fc61e8b3315b230dc0f781889fe7304c2868b289aa70bc49898968985b2b3407e8b26976f4afc3eb45579aa630b2281c4db1fe645042c844818a0612042ab49c7938e0be49a94aad98ee0c1c6064417955a2eda049c093082d417617c8305157d024e0498aeea0b303c40f5505598221a1460945e7804205b42f3504b8f261b92824c50d187d2cee61e8be5187e0b5c5de4b1b96362cea511c77d144531366268c4e9a57007c4ce8d2aa05f1a543174e978956367a59ec56b0bfa3a5c1144b2183f62b3a58dcb21167a0b5c58d502780fe)))) (q (q (ReplayFast.packedGroup 6 0x311247bc0f511fe4af411e88ff01ea4af4190838f0c36122401484b70ee212346bd8fe5098e085c23e8489053608e48e980c111ee004408d9153220d4af6263847d0912256c0138f6724522b5c218915300223114938858508124af207ac4cf01e94b0e2fa90a525fa481c9904a3183f628c2078c2ab055203c480f4285844a08fa07ac0f50c361e441c58d7b12b62704993830d05560aa401080f10df6407c9be85f504aa12dc35982290c7a2b8a07ac28501e949c611f9263845a0a6a142cd7b004e163430d92c90c3217cc4ad8027080e4af207ac8ff13824c9c7b58321098e4c9c4e082df05ba0e3c4ad861b042e03d42fa8285112a125c7ad86fb066a444c0f54285871e05b496191a482db0a1497e40f59382256c0b684971eb603d425b927082db4c9c4e082df071e027c4ad861b112a05b48d2906b84fe0a6a0b6d32713820b74013901f054605b4020802b04da2b8a7d1c6a924c6311247fd06b02123e8c835803b12b6186c92e90bb24520274039819d032223f47b388ff07160c3425b877291ff42ec9148f67033a00ec8d4809d00e606ac01488fd06420e3c47f80bd05354d0618993dea0d727047d191a912b6186c30182ab055a0e3c85d86fb2256477435b827904ee0a242c2823f05ee0b7416f8537045207b410487750482021c84e906b14be0d64836506b981a0d6483591609f473e8c0849340a687158c35953418c364d041038c9d098e186c10393331eda00a40db86a925394d06263829b1f46186c4ad802726820c8411c85291eda3dc40148931050e0bd491480e904922b8c98f810d00554d0614d8fa312b6186c9998f711262498499acad71ecd4cce294861a9f473e8c30d5331819e3712965c23b25954cae09a8a8aa64f4c9c50fd32b143e3952995c2bf057a3992993ceb31d820b0c7294f0d8eae3c3298fc233025609b298dcce90aea26242e5823507ba16c2980c1ff260133ee67d833ea63308ec88e5317846a0bca984c5cb046a08fa981c40d231608fa97fd059054d4bee9a48c78a5eb1d3444e4fab887610f43ac8faaa5e338ec0678de0a5db079c3b787ea9c830f7431c843a9393272472052e98fd610f431c83ec81372b8404d52e588762b8a971c9ed13121faa96ed28903654b5621d843d009e4cca968d2e1080a1fba65bc69b023232dc25152c98f1e25ac9be52c78fb6110295ed16515c52c065808ed90af63b52957c2df065e08a2955c9ed08814a9e1c682a694df29bc53a4d11a36634421d0c3a10f3d4a960048d0c9f57074c2a5498d931a3eaa91bc19d246d29be5378a72a54301ec028c05101854a7e38e87250dc52b56220899f15a94a763f58ae2a5372fbc16b8c78a5273d6c24b528f8f021b02581c38b16061474498528d859e0c82878d0f1081925ee2b28fe912f51f5e3c387d69bab00cc01c8da89abb35746ea5287894a41128e4c7b123914a0e0ed81d3036149fe0ec832d05e949de03e91d69f0b382c7668e7b1d8636dc8e487b11f0949c68f8847494df112c22b8a6e9e873d0c24b4c15889e305252fca5f14d9220e3128882893b115c24e526b886610323bdcca70ef61e14655517da2fa08a24f6c0bb13d9496e02784409ecb48bc7b25251888202ec62247bf98ce1efc63240298eb200a2638c50915da318c8aa8c70869f0d3c5f88bef08ae299a91ccbf906b62cca919c7590b6124c63ab89309ecb3d9461d522ba74e47da356c3e30d5940967f18286834340946db4195834206540f5517d882a18fa8bbc96b0e71455e87e8ad7215319dc834508592d20bd2816c2a9138134362698d0ca04b033c7055017a656456a7d0c16709f93e3e37d86749cc339841618ef49f0b2c047c7422b9f0a08aa7a1cfb513813c363af87670ed616fa354c5f30d5138867a182aa9bc723ec2ba4ddf9d9639540bf8e0a9bbb04248164dc7959e1af481b497d92fa40b26d6c19d1439322e0d2819911e1218e7d086088527184414941898bfa0cdc43182ae824b04942688188988743645884bdb9b0e117a5bdcbf9060e30f21a3c34726aa2ca241cd1f10c1605c441c4b57809216648124b179bc6371c7868ddc9623117c49f4125824a08fa1eac52b08ee0f52572ca8f011a2d1250ac96b0e6d267650a82f9060e2f6a092c1890996176c09282991a5504964ce85db031204940848b10824b2b944ce85db052e195c329864f03120a640928b17071e36b488e908501d21d6c3af85a10912123c7d7837f1cba42647628c03066a350258bc2990312193c32982970bb626745728125004e24fc3ed87eb24a2239c4e393b092af01ec4ab4b118c9e0a640924ae58532027c0c4810905320624327899d0bb604960a8903313ee388409291e7088224fa4cec5db052e195c32785b303120a6401382030ba2171c4ce83751b3e1a64572922b16212b9632b85c70c9e174414c80270312080c14b899d06ea367c14681d30bb6194c099814b013e3d745bd88e7059a29a449f844109560fb40219156933b06241018299013e0a3432781d30bb6194c8be80270cae073c2e885c71886377c0ea82970976322c4ce8b1724b6405c5ab8c031b5a0fb400d875a933b26745724ddf894242a2645c6570ca6193c6ef848719153fd65c6830716d1310e14681d30bb62dee327829922ed0fce1f98ff51b710fce1f984011b752c5e5bd8b171885) (ReplayFast.packedGroup 6 0x11bc1668a69077e20ac4338a770a26144441180cf1c2a1c34491482394da4cac549446f86860bdc237882292f725ec7f4924905ea35b40f0812b246511be1bb837f05ee009c83d846f1ada18bc568877515712dbe47e81a31a8e43a25b6c343249529de6a88b0314ed208e9aa882316da2dbc6448b7097330b3c6ec8b99092e305417a90f9176d30567f491831eb52ede04f90991f092e662828b9914ee2c0c6a891ad254d29de54791ad254e29da5ccc82316d12e5e4c58b0e972716ac1f74b1581a23024594922d159d2c3e84c8d51168a31dc6068bb715dd2c0e63b8c0d18ca4aa463c4ad3914207fc56940d38392034a55ccb8916d2150c679839c92c7258c4d84a5b94da034454741cb83962db48628b14946350245188b4481c72e640718a5a948f164c1f745578c2618445878bb4821f133425b84cf004e155c0878d69148e1c743928321071e1a345818cd30535291e1c5830d135b1a345c9410f898e133c2ab92fb0642463411e840d157203d4395872311f60a6c11c8027096e3f8c52383ef001e006400d8b970ee2043c0cf89ac972f1ccc5cb8496948f0a6c8c68a4727e52e5e2ab918d047a1034395872311f61ccc11c83ef003204ac5cb87670bde0bd421183b0972f08f42068557231a1cac39188fb07de006c00c8733047240946788cb308ea475c83242b985723b0a5c9cd7b0d66427a523c63d23b20dc46568cb3148d2dae6bd895b260e1acc6564b1787b64592583d3f315c52ae62ab861a94df29bc94a8457182922560f681b31565155e2ab86130c22176c20683cf0caa193411c829705ee009c26784cd096e131c694838f225e2ed46748d1f0aca0f742ce88950df225ec24b80f924520bd4088907500c222843c1839d10361f3442d813b259e2baa550c377205928fe51f890d154211346414a2396d629422abc4cd233a44446c685db081a0f3c32a864d051a08e414b86410c060bdc01384cf096e131c6948f5f071e288c07c8489160e155c4508b1706860ddc1bf819f03260e54568810d020a002440d83ef0f9a216c4f68537022204ec6e38ab90d162c1258bc2cf16020fc45c9835911bf237c76685990b76221430f910f162e36725c9c2cf07e23e141ae8b8e8aaf0bdc2ab8b931fe604340828b9706ee2b440f44b979fe63db483a931f08be07a420d8c9097272da45ea83431aa12c1e013809f11fa3efc9384a239b1a3d7c8ce9111079e19543268603183e2284511834306ee2b445c98505092e2c1c90b4b9385ee0e5440d885b01a22ae434590a1193d288e8ce9111144614144e08b07892e0e3c16f83b11fd223a446c4a23871e4674888860305ee034441189c106b20b7c1ca88d910361b9c42d8a23157332a464c915b160d208e0688b9715722e4c4118b98983f467488883cf05ee155c60f837715a230ac24b8fe9242f11d44ea81271a5d30ae1a185051aa1307e17b83cf0aae46748888c1f092e2da490b8ff3185606e290bcbd5185746a423a91f1242d307e17b83cf0aae14145b492a71aa1155e2ab8ad31856307c95f8cb6a54f0d9c6094cf3971a29545c28837156d07fe0ff8cf283cb079421248e1971a2e3c55b8b6316d229545c28b89106e23823d5d2a70f554d5653b8a589b5b027c01d8dac9bc7108427e4ced918a378a087c193021d334e233858b12ea331c2ba8cd304523e243588ceca5f70e7c07a4d938ece363c17a812b1b252dae5b58b6ca467117c1f7522180e6030a883d107092d436e9d48ec28d5f17c486d88c488cf1abc233515980822a640d99221140d2b466bf82df1f752abe8ac8aae95872b0c5685103a20631fa82dc50d1529353620a82369883101c21e4bed8eae48ca377c6ef0dda2fb253cc1fd20b6034a4b9c973151d29de7e38a3514ee353453c42818502310296ac6a1209548d675d82bf9d960afc778519780fa42ba89acf8b18893a3699392291ecd2ed61c78e8c93fb27f447e487d976a21f26a6c3091a99433e89a93269333266497d50ab8e7e4b527e0c0bf219d1ab61b690aa8c7318e4356477b8a7e1dea7d6c51f246909363be9196817302e412649c386de3eb22fcc0c1138505b62fc816c9437088c50d4cd38442334a012c025004d272e0138299139537461968dd09c4f1d5c7134d519196354266bc56519ad28be1c68a2e9833080c60c44818dfa12023f0c2051f810ebe1d787e0967b17e459e4e8d8f1a3a323a0c2050e813bee2468efa8bd3142c2f44b43843e2d0a5aec22316b927fe03c89fe8e2b0d7438a535388024d1209fc2ff027d0a4e1c68292831346d40c45335a66a4c9a5dac30b17694d2e1ef92aa97ab2f54765534980524c526fdce6b030606046fd5347a74a36da378c0cf0de1409614d902508194bf611c91d90535138e00884e2935b0c844b489ad03d54b960b19372a57b46d41145271821a04140155107836a05840b384749cd739ac78e817f1c493f967f2836506b62db27f2cb1506b22caa1a3c34727812c0e11e840c810b021417849158bea4c848524189831208a247fd10723b123de3c7937c869f0c6448a40f581ea256c30d8027069e13540a689151ece2b5c938898308123f24972434f91ee03d44ad88ff0912186c4b792291ece0c341c580291606131c25b847d05120e9c9618fe5213a0d3c51451d388ae29121a7c34f069a2c8a7f2cfa3199e)) (q (ReplayFast.packedGroup 6 0x32e669c83ea91f3355c47c8228996b0b3420289289967169c0514caf880a37aa654cca917192b4e69f8ad29953031c14c8b8917162adc5b4806b1709327e5c484511715326602a8130992300f47ca92810ab24a2c50c4bcd896a2f32644c7ff0ec61ffc29b4b7185ba2dc2629cd8f025e2dc607b81ea93d327a4506892916e20b32628cea90fde4b849758b718b2e012c0318a7f1ae92d6662d9209174d03860708d7e91a3283449488d105992cb663f860518f52b7605980b71e2e3e321d8c497094a0ec216bcb8116b20b5c5b04abf965a31d24dac53d21f608a21abc35716e104764da8add023a2afa626c72b0c35312e57c8f8c985749b42de47378eb21d8439b4c2783b64d7ca0d487ba5fe2b5c33b856b10f5307e47d83ec97d7363c8a783ee97d3110c27cc08109f2252a5eec5b70d852f1e91591e097872e245b483471f8d202e2bc86471016461a5d0c05716bf102411f4b1b8d722d7c2b58e2095734d9c77b4a739bda3faa0e5cb8d228a072a51fc01f19f5280e1668a691bda3f9a4f2c72b0c292646488833892ff09846db48b5844a08749ef90330cd51856112821d118a185227cc4f9084918563958723195a09f48be433b859a29a42018928828b007c4b590be81ef01fc19a91ed2349031e26884cf018e28fc04a809702120a6407b9139132103de0638a3f01aa03dc0438cf9028e22d414583190ed2059c267823d09960514105ce6716e5051607b8ac4824345149a840c7818e0e3c1058123062640fc0858d67147d031e09080c70416123c0a684d1099e28fc14c833b028a042c0a6823f044a08746b3433b9ad64cd2063c0f7147e021c67c84d1099e12ec090820b0532031c4fb9033261625fc14a828b067627944e392070daa2f7c759433ba616021c67c8299052a0a2c60189e5240e1b541a340c7841603dc51f81210976133c26584d1028e0c645b6808719f21a1c17b8299047a03541458a190676426406392ff066a481c0b886151fa63b3c55c84e98c8e3c2a063c15309d205c46268b1b018e07d462a8c051702314c5e38ba117d62994323912689d313a4765848713810cee0438cf90676280c7da9207092e15ac6c38a72935b4ba4614433b86762f7c0438cf913823b344d68ecf0c8e2fa45e1829f1d492db611e8ac486771bec19d8c8d1851048614a812085f30be41838bdc965b40dc5964121947e03540908375071a3eda090c29516da28fc10589f7207e40cc09084cf09a20dd41c682990516279490389110d72158c54f866b047d2ede89489109733256c23a48b9917200925b6ca3f01aa2db451f807700ea021c07b8319122246043b44b6d89760c641ba838d099628fc267876906ea05c40508299001e30a448592e91fba0fb25b5cf51080a37ba59cc29506fd2cc67568ecc965f372465a8f0e95a7094412980191e2d2b4683c828723b24d6a55ccc5116724c3462549ad935a35a2501c1dd03b6280a53bca69125232bc1664a3f899e132c51f46178ebe1d5430b4a03a0b24d920a8c10902a2121454c41e39e6639bc0bf8e2e81ef133c55c820b01ee054409181e303b20a2c91f8f951a9608fa4b2d15312c90546246815093d324a416683fd141927962b2855d0bbe280a4bfd1e7023f41e411f40f794ee04241058ab901ee088c4f284cf090a3e542ae80d5116a047c0da81dd2349047e0cb89e9055103de53b8ab90212122c24284cf028e11e42f68f950ab615742b089c1012e082c0cb811f01ee1ae44bf90e913d20e7c3ae87650e6a3dea55cca7702123f422bfca7f1de615fc77a4a7f8af615e477b416fa61605ba380d1532036095c38084fa94ef0a6426784cb097628fc06a924314e730a498592e8947f082c51dc2991fda30a2514c61b1af645da4e4c58d16d525ee1308e1292533b2477948e18b1a477246fcb7310734b5c5c5482390b636148ad41ff914207fa2e2c8a115a607dc539458f83c203dc4f6454783de28ea1dfc10906fd0de65df8394849f0efc08780270912093c3c685c50e69093e1df847d0912131c26684cf096e03e408782f7004e176c6ec85cd1e4a0a5c11c828d1a5210342c8824f1fe20ddc1bc810d032604140cf8009226e1dd42a3829d05ba14dc4f6907500c222841ce881b0f9a201453f8a3f18f1151e1a180270cf6492417a824123aa0444971907521e6154c7b0424f8bb6043c14b8d290a8e0b741678591051a08e479285cd077e11f424484c7099a133c25b82f707e2009c6d6858f217a208c8a982a5172e4c6c938824f20d1208e5f08f848b1f16442e680f90c82009c2c78b9710460a94834901d0c5e09040f686590eea41d403090f3073a2ae44b9881b102e0d644e487cd0fee1a1451f88ea904748a4470856b04a63b122c7c2cf160220e427d88e117c235b446f45478bb6043c2e682971a52376411c82f503b20cf41df847d091213fc26384cd099e151c01d925d013a01e45f08a288a8f3dc45cb43bf821e009c25b84cf077e1e342e287370e6a163c2a385291a520dd41c785db1bb219647cc823924fe18c46ad840c8b1f1e3408780270b1e17162e285cc877f131c26684cf096e043c1f885db052e08e41468d29077e1032237cfc70a8a2cbc7e38929166232e461343bf9602164479285cd1bb20bdc5cc834306fe0ddc93f817516da125c4bd84dd20f635b44ea82dd16de) (q (ReplayFast.packedGroup 6 0x430c031808b0f661ed43a7844b13ce27ac3d2474f93ae274c3d041c9818e0a640628b45181a2bbc63a89e3174e0e5407e87870c4a206c40f8817190a154c3e687d50fee072408a811324ea09c4031874f0f65147605081210a3a14a47bf451d8242028414a82390516433409e83750df6031c55983431eba0bdc14c80910a3a2ca45a38ab1168a112c8d68b3f0a0a35cc9f78d890fa32d240358b408a3b0d0c17b80c705321474282874b235a303c9ae8ace8e97031c14c8c75181a1f5c577451d8df641dc9c680c71ae64fbc39a81bb06421dd41119211054a147441f8d89080e0f742c8849713623fa228ecf5d018e0a640628cd9269e0c9c98284e5022a23442038a768123031c14c80c516262da44a98ab716aa2e2c1ca87870c4a206c40f8817260a1f343ea87f7039204540899275012209c2274c9650a02106c4d884710b1a341a09ec0a1052a0a2c09090cd068641dc17b80c7053213a4301873324a622549c983951036207c3e688050faa0a649c980c70a3a0d0c14c92d1053a04f4355cb4708a22d1209ec0c7053204f457880fd058904f62288ba715de189409e8405113913a60508121219a0ee41a1829520ee0bdc063829915664e4c1ca881b103e1f343ea84e90a3b2ccc1a18c3915b21d2c07e8c37121a14742b9c96508da30d2274d2d12422072a1dcc2051475072e65a8c9e837740e49f7920e8333305424b412181420a54090819905320bdc14a81b12132186c7678fef03763d7406281cb08520ee476193b917c50ee617b8295051606c484c82990c363b3c0e580b71fde06ec4828c411ada3b1426684b71951072e14c80c719b24ee447641bb88a2428a0ccc2990c3606c484c8ecf03323cfc6a34199853206c484c93b50c363b3c2638905179a302a090c0a1051608e414a812082c3130c7bc412182424e344e78f5d0532186c0b08199099a4e344e781d31475066635a80b70166074c9c680c50f2a134c3688d0d11f237a44f48b7282430ddc9c680c7064234bc49e89cf016e02cc05881d30532031430d8161008227ec15187d11ada04820b0cfd106fd04861bb8d2f1eba49245f592d10fde4b8412a8ea914fe17840258a4d00c6191c3d98e151dce3e0c66540a1818e02840dd8295047204840e583210f1641041dc84e9033205840148e9689d314a467143b9853214a439e8931005235ec2c683b88397007c06a8095012e081414c8969143216b429b81610e7a24c44ad932e824303541458295014206ec04a8097040a0dc47ec916903960c5497f8121040a031c0628d5d095a32640778802824313a41e4812089d31e2c29382990bda32444a0890b1851072e063832112d20b7446a899321a6090c4a841bb8142081414a8239051603540dd81cb062a270497f8e2102ca1bfc58d833e876b2bfc1e641cb803e035404a8097040a031c1908969143216b429b89a726b2072c94982051b1e0bd435591068397072c67991a48397031c6c782f50eae418c43041bb85160a5405082f7035e06ec18a81cb241a06ec0cb80d5076a355c9888ca2876b0ddc0cb82991afa27546bf8fcd0eaa1d8438c903b063b133461441cb81aa081418e81cb1c421574090431d8d72156c09041cb8d6a03544e7811106ee065c1a182990c36031c0628d7d13aa35fc7e687550ec21c6481d87ef185233649a7840703f231441ca8031147106ee1bb80d5139e025404b80c7064225a42b4856f0ac215cc49e83b510961d543b08719207622e2090c4cd1f29028618e81bb01420c5406b80d50f160a648d189c11c421eac4ad8736814306ec18e80c7052a08e406a80d70642270416e8a1913824334063832105ba1a1c050803d005a4c2c0a982df20b22dc404382f7053213a40b882a5039604844ae840d07b64d3c1ac93be92bb4e4c1ad8359193e2cca090cf3f010e0a6425b8c2916664e4c4858121094a4c9486241cb82e2031c26d847507e2103424b850503963f94237c0d1162a30420e5c50502e21bec5808153053203147618abf03960f144128f8312ba26b4394846e935b05c447d8fdb07de2f24763495d9df22cbc78844e9a0b205cc7ad851d092d06ee18e82f703760a5418a878b06ea1bec14580d501ae13a419690591c4228643d5856b04461e2c06382992616256c508873519ae12fc26184ad0a0a37a48a844e981aa0dd437d8c9326224fd403a8d7f0da21e2c98584e91fb600b44ae8299099a12e44d6495d86ea1bec3c586b5018a1f2c25c84d31992307c62841bb863a031c14a82390516035406b837506421bec8998d8f12ba1ccc395912b263a35fc3b381bb06ea125c01e84e892bb031c1908d8f219a136c1f88d8f06ea1bec1a180870532031498584e9002200f4580840d144a4c746bf90390a0a2afc3f792e12016191c4ae904e89d34a04274495d809234ea49ac077191913a6050807727e90c7614a831c88df13a4767431da1322ce469c91a308de0c54153828b063a1324295867793163b2a237c2990c36468c84c8b391a72021c17b80c706420b7450c828b01ae359c01e8f3f1a962acc76789051fde103449a867702e2262c237467785321e7c06382ad23f2159433b80a312ba2c3a6a5d0991e7e0a6430d8ecf1a8f131c4824d3996722702512ca250d7133ee6c58c28836308140d84cf3880e15747ca4cd3890a10320d8d0770361) (ReplayFast.packedGroup 6 0x2afe2c585f10acd063e6028bfd031e2c9a53ec8fd1916027a53bd25123ed22262f887390c3917c62f88888947303a411180c713f6067c21840bd8042004412480bc945b252483c4a258b0e445250ac29b073e08fa508c6a719b903960d480e524cd280e93987332195153e2c083ff0c8e153a4f5c78d0cb127a600f878b0b92174c50a49e794be30324ebc8a10739275656a8fce93a7009c009801b2352281a4e7d1a9055926b637d92b093274b740dc497194da1154607496589563f524aec231050d08be117829a92a70a6c4a8c27b047d24f639a893d0dee1bd44db4941804e25d414d47fba16a1fea0e5c1b702c6072a2e1c5c3064124f6564873492131d9c3b78029213e139247cc3e7238123b65ba8a53089e2df20e3c1c70192062a0b8c1711afe3da40f548d5932235fc35448d18eba1d9439c47b5847a1ed244ac78d0b0e1c74308864b145a321a43dc64707fe218a430cfb522a64402425c405253120de9dc864712f51f5e14c824e8fa329f425b90f08f6b08ec092478583f21a6c18591ba8d4b20dc27546758be64382338cfd701410e660fd8399027517f62fe822885df4c4c177866f0ae9194688592bc848f17941234573963e2832273c4e7181a07e457744e784022c82272c7591ffd047e8b1811e892710ec22081e11f4511be11482df0ce90fb633885bf08e90c762568c98858b462c92d823684db30ec53d844f18650966168910525a506ee0ed858e82c318e44b840e7a68e3672072c0c701cd02860488315052a018c14c80a102c206ec83b8239051608f4865895b1af62b5c072891520560964102912d036e4d343908c9284b32c040638299018a1dc426484b9099a0fb46f48bdf0572382c3a793471dfe413a0ddc063012202840b08299039206ac30d80290f961e2c82091850e320c720b0c315052a031c14c91bd271a41dc14590cb12b61cac3998ad720c60514102912d0ca203649a69277195a1a9411e848d081a28ea0a2c4e3176d0396249858d0289028611e8091062a018c14c826d040a058414580e5166e0284293873d1f0e1bdc0d592e504b244b416240e584da0a2c0b081bb01220c5414a80e5040a0364058912d20ee0a6437086d109ca3b142379297277d13960c48f9c88df3b145628b7281cb018c1368191012a08141458161003e06ec0488315052a0a6406280d51602039443d9009158a133402193d5120a0ae48278de482c3018c13681a9037606b4102828b225a4e3404886b50532031437086d120c623e49df8a6912520b3401984e7147627a42c98160858b3b149df426d81220a5403181bb099a09b4923829921323cfc4828ece84db0dfc1ba86fb09124fba0e4c0c71a0106ee2468062812308f41628063018e0a649c69077052a08e414583210122186c4ad81bb040a44b4328852701b202c489490bb2452363c5f5848d244506ee16282990122256c30d80c7052a0c84031828b047241dc9c684e3225206ec80f922905ea122449841bba0ee031c14584e322520a544888431007e00b466483430532186c8668ab301f20bdc56281c9037612dc23e846f12ca31c413641bb9666454461e8bf915b214242728573186d0246162806320ee4e3404882050ca2036405881bb0397007c93841bb858a024410280d9016241dc9c68651018e0a541908063047206b40dd903905ea088c93841bba71a0a5411c80c70642081406c80b106ee34bc49e92708123018c2448063058a0a5411c80c706420244167873d2132123479f8f848123122406382951fe2433455983750df60d0c145823920ee4e3407c82f70532031439a81bb0eea10c4908802d007e072c0488a77140604543c284b708fa3e2c0e4855310d611ba3c2c343052a0a642a993928bfb17f412a451d9ee240743b142c58a3a007c031803b018e34044e88095018e0a541628a188e9f327c5b9474b891a103228ec063018e46f2031c23d00c50b164b48320827b03449c941218b120f32050c78b0e6e3e3c59b40638142018c090828b04720a5409e90cd058a031c0d8907705ee14743a58505099a12dc242846e8e970fc414c8029138212dc60a8199080e0f2441f91dd24564d3c80f8b0d1649147686683f105ee06c47f280c715663d740e442c583620bdc39e87370a0a1474162873c8a3b0a64068934f0e3235b47628b68858b14143a58b44827b02840318121051608e414a813d05324e4c61482f7058a256c83b851d01a2141401487191ada407c27489c08a3b0bdc0d88fe50a3a14142428f3f22a1147617b8299058a35ec83b938d018e147419081450b1a3d0a28ec02912620a644ad82f509d233ec80f44e9855a3d6c009940b092d02460638ab301210b160d8907705321cf439b850518521c646b68ec5203e2f0a09ed0cd0241018e050829504720a2c09090cd05ee04f428e90770e66494c39180c720ee225414c83f106864e347ae81c900c609b60458b4684cb18642f991b081172ac459484b7099a1f42031cf5d06860fc406388950392024414c8d7b12b6018c136808b1346303c567878501fa4c3c274886a81170a646bd895b0686031c1ca8fc70a12022c4838aed12ca140420d89b108e216340208908811703f440c87f310362014301834301160904132408b8686244414e82c480c7031c14c80c519b24d3c07e8789190a154c0e281150226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c694823e80d3194c14c809f0a5201d43b5876f043a0a1411280690bda0fb420385b087db01d41428299013e14a40ee81d5036a01a43b7878d071e46a43d5872f0eca1dac2d4874480eb193414c809f0a52184c3c68653004e00a41f684cf096e13a45158407091600f403a8773174a06d411c85928ee70a6404f80271a46337a2c9c1a3264d13a61f684b7053200a404f85292352184c308878d004e33c408785750b2611d424b871d09d1164e3c686f909d3105409243ed853200a404f85270a5246a430986110f1a194c01386410bda1dcc2ba859315a2252c65681970e461cbc1b884e90d42259440184a716020fb4099907b285a00b46f492e11d521fbc2dd90232331252e56882990f1a027c29487730bda00a42938611036a2b847b78ad524be252a56ac529036a2b8429388031262441c2528be9127d2b462f682990052027c29491a90f1a068c568869120823a5a568c299013e080c0e980270c22184c3c685ed0052149c26d85bf0e3a3ec460c894b888624fa481c1db03a606ca1bec37506fa0e2c65648898532009c90f88888ee717b40148cf086731bf44a58fca86233e7c5ae911c81bf3e0c418804b0856037c1eb424fa0f247649f28ad08053027c24483110052149c86c861a805300ec04e824f091206a424783390052388a19cc311049e00ec04e807909ee36b40f08b110c350c4601d809d049e01e424484f71b5a0784621824f1206123c0d4824f007613dc6d681e124ba23f4244819d021206443b98311067213242a58b250eb2119219cc24f1ec90c4618888a909b5093e0d48109091e123425b84c706722b5412791aa95ab23f40ce84f7032236b40f08773007602740d4830d1ab21d64a158ae2867323f40ce84f7021206446d681e1096e1dcc26684c700760274244925d0352123c2468b39164a093c56a82e106722c1a59cc8fd09ee36b40f084b7099a00ec04e80790352123c246810f01ea117c329874b024a16bc1f74b258b9e232c2b78eaf171d2a8e1a688c69473143455149c982560bb24c6c7931b210b5e16b8b7e920712d47b248d1904a20bc413861f0f76240a0d5c1ab0e791856244854a89ef1224142918d091a021c8c084f70c2a123c3b2875d0e72432a27bc48f0eca1d741c587351e522632142c21d044a0a1411e848d02490a1627b8285043913de14c88d109ed26361c6838b17c23482468c75d053248140ea854b0ede079ca1d87eb05321234087893e912b1ed48c64615a2f607741c581a9122115be79b8f231e3a1c3479044f79e4a4632238c58b112a4a7a1d7c42b075d116e0b2915706710f0621d816d0879099613a823e82e307640ee8cb081472c840728b5502e241dc83280a283331e4459240a3931a028c11f4171896e0a6448b8b2101ca031c86e907702e211f4271913482e30a2c0cc40a39642022c468829901ca14cc25b898d1262031c051901f205647747f4858d092e138c8ed40a3814205141459303271a028c1784145891a4c9a051c29912b648a4993408b81ca0a2c7eb8171052a2634266872b0e462c840638299096e08fc20a84f704ca123423e874b259644b404580a3195a0b9c0a2408ba25a10a47c580f9271a031c06283f10e321d9c17888cb14723ad401683c1104e211c22d845d1d76031c4658c71011509964c6872b02e213340728fd7051613dc391823f082a4e3414a8b211efe0994832847089ef0a644e4930288e30a64238858d11c24e8c5ae891088e34b2c24b87191fd21d9c17842658e461cac11f841505160a5414c89171ada4c0c20680a3195a0b9c48841718ce203960728b5f073e2ce469440e581ca0a645af895b0b1a18642b7826507964a044c684cd096e0a644ad8d7b047e1cac14c82250c2a087435982eb14310396072808719f20282072c4b7164226345af8471071a08fc39180c70532035406b80e50d6e0a2c24b8d6502e22e62238c98d047e12dc4c6840d044a087410f829916be256c6bd8d79099a1cac3918b2100ae41145ba850f230a10cc24b8cad239613dc23882eb05ce46cc804821112212dd682280b71f120a541ba80d7012a025c0cb8b4296bf2d7c59088d1131a00a45ba84b7003e2df441f871928564c9c01d923720cd2df6822874b264d2dd65af898d047d274606a80d70a5a0a64470840d13a200225afcb2116ab2344050498d88122c845aa87570eaa1d743c5872b053216148ee8b5f012212dc2058585053247747e4895b1af608ec06a80d705162dd44c68a3f207a27440cc498d803e2df404a8097131a433a5bec0c7234611d4680849696eb14044e8932696bf024483b938d0476407c17990ce96ab16145908299098e256c70c856f145209945af85dd1fae231414a869916a92d7e14c8b5f0b0a38642b78b2114522dd40d48efb00d12dd61c6838b06e92d7e59085850532177470c88c50d32256c2b782651452131c14a8b55868616cc063829919b24d3c47a832696a336bc6de8dba96730e3c0504b37818e0a6466c8b2fa69e0c2c1934b218e662c84593426585320992590cb21044a08740504b2196421ccc11e8b2789124c9a590ccd316422d7a592c21107552c86050840700ce3f5a48bc5f3122d2c7e3238ebc96372d449934b1583f246ea587d219264d02e62ba897501712c36667895695ff1d5c16f87aa95ab1a1c03b82dd22ad) (ReplayFast.packedGroup 6 0x8e01180b882e3076c0b8494b8e5a2c8248ac407179923560f38c4a89ef13dc6d64697803a1a5a296c4f70a59231e3b38afe91430dbc65e45c581764fc20ffc5c50a7e07fa2a3c1f50a8d0a06027828081230a640484889833a13dc4bc4201840214fc55980c726011c0e3818dd090c7134471348538ece45ca2afc5790abd1e8e7e29160810b4c4c0424773807648da3b5c58110c51d961c591e88e8b08144d44697801e4d2a33dc5a3243918e631985d10cb108ae11592248bd70d3484445e78426145c66d44af92ae095220fc425232e107a1fcc1ef03e207cc51a411b92ce0fe46fb40918516186c2fa84af0236024431c8e19214a179c37d90bf0bea095400c91790bd5024608d85e70bea095400c91791c3235ec11b8091047d196e6fd8e6b1c5a05f473645eb8df61cac4ca823e823712bc3e585e70bd612bc2fa825500fe031c31c8a11023624c4358808b09b5046e2f3912b095e42944b785f504aa046c06384e30c72196c90893268cb74e3417846398bce45e405045eb8bea3862257c5e7095e0e3c05087330bce2c9a257c5f504aa0084399891512b60aaa08dc5f5040a186c08d912b204e429492983710912407208dc61b0a52046c05a80c70c3645e429382050bce17d42f587231c7207ac097808b09b609e4682411b8c3602d40639179040a17d499985eb1c720dc40f5811b161a12bc13c8cac8bd702d4063861b22f2149c10285e70bea08848918d7900ee025c70c86fb140214dc09490bf13a2136a2f3c58b23b9164e97390008aaf0e2c2c9829516e60a5c30d895b0aae0c340788f65042a0a2496145bf987e141c61b459d890a22a2078c59301e20d941a68b3321762f922c9c295218e2dcc53d834306de2f941448297173a30ec22b88c71872506461b4557a0023d92078c0f1052a186c61d809f14f6149c22b8c3881e3256c30d82951eca149c8088e1d20020a245ce830d01e2090c81e8be484b7348467c825b1a2514c686d83ff0a61105e5078451082d14c67098e9d04b63b32274c203140d0e062c68d1c867315942ac905f0d2d0a4e3cc913682a3080c0a8428587ee058480941dd880615f40ee42479f9626c206fc06f005e033c06f928483bb413c003853082d3214c123416187021fa20a7c653090a2b12034c169090a0a143098169079a0a34326800f1f721e343298069047e08945e2821d132a33ac38e932680d30a143098169079a00441469129052e1934009800f00d218443298299004e08e40a78161176a155c32d812f07d1058630983cd002244a40a7864d001e3ee43088299004e0ce41f481dd0d4205820eec1dd052632b40dc41dd8ed607740ea81b305250ce625d84b90641058649f84cb0641053e3268613079a004c008878d09d21eac2c9814f02c21d9419c4593a176264446a90ec829f184c1e680131f720a9c0a786910b261c8c4e045938532009c30986110d4242fc46c894f1761053e30983cd00260a9c0078fb90c221e3419085930916053c39c83750366076c7b792e88b271c8c38e89c089d3184c1e680130c221e3414c8027176a347c32d8ffb1cb50ce630986110f1a0a640138f0d0b7e18e49768745067210921beca93146e29b48fa8a8a82d30a3c2918721050a1e3414c8169051a19342c985eb127d05a614785290e421ccc39682850c2618443c686530532009c146864d052e347c0b4837d08de4604562901086fb12244e04169871a4c848898169066a328a147c28500d2184c308878d0ca60a64013828f051a193414b823906fa13a439183751a3e0e342ce86a10642132c33d85e70ae919ee0a68cf08bcf0e342b288fb24d242cc46a85e710c23112274c6130c221e3414c888909d2404491c8e0a89d337a479f85ab0b3a0d1a1bec6130c221e341be888903723dc42b281050cb62b14274465b8aca0a640138ce9229e167415644e98212149c3c68ad706424c84348904104150df630986110f1a0a6401386410e46347c56284e9195a1a84190810904060df48ac44e9843a349465f8e331a850df63918c93195a23ec19081091c4d058614c802702c10a4e30986110f1a16741be85b111110a3e14b82850c22184c14782930b2601a4274829922322af42658453155917ae09282c5882a0b122c9c64d178a0492149c069050a13a4329828d0c9a0a5c149428f8532009c3508691051d0a4e30986110f1a180c14c802716e629ec5ce8bf9014e07f42c9901122422f9414986fb1a3e271a2c9cbf90b2606e408485a9860a2b622c9c6130c221e3414c80270e461cbc68f92d5138d13a63298dd31d6a2dcc14c8a7b0c060a3414b8b9d17f2029c0fe85a90a4e30e47e288170fee20342c984e88b530a648088e0889d305d485d84e917ca219c3d191208b272e741208fbd241230ca274c70921762f94121913b0a263c22142c299050a043c092864d051a0a640878653178a4c0a142c48d05090fb60678a08875f366477642858ca60a6401384cf099a101c142823f0c9a0a5c2ab8320850b122c24284c708f2101c26684cf050a0fc430986110f1a0a64013828d0c9a0a5c11c8bc5157a0ebc2ba84150e461bec86743af8c2618443c682990aca196c29e86f5046e2224162867b008600641a1922b0d3244a403090751d822284612857b1d52434c75c8597043617ac1d742858ca601d610e8225071e)) (q (ReplayFast.packedGroup 6 0x18025cccabd09ad097e6fc825f1c9d257614d863b8c76257248fcb1303e607c4528419186ca247a005c00b0321255e00589568e77002c39d4b0780162c1a5c7c00b25b52c360058b0c88e3002c2384a7d801629f25bec00b25492afe0058abe8c87002c32146518016194228ec00b0a392656005899480c7002c03144938016124a237c00b08dd2dd60058c1e96e3002c5b84b6f801644ca5afc00b18a503de00580f6936b002c4da4b5b80164bfa5aac00b16dd2cf600592ae9673002c67646af80161aba592c00b1a452c860058f388313002c0c44b1180163e8a57dc00b1a211dce0058772832b002c0ca4af9801645b2561c00b1d2d16b600585ac943b002c50e48538016214a557c00b23952a8e00591a4951b002c8f34a6780163f6a531c00b20b1069e00581a68e8b002c3a246178016185a520c00b21d128660058af893fb002c85849af8016438a4c1c00b1959249e0058b3c8d9b002c366491b801632c247dc00b1fa923c60058fd891c7002c6a048d9801633c2431c00b10c5234e0058d5e918b002c6b34539801614e245ec00b1759224e0058d80910f002c6514883801634b2440c00b192521f600589ae8ff7002c5cf47dd801627f23ecc00b1431002600580088f13002c47d476f801623622b3c00b0acd1da600588f08ec7002c462460f8016183a3adc00b0ed11b8e0058762855f002c15746d780161d6a343c00b0dc519ce00586868cd7002c3394645801619aa2dcc00b236514f600586448a77002c2dc4535801614f2297c00b0a7503be00580ee88d7002c2354229801608a20f5c00b03d50e6600590e500422f5a1aac1d327cd0d261aa834886af07e4699434996260d241ab434d817649c218cc75f19ed0a7e4098c2881730a5405c40f183f607bc5a240b986360c6418682f70172298c5e98bd1158207dc3bf8457179e149c58e80fd098e12d45de8bcb0b6e4ca205cc3190172039e51b8af111c61b5a05cc31b0172238c88d40b981ce045c1c3830d06320c6c3b7879101722a440788c750a5e1e0449388710a8a141414f8b4706e60a241038c9d217224245d48c6f0f56029c7c387d902be2fc214fc08d06ca1c5c48d8c6f02a60564430853517e103c605c8a91061a0c6418d876f0a4e03c41b280fd0732131c2918c3b091e25bc12c829f17e102e607380b881e3039c05c8b4681cf07ec0fb81ef151e149c52240b98d3a045c1a6830d06320c6c3b7877f0a4e027c26380b9148a115459940b98a460e7c4848289047a131c2938319061a0bdc3c8836501fa4bcc72a867d09c6123405c873d22520ae476680f10806039a1ccc39f1ca90d367b2877f0d3a0c3418c831b0ede0bdc3c8823d073e0e9c144834d013e20dc1cc8b4515ca0d9407e8e3f1bfa043c24a80f4873306f43bf869d022e0e1c22b8a5d148a249c31280fd11020e6497986e70a0a32521a6cc9d0a52242485c87ab1f0e1e2422b8a5d151a299c312834d22911e265478ba718da2a8c5f7476f97162d6c55b8b8d14aa24845b984c721391d760058abf20951b4e63b929b179d1b260f881f3159e031c536467b860a2eca2fec23b1bd1172622a8447151115f67f98c0c895f04643c4930487db454c80d40178016161436986c90b92231400b8d9687830fc44694391a27a35b41e0438d807a50b21c5c4050c8e30ea188c31123150bee25b90448143002c05042bd9c2e3b441308ef68563002c257421d85620af472840d380be1f3c3e280d322190866319867b21ed079e28586ed1032227c80c41d5930627320b6c3891105019e005816d0bf9002e005848b00cd01d664091888017075403a80670bda35240f38d43043a16646a78219090a34f423c918f1a6e002c6988079071507566708d4f03ce350c10e81d5198a0bec6a4802f07190bee03a940b00cd07560f38067043a00b401e81d50c8233846628d4f07da350a0eac2fb03a90e3632383ec83ab019c01e807503aa28ec7b241e78afa3f5c0f391a11a91079e17d81e70ede1d743f5857d07220e34681806719c2331468988870f82224c2428ce100ce34f445e848b1a9d1d7603a893e8afb019c03a923e87f321f45618afa80eb019c2058074871f0fe45208aae87171f747ca42fb80ce1d740ea919084b7160412f87fb234d019e0338cc483bb114417d406780ce08746928225071e0e2c6a181dd018a031c2be86b5064208fa0eecd2500ce07746a1825b043a08941c88a1484b708740198641146907760338b1122f2331467c8d2504b6033c0ee8d428afb0124019857d0b32100c6154b11962233e46a482611a412c4667c8d49071a0e4458885e10bca094c6894b119a4a00dc588887b8afa21ea588c0671a85225602480c526a5019e0338fd711292c1e2c5862f0acd2bfe3c3932295ab1aec8e3425d9cc60974727499193223b5a504ca091ce238040c18e7295a3121c4504aad8ad610923d4c7a91f2d1c3e3878de0946b100c7194a09941206040be8e48941338fc0bf8f46940f3d147ab870f1ea928060f991b693a315f47c843ed880a0fb24d4c401113526569418c8893233a4c12e8ec292ff00c452649799b3a25fc6e1496786d22e3a4b2c51720e51f762ad8424832302540c8896914310b2e16582c701f21f724abc315201e324a06fc04b01bd1cee2ba896b118a1cea4a7d3bf05322e0a05cd19f1985) (q (ReplayFast.packedGroup 6 0x1c7c337822311961a3c331862f12810b261b7832b0e5e122c011827f01861c9c1a1829d0cfa0b2436e84d127620e3c15442c986de0cac16484cb06264ec448f8b69171a253c84e93830b663e62164c36f06560d0c14e870908620e3c15493b114d20b6c11e8f4b273224a419d82cd078a17045d88e8885532c4c55b8b6901fa0de416440c38e5e030c237917506de0cac1b8873110c21c9c39780c720c645bc29d93b116260aa44bb8b8916d24ae45c642a98e5e0aa229dd17506de031c398872f0e3e3cec55e446f8cde4964944872f0fb2008a061c66f22ea0dbc11186950186260449e40c388de030c8ba832b0cde0aac00d928900423ed439884210e3e1c9c1118695173e0dbc3fd8703050e487c29e8dd90535030e33787310556008400d91750e4e1c7c11181d30186152c4c0870315c6487c29e89ea88df19bc155801b004245d41b7873110c23dcc24587270e3e088c34a869113121fec233913d22ca3534212856310c60a6c190812488cf12ac55742a98e621c7c79d424587460dd2011c2a906de19bc13f88b705560914931832b05364764393871f08ce1cc4111867d0d2a1a4490f8981004618dc3fd8b3d2116074c4fb86990a960e3c2378a9b060e29ba237ca9b237629ba122c2a90e4e088c23787fb048a18c490f446f84fe1c7c39382a9116e376433782ab0656088c2c3864f0a762cf41738d8324860492154c66f04fe22dc156427f8cde16ac1b882ad235216ac1b8827f203619bc15680210552486c3988f590e4e1c7c1b9899303a6493c3fd846f05ce0a1c4ea829a84ff16ac3378371055a0aa400d80210e4e1c7c1b9863905be11bc328827f135a1a544ba49ad8cde088c817427f84fe26b483546398cde16ac1b882a9055a049c00d80210e4e0dcc5278a4114ae1fec17989cf04fa41ac31c80c294af16ac1b8866f055a00841548127149e290452882230d2a360a528c27704a1293e2d58371243619bc398899303a60ab411182a9024e00841b985270d2a273c3b38d8304a20a3494e49d5891604924e7c66f04461fec179862f174916ae34a85aa935b18cc06148a18f462efc1ac82c88b5716ac3c68529135a45d429485ab0f1a26b490d90f90cde088c85b873b0c5e4c5c11e89ea8b5714a445085aa8bd7311c2f58be6914342dc293866f0446273c85d88a1135a4974009803b053643e413a824b0aea0aac930823d17da3d941ee8ae2939f19bc4e749198e3a1c9424182290ede162c9834673818e246414d448389061cbc39685ab891e06e2241c48f0b560a542d58483230a1d9c38c80c700d21a64348867d0a4e2aa466c934f060e2c522d5c0691af6162c397872d21f22b8433487250d22149c2d5829b23ca08b435984b71ec916ae2938207075619cc515810f1ec9120e33487670e5e007c39692b31eee331c2f985ab090627540dc474581aa1d1250dc83f178524f6317829a85ab09e499641bd837a0b520b6c1bd02d923460de90e68fbf06f43ef41cd837a07323d7c1bd0f5d1d4e0de875290ff06f443f47fb8e4e1c7c11446e59436354a35ec203206606ca351c78b12791706024859911a1154e3298a9f1c3113c65288a59149e295c8759124835706a40d544e99af6161435185f10c1d129679a86471e650796920907500c20c2c8488a36834f0a641c0810f0be618743498d8d233a1b94206812500ae0a5c25281e5034e1dbc2789003065e133c24488cb09ad069e09284ab19ce1acc21a8bd7034e0dfa252c28d131907962f9829907021d442748041004e043c349840d024a015c8ce8553094a4a1c0f2841b0b81154e1c085f309d21b9424b44e98532009c1c0810f0be61a4c206812500ae363414b875109d21b94301847d0ff60dfc86c819f0aa62e441ed927703d5154e0ff819f01f2015c1a183ef086a14e40f5837702220b948a989ab160a31e40f485410aa61af2582ca7d0efa1a2c2a986bd160929f60f48c0c8ff717cc3fd44e9870217cc349840d1b1a4cdc21a84e9117a1fee7b7837e89d30104274837e8ea30a641c085f30d2610340878125233a1b9404f918519fe068c8d4943b032e10d40f584d911d21dba372c58b0ea11a263aa878d24910a3e14c8027051e1b94344871d160d1b96147858b0f261b2c29ac7630c390eb636e828f851e13342f6428f8c9a194c3c98299075a0a3c29a91a90dca0c543d546e58dca1a9c15543ad851a1e4c14c823911fa3642147c29911fa0eb41478653180a2b2418a831f0532043c1468299235224fc25c90d9026229f2147c299013e30143af864d0f2630542ac8d8d0ff60a3a60ac2990c9a50ac04e803b2352194c56483150ebe0a3489582970f26009c2f8855d0c2635dc5508d7f0daa280c5614c058ca61dbc368823e8b37161c33585748a370a648c2851b013d0f0e01b83c285ab1ebc43f82d50b352fae05b874522592fa62c587670eb2161405086e5018e0a5405b858d25ee10f46f49185225a4ab461b8c39166614248a84bd785d60b8c0924bd38c3626bc66e4bcd8a6e2a8a5e5d27d1db12f262e68fae978b05941b681b4978744f414d4bb7885618325daca1d03650fa600483e88bd306b480041f183e217a25d9c00923dd11ce015847314252ec6323855e8c1b4734025860c975b1cbc00f847092eb009c14d897508c92e9613e829a973f10546a6857512ea) (ReplayFast.packedGroup 6 0x5082061c29705ee18cc0998641004a232c33d85d711921a9c566904b1b1a2afa01ac1330d6a00d414b88ca81130a6414b8a6c806b0a5c14c8035001a131c547869b085207bc08c864107e202245368a5b027642041c18fc502ee060440d881f08ba073447a885b108a01148c9915a806b131c00681ef006a023414b80c3079e456c42f8859104221b44518a01181a4f2467e85050afa19f406440c380260a6404f8fa521ee0e4420681db1e06334c23c80c90702173427f898b1c92030c70f40c98026034a044c00d03de1f243e68859103621c48a5915b1402118c1e78c0d1f4a1b6c9e481db182614147c5886a806b0a5c5c486a516d100360068b410842022459480c9168a00d45a3845700d614ec522403581122ca4210800d168203245a28299148a1a9401a8ab081a701a45e4404d85b2423c2cc88ab009a3e041eb40c981122ca406484cb15610326210800d168247d40644089852a29140448297168e1154064c4c7166502265a28533022d00d60638a4508a603aa006c4b7166600345a284530d560a64522400d85221e640798b1d0d620a6452284b71666108412c8b2909822ac42248b3f0c6608a4373830b0f0607e41ce881f01a6206c3e6937f006a443408a8113038a03244538817070624ac497828d16262c64044800d0f4a1f9c0de874d0c5218ac36286c10b6a1a043f141bd8fee06f4458429184b22ca421084c115620c2c3c181f9073a206c45384b7166603cc58e86b1125a2d1c22a8bdd148a4e5433e8213016e02847e1911d1f3e3d34685823b14c600ac01e8dd284b312dc59984b5168a114408bc297168d03ce25b80f31562031c18c8a4481e72ccc210830301e62d1c34e85b71c0a22bc410891d1652248414a8a4481e7108408b83870532291416881f704b21f2414e87f701e61d0c3c1877716522d2c1488b191626029c13887af0482090c0a993f5164503ce14c8a4527fe03ca29dc0c7156114ce14a91d288432d2429984210a7e1aac2668b328a67108414c8a450a66114c5994533899a2d220e0c1c10c1d10865a484c916890c6659984c108a62d12157c7590ece1d8c70c42199fbe10820e1d05107dd054695f86c480271ed42428013052e08f424685d10bb2176c3298299004e11e40e188f90a7641f40a884da83870a3432b864f052e08f424685d10bb2176c32985c70532009c10c83192066122c0e182af02a33e540a8431984320a3432b864f052e08f424685d10bb2176c32985c70532009c26d848b20fa152c0e181cf055f0abc18c837b264d0c6614c8027063228ba157c92706fe15d4250825284330a642ed8013096a24fa009c5d10bb63e54242828d0cae193c14b823b047a12342e885db0ca6171c14c80270242122c00880130386153c10c845f21ee44742558d9f00ce0abc299454f8ca60a6401384850bb6123411e823b052e193c32b828d0916070c09080130ba217642e38d6d0a9e41f40dc815109b644743d5846e8a9f194c14c8027090a123411e82970a77122c0e1837f264d14ce993846f8532009c1bb83192491077e0ef8a39154a142455544318dfa0de2217c4530b7d0de64b9923d061f2914174d05b151d0b2684c906917c10aa617581ea8547160c7d341b185aa1b5c0108a5114c5030e12086031415010e07e835b1ca9008e14a8691018e0c8416e80c300860b7c7b5848b047a0a640628023135e3ff40d88991158a3ecc8278049044720cc74441b1818e1a4419080c301ae035416e866f154614dc8668ab305ee0a7433e8b1316d20d6c15440c3818e1a4419082df047a19bc11180c30e5a1c942c5871d1672418c8a08f0309b5030e348828b05ee008c337829d044619f40618d6d0d2a46c4866894f018e139c83b8299036214cc49c41b1818e0a649a78cd901fa2282061c0231d8a030c90c80f78df641dc19f40c38d22031c19082f700460a7433e80e9054606c48668ab3068e0aa2021c0d701aa03dc3ec40238cde1cc4393872f0e3e088c0618023018e418c0218695048a1ac43fd8989053d091679d84da8087008c061866f25121c9c38f80430fb2035c17280ed05ba0ba496f91cf047e031c1f8866f0446161c29e86d9081215d450c88cb085d010e39387310046418c063866f25121cbc021848f0db208f469a847b052a3e2c90888cb06f1010e01187270e6219bc944871f0086486c69a8f030f1212dc1228f78808711ec398872f0e3e3cec33792890e623e2c01180c70e4e418c1b8836f091e0cac061872f1e06232c021837905be2cf4219905c808719f414e834306e2008c06387270e62418c1b78ab30e5e19bc781840711960aa438f878906560fc406282230d2a12dc8d883ef00863ff4534904f0599008e397827f01860b2490d8375004624dc398872f04fe0dd4454830f052e446c18490c0861f0a24393871f0cde088c3478663052e26241d1839880471cc4397827f05920dd433782ad00423d6490d848b0046030c384830f11de0dd4454839f06f34ec45898ab712ee373a187c8a900421344106830f14c629449d88b1316c62e345c48b8712ee358479a854f1e4d0b26164872f0916008c247804085930dbc195872f0916008c06187270e3e0b241bc84d11fea29a421885870f6a133c343443189a23fd417b892907fe2dec262823f1e06498c119913686f30b241b780c30e4e)))) (q (q (ReplayFast.packedGroup 6 0x56242840701fe16341e6800f002a05f473481810caa31320c0cb7509561dbc4ad8b3882fb12340be81b90302377c0064181830237e40c1800c82fb06e47088ecb1cbe05f400641818302003207fc479049e3bac127840709160e1c07f90791c2a3bcc6e18405019e108453d40ff8916093c23c83d7091a0e1c24c80fe830b0fb48ea40ff9eba15fc70a8ef31cc6370c77b817f01ba19742348857109e21443e387c10f4e210443280ff08263b9c0c283791d3d104e03784df2336023c20985130a22154402f868511190f5e1278eee875f4a043ee87d907d6027404f80bb14810de6041870123a9093e203848b08f21234242838707ae093c1d7837888232a2c61a845318c90de67b28603053e3e643cd8bc90b9a10441bc84831dda36fc20280cf14f50de61bc870d2662385a241cda51c8e37fc7258405058245421d7c407049e0f5c1c38485091a11e424584830972031c14c829f0c0641dc7f6912d04224e4c050874f001a0d7c25283af18ea14342848c7d1f1631ba1d7c647075d129681b8c7524821292241c407070e122c83c8421814208fa127c3d7122a4ed420384b50c060e1c2108485122a167423c824f053511762608c3a87db454c6818c2709f9093e83c8f89049e0fb447f4421a84a24521ebc4850916180c210873d09060e1c203845d140e191c1eb8c3b080a1c3c6fa44c1896a167426584c918ce303c57891f518f510862038f950ab200f42104483880e3e542ac803d090610861eb84208907122c1c38483090a180c39e845d0e1a1c4c7a4445d880e3e542ac803d070e1214245845d187e11542288a9518f2031c25a859d09922bd46358c1323ea31fa241c4071f2a156401e8387090a180c245864708ba191c203870d0e260f5c61d8405080e3e542ac803d091610846f343d785323e542b08559007a0f5a22ec41118fa1cf4210d28b25021f643ee90211ec9104614c8bc9152a30fc224845318c2509463c43d791fa46a41c683eb13da117a1c3c4070b12168c0908319001e12e48b143298c36484c39980f48633004c2ef430380260a6a174c2e9088e2c2c6188cab23ea326a174cafd1836323c8fa8c8285b3372c30742d182b2073440883288523168c0ee42598bc62124420889108b2104428386068467477403491de83bb004c51241cb8656135a0e3ccd10e5e193432a88d2837b081c5e2418b880a2eda0bbc037006636720aecdb5247636a20abc03d00f2015c2d7821f248602743a289a701ae2b741458b4282a3196c00641178a3e125a079c15100260bdc079869102a20a640138acd022d054607984cd028305040a8815701e60bdc11d815d0d4e3d3449288e501324e320aec2f71d56149c0aa415781e61a443c582f714222b2411f828b040a220c0cb907682a303cc17b815082ab024c0ee8ac682a31a443c581510ba61b3c4f487630c3105463488cdd0a5224c208bc529022d05062938f64822f009c3514113a16e120c49840f385ee3aac46540ab8466272204cc8f1024e402202ec2052172007c80481cb0371016e0ac82430131013638486410c362adc302800d06d6013451b809f011a0dfc71f404d956e0034567804d20fe207c439805b20862bba02dcab70c0a00343648acf06d601348508aed0e12190430d851706fe3d1a026c60520fe207444c850d0a162bbc57685e715e6131c56c85b7272218941458aba806b016c3c0869b03f60fc408c82990c8201744d28a6d134200d42268d9521023e4c95b8c07079e165c3e4857b12c216ec3fb880710b201345cd8885229608ac32e88b10c5221e201ac29900b6017453680130f021a6c0fd8035001a02ac2b693291b560f3c07c850519ea10347d281db03a607841e58bb48157016c02e878103f600d4055915b196e216433e886d27921414064905481570a6402e8a6d002607ec00683f10232190401283cf015622b443987cf279204ec2828cf501f210347d283cb03a6274c4f640ab8b2e0a6402e8a6d0d361904947857b0b762214418844d239901763c0869b03f6046414c86410d4a03448dd91b700ea141433e881b01921f3442d88a7152a0544840915b0d0625fa02dc13307e2046414c864118ee278c4ef8a8f0d3607dc14b8c0d24820e0c3c191bb236e01d440d881f0f9a216c45390812296456c362805d00b603742cb857b0b762214418884d0f4247347cb80ab02ba0732061c4870fad00d60ba80350186316c14c8a8f03de04cc08980f30f861f348408297248103ce14c8a8f015222ec5c440c382ea030c01a80f3022e07bc9e48877104213ac044411782ea00d4079844d18b61a9414b8c068227003401a80c301e604cc0f7811310da205c9e48297181a49048db41138152046407981ef10b2452c08987af02ae056c0aa8117052e418208bc3b300b6017434d81190d4a1e0c18591bb13be1ea403a411387060e2414b828d1735030e01a84c7001a0464079811318b607bc0998297051a49046068ba70f0646dc06180748227141432080250532044c08ac0691fc203aa089c00d0a1a0ba42268c6081e70a6403040c3903e05dc8ca40358c6600d406184cd01d6131c88140eb8026034e03489ea8187030c01a8429001a07bc14c864107e20a5c26689f313de2a4c5c68c11011a0d7c1ca881f10e61f543e2818b0282071c0ab815501f622ec02d87a12086) (ReplayFast.packedGroup 6 0x3ebc2b591d5017607842138dd90f261e6c97c89f706fe0c4c19f8aa0806b037c14c8027090a123423c848b00a6005420584c7079612dc1e484cd099e046c01a8fa521ee18cc0ed81d30176163c0d9829d00ca308453b84270bf62f243cd898b06fe3b1419f834925e213c2032d0bd0532009c5098f8b048e36342e64035802a014c2458479091a121406f840b098e12dc26684cf02360f2401a894f00ca35145e3861c80cb454c5e485cd09f648f427f8081228e1e6c1bd8ec4806b133406f8299098e0054029848b08f21234242840b096e133c08d81451706133414c84c700c2102c246848b00a6005414b83f10c823d7450682cd1252012c2cb8a7f0b762934442888b019e20c43dc8df907b2266c01a8064828b0054029848b08f2123424280df0816131c25b84cd099e046c1f880c90532253c3018061052e07fc83a92bf02de05141a1903718ca2a3c83680cf21362bba0b7c061257e41d40ff894f23ee180c4c5897303720d0c83680cf03ca2d4411c8db4828b06e44c58bd482370f2408d860b028a05bc06491de82df0a345e48241053205bc14b806120ea4afc0f290f282df0a640308241131625cc8a181b906860a5c83a92bf03ca275c40b87f711d648246e386a518ad05168f084fb23be173208dd0f712c2061206fc01501be046c7b28ae301f6014c246840b227a10a4917909d07223d747628a0d059a24a41a1829b239a1834502883b019e4ec43dd899b1bf103ee48b93a30875037e08d8485091a122c029801502de102c2668145107e19c41f882951efe24e40638cd9269e037c4a7891721660d7c59b8e5303c63284252817f1c6238a470d870d0bca202a06fc0c5166e394c0f180fb02fa05fc7988f2d01be375a0bece2b1c52062c6d0414580a61214246816f1efe41dc266840b018e046c23c848b002a1d643b084ff02fa4a4449c8145052a4d3c145934d129e1cd44c5835f094905f6242847900a605bc83b876109fe1d643b3848d1efe133408d848b13fa3fb410889170ec21d640638735172d05be08d829f002a20fc3b380c700a605bc9c692f882df014c23c8485002a046c14f9291107e1d9c3ac876102de122c33889cc82df048483b801109fe299a09bd07709fd046e242848b00a6005425a84cb0992167426381370236418c86687750eb220fc9ca845d02de0ba42238ae918be301c8f98c5682df4ab461e8ad9186a2fe48ae81190d36424c47a838b0ce2432c75f411b802a046c89e859d053504de242848d00a60054452899f1f563dfc08dc4c704da1724260409b8eaa152a038c09512d2290202cc6e10741014e08d8137090a014c24690f880a7014c11c8485030604dc01e8015091a026c02c91a9007a122c09b818300e2121410d811b091a007c4d381b5040e026c1e484cd098e014c11c83f124ba45fc00a802b00f210f4694816f118e0b3c127817d170619042e68fb320d22f847678e7b1e1629fc3f2424f81ea195429a421b899a1cf406480f48307014c0a2c48b014104de029848b0142005401e811b0306078492e802700a601c40a3839f035e122c8bf8479098e12dc1e48b2105c60b74170817d0192261434485b108dd014e24580530289026615390a90555014e029917f047d014e10d8137007a046c0c181e1002a014c0be9263096a132c5904053807a046c0c18053043e086c24581e1034606a40639009013201c453184cd1731086e09b803d0236060c0f081af002a22a414a817d871a10f4571413788f2122c01e811b030607840d7917f002a0a6486c925d071a027421e829f099e12dc1e48ccf052e0a640138137047e0b944c286890cb239a4114411b813e123401e855522fe031c06b8071091612dc08d92812616468c4628131052a05f20c0c229065e1b5a0bec91101420b9411f411b82364c9a0b7c01522fe01c43a589c08237028404f409b81aa01cc04d40ff87521e7a06ecc7d08ae31e2038c015090a3e5423c855b00e203747d0923d00f2108c3b0883f071903767ca855b1f9a0054245848d090a11e403880dd01fe45fc01e816f15c243e421e817d0532046a0beca1d04120a7a0b7cf950ab63f3400a848b090a11e403880dd01fe45fc01e818303c210f40b7811b823624120b7d0d9053d04de17582e3047d03767ca855b0bda00f46b9873d1eee149c0c18fcd03c2093a038c01500e2027c921929102f901c69218f950ac211e4242803d02de00f407f8f950aee11e4242848d091645fc00a8137030236fc0c08e5f030215540188ee91de23bb47718e9b1efa3b6c1d980dd0cba165c038821b13f104de8bf8015023503fe7ca855b08f217b4242848b22fe005407f81d903c204dc1bc83af1be60e1a1d7cf950ab6005403c8423215a2b6a1c3c4fd03023bba1bccd731f163f3404f844302fb433414f413781fe07847ca855b08f217b4242848b002a05f409b8d731eee149c7e6824f88860a7a0bec5ed22fe00546f941378bda370c2f6847901fe3bac2f6848b1dee121424690f906863e542ad84790bda021c7318eef05823afc1cf814723c6454c7e68b731dce137c6248adf17fa1c2c09b906c81ff17b4246848b007a05f407f818391e2068c50e417d807a05f404f4181986e2ccc2858c3e802b101c245824f091a005401e85ed1f2a156494583af01fd05f606b88c481ff3bdc76782c31cc5)) (q (ReplayFast.packedGroup 6 0x504102839d103e2054276846300ea16e40b18f6f133e1bdc2fb824509560f94114805d24e21c9c4014075818e0a640a082050222076403a80f91a6a04b440190f91216025409487270e3e23ea1b1c0c70532050410281e3230a1aa49298b110aae03e408880752725082e4dd87eb1f1210f43ac87610b4e18d4945921f0a6e1ce41b9820a83cf14fc2df84512019075650293b0838b0e7c0dfce0903aa385a0c3c08d1522181454a4145965a2e3209dc7370d1a40ba026c87110de1f343e9813b038a061a01ac46715e200d457a81bf009a039c577846715e2112c01a8af508ce2bc422180e708ce2ba486080e715de079c12081bf159e08140a280b7224a20643f980d9010e099c55b41e783ce08141b180e715de119c578844b1fda2ba21b1c46715e200d457a844301ce119c66c808701ce06fc2738acf15de00d457a846715e2241c1b18abb08ae28dc1028097012a02dc55b8361224e093456588190a6e227c4b48bf315da47c46bf81af10c10d8e14581e788ce039c86041bf81ce119c14a90c081cf039c22e4145806a11bc57a40e787e200d457a846715e2241c22a8447146e2ba410980b709920a5456780e7001a149425a906315d61d543ac871908820f3c83c81bf23aa05141a1834b20d22b2a0dfc167247a3eb42dc800908fa402454c414595e61a6c1c1846715e200d457a877915da23fc3768abb02da189442e887f0946205c0df814481cf119c5788455146e1324579844715d202dc1f8803515ea41fc1b1881b03ce216c4538aed0a2e418c3ab8759096a11043638aeb079e41e4560869b1286128c17b9370806b119c578803515b2039c22a90cd146d039e01a8ad908ce2bc42288aee806b131c23390c1099a2bcc23c800d15de2adc0738acf08ce2bc4926881f10e60d7c38b903715da141401a84b715d500d637c8ab701ce2b3c2338af108f20034926881b10b6133457984a50d3623cc2d98035081a0f3c24f846309fe3d4c24b44a58cfa2adc2338af101ce2b3c1ac84a50a4e0034838881b114e1a4457988cb098e2f7456c44a58d222bbc2338af108a2039c567867d15e6425457584b715b1039e233829501cd11e625284790df60dc483480910b9d1296252867d0a4e2bbc23384cd15e6241c84a8aeb0d1a1a5466c83db219111e623c84a5852a2b3a241c46719b111e6079852715de3f1440c87f31596119c1a28cd9040a2b2c7f68087156e0a2c55d824304c511c67c3829904fe401a233c29708cd11a626688ca88cf11a45778013053228dc2268ae90c66034c2338acf053228dc57a84cd096e2bcc9548aea88df0d8455b4469898e119e00980c9158a2b6222ec4c715b1110e3028ab6886f3e6440944279fc227aa212c2cd276204e408d4423899a1324209c065053d0fb614f883f1ec90f664ad858d122e009c58b8ae287a33f8c5d5438d8cfa139c9a791bb064d045614c802702290c1e10887ca85f3267422b82f885fb308c182830716110be617c8bb905fa30ba0a2cbbb20de05120eac2b51c0d05263af8d1915f20bc20a1c79d042a1852098c143029207aa040c1771b7200bc706402b93da00ac04087ea80b71fdc406805a81df03bc14c809f034601a46c6851b0ea2193414788cf0a1e45c4501838d094e4d0443140ef919e3f24077840d01de256c30d850f22e233fc50184350866260c07291a9013e068c1e88a4106e613649f940ef8be618642b0861b0e461cac4ad8d7b0a1e45c467f918514060f6489e83ed086e104c0ec81d109fe03bc2a5813106e619cc14d806303aa4aea098c4a9013e4c2c0638be90261104e67f84370e56233c2879171230a280c03c8a41013e035c429849687db286c41f8373013d0f6667f8d71251610cc52089832616230a0f8c77903e1020604081ea87af0fac26183ee879b09b42e48c5d08922a421e5cf6521ee24fa1e4c403006616046b187e88777114c228886917150ece470810e875f19f405043a19ad6415a1c6cfb10edd0e2e72a8eb305663a921c3cecd070325ec779416b82d63e6a0c5c5a303150de68e4924484371f7c3fe8270803b0de400e902903a61e4401385dd0b9603d410d85ef243d086e3f585f30b3500763c880270436007400b8470803b16140138a28801f003c00e801b261627ea197c295065d0de68008ae2865f08e42c98ae28633031c01387db08bd0ba65438a43150229ac54286850e3502f601080bd05590b868d8829e84bf119c206424f84020edc595421b8e521c8429e85850632183c325930684231ccc3968b2683c7031c56c4193898e0c9a0c5c409251506160c9819f03d500e601c927883070d0c0db81b500761dcc03b925717c105f69568ad9187630f45fc8c3515fe046434d8785103619f442d933b092d05be2b1855b063105163c1877d195504864b88bf88237097c73140df884a35bc27a8701117d03262458479090a037c14c803500ca0a7c25a84cb0992167486c90a70f32073c08d80c9015304846198ad9001a30dc5fc8a7b186a30fc05483ba82430df4224915e8237378c27f80110ec204841e6858d0cb1019606f848508f2005487b86330882076c0328f8b09fe1d5400983811f31019600a80df0c66110487b80351842158c2ad85fb00ca183c18c4065891600d406f801521ee18cc2208c21090a014c0ed848d03a606cca0a8a770bf6) (q (ReplayFast.packedGroup 6 0x27a48fd42e9863a07aa0d0c48701410536265852a81d70534101864d05d203ac87b8493122603bc4ee40eb829a068432682030976238c0758d8c85d3132c14f41a1829a132c10181d903b6059c5888304829b01a432a831f029a1934469414d8c9a0c7c189814d052e0bdc1d0837f0c06031c0d088b70f5627020d0d09906fe031c26581a105d10e8614b909906fe004c00acf3f002a302a0a8cb2506fd007648c809e802f004c00e80170db20e8200bc013175a1cbc00f8016803b123c11e80130bba006c6688d69003a246424384cf013e232c0a843b58b0a4c1c27443ad98ce2a2c22b8c64871b2e9c5d4845714b90ab630986110d42260a0e2c1c51c1506661ef890a816708140ed80b1016649c40d9413783f2405c8db410f989e0c2c02e80d081cf132c07340f78ab615ac2f9916481cb18cc22081d3284a505428b84928147006c087408b9466283c22783f88037022c14c80a301ca10342c581990122185c30d8d7b12b623344d786750c324c1c2b3872512321cbc8d884b119ce12ac09b82ed07de006c98580f70559028e245808b8532186c0cc808b014505460dc815083330284865872f053219d439689090e320a544d786990dba1f2c17b80c70719039611e90cb076a039486587250e3a14f41d68199018e252c3e582991f92007c2c284cd0d1a1cec8d8869911960e321dac3b521960f1c392871d0a7a0eb40cc894b0f9643740489077203e0d1c00f85850d1a1a4466391b1166e3aca1e3d327075b0eb4865408b81ca022a1dad0cb075a123c051c0a31ecd0eb61d6808ba0ee022a1d6c72f01c905f60be800c85fb0a6406392ad05fa1144920439d818e2af21cdc23d263106ee02081ba86fb0e8c14d407580ea135a044c43b0c6a03ec70c840c80eb022403a436380a610321abca7f16ad0d5608486bc862f1ef48ea430588be0a7a15ac029091e0282157cd27064109fe7128f211e360f1c78341bf837e248c15a8958848b0ffc719413b9716295422a8b7280f7007c09d406780f6019a105c1e106a907be0198a3483cf15ec56a41e384ea190a0ebca1909f1073e1b88470839701ec52841b5923209fa0c0c64b055d05c60f786c882db073c0b8416380361a5a0afc19716a9050600f8a2881171cbc04541378ad61aba09ac3930f4504b600f92c8824f072c99340958f560b9c0c04089856a0b0472840759cca3ac415984d680bb14fc0448299012a078c14a9393060a022414c853f0a0a01d4093809500ba2ccc14a939303c61be42a0829918762bfc40f87d510361f3491c80fd03ae49d461a808708da04da06fcb1f1d7d025629f80890532025402e800d0112031c14c845115e2049c03a850501be2f4417f93f701120a64228850500ea049c02e800d01be2f440638af10a821f3442d88a706ae031c14c8af1080a0fec960908f18f612e463340df88a21be414c80df0a7e0a7c05b812d18ce11b43588ccd025e13fc8f084b3208e104c0e7841907ca11cc90f8497007628ea096c0c7053211442578af0824f01740448299024e11449b1412780ba4124599405d81120a6406f853f053e031c03a850502ce2e3c02e883f0ec248f454b8fad08c604d4095874f028211446338bd111b6217c4108127025a31f20a0c53f053e022402e883f0a0a01d40b387611f5a0a6406f874f171e04d4095923d08c62a5c0638bbd186a236c42f8821024e30fc096c39b0129049e29f89f502823f149c940df8a7e4d8202ec53f053e141403a8089016e057c219820502ce002402e841908360a6409384511b9a49c45f5813521a204b483c8a8d076a3eb449987050e9e037c5f88ba904863002093c5050a7e0a7c03a8089016e057c2a089bb024d057e3f5876120f5049e14c8c3b040a059c00483cf053e2e3c20d841908662fac09a9079186a3eb409386e7177a037c847869f173a21740b64135a01244b2044c53f0a0a3d9408a853f053e3d9401380750a82150c282808908a630fc286800d026a10440af8163079e0a5c17b853f17f20e7440d885b211e2ef40da83171cb906d601a86a5062a30f20b1c15f053e009c7b2813502ce18cc22083cb0b8a074c05f92710366058c2ab83ad1cb9058e31985c50026451ca17879b1cb9057e14f80271eca04d40b386330192058c0da896327b6057c20d913d0882074c0f080bf15c206cc092897d0c8a004c077942f0a0506d614f80271eca04d40648633036a11042e281e1017e04944be8d8d0b4a50bc26d41b5804e04d4064815e82c718cc082810d02be4aaa044c0750a7e0c3c7b28027053e141409a80890192009c09a8a7b02be17f4092415fa0f2049209ac1670c6624ec2368a9709fa1d7c3aa841b09e649c41f186fd1a12005447440898a7e0a7c7b28075011229ec31984110026150c2a08a6d05ee0e7440d87cd152a009c2828135006a0df44869081285e0c5407c84051b1a1b3443092e0826b29b418f8135152502261c98088825306dc0da942b286d01d629f807503ce10bc14c897280eb04a414a8129053201d42288c6f0a120034102853f053e02dc282939305161d3c5d4913117e242ec1b88935203904a629f8505025101d629f85410a86141461b8509001a01d4094c1151ec901d661b89bb053e0a6405b81e3040a104c10591d521762f94379815f06c601d404ac295272501d620780c70532) (ReplayFast.packedGroup 6 0xd0426382b713620ae41a0837f069219da15cc37702510ade0158487091201d2156c28d231509ce2d7802b0c9a1954146831084430d241bd8a20843b05f43f541ff9292411205bc29b065e285205ac38b043a394c15b8ea2815f07fc35e80f28127024c5fc80b101264ed46198bf9018e00d40fc8299187641bc40b87f71f8602d45ce80af044a02dc25a8c3509922fe40638035187a1e1433e8420827f132461e40b781262fe405b813f016302c461c413f853216cc063803503f230ec83788170fee03147e1920b276a02945ce810704e609c49c7804904824d149e18b72816f024c5fc80c7006a04fc5de823d271a031c11d88e5255a36d2058c05d206d024e05b8291016e4e3483b809304263f0c90593b501622ecc156857304420ac437191b505b205ba049d38d01260a9e6da84011d69024e14c9393018e00d417f830b223e08ec472809308a22f4205bc2b9054e37a414c8dcd27260a7c05b87eb0c6a169c27780c7006a0a6488f830b1ba50ae615393b51bd20f9c10980c71ba62af483b8b7c854f37a4153821320ee4e3425a8afa855b0a6441c42a7853e02dc3f58299193e1d9c063938d1e7e44b411c80a1067649948b74293a13205945f0429181360282147c95f1d1109b620484bd052509762f488a883ff042407941cb873e03a4908832b033e072c5b882a683ef0d1c2e78be083bb3fe440d88a71289073610890ca82b7031c01a414f91ba3afa0a0c23b11c904b61618dc4823b17fc31b41058c4a271207dc0c10fd503ae17c911881bb097472a40398072395a04dc0dd01361b640ee859f090e0a4482882990f960fb204dc01301ba0f3436c80dd047a0774247858708f6167c2b4816f0aca121c2d0829109e64594857841f03b6074c4fb84ff0136136a06ec4090db2037407584c7052a0bdc06380350b96004c2c38abd165e20fc3b3863504760bba075c4c701ba0a5406e80c7002e004c20486d90b0e19f42d984e701d63044606934f13461b0c41f90c9115a21cc9e48505210e14146068ff30cda29f2075c0dd018e139c00b801308121b642c3867d0b6604d49c1881f18f60c9c4f88c7710e620fc86490430c4214149d590870289037600986d90cfa16cc07d80dd098e446c36188af1042279c9ee8fc5151d037626786d901f60414263801308122b8c89e838d0b0e172c2d98035023a081c571913d071a0e2433e911b0d8622b443988a3194e11ec0138487096e123c1d680eb037a046434d80dd03ee029c0e68153048e06cc37786611f9a4b3443f411d806a0e2433e84c722361b0c456887315c611ec013800d090e28c425b83ad01d6046406e80a70db607340a9815b048e31b2082c4c7047a03ec00b84091d5600340828035091e03f472941059d56004c571834f068642741c8809f03a903ee26384cf006a1b640098309223503ae5458a8f01d61a6c2188daa81d72a54547897303f625b2066ca410b5a1cf2056c7cd10b6229c051c1372102012c3be838327f6456c3c2869b0af6343c2cb867f110a1e9c41888790dd221d43138752805703ec066864d0146255c01586b5090e03245018081015a004c320814f0239028e01580cd01f6032405180eb052e041426d907d1991041606480fb0056033439980a301d608e43268655052e04b2015c0fb00d200ac06680fb0192028c07582390c9a195414b810509b604b61908377167a363a082c0cd01f60a5c86c837e805712e407d80cd0c9a0a6401382ad052e0dfc06480130dba0a3c04089570d6a1904015810519aa047658083d2805703ec06480a301d603343268299004e0ab414b837f21b207fc32a837711021bfc3688d770e0a1b7418a834300260bdc56180f9033e04340158de9023a4542015c31d07d20024015411d823a45341ca881b0f9a462432f40cd828209b407d80c9014603ac14682390c9a195414b801305ee36348ce812d16020ecc190828f07824f546db82b9225200843d580cd1c150ae69ea8e0b05724a0c0dc87ff154214dc282820922a10ae622d90fd019b0ae40668e7a878303ec064801315890ece07d80c900262b1430180fb052e032405180eb02820c541d0cc3f006a2fe480a8c3c84db03ec034826c869b3954170c00d01fa00d2136c26d019203ec14c809f0146004c1f1426d81f60a5c84c417d817e0d34481414180d203ea096c0fb0532009c366911081f709b40be80a302821634013812d07662b8c4ad8d7b274617c407d92fd07520c6c1868aae84db05f40518141025a0f62119c3db0111007600e861a82fb05040968f6481ff1b8407f4141803604b4050858b119a256c33a82e0825b1324096861b0b1a028c0be84cb0472162c0a0417d825a162c050412d825a05f430d878f0e5a418a0bec0a1025b186c29391dd1af6256c0be823d025a028c05c92fd12ea076c99e83e5147e37a45ef412d82fa35ec30d848b025905f630d895b23ba1e3c39987cb1152152c0e989748283050405c92fd079905060a082330b1a17d405c8d7b0a4e224c391878f064248446c7829b209a09e40be877116ea0f04220826c82fb149c05c81411126148c562817c82831e3c29180b9028216342a988f70a4e0e841f2c09f07c73cfc8088e0a81730a5c05c43c7874e085a1d0c3470df642620aec2f702ba2f2c1608e5907ee395a18fc6f70dea26dc56443058f16))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c18380ab0f2a134c5be8d910d96122c03388d51bd2024c5b983431d8902ae129823b1f86013c9da82950726433426380c9015637a41a4834e87274114a0883e11971098e82f825b818e0a6448283a084a713241298295073a096c06480aa84b70a54029800f098e2dea129c25300a60c1c86684c71b6a3afc14c8eb508022412129c23f1f864ed426490cd0532131c0b790cb209a4ec446f425198e60e6a126c47f0a01048e0188c3a821f1aec49140e78fae136a058c115053249ba051c1231bb900c61468031016204cc1f4824d0026028c1f6810f0f1a09ca051c3e90c82028c5b940b181ce0fa403480130b9a09341c98b7b04e61e3461c8c3f07263a6472e91fd152e30da018c03107d20e4c0098641139601a41bf878d13d6263c139403187d200c41ac8250806302c412683e907262dec00980690c823b3412d82631d5e0ad411c8fb31caa088c0188253068b15e47674263853209341f4839316f60d1440c87f304b602c4043824104c50d167fc839503fa2a1212dc0b1010e09341f4839316f60a645298b7f16a61e0c0538a791d66004c0348ecd056a08e472a80311d9e032473d82451d8509461c9806927aa0d1491c40b180d202c476283e90726094412d93d5068b0d140e78b6084b709440ba80b100d219047488ecf0192382c12d8ec284a301a40588ec507d20e4c32092391d223b3c06485e501021dac76140b187d20e4c058923907d60fa41c99239049a2dec75940b18162004c12843eb80263b3432080c9047202047618e331cf5094e5ab87e502664a32058c069049a0fa41c98b7b01622e545b940b182ca004c03485cd067a37641f48393049a02c43cc84cb0412019c5b8832081630fa41c98069039e4f54058425180d20a646b682d504a6094469f86590ac600641f5879907950fb62938c3e821f31540878ae687d30a5c5fc424d8f26004c2648272814730ec00980a30f2609cc26480a387262dec0fc824d1036229c42d87cd10420d844dc89bd187a028c61a84b501610f9e6b6891087cb37fc71681391b490f8e7c38371036a1cf2056c1f9236e206c41080ac87b3026c11f43d380563b343238ece8793133459a43c18516462a1dac363053d0e6e1cd8f2a8693031c14c8a0f138e0d2422393b507f10ece2558b92873703146ed91af1df90e366f4800f23150e2646683b48283003c5b940ab801e02ac2638b7281570a5410980d9014a482c7f68307098e003c063829916f600d461d8bf9173a041c48e88170fee09c412093b0801f0fc41c4814102de154c1c68213052a0a2c055800f271a0ac447340ab818e00d45c68b69073647d45c2400f87120fc40a08299071a084c6b580d507360fcc8b180ab00aa2f34007438d871205041f880c70736136a0a0c4c902820fc41c480d50d4e3d34989823b0fc200341cd916305320ed42e9829507e20a6464f8f6307da4e4c857890b06be4e141bf8c0282830e249c6814087130fc46f48389166a08fa1c5ccaf1e9d0e266e980c7052a232a1bdccc7236109163238244860f0a64183861a869f0a64482861b1d7d0d260638299082e2dea005c0c7001634021a0c0570b5e0f5a197c6b92372246c33082e30ff50c4604b807086030424818411380d200ac00d809f003a044c66e80f485ff1ec44d442fb961e02d217cc30108cd0ae615c825285df0cac3f6832b03610b660348f98858701a4a1742b988d60dea15bc069276109ce0348436846b01a484b42218532009c4c7421b8532009c213420b856a08fa0d3c3c923a1045e334866b0ff60e941bb40f780d2186a072c389043502fe009878d1f3101a63298069022e02a6064840c80d3194c05f84cb022e02fc07280bf01920a5c08b8de901ee0a6404f9011015201a43d68965044230ca034c0bf01920a5c08b8de901ee0a6404f901101521904859806923e2069c5ef8e3680d301a41bf41a7a3e22f7c71e8da321be38d2054c1a7052e0a6426484b500d202a20d3c1170c6629dc87b40f7a0fa02fe14c8027022e0a7c3198441019202fc07b92c7041503de0158124817f0a6414f81170c66110405f802b019244f41e58a7700d2363401380f70d2646746638125046e263497b41958aca08d456b4117822e00ac0a88117005650440944151880e04940a4c2fb2821045e0158117025303240924117825241e425585af25161bac009863300d20a64013802b051a195414b82730ede3ef48c587630aba16342c5875d029205441bf8d19022e1c1a0a8d327029316bc94586330532052427b815121320f8a0a8c10902a24f546e9853115ed054679f92ad1d6504a632a802b080e049414b828d23160adc0948299004e0f742f8858b0ebe01a48ce8633005605449938e8d09123eec91a84c7131504a614c802707ba0adc2f8858b005618cc3af8407024a0a348c5829700d246746bb819508be074c0f081291a320dda094cb27025106563198069233a0adc3af8d770532009c1ee85f10b1600ac204875d080e04941468297034e10d47b393271d1a3da45e688bd09ee06547dd8209246a232c4b98db5019e382215bc02b080e0494146918b0c663ef414b8069233a08a417382b70b160ae422f81db0682492474642b980d200ac0d38f66856f00ac2038125051a462c319822905ce3ef414b8069233a0f7414c80270c3a17cc22f81db03a6) (ReplayFast.packedGroup 6 0x2c5724167801623f20adc00b22850186005806082af002c5714155801e12020a9c00b20e905060078cee827b003c7d44101801e040209ac00b0935041e005925c8207002c84540f180160eda06fc00b0ed1036600591a881af002c9f940d5801628f2063c00b24e50316007852e8167003c08140ab8016446a050c00b0dbd027e007896a813b003c4b4409780160272049c00b013d0246005829a811f002c10b4071801e15d2036c00b14b901ae0058a6080cf002c529406380162a0202bc00b154d013e0058a74809b002c544404b80162a3a023c00b1525010e0058a8a804f002c525402580162922011c00b1521007e0058a6c8037002c52a401780162a52007c0270017002c263800e80170a5400f800b002e006c15a800f096e0bdc011805718ca302406880a10522141478183df0e81008e00784cd018e00d40058023181a31dc1d787848047003c06384e7099a00d400582f70046304405082910cfa3c0c1e780468047031c00780350232007c005801700360ad426682f705320e0c09a80d1102e1414671874102a6059c3d78199032601ac09b842d18b9007e00d800f01aa12dc26680c7006a002c1cf801f004a268c4f089db00d627c200fc01700160ad404b80c700e245bc031401b802e081489680d91172006c059400f801e002c0648b6c802f008c14c801f18ea056c078800b014219f417b8017009a0a5463b8c0d27061e142db8c65009e003a00bc15b0016028400b801f018e0a6449c8295269e0ad402583211086010a025c0170016028415a828b01aa035c14c801f052a4d3c49c815b010e0bdc18a8327228a03f402190c306fe0dd45b7832f02a64fd2011c0c7006a008c033806d052a013c604804b0046002c050806d001a013c03382f725b231a43488c6a80db007c00582f705320a5402e813c80cf012c14a800d009a12bc608404d80161b74050404b801a07ec0058017010e0bdc02593c901fa0132027c00b052202841ed8f028097008c00580a10cfa0a4417b805d0a1a142478183dd07b60f3c0238c6b18c6276c34a868d0aea10648d840478f0232da011c00b0522005c00f83b5079e031c14c8cd9053e028433e82f70dba12dc1938781196e015a00bc00b0522002c01580170046121c006848f003e0bdc14c829521460dfc50490992771008e83b800b0056031c050829105160a5411c8023008e012c8158347064200546c7800f1e06013c5698ec4809f002c14c83d31715012e02380c7003e0a54559800b0142008c33e8239051641dc9c682f705320d0c1f3832105ea1a643b38719269e46fc193404780161a44050401fa19a0a54263837f003e003c022d0990029003e14c800f1875007e148800a8037068400540178142002a007c00f00160bdc063801b0f0e005c00f8647006a132448e8c3d1036229c25a93fb1869007e007801b099230f4063803503f2002c17b8b7306c2028433e86bf0e8e46fa00bc017187d006e14a8bf8802f4334007cc3900160a5417b805d22a1002e00b84cd001e0a54005804f00360a5400580c7099a2af200dc0c70532055200bc017052a0e740054017802e003e00582950036013c00780c7053216a49c9400f8846003a00dc04f05f9005e14a800b018e11a2005c0c9052a002c00d8017009601140e680c7237a03bc1d880748017005c022804b0122007c9938f670076072400591568037011c759804b00360a6403680470096006c301804f053230ec03385b31f924a445fd889d0516041a033c04b009e011407792910769005e02580171ba6305c11f828b0125011e0258343003e011c047823f0516019c049c093018a3ad46da8ebd258a3ada049c58b0036504451685af0cde0dea033c04b008e073400d8eb51d823aec91882a30e2220ac43380672471023e14c801b009e30ec0e68603018e16cc00b85851f924d24145871917f6111408393ba808f006c14c806c808b012c00d8299008a011c036c3891ba5011e1a19077003648e49ea8205042206da022c04b0036013c15383b91d66012c0488db51d6a031c0278ab3018a346c7048e8f00da0dfc664872f1d763b044aa817f02f2160c8278fe7008a011c468404b82820a6406f808f01aa08fc7fe8dd3182e03140498db51d6a413c0258eb707820c4400680c7018a02ac7f3409382ae035406b828b1ba63abc78f893522d2024c091415781aa035c145804f06863abc49a9169053e024e145823f2606265c965408f8282374c1458295009e0a640628ffd010208fc112815727622e5475a8db51d7a26cc1a19245209e024c4178827000e011498187c10f4e023c32391c5181e31d45d4859505a5023e0638035052a4e340628e31011e03f40ba837f2422394c5a682f082af050414c80df81be2e2a0a0c23b013629cc1288eb51b6a225473c40ab81fa46f4729406782ea017428a405785321efa027c2530516013c03381410156055c01e840701aa015c1099411145a342c3b6843e8283094c033805709a612fc08f40ab84a608ec027821305160e3406a80672316015c14a821f098e504408f8a2d16f6342c5f58935025e298c3ec830702823abc782832d0a3205ca033c4c704a608ec027828b00ce014c1c6406780ce1f2c264829504b5019e129823b09920a54109828b090a10341c68262809f094c11d8fc3009e41dc9da82950426)) (q (ReplayFast.packedGroup 6 0x1a403b80f5019203dc02080830ebe1d5c6bd895b00ca021405b80a5081a0b141ed82e700ea03e40b98347099e44fc01a40a580d20732042c23f045a3392041c06900562f4c4d7898301e9010603b818100d24e8c3b389af1af600ac2f780f7028203d411f89e524d60c3c17e896f11660e8c13e8083068601cc4ad840d260608cc21c8aa3010a4234020803501f207340558347038a0c248aa8172810701a40158eab010501ce07b80690056024c75580730302020e17e823e80e701dc07b8093010608ec03985f301de3f34290811280e701dc03480f70056024c7558091010609ec35b823b003a014c0b38d7b06c63e241eb807301e9020e07b80690056024c7558091047e3f2407d815680ef01a40c94065801a2e340468046803b01a400e403781923b0a010d00502d5003e267800e802301a432082cd12520d5c147400f802600440648021001e030c24380c7264d0046064802100d2480431989eb001e23240088487018600dc4658377024e0ada01bc8cb17290046010850500d218cc32c8775240250944f588c90c8212dc273803515ee0042010c069051a480400788c90c66008401b840d079e0f6c03b821d006a35b403280690c8210941668a69125208e40f7828e80ef01a44649425004200dc20683db001e3ff4146920109ce18cc32c87750b9a37644f584290c820fc403b87eb20f6076c0e981e115c2060c02c930305e20a747f484970cfa232c729803500223ad48298827108e11640f48bbb103620141634077804201a401b88c9081a0f6c1468d6d0c660f3c00792010cb227ac03b805902be049498182e50d11019617c806480ef01a42e6864120d201dc06e89911f6600d45f081391d9a3abc0f78239044501de17c8ab700cb2e145b48137171900de00784071f4a014c4814021819218cc03489eb284a0084900808f0b9a003c0b1840d0126262c02090ef083610640e4813d086a0312010cdbf00d2232431989eb284a480401a84e70cb21dd400786411cbe04e406484b700230fc40088c7713c630344ef8c65015a31e2008c0d10a8a3044604882310e1003e03488c9046a1e6c03b88cb00220294007878d0c820fc4009848f091201943eb90991c4a3c8478d856f1d9a00dc2af4011814a01dc00782350f361e643aa8069119218cc0ba80b30022008405d817f08be0f6c8e180831196123c24680e703ee09fa059c63302c60812052c63302c650ac102810280ef032411a878d02160424319816300ee366c0524077821201dc0a640a5846a1e643c6879b001e0424319816308520034052909900d219041f88e3b1e7a3d1c01b92f117c502964cc80778166106c18c400f802601a41468077001e08d43cd878d0eaa1d5c3198163091e12342c893030dca4c2424480bb083a117c038847d062e345203bc2350f361e34086837e801f08d43cd8069119218cc0b1807706421e343cd837f033e06b415a83770c660814007821d01062dbc3444077846a1e6c3c683be804b07f401240399baa00e202cc02d0472024c01581af00b2002c1cf80d70a4e055a02cc05d005a0c9c11c823d02ce0e7c04981af00b21b741bb9051096e11ec8a9836311fe0fba02cc05d098e00b402c805301260ad40d7849700ba12dc015823d0b2200b419380d902ce065c1b1910911b211d40ab83dd048d01ce520863b17220fba02ec02d032600b4193805d01820a6a02ec02d0126068c0d7854b0eb2014c66d84cb0a4e08f406c839f056a0d0c04382f714820944120805d143637a461d890504a6099c3fa881d23fe2fe202ec02b25160c7419c82dd19aa241455c402d847a059c04981af034600ac853802d0f2650bc1398f990c620f5c1b1402d80ba00b41cf8d2880bb00b404981af0346429c058823d073e0d0c01582f700620a7c319942b06922a741c58b6b00ba31e46068bcf18ee1c340ee402d847a01dc0398349005a2b14018402d847a00ac0b3828d00ee0c1c7cc877500e60d247fe823903c203640bc802d085202941cf8093035e068c8538313059e173405886410686021c1f8836302be0f6c0c680e70cfa04bc73e8e891d0a3a041e28259105104be17b812f1606012a097c4e71aa207ec0f490830fca4e0c2704077873e02c41bb8313005608f42e68093035e068c853828d14822dbc097924900ee0cbc1a480e68017002c1f141e5801634aa0bec00b03c9003e007817c843b003c10e434f8016257205bc00b016d038e00580e28693002c51540eb801603aa028c00b00a10d1e00583ac803b002c00e432d80160f1a18fc00f063d022e005808a8653002c1be43278016235a0ddc00f037504ee005813a862b002c1e541878016061a127c00b049d048600581208623002c5114183801e060a181c00b06050c3e005832883bf002c0ef41c1801e0702183c00b244106d600581b485fb002c5d242d380164a82153c00b07310a8e005838e8537002c1e642998016498a014c00b00510a560058a5a848f003c123429180162852145c00b13a50a06005895284c7003c842422f801608ba12dc00b0fa1094e00588ec84a3002c232421f80164bf20afc00b02bd085e00585468427002c1874205801e49c20fdc00b12e507e60078ea0839b002c84e41c9801e284a0d0c00b050106660058a5e81eb002c07a419380163d920bfc00f255505e600789ec82e7) (q (ReplayFast.packedGroup 6 0x47a000c2970001000e0d0887d05523532000c013002202a4000801b00210006000802d0012003c02f4001801201340008003047200441f8801700d219041a28321059e00c2016c009009a0004001823900220c84167802d07e2005c0348641068a00c63f28e7a80030044266800080330d0c190909905262f841648209067a444c5b840018022000406487d68003004c0008011068602fc14680c3091e426416486610d7206e2007c04d0026000490a82390022003c1f8801700d20c84167801901923ff4018894e80bf00240098239009a00440078001016e0c842e18d8f025603243eb81c3081901362678010800703240014019898e0042001c011098e000a004c4cd0021000e00180691b85000e6dc801100261034007828d002e000c1698009048a05246d7400982ee375409a820a800701a40098ffd0022003c1f88001051a005c3208db10bca00640048db71e26038c18886090ed60d2c447800302d1006604082cd10f500261bf840d07e2065c0d481a30072002406f8a271722291a008c0130c82048c0648ac48003004c000878d01a603ec139400180261e3416c804d099a0fc400980d30c6218843c682d9016e11ac034828d002e190402f813309aa056c0a980610f0604540088241209a4cb442a80ef003201fc012933709221cdc53f834305de2eec40b87f704de09c41128599014e04a400081310fdd00460588017002601a4762873112461aec9d8823909123d74008405f822a0fc400980d30162005c034805f01e603bc16a8ec527621cc411c832114fe0b3c018405f80be00341af801e80bf004c069807b00be004c06986210f1a0b640588069051a04a4112806d098e232c0ad8df102a501b606a93b119a648440ff405f80d2005c3988a7f07e2004c06980b104720c8416780312422364c669403180d21904018403d94fe4ec449182cd141a1aec4604031851e1f94166401b801e054200bc0170026006c0188167001e01a44a7826d06c500c6009803100360164034805f007a041c7858ef280bf004c76a801b00d2004c7fe8031056a016401c8017051a0a5c1f88ef31d9a190478586b90bc2007c1e283611079006e00b801b001e0136263894e8037004c70980130062028c11c8017001e182c00d817507e237047728e8700de0124067802f0f6d006e009804d0036017c0678dc080bf004c709404d80260a5c0068171003e00c405b8069051a005c00782f712520e1c1c082411ada0ae41ca881f102e1f543fb804d011a369c72280cb00be2d643cc80f10ca2188400c8271174610ac1368e4280bf11346aa8c5920e61414068405d818a426200bc017052e004c00f800d00ba0d6c14f86331d9a034c1bf405d802e003414b801f03e6024c14680310c82048c17b801300d2039c02e835f12520e5412088170fee132c01a804d011a017c6d3404d80da4824026405d8026039c320811d0245005e146829700621904091801300ba048400f8035002e4364034829f00fa18cc4948d6d0439005e0588059056a3b3487c8ae116ca14dc104807d06c2370402f8016824300c402e80350a0a0a5c320812305ee004c6e0805f0a4a0a52051c01300d224a2018c01300620fc4051811d01ce079208ed2ef0035028e01883f10252032400980a301ce50446f440a3852e00c41f881290192004c034829f0c66374c6f482c301a60ab408e80350146024c1bf8386823b007c099830b2482114c023407d87762e22018c031001e04a4064801300d210349658297174209b41a084c502fa3af2028c07d00a1007e08e81210026039c603801f0892131c5fc41218242131c08ecc0d003e047400f8c0d08a62fe208eccf5001e0662038c63d018208b45d58f89106a035c08e80710baa0992038c071054a07e2062c4cd0d2203140158737026e064c06286910056480a062c6910f160c1418f80c50e7104de0e080d2825f0a041a74127821214e2061c485018504961858136819b02cc066411380563b1203dc06900f5042e05981aa820702cc2e740fb80d2088207ac069262903c60348658801702cc00540ef80d2073a073c069284903160158210817f01a42e640b780d23762059c527008102b658d8074814b0e14168405b86a6016a044cdb31b69017602e84cb00820a5c044829f017e1904009812303ca06bc0cd84cb008204243ad80c908ee0cec90a81ba8113051c04484cb053e017414b86410b5a03040298303158a048a044c10925063074265829f00ba02242ad8bda811304249418c1d09960a7c02e8bdb02124a0c265829f0082158c2b5845f206a3b140f2405d8026132c02e80410435017614b805d06860a4c404405d82120a5c101808906ee059402e81b281133b340448db6811f2dc416d8286811319042028122804b03c41008025049d021624e81de8107052c1d1819f011d01de3c780f680e71dfc324404180d201dc02084091f9202240ab404180e6122c07b80730e5e01a4015804103a640a4140404180ee03dc0398069008219d4041802b081a1fac5d083b280e701dc26680c901ee01dc02080830ebe1d5c034895b005601cc7558091050209945d5825e80e701dc03480c901ee0104041875f0eae256c015823f00e608b412f407381ee01dc03480f5012202140398041010600ac11f8343016e1d7c3ab82c505ce0712042c02b047e) (ReplayFast.packedGroup 6 0xec81483ab0eb21e5c3f58091209a1aec33082bc8007000c1c880c28007000c02080091d89000e004803b0006030c18a873f215610f421d8e411f8208e411d812d01761d9c041840d007e1b92001c2750722355c0b6807b025a02ac1d280030ec9014629589aa803b00ec098824d0612262c2958eba801300ec03e808b00520024083839f003a036404980c724323aac0288ebb029e11ec7d080af014607ec22b807e801301ec13d808b00a601f404d803b012629040048b9121e10026004873f0229022e11c808b022e024a045c05300fa026c01d807b01de007404580930202132c7c490f1053d02567d9899108063c2c951408b80f609d401d8eaf1f66022c7c48483027200a406e408b80f609d4757807d013603ec029803b1f12022c25f90f1022901f611c807d00524c9a03ec23b047200ec03e807b023e03c41188275012a06a40d78a4100ea03b40a4875500a6054403a86010b2219e204ac07d012a025e071837e812b014c11d807d00f600ec7c480e680fb08e404a4079899e00d2028c2f7028d00ee03e848f00760144049823902a226cc21280350186135408a403b80fa05444d980510126054c01d8079051208b41bf80e30d2203aa03cc9b300a2024c0a8807d0076054c2148079141a16bc11c812d091e020e0a88425116a00d203cc09b02a232d416689290b2e473441d88310f7622144cd811b092a3ff404085bd06121992028c23900fa014408f85f704fa03547b7809b1e06034c0a180b31149014611c807d0136025c03c80f104f601444548f0301a501e604b803b047201f44d980e900f20364520808301f602fc3af87550e3e299c3828376817f026c09780bf0e4e11ec09b821909960c7422040bf8cd608a4365890e810700ec0748a4102ce0a241d280830ebe0bac6a6408380760e9403c80971432299c7e784dd085200ec03e80d9020e48640d4823902a2053c75582890346014c0b38175013619f4041814720a204c46da8eb51d763af445a82370806491401a8f9f016e209441584c71062219c05f91cd0a2632dc302803081d3025c11c807d02a226cc1aa8035091e109204bc48700f900ee11c807d02a226cc7d98ec51d5e01e404b80930076037409c8035090e0c02041c6dd0d22026c0a880d90126014c01481072432051c0a78db51d6a3af4201813c80fb08e403e8079012e00ec99380e901f6020a074c07d012b0484049408380f2025c01d80d9018e01640a5407d9366054403e82cd0476054c17b807b12a203ec077811f124624a40ad8ec5037e03a499f815f012a283404188bd1579020e3ca84d101060ba204acec506a2126409388bd06fe1e2c55e407d82a226cc11d892902b6054c17b89231d8a0e9414482cd037e03a404a81950bee01f406a8429141a47347c081e682bf054c17b8ec5012a06fa0adc1511366248c0abc11b0582054e11c93b082a301040a6c0e301ed052e03a82ab10c22ab20a4c09500e9051e0908117035e081c0148107028e0a2c90c4147822e06bc4548029022e04840a381c7029e034c75584cf006a0c240984147899213340694121822e06bc0298029020e4a4c03a406b9782115c0354051886a014208bc2070052041c99382fb090e42e2033c0b717022de4033812303e22c4a083c10706da024a083c09302ca041c186828907521b5406c87ab262215c2083c09302ca25343aa833f020e06f42439326820f00ec083405f88ae017a085c39f1f6501f613e807c82070da41b38b1281c7149c006905f03da083c10a8035003e132426384b51196040c40d80e3006230d422a8042820746dc78a804c81c704643e680fd2311033676f8ed30786383a060d0d51dad02ce80080af818e22a2038c07106e6040c038848701660dcc85b84e513ea1e4410389ff03ae06da038c09f00e2149c061409f9fee002c80d407181c601c42948527016602bc9d880d680e301c42ea809f036a03347c3871f2036038c060409f80a602cc2c8407180f618f409083dd013e03342048070819b01ec31e812107ba18b434881b51f0e406c07183d101821c9c08b8aae818306d424780b480e301ec06080cd03a218f409083dd013e042c0a3808f00e1051e0e881d9018218f45ad888704ca42ea085c10b028e031c4e04147821602cc39e805900e9051603d913d098e030a0a0cefd1e560a14797413d899a02da094c129001904ee95a9186820b188c08240859b82191c6e1400180020212097c001025d01c60008070826f000486b40eb800203aa07fc00101fd04d60008346826300040a2408b8002022a096c001065104ae000813a825300040c341218002286a08fc00105f9047600082a6822b000414d40fb80020a62079c001052103c6000828081df000411740e78002096a071c001043d037e0008d6a81af00040e640d5800232ca069c00103250346000877a819700047ba40c38002055a05fc001194d02de00089008163000406b40ab80020a0a054c0011ec5028e0008fee81230004055407f8002403203ec0010c7d01ee000809080df000464b40578002015a027c001009d008e000802280db00045fb406980022eba030c0011949017e0008b4e80bb00045d4404d800231ea018c00118cd00b60008bf08037082487a401786ca259a009c34300b9004616f89b4801f04b46d440098126059c02c8a41095a)))) (q (q (ReplayFast.packedGroup 6 0x260148057051201a4053808d099a01841b58151001201b40838e3f073e38c418480788053012c014860506d6054400183f1011a09a43f988970076020c2d9840900e63a240828ede807705441cf8ece8053133463b40118512004401481511d8a081c028899480530db401483a5040e06c41cf800305120f6403a825d1a7e030a014c289004a0db41cf83a506860044103815100060754147803b12460474160842902362be487e9229059e157401483f1045608fc2048a0c8053000c01e86b5197608fa012c2890136000c07940118512009406c810722d200a4029801102a2000c1cf831b047a0c34085804d1322088c04c8b3b1ffa46bc59889d1098e115c369402580060f640904011802201ec05c8eaa8023002c0388f890021008600193e8800f001c03d80790015001e01080c9010e0204012803f02a2001c6e08db91b86000c1228dae800f021c03d800b0102009401f83f104d6000c0038ed524aa39f2003c07b04d6002c1f880870102009401f81511ffa000c44d854d209e209c003884717ea3a2403d800b07e2000c74386470abe118496c804e807f01ec00583f104d60544001823d0812102c04d8db51d6a29cc0a0939b2689009603d800b00060bdc11f85dd003e0c2c0324021811a003200cc6472531004607180c280170064008800b00b2020c008c01900a600a404d803d0d6a05bc06f8289047a004403a9327251201542fc80a901c60dfc1048bb302ba49ea00cc151003208f404d80252762248c0108040804b006404d803d0d6a05bc06f823d002209dc012805500ea02242468401007d015613c8003065602f412b402582a22e547468f67264e0c2419a88bd00690086008848d00fd006600c8011080a004400c83ff019236e200cc0c900320042005c011158a002c0a880531d8900665388ed480230a2408a800323b23e2489e8bf9007a1ad45bd8151002216cc04d823d031600641a1932700aa2e5200cc03d02461dfc00183970042206c05b88a701c6027c70280250d320bcc00c4011802214fc06940218efe0e5c40d88a725ea381200cc12314ca01aa008c289001609e413b8003010600440718377242a0dfc19982490662082444381eb05c6098c292810d00b206ca008c289007a2ffc03181fd002202dc3458c3e802300f435a828916f6048c3bf834317fe0e5c40b880d0482006426d8011055e121419591eb004217aa00cc34300ee0c4c1b8809f25662f045f390ff188d004613c8277007a1ad4001832109b61ac402d8b5f055e1fec19689bf1005002e06984cb05120544005838712f2020c06980e304d605440088be1068a019c8e887e9105a05ec01b4011807a1ad419082cf01c609e413b800304960064008808f05ea07649b98e950115006601e86b506420b3c071875f0032022e0338379006d019e0018e7a8017020c17b803d0d6a0ad402982890116092c049800b01c6019c34c875f05be0cf400c89c1166205946db8e550cfa0a8c76191bb080630b2033c27701060a2404580930016038c02982b5010e09e401e86b50006004404789c11a2e0bd433e848720a20764945801b067a37a474a82a300ce1b9c0918c3f0e2a063a008c0e303a215242e18fbb0021002e13c8277007a1ad400184db055e2d7c3588337065a08a40d2800b01fd024e144808322ce00f2045c289000602c408a403f9d4e3ad201ec03d007d020e001823e80ab09dc02a80a080ff0544473407780f609dc660875a80ab067444480550a59016e03d81cb055d0146244851c809b0a241cf83a7009a01444ca811280a305448b48053012901360838946807f013401f8455008d00fe09f80d2807b1324069403b837e4ec2004c24304ce016c3f840038006038c07b803f0cfa08e4004805100fe01d2004c083007e002411d89290cfa08e401d807700f6022c2128f5d13b200f2045c23b047201dc07880fb01de002476281530006038c1bf8127021212fc55e407780ee050c0014077807e00240ab40418582046a01fc00301c603dc0048239008201dc491848f0236054c159803f1c0d01de11c800301c6002413a805100f613243ce8215200208ec1a18d57082a0714913848f0cc222d40a782b1006a04c418484c709164a2c1fa80b680830024020808b00ee0104247800304ea08ec0288083145a022c0718dc51dee02dc77a83fd1dc1022e0a680028107131c001407f800609d40a1807a80ef123c491404180fe010401fc03f00a3000c13a8051200201ea01fc66f0006038c26484b5099600fc2c58d8d00ee03d429a8b5d0d6500fe004803e80ff010400180e3001201fa028c00301c6014203fd32701ee248c028c32b03c64852020c00301c603dc004814f016a000c07184cb006a109413a807b03c60db4094403f884a00d200ec1910069000e0208003007e01fc13a82391aae05b403d918b03c60db41b7832b00a21d9c8da908d006a138c03a814f07920072028c003007e01fc13a807b03c60cac0ff918b04720dbc1b683a502da355c1a185af001200ec3f58663209a156c33081c5015a022406781550426014203fc03b007e030c11c80030b5e00247c4812d010601040a9823b12520f240208091091e043a01fc04100123b14061827500f600fc0e98207041a323401a84e300fb0644006403f84ea01ec00480c3008208ec1c38239172a) (ReplayFast.packedGroup 5 0x9ac0a883f100a63ff400e8ecd1b6e3d04780816123a1001e001800100f609ac0a88007003200240298db9004239f200ccffd091615fa004c0070012000403d826b02a200640108db88033001c004800100f609ac1f88407003237047098edd00921bc48094019803204ec6dd4009800639f46d78e871c06101c2bc802f1cfe033c8b54007800a000403d826b000600240038ecd034e39ea003c00902a24e640018001047e01ec13583f1000e0124011827704f20dfc1bb833302ca221c16782272845008e000807b04d600241f88003047e001c0d3815100b224a2003c05902a2000c701828f000e0f0c412880100f609e413b800306ee0ccc90a832302ca09244438e77059e008c72682bb01b63a2c150866708f63a0a011c185021a027200ec00300b208fa004c003047e36bc6e0800902ee0912004c0031b5e0ef415a803904890016000807b04d60544001801d0012014c0118db91b5e37040428004804700740a8800900a6008c76b8023003a054400480531ffa000403d826b004a3bcc17f91d0804b05440018e88804700041ac80ca80433ff476a80c110950026000807b04d60d0c00481510006380c4bc838107e2285c94c88371c290076000801788120512004c343000201ec135815100060fc4043826112f23a240178049019e507c92a87b30f760e0430f882f0816102480980cc8003133c0048011099a008c00b8001091e00740124001802e008c004853f004200440a889c3004e122423e915300020afa012c03506120092013c0170046287a012c05f004d005e0118011002e123c03e8034802f008400484cd004a122423e915301f205444e180d1002200d44c3800d002e4c3a012c023138200842668023096e041c0128335020e0a2401483a9074e0c34586933904aa06242509342805305445ca402582a2044c73a40238042041c1cf802500460cac01481511246046c16093b080530084011832b06de0024083801102a2122423e9153130e282a011c02500420dbc1cf80090022008c244847d22a6261c4d54023804200941cf800906de14fc008810705120f54070898702a23c6409483e5006900862668011096e002401084cf08ae032401a82e1008644fc0234021801214fc0618029006a002401d8021096e017401681f506a6056412180230062029c08c80a50e920392004c4c700120a245d34009896e002401d84cf042e00d401f80a7009500fe1218353007e1d2431280a5023201ba01fc24302b20d4c001827101ca1fe40888bd9101e0c34176829d064900265f7800902a231e456889c28013002401dc01100190026263870901460022014c13300f1)) (q (ReplayFast.packedGroup 4 0x2e004839f003a038c61f800f0996040c1a64009803a004c004801f0016003c00d8487000f001c00a401b81c60054007801b17c1007e00e8013001208e40058525003e3b341a28028803f038c61f853f06ba2a0c00f82b50035002600e800b0992007400481e5004a004c071800f06ee059445280531589009600e800903ca007401280130412038c091832100120bdc03d8ab516ce2dfca0783770f0a24740b28b771036349c402829d00b20b2a009c02d004e00bc0098014805f00b401380c5003a00ba013c01d0012009c00e8025005a08e40228321059e48e47668db7006e0de473d4029806e36dc0198028805f457406480371b6e3ff4019802e804b0074012402f847200a2016c01d0012025c0f240299d9a00dc6db8e7b0b820f12013c0e303c9006600c812a804b132c0054023820e1ab2001c00301a5008607e8309001e394a00fca83222e2ffa007c00f003b000c00cc4c701ad003e0078017801204aa007c14301a5002e0f28009801601ea003ce61080a003a002c0d70007032426680050002000c11e840d079e038c267807b018618b401a801f0122049409a400380020014071807b000608fc204913d018500160008017000201ec135815100060fc400380051c2a3bcc7448dc3005e033c92a4005800e000c000800500f6) (q (ReplayFast.packedGroup 2 0x44010800c8007000c06b4007805608f40034005802e131c0028016800f002c003848b1589001e0058009073e003c003400b803a0024005801301c600440f2401380120c6c00e800900160e7c61f8013002a14940f24015803a0024005839f187e004c011830d05ad002e00e800b01a5004e05b83671d9d) (ReplayFast.packedGroup 0 0x7000a00640008003099600d40028019007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33829 : (runProg 6 (evenMask 217) (s33829,get4 s33829 0) p33829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h68 h82 h84 h86 h88 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z4648,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1831 40),Z5714,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2750,Z6899,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z4864,Z1167,Z1167⟩,⟨(R u106 Z2169 106),Z5824,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u26 Z2969 26),(R (R Z7180 u18 18) u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z486,Z4078,Z486,Z486⟩,⟨Z1401,Z5047,Z1401,Z1401⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7351,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4450,Z690,Z690⟩,⟨Z1553,(R Z5381 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6586,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z5743,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z6960,Z2806,Z2806⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3854,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1261,Z4893,Z1261,Z1261⟩,⟨(R Z2212 u44 44),Z5865,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4128 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u90 90),Z5128,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2384,(R (R Z6190 u18 18) u82 82),Z2384,Z2384⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩,⟨⟨Z710,(R (R Z4517 u38 38) u102 102),Z710,Z710⟩,⟨Z1645,Z5472,Z1645,Z1645⟩,⟨(R u113 Z2622 113),(R Z6719 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3665,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1023,Z4757,Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z5764,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6991,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1304 26),(R (R Z4982 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2275 108),(R Z5955 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3094 u44 44),(R (R Z7237 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),Z4184,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1499,(R (R Z5159 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u40 Z2468 40),(R (R Z6220 u18 18) u82 82),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3233 63),Z7695,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4558,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5613,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2673 u20 20),(R (R (R Z6761 u18 18) u68 68) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3380⟩⟩,⟨⟨⟨Z163,Z3739,Z163,Z163⟩,⟨Z1096,Z4828,Z1096,Z1096⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z5795 u38 38) u102 102),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u49 Z2927 49),(R (R Z7050 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4020,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,Z5017,Z1375,Z1375⟩,⟨Z2301,(R (R Z6034 u18 18) u82 82),Z2301,Z2301⟩,⟨(R u108 Z3116 108),(R (R Z7264 u18 18) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4306 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R Z5353 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2529 113),Z6482,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z4606 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R (R Z5654 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2700,(R Z6835 u68 68),Z2700,Z2700⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4688,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1852 108),(R (R Z5719 u38 38) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2776 u38 38),(R (R Z6905 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z250,Z3795,Z250,Z250⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4868 u38 38) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5833,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2992,(R (R Z7186 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4088 u38 38) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u26 Z1410 26),Z5054,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2352,Z6147,Z2352,Z2352⟩,⟨Z3177,Z7430,Z3177,Z3177⟩⟩,⟨⟨Z694,Z4460,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6619,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4726,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z6973,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z4899,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2219 108),Z5871,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4146,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R (R Z5139 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u106 Z2393 106),(R (R Z6196 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3217,Z7649,Z3217,Z3217⟩⟩,⟨⟨Z714,Z4522,Z714,Z714⟩,⟨(R u88 Z1650 88),(R (R Z5478 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2633 113),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,Z4764,Z1063,Z1063⟩,⟨(R u40 Z2037 40),Z5782,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2881 u24 24),Z7032,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u40 Z357 40),Z3980,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u26 Z1311 26),Z4989,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z5964 u18 18) u68 68) u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3099,(R (R Z7242 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z603,(R Z4264 u86 86),Z603,Z603⟩,⟨Z1503,(R (R Z5163 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u108 Z2499 108),(R (R Z6226 u18 18) u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3238 63),Z7731,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4576,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1752 106),(R (R Z5617 u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2682 84),(R Z6782 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3432⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3749,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4843,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z5805 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z7069,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z5021 u38 38) u102 102),Z1383,Z1383⟩,⟨Z2313,Z6060,Z2313,Z2313⟩,⟨(R u63 Z3125 63),(R (R Z7279 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2533 113),Z6528,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z755 79),(R (R Z4610 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,Z5669,Z1813,Z1813⟩,⟨(R u49 Z2717 49),(R Z6839 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4698,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z5723 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2781,(R (R Z6913 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z270 u38 38),Z3813,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1217 88),(R (R Z4873 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2179 106),Z5853,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3003 106),(R (R Z7191 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,⟨Z1427,(R Z5078 u86 86),Z1427,Z1427⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6172 u18 18) u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3196,Z7441,Z3196,Z3196⟩⟩,⟨⟨Z702,Z4470,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u82 82),Z6672,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z4733,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2003,Z5751,Z2003,Z2003⟩,⟨(R u127 Z2837 127),Z6980,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1289 26),(R (R Z4912 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2235,(R (R Z5886 u18 18) u82 82),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,(R (R Z4156 u38 38) u102 102),Z562,Z562⟩,⟨Z1481,Z5147,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6202 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z7663,Z3222,Z3222⟩⟩,⟨⟨Z718,Z4544,Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R (R (R Z6749 u18 18) u68 68) u82 82),Z2645,Z2645⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z4788 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z2047 40),Z5786,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2896,(R (R Z7040 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u40 Z368 40),Z4004,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1343,Z5004,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6000 u68 68),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7247 u18 18) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z612 u68 68),(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u26 Z1507 26),Z5191,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2514 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z7766,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4588,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R (R Z5622 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u84 Z2686 84),(R Z6818 u68 68),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z4853,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z5809 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2952 113),Z7126,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5026 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2329,Z6072,Z2329,Z2329⟩,⟨(R u63 Z3138 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4368,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z5372 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6555,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z760 15),(R (R Z4614 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R (R Z5677 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2731 113),(R Z6853 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4708,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z6921,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3829,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4880,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z3018,(R (R Z7196 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4116,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1437 84),(R (R Z5093 u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2377,(R (R Z6184 u18 18) u82 82),Z2377,Z2377⟩,⟨Z3201,Z7628,Z3201,Z3201⟩⟩,⟨⟨Z706,Z4506,Z706,Z706⟩,⟨Z1629,(R Z5414 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4745,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2022,(R (R Z5757 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6984,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1295 26),(R Z4948 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5930,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3082,(R (R Z7230 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z579,Z4176,Z579,Z579⟩,⟨Z1494,Z5154,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6211 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,Z7687,Z3226,Z3226⟩⟩,⟨⟨Z722,(R (R Z4553 u38 38) u102 102),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5605,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,(R (R (R Z6754 u18 18) u68 68) u82 82),Z2668,Z2668⟩,Z3357⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3716,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1075,(R Z4795 u86 86),Z1075,Z1075⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z5791 u38 38) u102 102),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R Z2906 u104 104),(R (R Z7044 u18 18) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4012,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1366,(R (R Z5012 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u108 Z2288 108),(R Z6019 u68 68),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3111 108),(R (R Z7256 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4296 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1511 26),(R Z5342 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z7851,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4592 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨(R u84 Z2691 84),(R Z6826 u68 68),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z4858,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5813 u38 38) u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2958 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4060 u86 86),Z459,Z459⟩,⟨(R u26 Z1395 26),Z5033,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2341,(R (R Z6102 u18 18) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z7296,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z680,Z4430,Z680,Z680⟩,⟨(R Z1549 u90 90),(R Z5377 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z764 15),Z4634,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1824 40),(R (R Z5708 u38 38) u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2739 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4676,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1834,Z5715,Z1834,Z1834⟩,⟨Z2753,(R (R Z6901 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z4865,Z1168,Z1168⟩,⟨(R u106 Z2172 106),Z5827,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2976,(R (R Z7182 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u106 Z489 106),Z4080,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1404,Z5051,Z1404,Z1404⟩,⟨Z2347,Z6134,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7397,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4452,Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4718,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),Z5744,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6970,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3858,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,Z4894,Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z5867,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4138,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R (R Z5129 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u106 Z2386 106),(R (R Z6192 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3212,Z7642,Z3212,Z3212⟩⟩,⟨⟨Z711,(R (R Z4518 u38 38) u102 102),Z711,Z711⟩,⟨(R u88 Z1646 88),(R (R Z5473 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2623 113),(R Z6720 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3686,Z88,Z88⟩,⟨Z1025,Z4758,Z1025,Z1025⟩,⟨Z2029,Z5765,Z2029,Z2029⟩,⟨Z2860,Z7006,Z2860,Z2860⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨(R u26 Z1307 26),Z4983,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 Z2276 108),(R Z5960 u68 68),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3095 u44 44),(R (R Z7238 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z594,Z4186,Z594,Z594⟩,⟨Z1500,(R (R Z5160 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u40 Z2469 40),(R (R Z6222 u18 18) u82 82),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3234 63),Z7702,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4560,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),Z5614,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2678,(R (R (R Z6762 u18 18) u68 68) u82 82),Z2678,Z2678⟩,Z3394⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3742,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4829 u38 38) u102 102),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2083,(R (R Z5802 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R (R Z7051 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,Z5018,Z1377,Z1377⟩,⟨Z2302,(R (R Z6035 u18 18) u82 82),Z2302,Z2302⟩,⟨(R u108 Z3117 108),(R (R Z7268 u18 18) u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4308 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6490,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z752 79),(R (R Z4607 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R Z6836 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z4692,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1858 108),(R (R Z5720 u38 38) u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2777 u38 38),(R (R Z6906 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z255,Z3799,Z255,Z255⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4870 u38 38) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5834,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z2994 106),(R (R Z7187 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4092,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1413,Z5055,Z1413,Z1413⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨Z3189,Z7432,Z3189,Z3189⟩⟩,⟨⟨Z695,Z4462,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6628,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),Z4728,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1978 40),Z5748,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2824 63),Z6974,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3862,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),Z4900,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2223 108),Z5872,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4153 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5144,Z1478,Z1478⟩,⟨(R Z2398 u102 102),(R (R Z6198 u18 18) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3218,Z7650,Z3218,Z3218⟩⟩,⟨⟨Z715,Z4524,Z715,Z715⟩,⟨Z1655,(R (R Z5479 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R Z6737 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,Z4766,Z1064,Z1064⟩,⟨(R u40 Z2038 40),Z5783,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2886,Z7033,Z2886,Z2886⟩⟩,⟨⟨(R u40 Z360 40),(R Z3986 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R (R Z4993 u38 38) u102 102),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5990 u68 68),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7244 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4266 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1504,(R (R Z5164 u38 38) u102 102),Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R (R Z6227 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3239 63),Z7732,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4578,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1753 106),(R (R Z5619 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2683 84),(R Z6783 u68 68),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3433⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1129,Z4849,Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R (R Z5806 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),Z7107,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R (R Z5023 u38 38) u102 102),Z1387,Z1387⟩,⟨Z2314,Z6062,Z2314,Z2314⟩,⟨(R u63 Z3126 63),(R (R Z7281 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4334 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z5365 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6535,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z757 79),(R (R Z4611 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6844 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4700,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R (R Z5724 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2790,(R (R Z6914 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),Z3817,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z4874 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2180 106),Z5854,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3005 106),(R (R Z7192 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4110,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z1428 84),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6174 u18 18) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3197,Z7442,Z3197,Z3197⟩⟩,⟨⟨Z703,(R (R Z4478 u38 38) u102 102),Z703,Z703⟩,⟨Z1606,(R Z5404 u86 86),Z1606,Z1606⟩,⟨Z2594,Z6690,Z2594,Z2594⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z951 84),Z4738,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R (R Z5753 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6981,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),Z4917,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,(R (R Z5887 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3068,(R (R Z7227 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z565,Z4170,Z565,Z565⟩,⟨Z1482,(R (R Z5148 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6203 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,Z7682,Z3223,Z3223⟩⟩,⟨⟨Z719,Z4546,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5599 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R (R Z6751 u18 18) u68 68) u82 82),Z2647,Z2647⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z4789 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2048 40),Z5787,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u88 Z2898 88),(R (R Z7041 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z374 u24 24),Z4006,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,Z5008,Z1355,Z1355⟩,⟨(R u108 Z2285 108),(R Z6007 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3108,(R (R Z7248 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z618,(R (R (R Z4279 u38 38) u86 86) u102 102),Z618,Z618⟩,⟨Z1508,(R Z5317 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z7794,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4589 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R (R Z5623 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u84 Z2688 84),(R Z6819 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z4855,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R (R Z5810 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z7168,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R (R Z5027 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2330,Z6080,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7290 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨Z1542,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z761 15),(R (R Z4615 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1819 40),(R (R Z5678 u38 38) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2732 113),(R Z6854 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4710,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,Z5731,Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z6934,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3830,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4881,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2203,Z5861,Z2203,Z2203⟩,⟨(R u63 Z3024 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4118,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1438 84),Z5117,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2378,(R (R Z6185 u18 18) u82 82),Z2378,Z2378⟩,⟨Z3203,Z7633,Z3203,Z3203⟩⟩,⟨⟨Z707,Z4510,Z707,Z707⟩,⟨(R Z1630 u24 24),(R (R Z5455 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6713 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4747,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2024 u104 104),(R (R Z5758 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),Z6988,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),(R (R Z4957 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5931,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3086,(R (R Z7234 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z588 u44 44),Z4178,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,Z5155,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6212 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,Z7688,Z3227,Z3227⟩⟩,⟨⟨Z723,(R (R Z4554 u38 38) u102 102),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5606,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),(R (R (R Z6755 u18 18) u68 68) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3359⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,⟨Z1084,(R Z4798 u86 86),Z1084,Z1084⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z5792 u38 38) u102 102),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2912,(R (R Z7045 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4014 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z5013,Z1369,Z1369⟩,⟨(R u108 Z2293 108),(R Z6023 u68 68),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3112,(R (R Z7261 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),(R Z4298 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2526 113),Z6408,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z748 79),(R (R Z4598 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,Z5648,Z1796,Z1796⟩,⟨(R u84 Z2692 84),(R Z6827 u68 68),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z4859 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5814 u38 38) u102 102),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2961,(R (R Z7177 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,⟨(R u26 Z1397 26),Z5034,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2342,(R (R Z6104 u18 18) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z7332,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z686,Z4432,Z686,Z686⟩,⟨(R Z1550 u86 86),(R Z5378 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2543 49),Z6578,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1825 40),Z5709,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4680,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1837 40),Z5716,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2768,(R (R Z6902 u18 18) u82 82),Z2768,Z2768⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨Z1171,Z4866,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5828,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u26 Z2978 26),(R (R Z7184 u18 18) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u106 Z492 106),Z4084,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u26 Z1406 26),Z5052,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2348,Z6136,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7412,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4456,Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6588,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨(R Z1922 u102 102),Z5745,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6971,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1274,Z4897,Z1274,Z1274⟩,⟨(R u108 Z2217 108),Z5869,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4140,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1468,Z5137,Z1468,Z1468⟩,⟨(R u106 Z2387 106),(R (R Z6194 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3214,Z7643,Z3214,Z3214⟩⟩,⟨⟨Z712,(R (R Z4519 u38 38) u102 102),Z712,Z712⟩,⟨(R u88 Z1647 88),(R (R Z5476 u38 38) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2624 113),(R Z6727 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,(R (R Z4759 u38 38) u102 102),Z1039,Z1039⟩,⟨(R u40 Z2035 40),Z5774,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2865 40),Z7013,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨(R u26 (R Z1309 u18 18) 26),Z4987,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u108 Z2277 108),(R (R (R Z5962 u18 18) u68 68) u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3096 u44 44),(R (R Z7239 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4188,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u26 Z1501 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2477 u44 44),(R (R Z6223 u18 18) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3235 63),Z7727,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4568,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),Z5615,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,(R (R (R Z6763 u18 18) u68 68) u82 82),Z2679,Z2679⟩,Z3397⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3745,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4836,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2096,(R (R Z5803 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u49 Z2930 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5019,Z1381,Z1381⟩,⟨Z2303,(R (R Z6036 u18 18) u82 82),Z2303,Z2303⟩,⟨Z3119,(R (R Z7269 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4310 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1517 26),(R Z5362 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2531 113),Z6500,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z753 79),(R (R Z4608 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R (R Z5663 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6837 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4694,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5721 u38 38) u102 102),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2778 u38 38),(R (R Z6907 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3803,Z261,Z261⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4871 u38 38) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5835,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z2997 106),(R (R Z7189 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4098,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1425 84),(R Z5076 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2364,Z6168,Z2364,Z2364⟩,⟨Z3194,Z7433,Z3194,Z3194⟩⟩,⟨⟨Z696,Z4466,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6662,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R u84 Z948 84),Z4730,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1984 40),Z5749,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2826 63),Z6978,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1286 u90 90),Z4901,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2224 108),Z5878,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4154 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z5145,Z1479,Z1479⟩,⟨Z2401,(R (R Z6199 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3220,Z7656,Z3220,Z3220⟩⟩,⟨⟨Z716,Z4534,Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5480 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6744 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨(R u40 Z2039 40),Z5784,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2889 88),(R (R Z7037 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z364,(R Z3988 u86 86),Z364,Z364⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5002,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5991 u68 68),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3101,(R (R Z7245 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u108 Z607 108),(R Z4268 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u26 Z1505 26),Z5184,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2509 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z7738,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4580,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),(R (R Z5620 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2684,(R Z6790 u68 68),Z2684,Z2684⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R (R Z4850 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u106 Z2110 106),(R (R Z5807 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),Z7114,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5024 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2321,Z6066,Z2321,Z2321⟩,⟨(R u63 Z3127 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1529,(R Z5369 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2535 113),Z6539,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z758,(R (R Z4612 u38 38) u102 102),Z758,Z758⟩,⟨Z1815,(R (R Z5675 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2724,(R Z6845 u68 68),Z2724,Z2724⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4704,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z5728,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z6915 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z275,Z3823,Z275,Z275⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4875 u38 38) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2182 106),Z5855,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3008 106),(R (R Z7193 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z517 15),Z4112,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1429 84),(R Z5084 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6176 u18 18) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3199,Z7450,Z3199,Z3199⟩⟩,⟨⟨Z704,Z4498,Z704,Z704⟩,⟨(R Z1627 u24 24),(R Z5408 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),Z6691,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z4740,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,(R (R Z5755 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6982,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1292 26),(R Z4942 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5915,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3071,(R (R Z7228 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z567,Z4172,Z567,Z567⟩,⟨Z1490,Z5152,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6204 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z7683,Z3224,Z3224⟩⟩,⟨⟨Z720,Z4548,Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5600,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2661,(R (R (R Z6752 u18 18) u68 68) u82 82),Z2661,Z2661⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2049 40),Z5788,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u88 Z2900 88),(R (R Z7042 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4008,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1361,Z5009,Z1361,Z1361⟩,⟨(R u108 Z2286 108),(R Z6008 u68 68),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u108 Z3109 108),(R (R Z7254 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2520 49),Z6264,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),Z7849,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4590 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z5628,Z1786,Z1786⟩,⟨(R u84 Z2689 84),(R Z6820 u68 68),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),Z4856,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R (R Z5811 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5028 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2338,Z6096,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5374 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),Z6559,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3264⟩,⟨⟨(R u15 Z762 15),(R (R Z4616 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R (R Z5679 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R Z6880 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4712,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,Z5738,Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),Z6935,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,Z4889,Z1235,Z1235⟩,⟨Z2204,Z5863,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4120,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1439,(R (R Z5118 u38 38) u102 102),Z1439,Z1439⟩,⟨(R u106 Z2380 106),(R (R Z6186 u18 18) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,Z7639,Z3208,Z3208⟩⟩,⟨⟨Z708,Z4512,Z708,Z708⟩,⟨(R Z1631 u24 24),(R (R Z5464 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R (R (R Z6714 u18 18) u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4749,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2025 u104 104),(R (R Z5759 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6989,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),Z4980,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2273 108),Z5943,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3092 u44 44),(R (R Z7235 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4180,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z5156,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6218 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,Z7693,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4555 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5608 u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2671 u20 20),(R (R (R Z6756 u18 18) u68 68) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3372⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨Z1085,(R (R Z4804 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z5793 u38 38) u102 102),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u49 Z2920 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4016 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z5015,Z1370,Z1370⟩,⟨Z2295,(R Z6024 u68 68),Z2295,Z2295⟩,⟨(R u108 Z3113 108),(R (R Z7262 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4300 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u26 Z1513 26),(R Z5350 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2527 113),Z6458,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z749 79),(R (R Z4600 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,Z5650,Z1797,Z1797⟩,⟨(R u84 Z2693 84),(R Z6829 u68 68),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z4860,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2965,(R (R Z7178 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z471 26),Z4072,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),Z5035,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z7341,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,(R (R Z4434 u38 38) u102 102),Z688,Z688⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5379 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6579,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z766 15),Z4638,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z6890,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4684,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z1846 108),(R (R Z5717 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2774 u38 38),(R (R Z6904 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨Z1181,Z4867,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5832,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2986 u42 42),(R (R Z7185 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z496,(R (R Z4086 u38 38) u102 102),Z496,Z496⟩,⟨(R u26 Z1407 26),Z5053,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2351,Z6140,Z2351,Z2351⟩,⟨Z3175,Z7423,Z3175,Z3175⟩⟩,⟨⟨Z693,Z4458,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6608,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z4722,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5746,Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6972,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z4898,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2218 108),Z5870,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4142,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5138,Z1470,Z1470⟩,⟨Z2390,(R (R Z6195 u18 18) u82 82),Z2390,Z2390⟩,⟨Z3216,Z7648,Z3216,Z3216⟩⟩,⟨⟨Z713,(R (R Z4520 u38 38) u102 102),Z713,Z713⟩,⟨(R u88 Z1649 88),(R (R Z5477 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),(R Z6728 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1048,Z4763,Z1048,Z1048⟩,⟨(R u40 Z2036 40),Z5779,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2871 40),Z7031,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z354,Z3978,Z354,Z354⟩,⟨(R u26 (R Z1310 u18 18) 26),Z4988,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z5963 u18 18) u68 68) u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3097 u44 44),(R (R Z7240 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4262 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1502,(R (R Z5162 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u108 Z2493 108),(R (R Z6224 u18 18) u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3237 63),Z7728,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4574,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5616,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u84 Z2680 84),(R Z6768 u68 68),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3420⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3746,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1100 u24 24),(R (R Z4840 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5804 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),Z7057,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z5020,Z1382,Z1382⟩,⟨Z2304,Z6052,Z2304,Z2304⟩,⟨Z3124,(R (R Z7270 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4312 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1518 26),(R Z5363 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2532 113),Z6504,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z754 79),(R (R Z4609 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,Z5668,Z1812,Z1812⟩,⟨(R u49 Z2712 49),(R Z6838 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z4696,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R (R Z5722 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2779 u38 38),(R (R Z6908 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1216 88),(R (R Z4872 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5837,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3002,(R (R Z7190 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z506 u90 90),Z4100,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1426,(R Z5077 u86 86),Z1426,Z1426⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6170 u18 18) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3195,Z7434,Z3195,Z3195⟩⟩,⟨⟨Z697,Z4468,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6663,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z949 84),Z4732,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1989,Z5750,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6979,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z4910,Z1287,Z1287⟩,⟨(R u108 Z2225 108),Z5883,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3062 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4155 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,Z5146,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6200 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,Z7658,Z3221,Z3221⟩⟩,⟨⟨Z717,Z4538,Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5503,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z6748 u18 18) u68 68) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,(R Z4787 u86 86),Z1069,Z1069⟩,⟨(R u40 Z2040 40),Z5785,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2892 88),(R (R Z7038 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u40 Z366 40),Z4000,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1341,(R (R Z5003 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5992 u68 68),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7246 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4270 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1506 26),Z5190,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2510 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),Z7763,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4582,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5621 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2685,(R Z6791 u68 68),Z2685,Z2685⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z4851,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5808 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),Z7115,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5025 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2326,Z6071,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R (R Z7288 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4360,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,(R Z5371 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2536 113),Z6547,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z759 15),(R (R Z4613 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R (R Z5676 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6846 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z810,Z4706,Z810,Z810⟩,⟨(R Z1896 u38 38),Z5729,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u86 86),(R (R Z6916 u18 18) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z284,Z3827,Z284,Z284⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4879,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2187 106),Z5857,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3013 u90 90),(R (R Z7194 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4114,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R Z5087 u86 86),Z1430,Z1430⟩,⟨(R u106 Z2375 106),(R (R Z6182 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3200,Z7567,Z3200,Z3200⟩⟩,⟨⟨Z705,Z4502,Z705,Z705⟩,⟨(R Z1628 u24 24),(R Z5413 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6700,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z4742 u38 38) u102 102),Z969,Z969⟩,⟨Z2019,(R (R Z5756 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6983,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1294 26),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5922,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3073,(R (R Z7229 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z576,Z4174,Z576,Z576⟩,⟨Z1491,Z5153,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6210 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,Z7684,Z3225,Z3225⟩⟩,⟨⟨Z721,Z4550,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5604,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R (R (R Z6753 u18 18) u68 68) u82 82),Z2664,Z2664⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z4794 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2050 40),(R (R Z5790 u38 38) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2903 88),(R (R Z7043 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4010,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,Z5010,Z1364,Z1364⟩,⟨(R u108 Z2287 108),(R Z6016 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3110,(R (R Z7255 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z620 15),(R Z4294 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,(R Z5341 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z7850,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4591 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,Z5630,Z1788,Z1788⟩,⟨Z2690,(R Z6825 u68 68),Z2690,Z2690⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),Z4857,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5812 u38 38) u102 102),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2956 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R Z4058 u86 86),Z455,Z455⟩,⟨Z1394,Z5032,Z1394,Z1394⟩,⟨Z2339,Z6100,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,Z4426,Z678,Z678⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5376 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2541,Z6563,Z2541,Z2541⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z763 15),Z4628,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,Z5702,Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R Z6881 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4714,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),Z5739,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6942,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3847,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1236 26),Z4892,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2210 u44 44),Z5864,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z7200 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4126 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1440 84),Z5127,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u106 Z2381 106),(R (R Z6188 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3210,Z7640,Z3210,Z3210⟩⟩,⟨⟨Z709,Z4514,Z709,Z709⟩,⟨(R u88 Z1643 88),Z5465,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2621 113),(R Z6716 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4750,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2027 u104 104),(R (R Z5760 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,Z6990,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1301 26),Z4981,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2274 108),(R Z5954 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3093,(R (R Z7236 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z590 u44 44),Z4182,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1497,(R (R Z5157 u38 38) u102 102),Z1497,Z1497⟩,⟨Z2454,(R (R Z6219 u18 18) u82 82),Z2454,Z2454⟩,⟨Z3229,Z7694,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4556 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5611,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2672 u20 20),(R (R (R Z6760 u18 18) u68 68) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3375⟩⟩,⟨⟨⟨Z159,Z3724,Z159,Z159⟩,⟨Z1086,Z4827,Z1086,Z1086⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5794 u38 38) u102 102),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u49 Z2921 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1371,Z5016,Z1371,Z1371⟩,⟨Z2300,(R Z6028 u68 68),Z2300,Z2300⟩,⟨(R u108 Z3114 108),(R (R Z7263 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4302 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5352 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z4605 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,Z5653,Z1798,Z1798⟩,⟨Z2694,(R Z6830 u68 68),Z2694,Z2694⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3771,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),Z4862,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2168 106),(R (R Z5816 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2966,(R (R Z7179 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z481 u42 42),Z4074,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1400,Z5042,Z1400,Z1400⟩,⟨Z2344,Z6122,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7344,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5380 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z767 15),Z4640,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1830 40),Z5713,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2745 113),Z6897,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33829 ok33829)
