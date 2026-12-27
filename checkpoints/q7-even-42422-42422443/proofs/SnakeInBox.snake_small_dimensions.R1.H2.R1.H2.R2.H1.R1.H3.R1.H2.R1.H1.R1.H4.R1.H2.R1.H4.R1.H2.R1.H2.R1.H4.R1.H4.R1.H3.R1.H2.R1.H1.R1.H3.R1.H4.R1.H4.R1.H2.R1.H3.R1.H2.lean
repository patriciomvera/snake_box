import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s39344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304194132918326) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 954863182198407222) (lf 1368103) (lf 1368103)) (node (lf 120410819158163) (lf 6124985639985762959368) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 8560118003799113007142) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 981863889644093456) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 1004406080392364044) (lf 3288670225) (lf 3288670225)) (node (lf 120410684874907) (lf 8117414143935113560072) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 990893079265738800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161240211) (lf 954846689523990552) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 1062954526829281322) (lf 136901614297241) (lf 136901614297241)) (node (lf 7986798663) (lf 9002839847275296391180) (lf 7986798663) (lf 7986798663)) (node (lf 3293463) (lf 8560235103986494619698) (lf 3293463) (lf 3293463))) (node (node (lf 6107127819) (lf 1116992771199516712) (lf 6107127819) (lf 6107127819)) (node (lf 7047028807) (lf 1044940129527726140) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 8707664924895688933396) (lf 16175194319) (lf 16175194319)) (node (lf 107214597963811) (lf 9002920943954426413126) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 106501) (lf 1135014320964337722) (lf 106501) (lf 106501)) (node (lf 57727649128487) (lf 1117009263874179144) (lf 57727649128487) (lf 57727649128487)) (node (lf 7852499029) (lf 936839991085285384) (lf 7852499029) (lf 7852499029)) (node (lf 2039929) (lf 9002956955159259398182) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 9150422809263519252496) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 105013292957716) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241869853) (lf 1098992667415445512) (lf 6241869853) (lf 6241869853)) (node (lf 9445872510601273245884) (lf 1044943972181000240) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537312403) (lf 85766739132444) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 120959097602096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66527500738633) (lf 9002920912068589207564) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326259) (lf 7453376419664914595896) (lf 3326259) (lf 3326259))) (node (node (lf 51131384569877) (lf 1080977167783411752) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173196812426) (lf 122609506795594) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192107217) (lf 8560136008302017871892) (lf 132507192107217) (lf 132507192107217)) (node (lf 1080971122617221136) (lf 8560235117180634153034) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 7305658333200028598407) (lf 1080980471888609364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 105012487651336) (lf 15772115115) (lf 15772115115)) (node (lf 64877025181766) (lf 828737101985349640) (lf 64877025181766) (lf 64877025181766)) (node (lf 17249018089) (lf 8117396148228301717546) (lf 17249018089) (lf 17249018089))) (node (node (lf 216182128902242312) (lf 702645109585575960) (lf 216182128902242312) (lf 216182128902242312)) (node (lf 1098981675520901268) (lf 1044940126843371540) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 138553297944788) (lf 7453151215494289850380) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023615) (lf 1062964968028782640) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 837755297430192156) (lf 10268893319) (lf 10268893319)) (node (lf 1548445) (lf 945860937054306354) (lf 1548445) (lf 1548445)) (node (lf 1925227) (lf 7748380189865518874644) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 9002956965054864048184) (lf 3162451) (lf 3162451))) (node (node (lf 6936696433977169445004) (lf 1135039055815114792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 60478441701390) (lf 1044950575089516626) (lf 60478441701390) (lf 60478441701390)) (node (lf 8255332435) (lf 1044949472692207636) (lf 8255332435) (lf 8255332435)) (node (lf 107212853018652) (lf 1099008065410072684) (lf 107212853018652) (lf 107212853018652)))) (node (node (node (lf 79791760605869320014209028) (lf 8855121781696298680336) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049777679) (lf 1062954524547579912) (lf 61026049777679) (lf 61026049777679)) (node (lf 136353804877976) (lf 8560090965708674318344) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250203) (lf 9003074050948594499626) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155217544) (lf 7822203197156533583896) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 1004418176765280294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 990868890009862156) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 7453376416366379712562) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 819750793317302312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459221260487163908) (lf 122609506648120) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 8389533805) (lf 846758097833033748) (lf 8389533805) (lf 8389533805)) (node (lf 3178861) (lf 9002920938456868274236) (lf 3178861) (lf 3178861))) (node (node (lf 1269903) (lf 1080959575597318190) (lf 1269903) (lf 1269903)) (node (lf 131955422773392) (lf 1099008066416705644) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 846767993437683750) (lf 68727597867093) (lf 68727597867093)) (lf 116561319460904)))) (node (node (node (node (lf 155659) (lf 963877534855512118) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 7822347328837284118582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361344659) (lf 6936642379230459625480) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 8560136018197622521894) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 6862972500923845558288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1004418175020449804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191345281055680184474) (lf 7453376393276635529224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 891816085010481200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944596496403) (lf 9150512885654113337368) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064487979) (lf 122607492284464) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 8117414146134136815628) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8707854092572713254962) (lf 3309863) (lf 3309863))) (node (node (lf 12550643867) (lf 981886979388424232) (lf 12550643867) (lf 12550643867)) (node (lf 57179504164872) (lf 1099000917242314812) (lf 57179504164872) (lf 57179504164872)) (node (lf 16040911055) (lf 7453313349478921994260) (lf 16040911055) (lf 16040911055)) (node (lf 136352529055779) (lf 1098992671576195142) (lf 136352529055779) (lf 136352529055779)))) (node (node (node (lf 2617319431) (lf 119859854393416) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 9150666041026793046100) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832804051) (lf 9002758780282980319240) (lf 14832804051) (lf 14832804051)) (node (lf 66528373178424) (lf 8707908129171172032550) (lf 66528373178424) (lf 66528373178424))) (node (node (lf 9731956871) (lf 981863889644355600) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 860288693830090772) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 9002956938666584981512) (lf 6241820701) (lf 6241820701)) (node (lf 8188248174) (lf 945866977925742640) (lf 8188248174) (lf 8188248174))) (node (node (lf 117108525703317) (lf 981870486713860124) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 129757338239024) (lf 1548349) (lf 1548349)) (node (lf 62129453998121) (lf 1098992667683880972) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 8560181064089500958776) (lf 3350935) (lf 3350935))) (node (node (lf 414364153013288972) (lf 981901273039798312) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 614413) (lf 1044946177043005514) (lf 614413) (lf 614413)) (node (lf 141303419347153) (lf 7748524305053594992660) (lf 141303419347153) (lf 141303419347153)) (node (lf 107212584583192) (lf 8707854105766852788298) (lf 107212584583192) (lf 107212584583192)))) (node (node (node (lf 40133852209159) (lf 1080981571400237142) (lf 40133852209159) (lf 40133852209159)) (node (lf 1941675) (lf 1004403881100640264) (lf 1941675) (lf 1941675)) (node (lf 16577650899) (lf 114358336487432) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812360888) (lf 8707755008982864412714) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26389420015624) (lf 9297861658262689251352) (lf 26389420015624) (lf 26389420015624)) (node (lf 531455546046693414) (lf 1098983322371915796) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 138553297895580) (lf 8707529812508821061644) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445859000902036996286) (lf 1098999263142838320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642899) (lf 1080949679992668188) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1044957721042681906) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 6567806583544469602324) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 8707908139066776682552) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 8855256906177794457646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405666967751) (lf 1099000918718709842) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 8560235087493820203028) (lf 16846332147) (lf 16846332147)) (node (lf 927848736091652124) (lf 9003056058540317540434) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 9664798854) (lf 6862891436130552741904) (lf 9664798854) (lf 9664798854)) (node (lf 131403384971431) (lf 1004384090159480844) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 7305739390291907379208) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 909824986230177840) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 6863008534118911098904) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 1062972118746890278) (lf 3825655833) (lf 3825655833)) (node (lf 7315726437) (lf 6936777489418304241676) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 8560181060790966075442) (lf 3260681) (lf 3260681))) (node (node (lf 88520954912905) (lf 954858784151683112) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027664488512367419398) (lf 1044940129259290680) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980484331) (lf 945837291111579668) (lf 16980484331) (lf 16980484331)) (node (lf 3285391) (lf 1098992670905106492) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 8855392014166615818286) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 630578717843881992) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 990883183661023270) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 136352529055784)))) (node (node (node (node (lf 1597575) (lf 1135014320695902262) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 9298239977124063477814) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929206032956583854226) (lf 8117233999950018412552) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 936859784308146214) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 8855220860888101011472) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 1044957718492545036) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 8707754990291166740488) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 990895278289027120) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980732527781374738436) (lf 9298113859841822457880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 270248416591036442) (lf 108864469516336) (lf 270248416591036442) (lf 270248416591036442)) (node (lf 16577781959) (lf 936857583540027404) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 9003074055346641010738) (lf 3309867) (lf 3309867))) (node (node (lf 12550627467) (lf 113254932742184) (lf 12550627467) (lf 12550627467)) (node (lf 5302214667) (lf 990900782491205702) (lf 5302214667) (lf 5302214667)) (node (lf 1974385) (lf 8560117993903508357140) (lf 1974385) (lf 1974385)) (node (lf 878297594512916496) (lf 8707908146763358076998) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 10134560903) (lf 954876383787122766) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 9298276025712291807322) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 7453250292487068925960) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130793) (lf 990885382684278826) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892706443) (lf 8855391997673941401616) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 1004411578487455764) (lf 16443138197) (lf 16443138197)) (node (lf 8389369941) (lf 8707908112678497615880) (lf 8389369941) (lf 8389369941)) (node (lf 2105567) (lf 1098989367538040880) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 6862972507520915324956) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 1004403883919212594) (lf 8389107741) (lf 8389107741)) (node (lf 108807456308923179341512744) (lf 8707854071681992327180) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 8117477220718175928376) (lf 3260741) (lf 3260741))) (node (node (lf 103914386186381) (lf 981902372551442472) (lf 103914386186381) (lf 103914386186381)) (node (lf 761869) (lf 1098989372571549770) (lf 761869) (lf 761869)) (node (lf 1085498367919587536) (lf 9002902902068126203924) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 107212584845336) (lf 9003074068540780544074) (lf 107212584845336) (lf 107212584845336)))) (node (node (node (lf 22541666230281) (lf 1117012567442522202) (lf 22541666230281) (lf 22541666230281)) (node (lf 1941693) (lf 1004411577682149384) (lf 1941693) (lf 1941693)) (node (lf 16577650839) (lf 1062924286098276360) (lf 16577650839) (lf 16577650839)) (node (lf 8255135803) (lf 990906278640058410) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520417976457) (lf 83567715876888) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 860285396503117862) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 8560036924712169029644) (lf 843877) (lf 843877)) (node (lf 141304157634800) (lf 9002839868166017318962) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 7896026202252887867526) (lf 8855392004271011168284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 491576) (lf 1099000916571226162) (lf 491576) (lf 491576)) (node (lf 15906726059) (lf 936842190913880084) (lf 15906726059) (lf 15906726059)) (node (lf 3260771) (lf 8117459208518689669180) (lf 3260771) (lf 3260771))) (node (node (lf 188431) (lf 7822257252446690033710) (lf 188431) (lf 188431)) (node (lf 8781650092566125297862) (lf 1062972122370768988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 8707854076080038838292) (lf 16577880243) (lf 16577880243)) (node (lf 1080971123422527516) (lf 9003074078436385194076) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 2885787659) (lf 9297861653864642740240) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 1004396184787566604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 549489738181591066) (lf 8117396129536604045320) (lf 549489738181591066) (lf 549489738181591066)) (node (lf 68727329366109) (lf 1044932977064558640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570453523) (lf 8855256894083166552088) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 860285396771553322) (lf 66524279136281) (lf 66524279136281)) (node (lf 893029) (lf 9002812825677532119052) (lf 893029) (lf 893029)) (node (lf 3244301) (lf 8560199075189475590194) (lf 3244301) (lf 3244301))) (node (node (lf 10805780617) (lf 1116988373152940072) (lf 10805780617) (lf 10805780617)) (node (lf 118211393151111) (lf 891817742196850748) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 1098959680723877908) (lf 7584211023) (lf 7584211023)) (node (lf 3309941) (lf 9002956967253887303740) (lf 3309941) (lf 3309941))) (node (node (lf 8191210140627507527822) (lf 9150566940944269787182) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026200147) (lf 7305541231908302716936) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664576213) (lf 6936777503711955402790) (lf 139104664576213) (lf 139104664576213)) (lf 107214061240366)))) (node (node (node (node (lf 872488965) (lf 963877535123947578) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 9298239979323086733370) (lf 126456052375686) (lf 126456052375686)) (node (lf 51132995624981) (lf 747672308155727880) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 1044949473900167206) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537279629) (lf 7896026197850478526480) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 1099000914021089292) (lf 12550824083) (lf 12550824083)) (node (lf 6241869853) (lf 9002920909869565952008) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 909835981346619440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182981046451145187332) (lf 9298275989428408090648) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 13960208432) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 7748542315054057996300) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 8117414170323392626744) (lf 3195187) (lf 3195187))) (node (node (lf 1286173) (lf 136347495497768) (lf 1286173) (lf 1286173)) (node (lf 120410416439435) (lf 1062972120894373958) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129789829168) (lf 7453331363877431509012) (lf 62129789829168) (lf 62129789829168)) (node (lf 927848735286345744) (lf 1044949476316086346) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13355835527) (lf 1117005970372755534) (lf 13355835527) (lf 13355835527)) (node (lf 12550791339) (lf 860268901815189512) (lf 12550791339) (lf 12550791339)) (node (lf 134705007206549) (lf 8560054936911655288840) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249018101) (lf 7305712387385840779306) (lf 17249018101) (lf 17249018101))) (node (node (lf 7600842263877932630150) (lf 9298275985030361579536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007225) (lf 945860935041040404) (lf 2007225) (lf 2007225)) (node (lf 139103053766869) (lf 666609713886167052) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 129756331606064) (lf 2056415) (lf 2056415))) (node (node (lf 3691175955) (lf 9297942725255005323292) (lf 3691175955) (lf 3691175955)) (node (lf 16980091067) (lf 1004411580500721714) (lf 16980091067) (lf 16980091067)) (node (lf 136355549880550) (lf 9003074034455920082956) (lf 136355549880550) (lf 136355549880550)) (node (lf 3211591) (lf 1044949475108126776) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638221) (lf 1080983764853276712) (lf 103914654638221) (lf 103914654638221)) (node (lf 1695823) (lf 127557309030504) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8707773011286746021908) (lf 1990771) (lf 1990771)) (node (lf 981891931351760920) (lf 1062970472298020956) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 79791760533807327459983364) (lf 1135043458626453624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 1004418174752014344) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711868569) (lf 7453286321284087955464) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 8707854088174666743850) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 1080947480969150488) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 860290894061338662) (lf 135801968418983) (lf 135801968418983)) (node (lf 13060808272824844976162) (lf 846753699786522636) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3219847) (lf 8117414167024857743410) (lf 3219847) (lf 3219847))) (node (node (lf 13745371906056) (lf 9298140883638609985564) (lf 13745371906056) (lf 13745371906056)) (node (lf 1663171) (lf 1004411580903374904) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 8707628896098669903892) (lf 16846250155) (lf 16846250155)) (node (lf 3211625) (lf 7748542341442337062972) (lf 3211625) (lf 3211625))) (node (node (lf 1319055) (lf 9297996778346138517550) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 1062977070374420584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 9003074038853966594068) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107214597963816))) (node (node (node (lf 10403029131) (lf 79169669365776) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 1004400582834143244) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139083) (lf 7305757404690416893960) (lf 138003542139083) (lf 138003542139083)) (node (lf 563017031416119388) (lf 891813885987192880) (lf 563017031416119388) (lf 563017031416119388))) (node (node (lf 14161191059) (lf 8855274908481676066840) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 114362028474410) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986815079) (lf 936849886958518284) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 990906279176929330) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 927841584031383592) (lf 1269787) (lf 1269787)) (node (lf 963883583311200390) (lf 945860937725395004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927759) (lf 936846588960456724) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 9003056046445689634876) (lf 3219847) (lf 3219847))) (node (node (lf 88521156264080) (lf 9298276001523035996206) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410953392339) (lf 8117197971152999383048) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 7305739406784581795878) (lf 16980582645) (lf 16980582645)) (lf 981891932828155950))))) (node (node (node (node (node (lf 90117) (lf 107214598111286) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 963870381587365942) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361377491) (lf 666607514862911496) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 8707691956389057855526) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476885643) (lf 1080943082922639376) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 1004411577950584844) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855771) (lf 8560136001704948105224) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180253) (lf 1044936275599491120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161436819) (lf 1080947480969412632) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 1062972119015325738) (lf 16711622809) (lf 16711622809)) (node (lf 6912794663) (lf 7453331359479384997900) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8707809056576439468082) (lf 3162407) (lf 3162407))) (node (node (lf 6107389979) (lf 1135007169977434152) (lf 6107389979) (lf 6107389979)) (node (lf 4899528713) (lf 1062954528037240892) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 9002812830075578630164) (lf 16175194287) (lf 16175194287)) (node (lf 13086818339) (lf 990906280519106630) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 172037) (lf 113262784528456) (lf 172037) (lf 172037)) (node (lf 31338833174537) (lf 1117012562409111624) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241820693) (lf 8117315064743311228936) (lf 6241820693) (lf 6241820693)) (node (lf 66528306077753) (lf 8560280133385698639910) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 9297996761853464100880) (lf 5301739535) (lf 5301739535)) (node (lf 1515699) (lf 122605479002132) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 8117513223126915891208) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1062958370958917680) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 927827290380107804) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 122610311200816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139051561) (lf 990906276626792460) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211577) (lf 936857586492817464) (lf 3211577) (lf 3211577))) (node (node (lf 51131384569869) (lf 1117005965339246632) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058124478159274122) (lf 1004418179181199434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192074449) (lf 8707709960891962720276) (lf 132507192074449) (lf 132507192074449)) (node (lf 1116999919636250640) (lf 8707809069770579001418) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 1122313) (lf 1117009268907638868) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 122604673695752) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64877025181718) (lf 846751500763267080) (lf 64877025181718) (lf 64877025181718)) (node (lf 141303956185273) (lf 936852087995072554) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9346788458504) (lf 7822122132363240767512) (lf 9346788458504) (lf 9346788458504)) (node (lf 1499191) (lf 1044957719029415956) (lf 1499191) (lf 1499191)) (node (lf 121510666338460) (lf 7748299120674179547148) (lf 121510666338460) (lf 121510666338460)) (node (lf 1958111) (lf 1098993765584617520) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 7822257242551085383708) (lf 12282175639) (lf 12282175639)) (node (lf 2072765) (lf 1004418177570586674) (lf 2072765) (lf 2072765)) (node (lf 7315742795) (lf 8707610881700160389140) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 8560280143281303289912) (lf 3277139) (lf 3277139))) (node (node (lf 8117288054694580748428) (lf 1135043453861691432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912858300615) (lf 1044957723190165586) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255332403) (lf 1062963871201722388) (lf 8255332403) (lf 8255332403)) (node (lf 878301993364799516) (lf 8560280157574954451026) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 84122371432583) (lf 9150269686876188377104) (lf 84122371432583) (lf 84122371432583)) (node (lf 495422350444281870) (lf 1062972116733624328) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 136353804877976) (lf 8707664918298619166728) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250171) (lf 828760191729549360) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 8043564126041450856472) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1004423674323501094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 1044912086343614476) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 936857586090164274) (lf 3178761) (lf 3178761))) (node (node (lf 10268893333) (lf 837765192095219752) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 945860937456959544) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 891794094777827348) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244397) (lf 990906279848017980) (lf 3244397) (lf 3244397))) (node (node (lf 1564827) (lf 1116988373153153070) (lf 1564827) (lf 1564827)) (node (lf 131955422773392) (lf 5460866824533992112136) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681444) (lf 891803990382477350) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 117660831105064)))) (node (node (node (node (lf 9518673074317735018500) (lf 981891933365026870) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 100617059360903) (lf 9150539923744552026166) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056162730178) (lf 7305577260705321746440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 936857585284857894) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 783705504831881232) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 990896930777956364) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 936857583271591944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 909830483788398640) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944596496389) (lf 9298086838244058185752) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487963) (lf 105015708942384) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638257831) (lf 8560136003903971360780) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 9003001997752602951730) (lf 3162411) (lf 3162411))) (node (node (lf 14698127515) (lf 1080966172666970152) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 1004413780866187334) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 936849887495389204) (lf 16040911023) (lf 16040911023)) (node (lf 878285499884830736) (lf 8117513257211776352326) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 4764803079) (lf 131954482479176) (lf 4764803079) (lf 4764803079)) (node (lf 57728186064937) (lf 9298239993616737894484) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443416787) (lf 765686706665242632) (lf 16443416787) (lf 16443416787)) (node (lf 66528238960696) (lf 9003056034351061729318) (lf 66528238960696) (lf 66528238960696))) (node (node (lf 11745239183) (lf 1080943082922901520) (lf 11745239183) (lf 11745239183)) (node (lf 16443220147) (lf 1004403881905946644) (lf 16443220147) (lf 16443220147)) (node (lf 1024093) (lf 8560280116893024223240) (lf 1024093) (lf 1024093)) (node (lf 2105595) (lf 990902974870536240) (lf 2105595) (lf 2105595))) (node (node (lf 14295441557) (lf 1080949679992406044) (lf 14295441557) (lf 14295441557)) (node (lf 4094124061) (lf 134153237332016) (lf 4094124061) (lf 4094124061)) (node (lf 66527500509225) (lf 8117513225325939146764) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 8707755016679445807160) (lf 3178821) (lf 3178821))) (node (node (lf 414364153013239820) (lf 1080980466318344232) (lf 414364153013239820) (lf 414364153013239820)) (node (lf 7315628107) (lf 1044957722653294666) (lf 7315628107) (lf 7315628107)) (node (lf 141303419314385) (lf 8117459186528457113620) (lf 141303419314385) (lf 141303419314385)) (node (lf 878297595049787416) (lf 9003002010946742485066) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 13745036271621) (lf 1117010368419266646) (lf 13745036271621) (lf 13745036271621)) (node (lf 12684976269) (lf 860290892048072712) (lf 12684976269) (lf 12684976269)) (node (lf 14430134423) (lf 945830694041813000) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 9002902914162754109482) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 783709901133512728) (lf 79724190736521) (lf 79724190736521)) (node (lf 531455546046693398) (lf 1099000914557960212) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 1827035) (lf 9002677717688710758412) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 1062977062656868400) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159239) (lf 1116978477548503068) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 1062954527366152242) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 6789167512429386874900) (lf 16040960235) (lf 16040960235)) (node (lf 3162467) (lf 9003056044246666379320) (lf 3162467) (lf 3162467))) (node (node (lf 8117414157133615890572) (lf 9150404811357684154414) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912858267791) (lf 1044956072647655516) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 8707809040083765051412) (lf 16443662547) (lf 16443662547)) (node (lf 954870333855924252) (lf 9003074072938827055186) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 10201669766) (lf 702640711539064848) (lf 10201669766) (lf 10201669766)) (node (lf 855780147877691534) (lf 860278797688422412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072694859) (lf 7453313342881852227592) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 114361155076144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570207763) (lf 819738699897421848) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 1098983323579875366) (lf 8120639543) (lf 8120639543)) (node (lf 7852597349) (lf 7305712370893166362636) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 8707755013380910923826) (lf 3293449) (lf 3293449))) (node (node (lf 10805780629) (lf 963865983540641832) (lf 10805780629) (lf 10805780629)) (node (lf 12027736546106405347334) (lf 1062954527768805432) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16980517101) (lf 990873288056373268) (lf 16980517101) (lf 16980517101)) (node (lf 3178869) (lf 8117513251714218213436) (lf 3178869) (lf 3178869))) (node (node (lf 1826967) (lf 9150539919346505515054) (lf 1826967) (lf 1826967)) (node (lf 50033618231379) (lf 6567671468958578475016) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 1044926379994775590) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 138551552344104)))) (node (node (node (node (lf 1204363) (lf 107214866546746) (lf 1204363) (lf 1204363)) (node (lf 100067236438150) (lf 1116994970222919738) (lf 100067236438150) (lf 100067236438150)) (node (lf 8929206034056095482002) (lf 8559955857719852957704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 8560199068592405823526) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 9150368766067990708240) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550856883) (lf 1062954524816015372) (lf 12550856883) (lf 12550856883)) (node (lf 6241869909) (lf 9002902895471056437256) (lf 6241869909) (lf 6241869909)) (node (lf 139104664395965) (lf 1044938474622779440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981046451145187346) (lf 9298122867041077215256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 549472143847866410) (lf 122608834625584) (lf 549472143847866410) (lf 549472143847866410)) (node (lf 16577781927) (lf 8560181039900245147660) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 7305757431078695960632) (lf 3326251) (lf 3326251))) (node (node (lf 14698111115) (lf 116553870278696) (lf 14698111115) (lf 14698111115)) (node (lf 7181393995) (lf 1004423676470984774) (lf 7181393995) (lf 7181393995)) (node (lf 62129856913457) (lf 8707691946493453205524) (lf 62129856913457) (lf 62129856913457)) (node (lf 878301992559493136) (lf 9003056051943247773766) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 11208302727) (lf 963883583041880142) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 9298276037806919712880) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443482325) (lf 936842190108573704) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456441) (lf 1044928579018031146) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222791) (lf 9298113855443775946768) (lf 11745222791) (lf 11745222791)) (node (lf 1548473) (lf 909832138022010900) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 9003056017858387312648) (lf 6241820701) (lf 6241820701)) (node (lf 2105535) (lf 115462680231984) (lf 2105535) (lf 2105535))) (node (node (lf 1677910035) (lf 7822203199355556839452) (lf 1677910035) (lf 1677910035)) (node (lf 1423205656064114716) (lf 860290894866645042) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 108807751456828358694338600) (lf 9003001976861882023948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 8560199078488010473528) (lf 3293509) (lf 3293509))) (node (node (lf 121506572230797) (lf 1080981565829988392) (lf 121506572230797) (lf 121506572230797)) (node (lf 892941) (lf 1099000918181838922) (lf 892941) (lf 892941)) (node (lf 1153054011731837136) (lf 7748542319452104507412) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 927848735823216664) (lf 990907380701823058) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 40133852274697) (lf 1135026965952036954) (lf 40133852274697) (lf 40133852274697)) (node (lf 1941645) (lf 1004413776705437704) (lf 1941645) (lf 1941645)) (node (lf 9076798001593970114710) (lf 1098953083654111240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114248065300118170422165562) (lf 1044949474168602666) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 114908697043081) (lf 927825091356852248) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 1004400584578973734) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 9002758782482003574796) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 7305757427780161077298) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 9150539909450900865052) (lf 1253401) (lf 1253401)) (node (lf 491568) (lf 860290895269298232) (lf 491568) (lf 491568)) (node (lf 16040943819) (lf 7748398204264028389396) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 8560181066288524214332) (lf 3309923) (lf 3309923))) (node (node (lf 1745010702) (lf 7896044228741662457902) (lf 1745010702) (lf 1745010702)) (node (lf 8191291231262545068174) (lf 1098999268176199772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 9003001981259928535060) (lf 16846315731) (lf 16846315731)) (node (lf 1116999920441557020) (lf 9003074085033454960744) (lf 1116999920441557020) (lf 1116999920441557020)))) (node (node (node (lf 5033271307) (lf 783705503087001616) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 105012756086796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 8560117987306438590472) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 1062947375842476080) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659219) (lf 9150404799263056248856) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 860288695306485802) (lf 3825541145) (lf 3825541145)) (node (lf 958565) (lf 6936804511016068513804) (lf 958565) (lf 958565)) (node (lf 3260685) (lf 8707773027779420438578) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 1135002771930857512) (lf 12416458905) (lf 12416458905)) (node (lf 127007486173319) (lf 1004411581171810364) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 6936777493816350752788) (lf 7584210991) (lf 7584210991)) (node (lf 3342709) (lf 8560280145480326545468) (lf 3342709) (lf 3342709))) (node (node (lf 10805813401) (lf 9298140893534214635566) (lf 10805813401) (lf 10805813401)) (node (lf 63227757748243) (lf 7453115184498247565320) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549875) (lf 7305712385186817523750) (lf 16980549875) (lf 16980549875)) (lf 927848737299611694)))) (node (node (node (node (lf 1409359877) (lf 981891933633462330) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 9298276008120105762874) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7852433491) (lf 6567788562548890320904) (lf 7852433491) (lf 7852433491)) (node (lf 16577781943) (lf 1062963872409681958) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771571798154) (lf 8855256889685120040976) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308986035) (lf 860278798225293332) (lf 16308986035) (lf 16308986035)) (node (lf 6241869909) (lf 990906276358357000) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 114362497417264) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86321931657363) (lf 783712100156768284) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 14966980656) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642343) (lf 8117477196528920117260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227955) (lf 8560136028093227171896) (lf 3227955) (lf 3227955))) (node (node (lf 33537051025429) (lf 138546787188776) (lf 33537051025429) (lf 33537051025429)) (node (lf 1053962173398212802) (lf 1098987173548294214) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129789796400) (lf 936852086518677524) (lf 62129789796400) (lf 62129789796400)) (node (lf 954870333050617872) (lf 1062963874825601098) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 1004384089891045384) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364884) (lf 8707628889501600137224) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114409) (lf 8707664936990316838954) (lf 16712114409) (lf 16712114409))) (node (node (lf 1187857) (lf 702645107438092312) (lf 1187857) (lf 1187857)) (node (lf 1548437) (lf 1004418175557320724) (lf 1548437) (lf 1548437)) (node (lf 121510733455517) (lf 6567707499954620760076) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 134154378182704) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 8855256896282189807644) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 909832140035276850) (lf 12685107357) (lf 12685107357)) (node (lf 16108036326) (lf 747678905225494548) (lf 16108036326) (lf 16108036326)) (node (lf 3260743) (lf 1062963873617641528) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682637) (lf 1117012562409111592) (lf 121506840682637) (lf 121506840682637)) (node (lf 61028197556295) (lf 127558315802728) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 9002920916466635718676) (lf 7852679251) (lf 7852679251)) (node (lf 1080971123154092056) (lf 1098999269317050460) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 79791760605864921497911300) (lf 684626310882066448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026184060971) (lf 990896930509520904) (lf 61026184060971) (lf 61026184060971)) (node (lf 16711852185) (lf 936846588155150344) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 9003001993354556440618) (lf 16980598971) (lf 16980598971))) (node (node (lf 936828446616682632) (lf 1116976278524985368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 1004411579695415334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 891789696731316236) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 8560136024794692288562) (lf 3260675) (lf 3260675))) (node (node (lf 30788003479572) (lf 9150666010240467468316) (lf 30788003479572) (lf 30788003479572)) (node (lf 1728707) (lf 909832140437930040) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 9002776801278559600660) (lf 15772246187) (lf 15772246187)) (node (lf 3260777) (lf 8117477222917199183932) (lf 3260777) (lf 3260777))) (node (node (lf 1564833) (lf 927837185985019950) (lf 1564833) (lf 1564833)) (node (lf 132505178595473) (lf 1099005865245966440) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 8707628905994274553894) (lf 2007157) (lf 2007157)) (lf 107214866432040))) (node (node (node (lf 11476770955) (lf 927820693310341136) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 860288693293219852) (lf 3288719377) (lf 3288719377)) (node (lf 121510733373595) (lf 7453331357280361742344) (lf 121510733373595) (lf 121510733373595)) (node (lf 563017031415988284) (lf 909828284765110320) (lf 563017031415988284) (lf 563017031415988284))) (node (node (lf 12013723795) (lf 9150422813661565763608) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 990896932791222314) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7047274567) (lf 8117396131735627300876) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 1044949474705473586) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 954863182198259752) (lf 3959660571) (lf 3959660571)) (node (lf 1035941177349128326) (lf 1004418178241675324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 7748434233061047418900) (lf 7449731119) (lf 7449731119)) (node (lf 3244411) (lf 9003074060844199149628) (lf 3244411) (lf 3244411))) (node (node (lf 319523) (lf 9150422830154240180278) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 8559919828922833928200) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114389) (lf 7453313359374526644262) (lf 16712114389) (lf 16712114389)) (lf 1080971124630487086))))) (node (node (node (node (node (lf 155653) (lf 927848737836482614) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 1116992771199664182) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 6567707497755597504520) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 936852087726637094) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 1116971880478474256) (lf 13624369291) (lf 13624369291)) (node (lf 62125695639569) (lf 909832137485139980) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003407790235) (lf 8707709954294892953608) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067049149) (lf 1062950674377408560) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7748434236364146507923) (lf 1116976278525247512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 1098983323848310826) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040927463) (lf 936852085981806604) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 9002956961756329164850) (lf 3211559) (lf 3211559))) (node (node (lf 10537361555) (lf 102259413696552) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 1062972120223285308) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 6936804515414115024916) (lf 16040943823) (lf 16040943823)) (node (lf 116561319460899) (lf 1044949476047650886) (lf 116561319460899) (lf 116561319460899)))) (node (node (node (lf 1105927) (lf 116561319460936) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 1135039055815114824) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852433429) (lf 8560036922513145774088) (lf 7852433429) (lf 7852433429)) (node (lf 66528373276776) (lf 8707854085975643488294) (lf 66528373276776) (lf 66528373276776))) (node (node (lf 5301985295) (lf 927820693310603280) (lf 5301985295) (lf 5301985295)) (node (lf 12416606357) (lf 860285395295158292) (lf 12416606357) (lf 12416606357)) (node (lf 761941) (lf 8560235080896750436360) (lf 761941) (lf 761941)) (node (lf 1007727) (lf 1098987168514752560) (lf 1007727) (lf 1007727))) (node (node (lf 14295408787) (lf 954848888546983964) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 127556167467056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642313) (lf 1044949472155336716) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178813) (lf 7748524324844804292664) (lf 3178813) (lf 3178813))) (node (node (lf 414347110381682700) (lf 1135020364117164072) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 761931) (lf 990902981514461258) (lf 761931) (lf 761931)) (node (lf 141303419347177) (lf 9002857866071852417044) (lf 141303419347177) (lf 141303419347177)) (node (lf 1135014318145765392) (lf 9002956974950468698186) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 13745036271623) (lf 1135023667417153620) (lf 13745036271623) (lf 13745036271623)) (node (lf 1548459) (lf 860285394489851912) (lf 1548459) (lf 1548459)) (node (lf 64877025083414) (lf 891787497708060680) (lf 64877025083414) (lf 64877025083414)) (node (lf 17249018041) (lf 8117414162626811232298) (lf 17249018041) (lf 17249018041))) (node (node (lf 26389420032012) (lf 8855139800492854706200) (lf 26389420032012) (lf 26389420032012)) (node (lf 31339772796967) (lf 1062954525352886292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135028616763703452) (lf 8117234002149041668108) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958079) (lf 1044956066809086000) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 8855274910680699322396) (lf 14429659287) (lf 14429659287)) (node (lf 16980091037) (lf 990896933328093234) (lf 16980091037) (lf 16980091037)) (node (lf 7315742763) (lf 9002758786880050085908) (lf 7315742763) (lf 7315742763)) (node (lf 3293523) (lf 8707854095871248138296) (lf 3293523) (lf 3293523))) (node (node (lf 8117414157133615939732) (lf 7822239238048180518958) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405666967755) (lf 1062972121699680338) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 1098992668220751892) (lf 7718199347) (lf 7718199347)) (node (lf 878304192388087836) (lf 8707854110164899299410) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 83572548509830) (lf 702640709391581200) (lf 83572548509830) (lf 83572548509830)) (node (lf 495422350444249102) (lf 1098983321566609416) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 16644751512) (lf 9002812823478508863496) (lf 16644751512) (lf 16644751512)) (node (lf 16846119099) (lf 846774590507466800) (lf 16846119099) (lf 16846119099))) (node (node (lf 1543675923) (lf 8855220865286147522584) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1044957720237375526) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 1062926485121531916) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7748524321546269409330) (lf 3211529) (lf 3211529))) (node (node (lf 10268893321) (lf 95662343831592) (lf 10268893321) (lf 10268893321)) (node (lf 47834058006599) (lf 1004418177973239864) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091627) (lf 909808493555744788) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260781) (lf 1044949475376562236) (lf 3260781) (lf 3260781))) (node (node (lf 1826971) (lf 7896134300734210031662) (lf 1826971) (lf 1826971)) (node (lf 131955422773392) (lf 6124949611188743929864) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681428) (lf 114360349753382) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 119859854393384)))) (node (node (node (node (lf 1138823) (lf 1080971125167358006) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 9298122883533751631926) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043744303020015894674) (lf 936830095480487944) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 8560181054193896308774) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946296333) (lf 7822203192758487072784) (lf 1946296333) (lf 1946296333)) (node (lf 11289668611578869858322) (lf 1004423672578670604) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029609626) (lf 7748524298456525225992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653501) (lf 114361826246704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46731190542357) (lf 8855392002071987912728) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 122607894986800) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911047) (lf 8707709956493916209164) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 8707908135768241799218) (lf 3195179) (lf 3195179))) (node (node (lf 12550627475) (lf 1116994970222805032) (lf 12550627475) (lf 12550627475)) (node (lf 6107553867) (lf 122609506762822) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 7748461254658811691028) (lf 16040714415) (lf 16040714415)) (node (lf 878287698908119056) (lf 8560280150977884684358) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 4765048839) (lf 136352529055816) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 9298276022413756923988) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916693) (lf 6936741458422261956616) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554793) (lf 828755793683021866) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892722831) (lf 1116971880478736400) (lf 13892722831) (lf 13892722831)) (node (lf 1466517) (lf 860290892853379092) (lf 1466517) (lf 1466517)) (node (lf 761885) (lf 8707854069482969071624) (lf 761885) (lf 761885)) (node (lf 2105591) (lf 1044946171204288560) (lf 2105591) (lf 2105591))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 14295474325) (lf 14295474325)) (node (lf 8389107771) (lf 134155384815664) (lf 8389107771) (lf 8389107771)) (node (lf 108807751488355205487820872) (lf 9002956940865608237068) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195205) (lf 9002902921859335503928) (lf 3195205) (lf 3195205))) (node (node (lf 86322065875085) (lf 1117009263874179112) (lf 86322065875085) (lf 86322065875085)) (node (lf 7315480589) (lf 1062960575552520266) (lf 7315480589) (lf 7315480589)) (node (lf 9445818464107210014928) (lf 8560181044298291658772) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 878301993096364056) (lf 8707908148962381332554) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 40133315338245) (lf 1135024766928781398) (lf 40133315338245) (lf 40133315338245)) (node (lf 15906201741) (lf 1004406080123928584) (lf 15906201741) (lf 15906201741)) (node (lf 16577650887) (lf 990866690986606600) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 7748542331546732412970) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059469) (lf 819738698689347608) (lf 114908697059469) (lf 114908697059469)) (node (lf 531455546046595094) (lf 860280998456541222) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 1827031) (lf 6789149493632830849036) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 1099005860212703280) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 1134992876326420508) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 1062972119552196658) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 6936741465019331723284) (lf 16846266603) (lf 16846266603)) (node (lf 3195235) (lf 9003074058645175894072) (lf 3195235) (lf 3195235))) (node (node (lf 221207) (lf 9297978763947629002798) (lf 221207) (lf 221207)) (node (lf 131405532717255) (lf 1044957723861254236) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 9002956945263654748180) (lf 16443662515) (lf 16443662515)) (node (lf 963877533110681628) (lf 8707908158857985982556) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 10201727113) (lf 7822122127965194256400) (lf 10201727113) (lf 10201727113)) (node (lf 1071961176664260774) (lf 1004393985764278284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626072629275) (lf 936849886690082824) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084797) (lf 945853783786012720) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5570224147) (lf 7600878297068635340824) (lf 5570224147) (lf 5570224147)) (node (lf 31339772715033) (lf 1099000915765919782) (lf 31339772715033) (lf 31339772715033)) (node (lf 860261) (lf 8560090967907697573900) (lf 860261) (lf 860261)) (node (lf 3326217) (lf 9002902918560800620594) (lf 3326217) (lf 3326217))) (node (node (lf 10268876937) (lf 981880382318559272) (lf 10268876937) (lf 10268876937)) (node (lf 12027736550504451858438) (lf 1098983324787834936) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 138554573168874) (lf 1044916484390125588) (lf 138554573168874) (lf 138554573168874)) (node (lf 3228021) (lf 8560235109484052758588) (lf 3228021) (lf 3228021))) (node (node (lf 1564815) (lf 9298113871936450363438) (lf 1564815) (lf 1564815)) (node (lf 63227757764691) (lf 6789032397843495747592) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028083) (lf 1062940778772693030) (lf 139104933028083) (lf 139104933028083)) (lf 878301994572759086)))) (node (node (node (node (lf 1597579) (lf 927848738104918074) (lf 1597579) (lf 1597579)) (node (lf 126456052433063) (lf 1135009369000837178) (lf 126456052433063) (lf 126456052433063)) (node (lf 1744981) (lf 8707529810309797806088) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 9002920926362240368678) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 9297942718657935556624) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 1062972117002059788) (lf 12282388627) (lf 12282388627)) (node (lf 761947) (lf 8560199052099731406856) (lf 761947) (lf 761947)) (node (lf 139104127525053) (lf 1062952873400696880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10182981044251920580612) (lf 9150666008041444212760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 549472143847866394) (lf 111063492804656) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 15503777959) (lf 9002902897670079692812) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 7453331383668640809016) (lf 3244337) (lf 3244337))) (node (node (lf 14698373275) (lf 119852807815208) (lf 14698373275) (lf 14698373275)) (node (lf 6107521035) (lf 1044943978019749958) (lf 6107521035) (lf 6107521035)) (node (lf 62129722695729) (lf 9002839851673342902292) (lf 62129722695729) (lf 62129722695729)) (node (lf 878304191582781456) (lf 9003074066341757288518) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 13355786375) (lf 981897981551394894) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 860264503768612872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832803989) (lf 7748398197666958622728) (lf 14832803989) (lf 14832803989)) (node (lf 16712130745) (lf 1098971775351783466) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706439) (lf 9150666003643397701648) (lf 13892706439) (lf 13892706439)) (node (lf 16443220153) (lf 1004413777510744084) (lf 16443220153) (lf 16443220153)) (node (lf 68725718556701) (lf 9003074032256896827400) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 120960238452784) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 7895990175650529263644) (lf 3691192343) (lf 3691192343)) (node (lf 1548475) (lf 1004406082942500914) (lf 1548475) (lf 1548475)) (node (lf 136905372803303) (lf 8707908114877520871436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 8707773031077955321912) (lf 3342661) (lf 3342661))) (node (node (lf 88521223348365) (lf 1117010363385823272) (lf 88521223348365) (lf 88521223348365)) (node (lf 7315628045) (lf 122609641062482) (lf 7315628045) (lf 7315628045)) (node (lf 1153054011731804368) (lf 8117477200926966628372) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 954870333587488792) (lf 1044950576230367314) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 40134926016521) (lf 1117024662070427760) (lf 40134926016521) (lf 40134926016521)) (node (lf 129754989936780) (lf 114362028195848) (lf 129754989936780) (lf 129754989936780)) (node (lf 16711868629) (lf 6936777487219280986120) (lf 16711868629) (lf 16711868629)) (node (lf 16980599027) (lf 1098992669697146922) (lf 16980599027) (lf 16980599027))) (node (node (lf 114909770817677) (lf 954846689523728408) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669479) (lf 860288695038050342) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 9002776796880513089548) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 936852088531943474) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 9298113862040845713436) (lf 13745439023113) (lf 13745439023113)) (node (lf 458800) (lf 1004406083345154104) (lf 458800) (lf 458800)) (node (lf 16040943787) (lf 8117333085738890510356) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 8707755018878469062716) (lf 3342691) (lf 3342691))) (node (node (lf 1319067) (lf 8855274920576303972398) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297806) (lf 1099000919389798492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 8707908119275567382548) (lf 16846315699) (lf 16846315699)) (lf 1135014318951071772))) (node (node (node (lf 5033517067) (lf 819734300642836496) (lf 5033517067) (lf 5033517067)) (node (lf 3288719401) (lf 122604942131212) (lf 3288719401) (lf 3288719401)) (node (lf 138003542139091) (lf 8707691939896383438856) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 1098976173398310960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403094675) (lf 9297978751853001097240) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 860290894329774122) (lf 8120639529) (lf 8120639529)) (node (lf 1892455) (lf 7305739392490930634764) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 9002920932959310135346) (lf 3178773) (lf 3178773))) (node (node (lf 12416393353) (lf 837769590141796392) (lf 12416393353) (lf 12416393353)) (node (lf 127008023044231) (lf 1004413780195098684) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960527) (lf 7305712375291212873748) (lf 7449960527) (lf 7449960527)) (node (lf 3252619) (lf 8707854098070271393852) (lf 3252619) (lf 3252619))) (node (node (lf 10805813393) (lf 9150666020136072118318) (lf 10805813393) (lf 10805813393)) (node (lf 12470512451469814947858) (lf 936825697433911304) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662549) (lf 9002812839971183280166) (lf 16443662549) (lf 16443662549)) (lf 954870335063883822)))) (node (node (node (node (lf 73733) (lf 1080971125435793466) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 1117005965339246664) (lf 31339370061863) (lf 31339370061863)) (node (lf 5704933397) (lf 6789149491433807593480) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 1098992669428711462) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 9150404794865009737744) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 1004393986301149204) (lf 16308920467) (lf 16308920467)) (node (lf 51133398294557) (lf 1044949471886901256) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 945864778902454320) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268876947) (lf 819740897712603164) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109979) (lf 115461539381296) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500755017) (lf 8560199054298754662412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277107) (lf 8707709980683172020280) (lf 3277107) (lf 3277107))) (node (node (lf 33537050976269) (lf 954876376337989672) (lf 33537050976269) (lf 33537050976269)) (node (lf 981897982089117834) (lf 1099000917913403462) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129655578672) (lf 7748479269057321205780) (lf 62129655578672) (lf 62129655578672)) (node (lf 963877532305375248) (lf 1098992671844630602) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 13355901063) (lf 963886881576763476) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 1004393985495842824) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 9002776794681489833992) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 9002812842170206535722) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26939175854089) (lf 6420169582758764707864) (lf 26939175854089) (lf 26939175854089)) (node (lf 2007229) (lf 990896931314827284) (lf 2007229) (lf 2007229)) (node (lf 139103053766813) (lf 6789068428839538032652) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 990907372917112880) (lf 2023663) (lf 2023663))) (node (node (lf 84023517546404981246148614) (lf 9150404801462079504412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 1004413779524010034) (lf 16980091067) (lf 16980091067)) (node (lf 16644907238) (lf 6789149498030877360148) (lf 16644907238) (lf 16644907238)) (node (lf 3293511) (lf 1098992670636671032) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 1135026961187029032) (lf 121506572181645) (lf 121506572181645)) (node (lf 43435675926542) (lf 134155385569396) (lf 43435675926542) (lf 43435675926542)) (node (lf 7852679219) (lf 945870280889876500) (lf 7852679219) (lf 7852679219)) (node (lf 1116999920173121560) (lf 1062977069367787624) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 79791760605869319544422404) (lf 6420151563962208682000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 1044940126038065160) (lf 26941189316623) (lf 26941189316623)) (node (lf 16644751572) (lf 7748434226463977652232) (lf 16644751572) (lf 16644751572)) (node (lf 16846315739) (lf 8707908131370195288106) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155233932) (lf 1134990677302902808) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 1004413778718703654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 909804095509233676) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8707709977384637136946) (lf 3285391) (lf 3285391))) (node (node (lf 30788003479560) (lf 9298239962830412316700) (lf 30788003479560) (lf 30788003479560)) (node (lf 696393) (lf 1004413779926663224) (lf 696393) (lf 696393)) (node (lf 9224444023324234301610) (lf 801722100888240148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 8560199080687033729084) (lf 3309929) (lf 3309929))) (node (node (lf 1826977) (lf 954858784151896110) (lf 1826977) (lf 1826977)) (node (lf 16107839694) (lf 1099005867393450088) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867123) (lf 801731996492890150) (lf 68727597867123) (lf 68727597867123)) (lf 13086818344))) (node (node (node (lf 13624254603) (lf 954842291477217296) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 1004403881369075724) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139035) (lf 936852085713371144) (lf 138003542139035) (lf 138003542139035)) (node (lf 563017030879117372) (lf 114361557778480) (lf 563017030879117372) (lf 563017030879117372))) (node (node (lf 14161207443) (lf 9297996766251510611992) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1004423674591936554) (lf 12416639129) (lf 12416639129)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 1062963873214988338) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 963870381587218472) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575395639430) (lf 990896933999181884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 8117369114535909539860) (lf 16175194347) (lf 16175194347)) (node (lf 107212852977692) (lf 936859786455629894) (lf 107212852977692) (lf 107212852977692))) (node (node (lf 352291) (lf 9297996782744185028662) (lf 352291) (lf 352291)) (node (lf 118211795902611) (lf 8707493781512778776584) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 936849888703348774) (lf 16980549845) (lf 16980549845)) (lf 1116999921649516590))))) (node (node (node (node (node (lf 155655) (lf 954870335600754742) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1135007169977581622) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605092909203) (lf 6789068426640514777096) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 8117414160427787976742) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 1134986279256391696) (lf 13624500363) (lf 13624500363)) (node (lf 7583703057) (lf 1004413776973873164) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029675210) (lf 9002857859474782650376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 1098979471933243440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 1134990677303164952) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 105015306240048) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 7748479264659274694668) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 8560280139982768406578) (lf 3227943) (lf 3227943))) (node (node (lf 10537361547) (lf 954865381221548072) (lf 10537361547) (lf 10537361547)) (node (lf 7047028745) (lf 1098983325056270396) (lf 7047028745) (lf 7047028745)) (node (lf 16040943791) (lf 7305739396888977145876) (lf 16040943791) (lf 16040943791)) (node (lf 119859854393379) (lf 1062963874557165638) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 1006706695) (lf 117660831105096) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 9298113889528636407886) (lf 57727112241161) (lf 57727112241161)) (node (lf 522468140014780436) (lf 8707610875103090622472) (lf 522468140014780436) (lf 522468140014780436)) (node (lf 66528373276728) (lf 9003001991155533185062) (lf 66528373276728) (lf 66528373276728))) (node (node (lf 9731956875) (lf 954842291477479440) (lf 9731956875) (lf 9731956875)) (node (lf 16443187379) (lf 1004400583371014164) (lf 16443187379) (lf 16443187379)) (node (lf 8389369941) (lf 8707809033486695284744) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 114362765885488) (lf 974959) (lf 974959))) (node (node (lf 10537345173) (lf 963856087935942684) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150619963546) (lf 129755190755376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642281) (lf 1062963870664851468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277117) (lf 8117459206319666413624) (lf 3277117) (lf 3277117))) (node (node (lf 414364153013288980) (lf 963886874261880872) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 893003) (lf 1004423676739420234) (lf 893003) (lf 893003)) (node (lf 132507057856721) (lf 936857584076898324) (lf 132507057856721) (lf 132507057856721)) (node (lf 878287699444989976) (lf 8560280153176907939914) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 40133315338247) (lf 981902379597906006) (lf 40133315338247) (lf 40133315338247)) (node (lf 1400973) (lf 860288693024784392) (lf 1400973) (lf 1400973)) (node (lf 14430134471) (lf 909801896485978120) (lf 14430134471) (lf 14430134471)) (node (lf 16712016057) (lf 8560181056392919564330) (lf 16712016057) (lf 16712016057))) (node (node (lf 26389420032008) (lf 9150287705672744402968) (lf 26389420032008) (lf 26389420032008)) (node (lf 252231819058266134) (lf 1062972117538930708) (lf 252231819058266134) (lf 252231819058266134)) (node (lf 138553297944732) (lf 8559955859918876213260) (lf 138553297944732) (lf 138553297944732)) (node (lf 1827007) (lf 1062970465587003440) (lf 1827007) (lf 1827007))) (node (node (lf 12282159251) (lf 9150422815860589019164) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 1044940128856637490) (lf 16980091037) (lf 16980091037)) (node (lf 8255266891) (lf 765693303735009300) (lf 8255266891) (lf 8255266891)) (node (lf 3342675) (lf 9003002001051137835064) (lf 3342675) (lf 3342675))) (node (node (lf 8117414157133615939724) (lf 7896026214343152943150) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300559) (lf 1098993770618060882) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691)) (node (lf 107212853280796) (lf 9003002015344788996178) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 83572548509830) (lf 6420169578360718196752) (lf 83572548509830) (lf 83572548509830)) (node (lf 96218744414351) (lf 1099000913752653832) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644735128) (lf 6936804508817045258248) (lf 16644735128) (lf 16644735128)) (node (lf 9298289549712696230074) (lf 891810587452260400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1812111379) (lf 9297942723055982067736) (lf 1812111379) (lf 1812111379)) (node (lf 3825655849) (lf 1062954526560845862) (lf 3825655849) (lf 3825655849)) (node (lf 133056612319426) (lf 1098955282677366796) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227913) (lf 8117459203021131530290) (lf 3227913) (lf 3227913))) (node (node (lf 12416393367) (lf 927837185984806952) (lf 12416393367) (lf 12416393367)) (node (lf 56630687899719) (lf 990896933730746424) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 114359141793812) (lf 16175177963) (lf 16175177963)) (node (lf 3309933) (lf 1062963873886076988) (lf 3309933) (lf 3309933))) (node (node (lf 1237135) (lf 9150512897748741242926) (lf 1237135) (lf 1237135)) (node (lf 16107839632) (lf 6272523563778688778248) (lf 16107839632) (lf 16107839632)) (node (lf 13724918087124272316500) (lf 945847186716229670) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 131954482479144)))) (node (node (node (node (lf 1204359) (lf 1116999922186387510) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 9150566945342316298294) (lf 127005338427527) (lf 127005338427527)) (node (lf 8929188018558074372242) (lf 7748299118475156291592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 9002902911963730853926) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946263557) (lf 7895990169053459496976) (lf 1946263557) (lf 1946263557)) (node (lf 11289920813158002606098) (lf 1044940126306500620) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 8117459179931387346952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 945859281344233520) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182728842672787832836) (lf 9150539907251877609496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 105015977410608) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911015) (lf 9002857861673805905932) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 9003056040948131495986) (lf 3244331) (lf 3244331))) (node (node (lf 14698111123) (lf 1135009369000722472) (lf 14698111123) (lf 14698111123)) (node (lf 7181295691) (lf 1004418178912763974) (lf 7181295691) (lf 7181295691)) (node (lf 8855513644349823500462) (lf 8117396136133673811988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 107212047712272) (lf 9003002008747719229510) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 9597689991) (lf 138551552344136) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 9298239996915272777818) (lf 57728185999369) (lf 57728185999369)) (node (lf 134705007206611) (lf 7305676339897124077576) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130805) (lf 114360618188842) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222795) (lf 1134986279256653840) (lf 11745222795) (lf 11745222795)) (node (lf 2007219) (lf 891817739512496148) (lf 2007219) (lf 2007219)) (node (lf 8389369885) (lf 9003001974662858768392) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 1062960569982206000) (lf 2105583) (lf 2105583))) (node (node (lf 954848893111279762) (lf 1134992876326158364) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 68723570860061) (lf 860288695843356722) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751488355205487820840) (lf 8560280119092047478796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227973) (lf 936859785516105784) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230805) (lf 1135023662652096552) (lf 121506572230805) (lf 121506572230805)) (node (lf 893021) (lf 1062972121162809418) (lf 893021) (lf 893021)) (node (lf 1153054011731837160) (lf 8707754996888236507156) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 878304192119652376) (lf 9003056054142271029322) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 22541666164741) (lf 1080983770423492698) (lf 22541666164741) (lf 22541666164741)) (node (lf 1548429) (lf 891817738707189768) (lf 1548429) (lf 1548429)) (node (lf 14430036119) (lf 1044909887320358920) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 8560199070791429079082) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697059465) (lf 837753097467265048) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 105014500917286) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 6936723446222775697420) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 1099008059235991600) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429905047) (lf 8043735265026314502172) (lf 14429905047) (lf 14429905047)) (node (lf 4094107697) (lf 1098983324385181746) (lf 4094107697) (lf 4094107697)) (node (lf 15906726091) (lf 7453250299084138692628) (lf 15906726091) (lf 15906726091)) (node (lf 3228003) (lf 936857586761252924) (lf 3228003) (lf 3228003))) (node (node (lf 221199) (lf 837765193034842158) (lf 221199) (lf 221199)) (node (lf 113813078204559) (lf 1062970471157170268) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 8560280123490093989908) (lf 16577880275) (lf 16577880275)) (node (lf 981891931620196380) (lf 9003056064037875679324) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 1138699) (lf 8855139796094808195088) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 860280996711710732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 549489738181656602) (lf 7748461248061741924360) (lf 549489738181656602) (lf 549489738181656602)) (node (lf 68727732019261) (lf 990889780730806320) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5570256915) (lf 7822239225953552613400) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136297) (lf 105014769352746) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 8707664920497642422284) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 8117477217419641045042) (lf 3178765) (lf 3178765))) (node (node (lf 12416393365) (lf 1080959575597105192) (lf 12416393365) (lf 12416393365)) (node (lf 127008023109831) (lf 1099000916973879352) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1062930883168043028) (lf 1957999) (lf 1957999)) (node (lf 3277173) (lf 8707809062073997606972) (lf 3277173) (lf 3277173))) (node (node (lf 1826959) (lf 8043744282121173909550) (lf 1826959) (lf 1826959)) (node (lf 47834460741651) (lf 6936606350433440595976) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114419) (lf 1098969576328527910) (lf 16712114419) (lf 16712114419)) (lf 878304193596047406)))) (node (node (node (node (lf 106662426919046) (lf 954870335869190202) (lf 106662426919046) (lf 106662426919046)) (node (lf 126455515504774) (lf 9298113878533520130106) (lf 126455515504774) (lf 126455515504774)) (node (lf 6241820755) (lf 9002677715489687502856) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 990906278371622950) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 7822239221555506102288) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 1098983321835044876) (lf 16308953267) (lf 16308953267)) (node (lf 8389369947) (lf 8707773004689676255240) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 1098981670956531760) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046450943836164) (lf 9298239960631389061144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 549472143847800858) (lf 122609103093808) (lf 549472143847800858) (lf 549472143847800858)) (node (lf 9076870068535266164902) (lf 936859782563315724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 936852088934596664) (lf 3162419) (lf 3162419))) (node (node (lf 8043618171440365453450) (lf 131948912115752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 1044957722384859206) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129789829224) (lf 7305757411287486660628) (lf 62129789829224) (lf 62129789829224)) (node (lf 107212047974416) (lf 990906280787542090) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 11208351879) (lf 1080977173353726030) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1004379691844468744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443416725) (lf 8117333079141820743688) (lf 16443416725) (lf 16443416725)) (node (lf 141303956283625) (lf 6936777505910978658346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892968591) (lf 9298239956233342550032) (lf 13892968591) (lf 13892968591)) (node (lf 1515669) (lf 122609506353172) (lf 1515669) (lf 1515669)) (node (lf 8389369885) (lf 6272559594774731063308) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 127557308317744) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 8855220867485170778140) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 891817741525762098) (lf 12685107357) (lf 12685107357)) (node (lf 136355549880550) (lf 9003056020057410568204) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162439) (lf 990906279579582520) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 1135024762163740712) (lf 121506840682645) (lf 121506840682645)) (node (lf 59379802521612) (lf 120960239263836) (lf 59379802521612) (lf 59379802521612)) (node (lf 1153054011597586640) (lf 8560199058696801173524) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 963877532842246168) (lf 1044956073788506204) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 40134926082057) (lf 1135039060579942512) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 122609506254856) (lf 1433647) (lf 1433647)) (node (lf 14430150809) (lf 7305712368694143107080) (lf 14430150809) (lf 14430150809)) (node (lf 16980599019) (lf 8560280135584721895466) (lf 16980599019) (lf 16980599019))) (node (node (lf 114909770817673) (lf 963853888912687128) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 1004403883113906214) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 828739301008605196) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 7748479285549995622450) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 8855419025868775440412) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 891817741928415288) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 8560054943508725055508) (lf 16846250187) (lf 16846250187)) (node (lf 3178857) (lf 936859785784541244) (lf 3178857) (lf 3178857))) (node (node (lf 1319063) (lf 9150422825756193669166) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125265038) (lf 1062977068226936936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 9003056024455457079316) (lf 16309182643) (lf 16309182643)) (lf 107214061027368))) (node (node (node (lf 9597722763) (lf 837748699420753936) (lf 9597722763) (lf 9597722763)) (node (lf 26941189333009) (lf 860285394758287372) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439131) (lf 9002839845076273135624) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 846777889042399280) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013707411) (lf 837753098406936600) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 1004411579963850794) (lf 8120639513) (lf 8120639513)) (node (lf 7449944167) (lf 7453313345080875483148) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 945870282903142450) (lf 3195157) (lf 3195157))) (node (node (lf 6789122479188201341064) (lf 100060390408232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1035945575865442498) (lf 114362028621884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960495) (lf 7453286327881157722132) (lf 7449960495) (lf 7449960495)) (node (lf 3187075) (lf 8707908141265799938108) (lf 3187075) (lf 3187075))) (node (node (lf 10805780625) (lf 9298239972726016966702) (lf 10805780625) (lf 10805780625)) (node (lf 12470512453668838203410) (lf 7748263089678137262088) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104933028053) (lf 6936804525309719674918) (lf 139104933028053) (lf 139104933028053)) (lf 963877534318641198)))) (node (node (node (node (lf 1409392645) (lf 1116999922454822970) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1080980466318344264) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158293) (lf 6936723444023752441864) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 8560235097389424853030) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973579) (lf 837748700360425488) (lf 1140973579) (lf 1140973579)) (node (lf 133602945163411) (lf 860280997248581652) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369947) (lf 1062963870396416008) (lf 8389369947) (lf 8389369947)) (node (lf 9335178535360133824700) (lf 990900775847247920) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117108257235091) (lf 837755296490520604) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001260044443) (lf 122609640030256) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642341) (lf 8707773006888699510796) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309875) (lf 9002857885863061717048) (lf 3309875) (lf 3309875))) (node (node (lf 51129237020685) (lf 963883575726948392) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 114362766843978) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107241) (lf 8117414150532183326740) (lf 132507192107241) (lf 132507192107241)) (node (lf 981891930814890000) (lf 8117513259410799607882) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 13356032135) (lf 981901280086278228) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 860280996443275272) (lf 12550758539) (lf 12550758539)) (node (lf 65426781003847) (lf 801715503818473480) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 936849888971784234) (lf 16712114361) (lf 16712114361))) (node (node (lf 26939175837705) (lf 6862891440528599253016) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007189) (lf 1004423673115541524) (lf 2007189) (lf 2007189)) (node (lf 139103053717661) (lf 6936642381429482881036) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 1044950569250865200) (lf 2023647) (lf 2023647))) (node (node (lf 10268893331) (lf 9297978754052024352796) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021021) (lf 122609506598962) (lf 139100906021021) (lf 139100906021021)) (node (lf 16644964585) (lf 6936723450620822208532) (lf 16644964585) (lf 16644964585)) (node (lf 3342663) (lf 8560235107285029503032) (lf 3342663) (lf 3342663))) (node (node (lf 121508719730829) (lf 1117024657037197352) (lf 121508719730829) (lf 121508719730829)) (node (lf 60478441734158) (lf 990907379560972370) (lf 60478441734158) (lf 60478441734158)) (node (lf 7986896979) (lf 990906277163663380) (lf 7986896979) (lf 7986896979)) (node (lf 1135014318682636312) (lf 1099005866386817128) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 79791760605869320014209030) (lf 684626313029550096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 25841409253391) (lf 1044957718224109576) (lf 25841409253391) (lf 25841409253391)) (node (lf 14363033752) (lf 8117369107938839773192) (lf 14363033752) (lf 14363033752)) (node (lf 16846315707) (lf 9003056036550084984874) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233928) (lf 7600842268271616311320) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 122609506500646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 114358604922892) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 9002857882564526833714) (lf 3293443) (lf 3293443))) (node (node (lf 30788003463176) (lf 9298275991627431346204) (lf 30788003463176) (lf 30788003463176)) (node (lf 827477) (lf 114362028589112) (lf 827477) (lf 827477)) (node (lf 1941613) (lf 828743699055116308) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 8707773033276978577468) (lf 3342697) (lf 3342697))) (node (node (lf 1269911) (lf 981880382318772270) (lf 1269911) (lf 1269911)) (node (lf 14027440272) (lf 1099008064269221996) (lf 14027440272) (lf 14027440272)) (node (lf 68727597867109) (lf 828753594659766310) (lf 68727597867109) (lf 68727597867109)) (lf 113262784528424))) (node (node (node (lf 11476787339) (lf 963849490866176016) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 860290892316508172) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855819) (lf 7748479262460251439112) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 945857082320945200) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013756563) (lf 927825091357114392) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1044940128319766570) (lf 16711622839) (lf 16711622839)) (node (lf 7449927751) (lf 8707691942095406694412) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 1098992670234017842) (lf 3326229) (lf 3326229))) (node (node (lf 3959644171) (lf 1080963973643681832) (lf 3959644171) (lf 3959644171)) (node (lf 8486466157489704943750) (lf 1004423675799896124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 8560090972305744085012) (lf 16175194343) (lf 16175194343)) (node (lf 13086556195) (lf 8560199086184591867974) (lf 13086556195) (lf 13086556195))) (node (node (lf 417827) (lf 927841584031531062) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 9002641686692668473352) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 8117396146029278461990) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1135014320159031342))))))
set_option maxRecDepth 524288 in
private def p39344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb861a582e085c70d2c171440b86b6102a191c34906450c861a4832088270d6c209440d86b610321bec35706f9114e266845285b70d2c16d42df86960b7a1bdc35706f50dde1ab837686f30d5c1bc439f86b20e7a1d0c359074110461ad8410891f132c247448b8996122a244c4cb09111236265848c9fcf0d647f3437f86ae0dfa877c30121dd428e1ad90a2a04b0d2c81251158b0616d2889c0df006e085a137c2130432143c137511184d602cc0558064a21f008c1b0510da18a045a885c0eb218d442674286731d0d441e2c185aea20b08e4190510383ee037a880c189038143fe2f390fd86c243ee3998770a17f03a48634d419a8242fa87cc6fd0ee143de01b90f3042d43d6289850b0c9115962b284e6a02f064c80b437f807e14541bf50f3816602bc00b50f189be004410b50ef8696184c0a182dea1db35ac748819d19c143ae254810d21c543a61958352a12b425446882e912ed42561799094a1cf196425e869a881f0d6c2074d41883610946a050e5869a02ac80d50e3865643860bd81a6a1bf064c05381f0a1bb060c32890db87d611ba86cc1f702ed435e32d8322a1ab133422e50d38a1614f2868c57f0afa139a867c34b02860b6a866c2f505ee0bac46650c985ea0bdc3d44c11813207225f1d0c9182206840d18be2982330440ce8bf8a197142c29c50c998122fbc0cf8c809a430e9c1d98d209f8f374c20e8fc6a18f008c08a90c5a0e20d824c0c92d06562632207c5d7081d23ce4c088f2a16f42dc3e950c3830e025c0e050c18d9a15ac34c50bf9a8a107471050bd959610745e450bb9ae21074761440f8206103a85cc7e905e61ef2683cd07083a32fa85bc32b103d42d61ac855b09cd42ce26f801104310c961a48324a16307540ef81768e271ca4389498185e60ba44c050af83ba07ac0bb48f391e60b9c46d50ad81f21042855c01100c942a685090a4a14f133423050a580660862851c4cb099a102a850c5130a1e1b2284fc23906450a3e0ff828ea13b07cc0bb509b86b603e420750998cb60c9281fc6cd207d425e1ad840ea12b0b9c47550938ad2139a848c4fb005614cc847c05d211b1d74375c7490dd5422e3ef82f30f6542260b6806aa10f0b840a1814b00d542161ab850906f5420e2858214a1030284132432786920c9a83fc3490cb60c9a83ec1f501320372138c34d04e141ee2768532a0f309b483bc58b0b0e139a698c1fd00e208da68dcd1b20ee0e9c6985077874a346a68fc38709da0d8268dcd1f075e346a83ac1fd00ea08da399c7490e651bf63a486fca0e70be42f350718e6a1bfe39486fe9947328c20d8cae9fdf136c26e86668e1f0cac0c19043034e0d44145810705ca0b02304c5151fdd04e62b980a1060e41c413280c5018e16642cd823109fa00a403880190a8a13a411b87110e1e1d243ba86df0e9e1c1c00584d9041204e430481d30d5205e43258326a0e315cc13f80a104c541be05580dc8d43026404b86a1006e005a836c0e10de941ae82d86cb0d9141a61ab84cf099a0dfa833c6330c861b2238bc075046903863bb871681b703840ec80daa0cb139c2f6856ca0c7040c20950618dca1cb214fc0171fee0a7c16f505f80fa0e7282ec18b030e0e7282dc6570caa139a82cc0ab01bd415e03e839ea0ab3ae41d38ea69a4f41541d483a71a4d41567cd83b31a2d414e2ab839b0cba139a828c659097a1a72827c17d08e109e62b982790b350f5626780b707a9413603e83a0a09712f4824c3470d3d411e1d783b11a4d411669183b31f71410e3288183062941061a48663207f15f4364503d89960d2433286c8839717dc34d41c9839207540e5503b884a40e60748116a06f140c016836ca06b020c26f84db0486063400b46e58ef21b92819c0d300d140c62c185b2a05f196c364502d8d9a1a5a815c4d90ec21ddc3a5502982a60452397c72f0ec71dd43b150278ce617a236ec6dd0ede17a2812c61d029e0b7a811c59107c140862d2859f0d91407e20f80eb022d1bee2dd80eb07ed18de3b486fa8c5b18b431b86c8a03b16042d9501b8b0609c280cc1350c0e0b3280bc6590915405629b90138c621904364500f86b2403a808c50b05a616de01d82188b6316c435785b6a01f156c043839e9b4b403c6d282b91b09403e15e82b31b2940363318322a01703d407981f0a0031c5c3bb876a8e07400438143d58b1a0f52804c34d04dd3f56267858d07b11a860d681b5012e07c40798fd48d3f1a7c35586a09fab026c00b81ad036a3f52803c03d002d40160a182fd02ed1cf626783d48e6f1d2439e46d58daa1cda801c73720031ddc3ab470b8eee1c2a3acc14503e11d0e36e87428e7313ec1b546d98db21d6238ec6dd0e391c6636c87388e0b1c143bc87189fff1de4382426b869a09aa386c7050ef21c327fec7770e051c6e38d87750e1d3fee27e85329ff305240a680169fef052c0a380169feb132c05680a9002e100424584890aae0e7a0a0c141027e005a7f9c6590316122a7f8c0a104f6031a7f7c03f04313fb62b980a108e203141d685989fd7075c0ef81c69fd30ec41d48f309fcf061c0c583a09fcb1ac4357835706b20f627f1c3a907663cd27f0c35907520ecc7af4fdf83b207840e34fdd8d661aac0c483249fb73f6c3fd827b0f413f6e13e82870f213f6635986b11faf00dc7eac03b03e1) (ReplayFast.packedGroup 6 0xa82566c54f0ad9000e0018005046e1c6c1484a9b87b6037a535c6bb06921acc1a68a6b048e094c1278acf159a2b9c56c8a9b15aa0ae41518aeb0d322b443398309131e09d44ec4a9b94d6093c91d8ad894d72a6c91e8ad904a229ac57352438b7a03a4920828f0e3e038437e876b022a0bdc2f3524185d60ba491f4a6b876629aa839c5bd01d24904147871f01c21bf43b590730229490617682ef247f045487c85e6a47b2b5491dc34f159d2a6e567923b153629ac0ed81e305660ae41518ad903822b440ce8ad906920d3491e8249159a0c2448f8275126148f65758ad90d761acc1a68ae70d3219cc49c8275125d48ee56782bb15b20adc1a78ad4a4730c241485237870a13ec91ac02b06d948ce1c084fb20f548c6223922f8a120df2916c5c501e20fd2915c5bd0bcd48a61a5834d244f00cc10941c38ae6070a848c3db2121489632786a8a44713741bd9221880e114a8cbc5d5232d487e327867ca38b005c87991c49fdb09fc7f645f18be241da90ec57304fe166a8cdc0a523351d0e3a184d8a4371ab435e85aea433181409b8444a42f028c1df500783e203f48035215814e02a400b5213830e0614908c063002d0c560bd864f062941fe19e907ea41f186c171520d892a0e347cb520b8c1604ec1665209895e06a2903c1370c0a110a750c3831d414816197917aa40718a43538596a4033fdc00b829505bd47fe0be8499035147f617891a4a3f7053c22951f98c0a189a8fbc18503813ea668d83a907663ea207ec10101fa07c28fac401098d47ce1fc8464a3e312ac256849512b147be25584ad119147b61ec83dca3d704b40e051e9895612b42528954a3cf003403551e583120cdc0e051e3869206240f851e183120c9a8efc65f0cc6139a8eec58d016e0f5a8e4c13b2391468e19f91a2a3b719448a651d9811a03128d6c1892359475e059820b04e1047e08f8016a3ab04dc0e951cd8b1a47328e9d11f07c109e6326867c838709fc2cc413984f204e2091c1850246070a8e8d0f304e1473e1ad83590911473605b8270a39706240e251c98c160b2a8e3c18f03e1471611d9008a387074c18a813105160b7a8e0c6d90e99447e05b911ea37f1b7c388519986924662032d0c900c946f60f080dea37715ac2d9415f821a057a8dcc0a701b946de08681a4a36b07cc0e351b3814603128d8c6cd0ad640c28d7c6b7229d46b611c907ea3571c7436d51a9820e056a8c1c17b2305469e0c28187002d460e1979182a34b04d40ae51a3831241fa8d0c6ad0d6a1a72670cce1074a33728cfc6150d9146761c6919b8af60efa8ccc65f064a465e2e886c884c715ec13151959fce0f628c3c189230d464e01a8066a3230ec41d48eaaa31f08e48a781e120fd46360bd832b0351462e1988352a2bf0cbc8af5189814209ec062508184721aac357832703c2453a13cc285014215cc13c9081044e031a09cc27f0271461e11c914f230b1adc19351838c9e0c5a3acc4cd0eb1460608d8016a2ff02740e79134a2fb014c0ae517b82f606a28bcc053019145de0f38176a2eb19448b9c38d08e145c611e855ca2df3fdc170516d814a0f028b5c665091d45a604a8016a2cf123c24683f9099145961b291638c16458609d8444a2bf05ec257915d811a06a28adc1f701b145661438352a2af050c16f515584f60d4a8a9c0a901bd4546055914f847240228a6c18308e1452e055907ca293050c17051478066085a8a2c50b042d450e0ba806ca283160405685b522360f5a89fc18b091944f62b883bea27714541be44a382fa128c89cc64d08e144de0f98129038544d618b8231201144ce0559008a26302ac890512f8ae244b61b283c0a25705940f8512986ca0e22893d0c900d144960be864d21b5448e05582392243160c804511f8b1a4022132c57b04c9447628590a4a237142429e51198c9a11ba88bc13702b9441639986e0a1bf1c4c38050c9805e00c40f850b98dbe1b8284fc10702ed42462c083d6a10f0034032507989e643fa829c64d209d411e138901b0b1614e2822c58304d940fe33d84ef0cf904e61a481389feb029c7fa470f89321c3a14fc34b053d3fb624a8feca0770d2c8435019869a41e268fc385212123ce17890188ef7411c8224779869244123bbc4cb21bd1dd600e8d1e8edf195c81f4769a19242e23aac34d213d1d4e86688f28e2f152438b474986b2414a394c0232075072e36581ca851b07fc146423383fa08ca11bc1fd046d08d60fe8234841307ec104420783f6081a148c1ff0521002e394800a8ddb1ca437647218e521c8209ec74902791b7e3a486de8e8b1d243a247518ed21dba393c7690e4d194e3ba86528e2b1dd438a46f18eea1bc2391c7790e451d2e3bb874a8da71ddc36947418eee1d02329c77b0ca513663a884d88e9f1d3c26c474d8e9a13623a5c74b09b11c063aa84d88dc31d4c26c413d8e0204f2005c6e100151b7e36f800a8db71b6c00546d78dae002a369c6d30015405e2659016a1af0d2486b509986924262856c35b215941d62a49074a0bb0d6482e505f86b2417a831c5d720c541361ac904ca0af0d6482b501b869a406a806c34920193fce25e8ff284db0d341364273869a09ca1ecc4cf07b1121e265848687470d641d1439d86b20e721cdc35907350f4e26783d287a3133c1e843d7899e0f5a16ec34b05b9)) (q (ReplayFast.packedGroup 6 0xe9c1bb8b5f07862d6a3b6d2570552437c15782ad152e2b443b68aad069e2a823b6c6b30abe1aec34c927d0eda03ac2dd84250046076c0f18a7f038234c43b587710e821bf41fb901f08d206842638a8a8edb091c3b68af5069e2bba3b6c0eb0b76109401186e70eda2c3c10e825924820d2c1a689608edb15140758425004619cc698834f0ee21db437e8763022a158c0ab85911482498458c527d96f20d3c58e525785460aa41578b8724ae2db2830c15720c1495e1a78b2aa1bf437c1518b6b05522e0c1a78b26a1bf094c86f82a314f5437e1548a7f069e29ca830c387218d2a5e27984f1055e2a5c1298bdea04f004c04d4d31883e16ec8134bc786920d349324bc18836179a5d8c6230bcd2e6e1c08b109683016c846853080070c240014b3b89f614c2535c5cb212d1b9e535834b069a420c3734b3785d20bdc5024aff89c2090a560c63b0a6d2ace8308360947318842f34719803a0d84830805a8e27169c1f346e794d62b04373927d2452492c1a5834d042608549268025001a003c26d84dd09ea1c4c5238a450e320adc15c8a3914ca008c074842515661cee0a990c68e270d241a6834b042a136c109800d048613d426e800f004a493456086e724fa48a49258719003a2cdc39d8b4115662f0426b85c517362d5c5798aa916da2d8c15e8b5306122bfc39f86d50e261cac698907506c229ec5ad8423167641325cdc349069a0d2c10a84db0426003412184f509ba003c012924b05720acc5648b9b160a2e1c5e3830915fe1cfc36a87130e5634c483a8361152e2ec4211904d08e62f4a57fc6bb03c60dac1b683b9087a0e7c57f4bc183fe0d241a6834b042a136c109800d048613d4012924b17820d8439586d501c21d2c86f82b905662b245828b8701d248e286fc349069a090c5ab8af306d615241dc839f16b52f060ff8349069a0d2c10a84db0426003412184f509ba003c012924b082a2f045ab8af31552108c20e8b6716c6425c2088473087a2d6c1b685490e6e1b825e0c41503fe0d241a6834b042a136c109800d048613d426e800f05720acc5648b05170e108c20e830917a62f1c5ca841108e62ec2559cb4103fe0d241a68243069616f45e082b3060a188487f8415084a108420d8aad157a2ae4208847315662a7c1848b949783176c1a4834d04862d5c5798aa905821094128836124ae1caa5a0c1ff06920d3412182b7057e0aec5ab8af316da2d4c2de8309172a2d6c1cf83a107721ce439f86d50e421cac148836101e210845b18b3b88e62d9a39dc1ff003a492c914871906920d341a5821509b6084c006824309ea00940f481db02a61cec5ab8af302ee0afc15d8b6d16a616f41848b9516b60e7c1dc87390e7e1bb402e822d16151cee0a9924b24521c641a6834b042a084c0068025056e0ae4159873b155e49b45cd473b83fe00741a484db069a090c27a8b3b153e2ab456483090b7a2d040788ab9172a2acc1cf83a108e60ee455e8739084219d436e873a972b152486f907496830d241a68243153e07fc148871f0e6e1b7c1b5807507720e7c5594b3b82a60d2407490c7084a2c145c38309130a08b41aa4b37803a492c91486e70e320d241a6834b042a136c109800d048613d426e800f004a4934560927d0d76078c59b8b2f15e20adc15c81fd154a2d3c21283610e561b541b5836d077210f41cf8b3b0a9201d43a586d307e62d0457fd097082610a42464ac18dce49f4914924b0d660d2c360834d05ca084c10a924d004a003426d84f515fe2cdc522801d045e2b0468f815302ae1d4c5278aa495830b940f481db0696188c8668ac1169d2bfe1a4834d04861c6457f801d045e2e541a58976972b0ba402e86ed0ebe0bac83d4aff947e2bfc51a8a41172a09441a78a4a972b0ecc5304aff86921b143598253049e16bc5308a4b14821654184822b13152b0615f8176949f0afc324471987020e1c52746e7a4fe2bfc9258b95245229741c1802b003a07b40ed871917ae09441298b81151e2c9406c8071017e2f0402d86e70de202440ce8ac1056e4a061a78b6897832a3c9148a5d017e2e041a481db03c608a49268b69168e0adc1848ac1038206744344719a4fa49fc57f81fd24962e549148a5d070600ac1a5834d0a8a084c10a924d001a136c27a8b47074e2ea41cf83a107720dac38c874d0b8a0ebc5e08473179549fe92e8ba904920e9c5eb527d89da13cc2788bdb17ae0ae493e824915fd49f627684f317b6492c5ca922914ba0e0c00e84d316d229740f4834903b60d2c15782bd057e2d1c5c08ac102ee0c240ab80e911d20a44173871f0dd649aa93dc4db0ad949e62ff927789c215b2505c2e7141549d62a79056a4e71a442ff52718b7a1d442f3526f88e6102a936c425217d49ae015805c8ddf1bbc0485269817e01c4048524d86920d2c1a68213042a003c92652678056055c02e526580f6090a931c4db09ea415c1dc836aa4c3034c1f3525f87721ce292ec349069a496e2ad8087048549662ca8530a4af13ec36a874b0e7215242a283b9073e2eb292ad1c10a65494e2a2874aa4a3136c1cf524f86960d34841524d89ba0a827f6c1830ca23fb2925c34b069a492628a803f0435491e2a7904ca48b019c91ec00d013548ee1e1900e95d711cc8264ae7888e2b6601a837c95ab172c2ff4ad186920d2c567c1030bae) (q (ReplayFast.packedGroup 6 0x2dfa1d5cabf16ba10e451c86c30d721ac40f285af075627cc24a8a8d17a2093c123859516fe2bf41938a19069e0c2459849f38d8607bc2658a2f0b2a2a54123900913e50eae26584cf14ea2ca459183ab20be2c5a55fcabf16ba2b1c21c8a690996133c82f83ab15692d7621c8b5d04a629a25aecb5d04a62a325aec3a525760aec51c86b90d621afc2658ba716ea0afc15b869b176619245ae86750c461254518502388564b22572c0f10b8a1c0221cc43925762b925a4c42f25912b961d98a3909da28e421c8ac725ca2f1496e8b0315ca408c26584cf073615040108b490e560d8420d92ee969307f45a452c384b20a22811c4cd099e13f427d92c296931d2c2e285bb169a0ac45f04ae5a59a0e045cc4ac3886a2b0a21ccb49204610e42ed843515c94bd61ee8ba0a5e303c414844399692408c1d992ef075210e45d94b8985762e22977c2bf17c14b660cc84c295232a4439652d389fa00a41138206a5872e641bf8ae8a4670e1c1c08b8d17b2295a87cc4cd02ea1192811c3a915692f7626684cf09fa13ec54e837f15612d261d88b48979b028c0634b31855a0adc5984bc3806601aa5ddc4cd099e2bb41bf8b9c9757133c38c85310176408a5a4c3a9174d2b9635886bf25a64bba561c4cd02da117a548c6d90a5928e651c923325e12a0626584cf20bd0dae016850306d528e626684cb17ba4b0c2798bab074a0ea45e68a9114724b6426184c1033206f43348ac30046297c5e1835b20c6428c5a485b921f1297e2dd92c5203d28e69618bab074a2f345ee84f31502054c266841508522f0c2dd8a3925ea2b0c9618bab074a2f345dd8a5f08522f0c0758bdd0b76007420a84f30ed61dc43b987410e660fdc1b0839507062b9297ad2c317560e9421a8bcc97774b0c5d58bbb099e0ea454892f381a60f7a834c40d2146003c26e9068a5e32a040a992ef899a117a5cbc64908c92b965728b96a5db132c975d01f0bd210fe0cc843ea5d304dc0ad4a81a5862eac1d38a8095cb1334267837f06f22b9401281fb00154b9e01486d2a5b3109420d92d915854b4e0b7864921a92f6626684cf25652a065ec8a8124674b0c5d58433074a2f325ecca8125d22f3421a8bd88dbb1b743984bd9a5ce2a445ee8ac325d22f3454084cb099e2eec1ef92d30cd202642634a81899a132c5ec8bc306b6418c54090a325922d2456185b917ba4bac87cc4cb084a13042618669033213cc2f490f90e512f669738a9109962f645ee85bb25d22f3426084c30cd206640de84f308362b0c01192c502312f665ec923325d74ba45e65233899648ca974d2c3074a2eaa21cc691099610e426052b783ba079426584c3256e0702973d2c307522eaa972c4cd0996133c1ce839b00264b8e270841293e709f44f952e185761a7296fc4cb09814b7626584cf25b7021c2ad83a2887f19a426343bb887e0eec35452d995022f0a51cca3908c94b5e2198698a5ab0d1434c52d3882a10a45e1802309e603ac2dd92c6a5a3188423252cf899a132c96052cd899a132c267837706f2136c00683a2a597133423252c7822a4b1687c85e884c7029413152c38996133c82f92bb15220ecc5ec52bf81760f9295ac7510eb54ac626684cb01c603ac0748a8914f2175c20952338d221302540c4cd09964b12527ca9125622a0495a84ed03d61ac435f8a4f003a008c51b8a69258605b415f82ad14fa192416f8752949f2a4495f92b115024ad427692c714fa293c1b087350e5a1bfc36c92330c42188c54c82bf055e29a453c80e9218e045c0a981a1214e10cc5464a4f8d621afc20a92cb14d24b3452790a6a59b4b2c5348415099a132c15f811d1532103420d8a88a5971054212841d15322a24964c5cb21454b1e9588a81256a13b496152bfa5622a0495a84ed257e4b0c53e52c581f21032961c2b705720a8c5348a9914f2008c21292878b7a03a41b0872b0e6a1cc407086ff250d4b061ad9062a5634ac496092bf845629d2958d2b509da4ac439686d924664afc960c2b314f94906298924100b54afe31182bd15314af6541837f14d94ac695d92b1151a4adc20a843506c2008c53452bb8996133c95cc54f07354ade265869509814ad626684cf070e0e0451b8a83256700d41bc523389da1334267923315060dfc53684fd0a660e1c1bc8035146d4ac61d283b1150d46463328195064d33868c88ce08b87170c3278290a27700fc89d52af8bc2189a956c339213140be366902ea55741b41485259845a4962954c02d040d4a9e323853c8de718dc37952a5a4fa1d1438f52a38cb2121a950c54f073d4a7e26d8216a53b156c1d0529b817e3b3a94cc6450d914a5e233928b0d9e1b2294ac17302ce07c2949c5951ac94a46260818b09914a3e26084c9251b062c247528b88ce184422f528989f60e14015836aa3f713ec1c285328e8f1d1c37f81148e2b18748fd4707847e06441904289840e0a2438a8706a50f1d44942c2910e520cbc2f4466b8cd61aa2941c013048549fe1d38a92a4fb03c42e283f6a4af0024148524184fe081a91cc7510ec9437e2e292388e030a44390870096c713842ff4b5781d2008c08a906d051d2a5e2848ae6919b055c466476da1be0ab454b8ad10dce07ec15482a324ae1db45548b6314f62d4c21285bb01d6091c6988af30ed615143a0874b07ea13d4281843d16ae) (ReplayFast.packedGroup 6 0xf745da46c789f212845cb80230e76408c5b2863f0d8e2b4c87c8a5895a70e0427683610e5a1b64268802b045a2eac5da46c7a0462c7a250c4a109f20e042768519145e1cec01180eb06c21cac07082af057a094c1238b4d170a437c58144a185720ed425086c7045e08ac56e46c7876a1b1c0f781eb0d7e2c341168ad314912b7636381ef03d61afc5218ad380660abc1238af6894313e41c084ed076a134428c8a2f0e76008c1b087350e5a1bb436c85310b2a2c6c5869267148600cc81943b58a3228bc59c8ae1076a17145698add055e2bb21dacadd15da0ed439d84f9070214645bf84ed06c21cd437f872b0e822ce45708b2909960fdc863811702a6066425090a715c617e42624add876a1cec27c83810a322dfc27683610e621d4459c8ae1165216ec86385e702a64af21dac73b09f20e0428c8b7f09da0d8439887510e6a1bfc59c8ae1076a2b8c2198aed0b764bb21dac4cb099e0e9456e92bb20be2ba41da8a6c96731cec27c851909da2dfc1c084cd09960d6c8318ad316522ce42158aed0b7a431c92990fe9673133422e92c92146188457685b921fd2ca626684cb01d603a457092c115a52b6e11c907e8e77146456d8415020e1334265873b084a42f4576840d2146003c26e8b388e77105408381eb099a1afc2658425217a2bb41ad906321461cec16f84dd21492b6e20e8415020e13e436181eb03ca1afc9648ae109da008c15c8adb15af00cc56b4adb96ca041c52c90af214e08bc0ab86211a3d2b5e15782df020a42cc8e28212947b006c93349f383821a64262473b8d62133435f90af0c92118227cc4ed09f22b5c5ee842b15ae2f7426784cd0e760dfc27c841513e628f43ba87310ea21cd428c8a2f20d210a45714ad789f210544f98a3d0a3228bc5948ad716e62d7256bc2af07d21cec1ab84f9082a27cc51e87750e621d4439a86ff0a3228bc00d810709962eec21d8adb25d51cee27c841513e628f43ba87310ea21cd41c38519145e2ca439d9069172610a45ee8b7316ba431c4f98a3d0a3228bc0ab82a315ad2dce3ba872b0e8203848308b72a0d32eec37f8415020e1334265849108760d6c8318adb16ba1ca425785e88e7713e420a89f3147a0e1c28c8a2f0e76055c15c8ad68e772ca486344f98a3228bc27c89f3147a1dd439686d9070e41a426884cd0e761184310907b045a2c4a39dc9f3147a0e1c28c8a2f16521cea834c519145e4b345dd906913e628f408387750e5a1b6497090a7057242ba970c9f3147a0e1c26886210c7e41ec1178ad6a0d341a420e8bdca0d313342659068a59b176c35886bf0a32435432484cd0606117a95ec621214d494e310815308c92dce2e2828f24160fd2594c0eb01d22ca45ee85d716b927ce5ec89f305720af456b8b73069e2c4a594c4cd0996038c075841317b927ce5ec89f295b7133426585bb0b7a2f748318b5c93e72b6c01989f324a62b5a4f9c519145e041c56d8bbb09d61ac435f82e50c46192459482c1259e2f742dd841f0bce27cc3b54b298d8e07bc0f586bf0552091457bc2df04dd27ce3118519145e041c26881dd03ca2ca457b92bd13e607041298b9896534b74124824717162e641d68b28a57b2dcc35c81e5064e26041158b12a05316ec07584ed004610742f3877100d61bf481452b5883e179a5eac17500d52d7626684cf16b92ce610c82fd05fe1182598c1a10cea297a268c4fb09fa2e5c268841509f3109420e8bbb25922f72268cb9709f613f459882e509f2134426a84cd099e2f545dd863f256a2ce41bf8bd9147a4b341538ad296732e5c01184d1166213ec27e8bd5177618fc95a83610e56038417284f909aa13d456d92bd214a28f496682a716714b3601183610e56038407490c7051e055416652bd85860b3c59c80e9051d4ad627d84fd16620e1c87c8a3c97ab13ec27e8b3109ea13342678bd5070e0ddc51e925395b605d45e14bd5972e13ec27e8b3109a2135427a84cd099e2f541bb8ada97ab008c87f84cd099e0dfc5ea82a316712f5601183610e560384074828f11e6431a5aecb3906fe2b4a598c4fd09f62b5c2668b5d259e2cc451e8b97020e42bc5ee80eb17a92f7626684cf15c20dfc5c74b978a3228ba598c6b1099a1afc28c8b31172e2cc45c4c4cd08ca17ec22f4b3196ba4b3c27d8bd9171e2cc45ee841d171203ac27e8ad702a6045437e877124a60abc5dd525389a213545d84b3182da2cc25c4c51916ff008c5174b5d89fa13ec5ae8adb03d61afc16f84f5214a2dfc5c48bdd09f613f456b8b5d167203a42668a3d17ab117c268841520c12d7627a8b5c971307ac35f82df09f613f427a90af17b2429456d4b7f8a320eae08383aa96bb13342678376947b13342678a5106fe28f2598c4cd166210dc22f4b318a321ac426686bf172d2b5e26684cf16b20dfc56b4b29899a133c95e4b239ffa1b8a39fc6ed0e7d28be1d58a2f1646094c5634b238756133c51784cb20be0e9c55a4aa795764b04553452f8bce4ad42974afd886a130a1d5c3ab145e06f426584c3086a0eaa55fc699098d29d62d783dc945f10e453482b714fa293c54a8a390d861ac435f8a75045616bc2ca82bf0c922a6431189be93e707f4274925287571ae43588b5d157e4b8455f8b5d07560afc4f98be117aa19dc5c449f393e619c433a82bb170927ce5e886730576)))) (q (q (ReplayFast.packedGroup 6 0x255e256849512ad4ff62aa8242a7f72cd41ee53f983ea026406c53f78a1a0dda983c1d7260d4fd6054814b00814fce1a185f321814ee60eb93b8a7e309541928242a763137c9d853ef8aa60e7a7c7cfcf07023e3a7c6c3831f194fb605683dca7d7131c21d53e98d6e1abc86084330d394f9e36286c327cb01e403b81f0a7c700e41bd534b8c0a0d949a58444a78705049e18016a7c3100c22953df825611729eecfb707023e0a8dec1d523794f6e14992ad27b3077c16f53d78aa6415a9eac013025d4f4e219842917b94ede0eb93b6a7a305f40e953cf895a06a29e6c03102a14f2e2c192f6964704d44798b2323f94f2625681a4a78f17cc2ec530d8a1a4c329e2c5050a754e86254810d00a64e840e681a6a78704740bb53c18a324d6a9c7c2fd271d4efe20185d8a77b181c31353bb85be0b740a58216a773079c06f53b783ce03729dac14508b94ece08381a4a763138c2c753af83fe2b929d6c32d06a14eae0c4833727530a4c19252d58d6e1abc96a53a785521a629d2c5050a6d2c362c48b0c88db11b41df53a385360c929d0c10d02b14e7e09d9308a73b0624956539b85721a629ccc52526b54e5e1ff84868e0b1c141484b2396464bf29cac35b0bae139a9c9c29705bd4e4617e9156a717182c09d86b70d7a4e2a9c7c29722ad4e36086815aa717110c8e483e9051617629c4c6050c51322664483871efd4e1e9b985b0a70b02e40f85383891e077c2294c8b826a322a9c0c0a522590c4e3278312a6ff0bdc1a8537d8852123a9bac46526ea119a9bdc3930e954de679c937787023c8a9bac3f90e29444e8a39112a27f12f489f53738b020f7a9b8c29310ed4dbe14990249ca70e1c729536d829e0b8a9b5c48f085213229b4c13b08852c8e591815a92fb04d409b897ca6cf00ac91b873f00b54d9669286231a514d8e5fa83871a494d861f58442a6bf188c0ae535d82ea19229adc2eb25f94d6614992aca6af04d481c46d780b61b9436b5355851640e29a9c48d090e063c84b535186ca4d3e3028444a69b04d40ad534b83a20f029a4c3dd16994d1e2928596a68b00ac8468b3aa687402c0a85341863207c299fc60705e218a299ec0ff03e14cee7f18cff074e33da99cc6770ce63d1a8f9d1f308cd4cde0ca818d08214cd63ab8ffd25514cce0a782e09f2332c41c18f90a553140c954533188761172997cc6d07063c8a996cfad075234d2995c33106a14ca61ee80daa64f03f42085325895e06aa991d2af007e16345c25321887a119298fc46708ca10a4229531d85d625fa98dcf3b0b2a3ce260ed31b18e6088460e531b845a087c700531991b20ba44bf53179e920e1c63a52d38062114a957c03f042d1c0e27e92d30e0614c2659c607255d324e649838119654c5601e844f06f92c8e00d8b22a6272d546eb4dc39b8616546e0531187c22d32815d02b0ac54c3e019803105c51c363868206a61b0f24985c03f06f54c261b28444a60f079c06c508da11a016a3a7c6510d51194e329874ea60b03f42095303878a403a980cb350156163a97fc43308cd4bf63038628a5f70a940e052f9806a421297bc58d07b94bce1e483dca5df02ac1354d038c8e14fa379c3a71a0502463798090a5db07540f080d8a5d73ec41d48d38a5c300741c38b2380524b4c591805aa59b07d40e052c9878a415a95ec5bd20f1499e01a837aa4b316f40748290a4a707d406c524181d22932911c0290e561cd43968ffd0dda1b64920522184fe14c286ec18502093fd60f08ff494bf107c52f506189da418214fc4e5053d2ec62758bb09663124c86e441988322cc28e3c4e924b146b624b8278a15348a4854519d8a0a2e4a39dc4ed0e7540be1a4902ea30f02948ce51758676461a89ac18322e9449624e9124a1ff18549104315865e0c5286fc33d23591c5e0fe8716a12302b48484ff389963fca85ec1d503c20372705c4fb09fa382a853c473074141fe01a9088a0d318ec86950638a0a141c36450398c0e0b2a819c2392321408e03d807720113e2600980d50376026a645c05705da05725eec6bd0d6e17648684bbb89be14da5d5c03d06f12e5e007814924452e4e2a584e6970b14341bd4b7f807207c25aac421084a373a5a6cb5516992dce7c483811f7d2d7627e820696ab0e1c1c18f84969b32741c08c8a96730e1c1c18e0c966b133c05681f08f6f1edc2734b29875e0e9c7ad4b1b8ab6021c25e83a0961b16142734af784fe2b8e05080c495c3028c2b883c095bb021423d83a095af07dc3bb921115a7132c8e34a7d82f2078489a4a7985060d52526c5bd051d1cee1c0910e8d8f1d041fa44a181d603a45a14439899e4bca1dac4a10d8e10e415e83b509f20e042768519145e1cec01180eb06c21cac39a80e10dfe29f41578b3515a629e21dac2bd08720b9436384a109f20e042769023076a1b0c0f581e50d7e146451781070e76008c0758add06c21cd437f8ad7149a2b4c51b4add803a13e41c084ed0e762acc9334a7d81d6171486382ed051d10e62508439057229f221cc6c709f20e0427685190872007c39d80eb06c21cd437f82b9057a2d54569c19d022d1b1e25090231512146421c801f09f20e04276873b06c21cd437f801f057a0abc5bd8b43033a40e2250c4f9204612845cb873b00461b1c58f838109da0d8439686d909a2133c11585310b22) (q (ReplayFast.packedGroup 6 0x15ec8b64b978c2a2e5a999c617271d44fe32c913ea593187499952af8a2a4aba87fc553259105260a490fea00f0d5c803470183fe1c02a89d3792a23278473e550f86b654361ab9490aa0f0d0ca8394ab8d6e1abc28294ff29561a62a83c34313922e4ca349506aa1733f41c08cf4aa133a0c1c08e78aa0f1adc35786bd292e119c232869b0852541603592d3806a4b4aa81c6bd28f251b48a494e0a6031b1485e930101b940a6112852b20515386a708a0585ea2812991c50f264528161738a04aa030f245c254ff8b3e4f12487c2f305ea243aa7ece850766335aa7dcf3b076633e2a7cc3b119f14e6e06985b0939327249cd54f7801e01aa4e4c56b13924e6aa7ac849109e0fac42054af81fe065aa2ed45d20ed528e01a8b84a94342b425e940e93932e4c0ba82e5054601ac1248b9300661af498792ef1726010ca508355050609d4a5189c9026a2392a50c35529b64694a6c549386aa2786a49828304ea27829f0d3e12941529e01994ba9a2f0e9468b5483810a12040cb493393a20cac4994fc99f9210746eb546da0de52ea87ec4f30046109487e85eaa17752bca3690baa7d3108c2108d7093d309d414189e8a05337ac6f78d3b2052379a5c9d4a7172653cca7a946929e21adc1a194dd27d2520aa7ad4a7172653c49cd54f38b46036aa78c5a101b553761a190c0a99b0bac4bd49b5934626d49c08970a9530a8c171498982fa05ec4c44b93a94e2e4c0fb86c529b94f8613a828306a224dc19589d4a5e702ac06c4b9386861adc35794a9278a0d0ca5386b70d5e1af4a4b869b172651a406d930725e64c7a5c9c6b70d5e0d0ca4b869b05ca53341ee858d0b124f842148355293a2e4c15193c6a7c30d0ca4b94cd07ba1624056858d25e61adc357869b294e1af4a77949d260e4fe49f08b92a9df0b941aa54ed8a1e0852a75c6bd055e0b7aa74c2392879539e40e832b0fa15286a508354a9cb0cac1a854e392ea0cac48e54e193320bac4bb54df93320bdc46854dd81b64bb498393faa9b7236413e88caa9b3258413e897ea9af0a4c86b4bfb98823a0c1138dde97cb2fec1128be4a9ab53546588225184d535611782231c514e9e35b86af055e4e9a9cdc6b70d5e0acc9cd458f8a1a0f242c754d3870e2fb2a68c56f0d7a16644df931d05ee452446c54cf9d060e1c6204bf197e20e045fd4f93870e0e0c7c94a298a5614a45145017a02e4a82a66d4a701b5532e2498928a993108483c50b9805a42e2970c25925c1531e0a090d8a98b25a413e89aaa21713cc88554c381d613cc20d90c69b1b365420d8d8ca98303ac20e90c6a97f106c83c54bd8fd20bac3ec54bb8a1e085aa5cc01d20f152de216940ea5c3089c9704f41884a10747a054b58b7616f462e4c0fa96a303c20d8c16a96b109420e8ca8a967114c23054b18862503aa57c425217552b62dd85e8a95717e429e5481a9023122a54c699292f17f4a4b54a78d6e1abc12983430d3217e42fe82b929070afca415477868651daa52c2fd02864362a51c28304ea057447254a186a2527c13e891b0656258aa4fc98b065624aaa4ed49d050609d43fd549d8fce09f43eb549b8e2a1192a4ccc49070e3adaa4bc5f908cd5256229845e9d433a84627838118893a861c38ea0a927259413e8996a923119c22e814508a5523e35b86af0d3217cc868531da63a26faa46cc6d070e3ce2a45c82b20ed522631f84669ca7394c619548798fa0e1c7b254858046109483c548388ce07dc9da54378bae50daa40c3831d3551fe40f880128fb0bac1aa547b9cf20e0c6204ea39d460e0c62853e188be4f8426154799d360e0475b54778d6e1abc34c85f316194e0e362875908ee4e0a9dad3b502ed51d607e840ca84b14942cd4a1ba84a286aa39c41b1b8d51c60be8499034d4f1e35b86bd278d51be2298464a84b0bdca12546d883635a2a35c0f7025d344e1c18d12a8d31abc35e94678bf21922a32c46707fa1192a31c23928c3062419d8326a8bf127c89a545d868608e414d90d6a2970f748a5545b81f21762a2cc3430d6e1abc34c94238be641daa01c18f2805507e281941e9437508c3de494794360cb419889469437257c1958a1aa8af0ffc264545587523cba828c34720a1514e0ef81e701120502a28c553078a0e6aa09c6c50d861554121941300fe07c2a20c28728813ea62f084a70cf5346e68d83b11f514f3e04693cea89f33e405f8c6ca89b05f48ea544b805a0822a24c43508cd511e09681c8a88b158490f4f159e3a0e9c78a5443865a0cc4434544184f627daa1fc54b0ad950f619a8326a8771adc3578253049e1a62a0bd417002d50e635b93f321a150de0818410a86b0e0c63b5433824e4272a18c6b70d7a0cd49ecc29327b20c92a17c27b0f5550b61b88040a857225413e88b69133181444c52f18b7a4bc2a14c341024207029c1c6b70d7a4e0aa13c3811675509617587aca8470ba4407542182061c52a0fc02d0511507619589cea83712bc90f5419866a0a4c38352fb83124bec19254178d8a1b0c07d933c847f08fc04454159e920ecc67e541381064ff2a08c561268d4ec61ab93b0a81f03e4097540da656245a163c135058d25061968940a8173d9c2ca8f64a81315848d65403a806123aa03c5610cf94ec61ac93b1280b02b41e95403891a10042645401815201029ffc4fb238d) (ReplayFast.packedGroup 6 0xe72b0cc25912d1585e23c94eaac2b086484180372011584e2e5961188e61042b07c63b2175550e3099542ac1b0a4c877560b85d209f41aa560985d24692b03c283050e221ab02c5a70ad9580e2708410a33f13348cf560189ba14f2affc3db201d57f68cb82a0a47f16ec075923eabf7063c2008488abf338b473183091ced57de19a9032abeb04d40e955f383be0c928b9c49522e557c630b829705c557be11182270c5157b63108466a747197c9d155eb89da0e1c38c55e9a9da420c2da55e785020bd41aa4f41883a364a6c6cf411b19578eaf18d28abcb50dc38a557181e255c2af1c3b31f8157861d98fbca94f1af4a5382e0abbf153c1d0538384ea4e0aaeec6b506494d0e9a181f0973f0ea45cf55db8d6a114aa2ad45519f1576627884ed09e63f4a48ac2f31229575e1798918abab138c2b655d389b614daae8c141242607c299ec34b028e4cf4ae7c61305bd573614a82daab97469c0e055c9a1a216baae3c19d1261571631d853cab870bf48a453818af64e02ae0c52b05de4bf29c1c2e70406377a66cd3831972068466c420989fa0b1411285330eae3ff40708209000e0a3a5e8c1fd00e21b4a5d3c43b08bd2a36ae08ba715022a3495d83b317a15706ae083a91519570612983a717a142e60fd90b8ab7f02fc5a055bd899a133cad74f0581d6107c1fbc5bb07ed360e7828d83083635ea782c425083a3c12addc18f02091c363868234ab734abc05b9560ab6f12bc33d55b583ea02640e355b3a1a216d2ad8d50320f956be2848376ab5b18ec88d55ab855e0c92ad4c6cf0d9a17faad3c3d12b361cf2ad2d59707ad56761cb959cab470bac99555a1832a1994192559f8a122b62acec35909cd56161ac9584ab3707841e7848eab330f441e986bd2b2f079c229559583c2123aac9c659091d56460c9818f002d45ae0ca916aab1f197433084e6ab1b02b41eb558b810a0e821e6c6bd079a114aac4c5070c2a139aac3c447085211cc85384e1081556162a784e6ab071d143b85581806a01aaabfc00f025d55f61e793e2aaf710c4856557980fa005aabbc229000155d622c806aaae71b5491b55718b8a0a3aab7c01900b555b61989158a07319cc277856281cb03940749038aad700cc03455698696184c36455678ace139a94ec087253955961ed80ab2036558601f9560aac714d42734fd78c22192210dcfd70435558628a837aaabf136c29e555d801a02bc10c901a8b9f174c2e786c8aab7185436485d308a55566950900f015e4022aabd0850a124f8c01f901aaaab142c10c55538c8e446aaa8c5c90b8e1b22aa7c12121e55536367903084cb0294132554b866251c2aa4c56b0b611836307860d09cd551e36585f921cd159636785650c1a17b43245545860614faaa1c301229155061438354aa7f15ac883439987320f62030c6cb0d2d017e17b835480030184000805eaa7b13cc39485bd258954eea99896f04f6220aa9cd50f132554de28886c8aa6b418c29b5435a86a3cb2a99c28704fa21caa98d13b04e216349fb418782360d3487981f1030e4602a97c01721e600cc138552d9f921094989552b910a0a1c4df55298682049c0e45527828605da993d3271b81549635e82e0aa473ad42118d66aa43137429b551f89ba4f8a9f4d3e91d9210946b5551d80d200bc01a83d6aa370df401c873caa3300d40345513870e3132a87c9ad0a4a26aa5cdcb9b16493afe75f841d1ad9541e75e841d1ad5540e0ec81e1013250a490a54eb8aae0e6aa68c4bf0d3d532e35b86ab0b5d522e2fc947786861a7aa34c6b70d5616ca1dac53520b504661da8a3882271b3c2da40058232001408954598a1214ea5a0c02b0b2a13a411684fb070a2d029f0c91b04fa24aa560c50515814ec6196891ea74f4a4496684c8a707067c0d18d60a64f0e046d3531b930a0cac490495d865a2572134c269294d40a625494ca97273b141c08e9e939308741158e08936b541c5c98165136a1abc35b834320521a642f985fd0d3a2724a55946900c607dc36286c30d7a09549d385552636033ca8081f108ba524456e9383264d4c6e06e90bd0156029c9f8530182822b5a4dad31b1726034c04a8343295640a49cd80cb0d5e1adc34c85f3139251a4a83806303ee1b14361856f0d7a05940f8930127c242a4a70947928b24ec4a3b80170202114c4da5459939240a41a194ab0d5e1adc34c85fd28d21af4a879458a7c31abc35b834329d61a62980d37926014c6e8148b9306ae51dca5153019cfa4c6ca4589e0a5ef07dc0939213038140a64e486bd2a0e2e4c97b94a722924c040b6834301a6018c2b4856b0abe52aca34856f07ba0f142c493e129c240a4a8c821d045633441d48e12a05352aca3494e10abe338434882c1272a51b481494d0a8db338c1d48eaca7c34c042b583dd0b120f144e4950717264bdc0fb86c50d86033c0b281f102da0d0c06980632a0215a4a55946d2a12527490984e70be60b0414d93e0a8db278466b83a91cf54bde980856b25ed4c06a838b930ad215ac2af89c9068652aca34806303ee1af40b28253260251b428682e12a0526d670c89b505d65362a81c1f701ba02aca36856f2a265384a8195191c3308741158e18aa334c749a3951784fa25c2698c4ef1a6154560de94b0a7e719549f953938b3e4e929c7c61727254d5e1789356a2db))) (q (ReplayFast.packedGroup 6 0x1e6c12680a101461fd488f8830acef0d5c1ad8135026e59aab3ac65103060d5c1ad86b50d6e4534b3781d3026204dc229883cacdf0d5c1ac809d07b20e344185669ace21ed4422966f102e0cb4b3483509fab02dc7ea567385160a4c9ab8806acdf59c43da95b52cdd59c60f98127038959be3cd96692cde041c0e281d906aa09ec8ba87f4acdf0d5c1ad92e9107a1c549a68806acd30bcc3f053bd9fd607240e38107024e07d43da879b277a205cb3482e505ee0ba442188072cdb0a4cae7566986ae0d6c974883d08a61ad4a31835504f61fd2684c3591a114ef68e7883f06b24ef4b3488451a13125c68483a91eb559a69de81c703ea1e6c0e481270f6a3f7c8e7883f2cd217e49bf8842a77b071c0fa879b0392049c3da8fdf239e20fc1ab835b065a2114b3485db0bf2210c17b93bd23f259ae4038715107959a6328818306ae0d6434f856b108245cc7f688311faa1fd2b31c4dd0a6a5722b2fc61305ba43d49dd5651830a04840e255d18ba6102aabac5610b3129f6196864f14f9545e0f991e2aa1f56e4804495f92be0be446454d9865a3ea2346c68d006a546405594d9239a2e1413854d9869a00d40359519015654c40fb875906ae5584304911f13ae0bf40419200a69f1b2423f8bd8a5331a2c34186c8945707c4515831f2532573a8b3c2ff2b9d1a3601a868d00d12f662e7841095a709ec4b249f9a23616d24fac27b12c51a3601a868d00d527c6995892093bf0a4c17149db87b616c24ebc5110c3a2b6211fc191047d255e5eb83b3151d1a3601a895729461a34aba85b507b60dec28892b3028a16bc06781f715a62f64021836306ae27d413a89d705ea27c43ac8ad70d9205e4325912b13b645cc4ef49f18dce08840ba8b6893af157c4f3856b13f212ac4f8834913ae4586196921e93e305140fb875915ae1b240bc89f10c9645ca4fad4a32aea16d41ed92b306c6458422b89f4a2c30d744b2916d132127d64ce916d12d1255e569804306c62784a8789f522ce255c1a594d908ae181c8b0965092af0d8c0218ad313c227d48b383890a4a25bc8b689a1015a07dc5ec803506ae57444ab875903e25944098934e92af05e4ac891a70322255c4dc951727c157460fb95d1002e050498093e103e2255c4dc8179031a545e4c5918d0ca20ea42385167aa2e26fa4fac28304ea27d4895c52b07111a36569804306c61abc35991670d1a0254895950f0196034c39e83572602413426d845715b1543ea8789e0a2574abc04a80990196034c0fb9575006a0d5c959916926021d6407f936d02ea115c261894f1e6e3edc70b8ef904560b14a6c468da2ce2b4c36889e103ee2f6401a804306c60d5cb2f80cf07ba0f0cb31837d2a1e1acc89590352b2259a4343868b0d1a04ac0ba843b25820b02b34cd1b0d1e0952b31d16715a62784021836308ae543e1c4835d13d2543a4a7c495095a12944a7565fa2ce2b4c4f081f7006a010c1b180dd015a4acc1bd84db02ea115c1c4964928aa0d74115950eac3302b41ed80dca2cf55d49cd86cd0d6607dc01a835722ce16c406783db25660dec0a2875909b62b5c8d3839b098e346a8b3c1750d560d5c0fb92af2aea4e6c2d480dd242a58643668035015a0dec26d96492c964acc85e91670d5a40ec01a81f701ba02b41bd84db2c924acc5cb93b7217a157caba8ad3255e422422b84470bfe041414c965f2cc609d412889331431597ea2a94e1069e0d74b2f561983ee55d49cd85a901ba0d5c90a90bd28514e6e129939aaaeb2b4c88d4bad87660ea45d64ad395a600d403589e12aea116c1ae89e8aaf31b2c32485f708bd55d656989e106ba116ca624bc78a22184456c4bb988ea199a569cad307b659925d2c3b107522e9257cc4ab094a26ba569c03515a61b3ca5185b50a1255d456c4ad3a8b25994056803506ae2784ac0845903ee116c0b2837d01ba136c286957922d21cf41d08ad30dce2ee45e38af906ba0884b0c566788fe10eab32c0352aea4acab31d52d04423502a51c581294559862a5854d0d91597e4d791ad135159769958864aaf3004cabc5385a7ca4e12b2dd191098d595e1419656acb3263419689c2916f0a0445b4551a0ee139c2a89008a6830d040e44a2b85ae4d02430c86111b125464a8932b14553d8e35585d894333d8c1d88d0492bb152c2a89132928b25744a2833114312576195895cac8f47349f796469e5f0e9c7975647a01e09b2abcc03506ae005cabc964690c30a04430565790b60a1c46c552b8b96104245ad52b05060a0445a48b191620a044d55655a39a403ab29c2b304a959464d9827d12d557861dc900e9a4b5784692564f8d9e56cab26c275050222328fad1f50991592ea0184c6ac5b1384b164891850609d41408890ac9302b4053839eac8f01dc39e56458b7a0a42b21c2211bf9590604b93d4ac7f0bac43a563d8d5a1af42da52578612495c11b563ba55e182488f902506fd58e6348856cac6f02ac1385635815a16041ed873cac67028c8975631828616da104c5bd041143168628004a6db18749b6562f88e650dab16c23d203158ae15c82af20490fce01586d50da60fcc91b562985760952b09c42f2c25589e06b8171210d5896219862f08b94a7e1d0961d253d56fe00c95beac47168c9e256218aae11e41d0561f87865582b0ed29d223e0e72b0dc081078e) (q (ReplayFast.packedGroup 6 0x201438a883284c30d5c1ad969c840f0d5c1ad81d32bea04dcb5a880e83031efc09982b50f7a12bc0cc835906b606043c59691011a1ebc8b587b9098e05f49d9843a83030d5c0c087b32d1242443d587b10f7615cca084181895e0d641ad90530f7245ac3d7832f240a460c90f944504620eb43dd919b22621eaa099c7bf056a0d6c09987bd0f4e04b421d849109761ee432681810f660e348c3913522721eac3d781cf227a1eec10391230f15081eaf387a883035a243de835706b20d6c23287150f5a181c354856f07b202740f081d9015a1e2c0c0942f0189060604596a882670d5c1ad81332642212c38a880f105a322c3f441338f7e0ad41ab835b2936286c20a835706b6081c21d8491030247f40ae87c30f0204c40e68137026612ec404880b08a6193489c91190c021aa41c982610c4e18a427b83f50bbe1d0a103c107025a056c09a87c2830306041308207026a181c9ab933f11e6056c31381ff01d213ac11384fd0052006c80f86f51ffa03843a58b5d0efa15dc91242078302098420a835b0f8604b421d84910976202c10380eb0036045c37a86370e821cc41fa92190e764e22130c5bf0bba189a103c35706b20d6c0ad92e902620734404913908a60e3440186bd100a014c1ec80ad0f2506061ab835b0302056c09a87c3025a36a41c18802830310541ad8107003610ec10380e7022e1bd407082611b8e060c0c0877d0f021b4c02488028efb181c9ab96450c4d09861ac835b22d612ec3e2877d0f8605fc97388f2840f124400d841506b20d6c88c8dc722d612ec3e283bb0f86489431493572bea23cc13084f701d2009c1138207022e1bf43844dc790164cfc1c388288f7f1efc42c835706b6119438a8811105e47f46d5c387267d0ad615a88590f7e176c6d582f90fd536ae1ab835b0c4e47e4337c6072d610ad62ed82b5086636ac337835906b60cc499584af0cf60bdc325864d090e1ee26d5c35906b61f4c19884af0cf6192c326848710a119be33787a697830d5c1ad87ed0e2a1fda572c35706b61f8c38a87d88cdf0eec17b862687770d5c1ad86050c0e5a6215ac2b50bb610cc2559673020e0d040e48c11011619bc3dc878b0c9a19ec33c83bb038a07648c4832d0f5645d43d7466f820e0d040e4808b182259cc33781c515ca076442887a31782462419687fd1b3b45d440f466face6062433796d495cb0d040e4808b18225a1c1ab835b038a076417b835123f2189c196860108a620643ce917523121fda337c35916520eee0c4967307760cb440d43bb82f20e9c89c42b588660ad409683bb09560d046cf45c3908e1c5440543bb855e0ca40e4835906b612ac6e38db51afa091c2e296cb1aa90ad62ed841506b610dc1dd832905560ad433796971b8e35f4078867b0c9a4a942e1466f86ae0d641ad91cf090e077c35a864b08a60b7cadb87cd0f861e9c3e9860505e2189a1ddc35706b20d6c3378d991b2e36746cf84af2d2a473c24381df03c21ad432586b708a60f643e683bb0f9119beb7096972dc60c1c1ab8dab06b236d41ad8dc70bb619bc33c86a30c9a214431387e505f21ee2337c66f0a8613c41578d7d03fe2b9427f85010d515b8eb4b85db065a1f1440d817d034a0eccb6a56e186b20d6c8b5832d06621f12b6fce7b074e3a12b6ec5c52d955b6e1ab83592db30f741f396d7815a0f62b6ac6792da7193c326881aada309f42cd56cf811a2bda829c38d20a52f06326867a8ee70794364476985ca433cb6687688e4313cc2de95710e421dcc5e056cd8c260b72b65c0f10e370c24148871b20e95b2617387ecad8f062419056c5936a44cab61c7e306ca1f7aaf9c29305ba0b6c35a95f2aae755cc39556c18ae615c441c96bfad121ff2b5ec5610fd5512e281944aad771ad434c56b98a3216bab5bc08b01855ad638a884aad67180435a86250bb65372688c3831a215ac6408871510995abe3d591fd0fd95ab629e85aeab2f565c1ec559386b20d6cac956ab8bfa1a7ab54c34123d55a9e1ab83592cf15a5eb4a96970fa95a9622f928b08a55a8eb4483dcad431f6c8b587e4ad3f0d641ad881322d620a2b4ec7930e2a1e727c2c7a10f2e14943cc801106ae0f947c28b4d06ca019c22b879cad370e9c7cb56998f861c543e656978932214a951c35906b64a8ab4ac4af092e1f3ab49c23904a95a460469204ad1f0f7c693568d825a10eab45c4952269487e197921ead1316341ab8359016e0f62b43c1df03ae07127e1cfc3050209d43c84fc38f1e09ec3eb4f8b86ae0d6c7e183811f1610746d54fc39f8610746e756859e860e1c638568386ae0d64b40c58107b159fe008806aacfb119c1ab835b09be051422986ad0d7a049c0e4853d2cf7094c2d756798b020f42b3bc35d0f6959d635a9490ace7062c8e7566f8962126c42947b58f6a1f2ab34c6b707b14ef614385989a130d6468d47b5a77a1ed40c5883f0312205c32881e102f20d5c1ac8d1b0abe3424422856b108245cc41883d90ade16342cc827d0fe934261968d08a77b1ed40c5883f0312205c0f08179277a02643cd53bd8ca24ef48b98830a77b0d5c1ac83d90b1a16043fa8fed10811ed6b3887b5277a59a4b378817255a59cc8d1824d0d3d59ce2fc9673108559be8e7883f092a473c41f8651030659c43da96692cee4ef4b3a81d3229a59bc35789b50d3a) (ReplayFast.packedGroup 6 0x2cc427b86070ad61e26354935b0ade5ae22bdc3eb26d10f4630286072cd50c3e2b8857309ee5a245e0426384c609fe072835706b20d6c18787fd04fe21044278b3110920f9cacc427f861e1ff4b44827f0ca25a24103835706b215ec354856f07ce0f422bdc6050c0e2f047f6826084ff1fe43cf827f0ae62bdc1d98598861f207cb45884f0f3e0a1c90b87890b31098e3f487fd04c65a2c42787cf21d20a0c3f242638fd21ff441682630ae215ec3fd4263840e5a2c42787f90b861aa413e8353061e098a41cc27d28f9170e1ab835b0c0a181c2e1482d8fd2452a40fc6a50ae2213c0c191728ffb081c0728831106e20d4598865109ee181c35482eb26b6164c1aa47e981ca0d5c1ad87d390b21af4a4847cd936a21623ded675090f0d641ad848f2522121a3d1c0e506ae0d6cb3a4789875a46ca363d00323f5177e20d8dc4856b3f1420d8fd0840f20b4072835d108504ce64783811955039607286c70f460ad43de8133103e21442ef87e90f9a20e405187890ffa437c10387d28f9b0394b4487fd0f13039436387a30266177c3f4865b06521e2409c88550bfa43022efc6c701ca212c2ef87cc9097039436387a301461f3607282b50f7a04cc40f885106ae0d6c1a88a1b0e2a1f34425944d0fa51fa607281330f9a42da236c9b52c6d081e0be8206856b0394099882d09be1b1c3d182b50d9a15ac3f4853d00aa441c7f887fc856b039436387a308da20b422b884b10aa2eecb609633277a166c2ef80c7018a0eb4021838505691b1e07287e901ca04cc41684df0d8e14f442a87b98d9a1df62b58603936a16ba236c0e509be04cc41687e90a7a1b1c13a885508da1ff21dec3df26f103961de80e508ae04cc26f87e30a7a0bd41aa8a7904ea21243fb846d8d9a54fa072c3bd0266207c1ab835906b6119438a846d0f72180c68680e5017658d45918dab1f090396366835706b61c5433484151f3a04d417888f302b607ec014801b07be4d5c99f82f1099a5a0c2c08ffd013a07b436486012bea189c07285bd09d617a43b580e10da605fc3be4f9d9006014c3c94d0d82660ef41ab835b08ca1c5423687b90c0647f4686879307be5a247f896ae9a1b207c8fe880b06b258d46864f85901634364028495230e44d45e091231001180e1ab835b08ca1c5430187ad0f621ea429582ef0c511ee626f853d02665524236c35706b6119438a83bd0266207c1ac8bbb1f3a566423680bb103e0d5c1ac835b16462d340218d0d0f72180c3dd87b30a4a15c47da8f9908d61aa2686c81f06b247f4405880d1a1a2012591c7b11006208c09a82f10c0e23cc99f91fd02b657bc00d8b2326ce45b2236c01106ae019c7c28b4d0f6220ac4148803104604d430385710146074c23686a89ffb0d5c1ac835b0d6a1adcacb4f9d82660f9c4da96da9b8f286c1aa4d0da41a0e3489e84331f3207449af8f9c991313b439d84fb22091f2632d85fd29b90ef63e483bd02664c8400a84df191212fc219809b1a1a1b342b5853d1b3a0d64b474d9d8b0216ba686c35706b22eec1f38b4d16e605d49bc93650c460ea47cc4c8982664c841ad85fd025610ea3e4c3bd0f2e579c3ee43bda64204cc40f835b0bfa1f3409589b50876124442c8d0d19121f243e3838d26a20d940e883bc9a1b21640fb8605105220d41b2939f10164014021912b0fc932260be89b5191245cc89a91870d4a4d2c3f89151102532264da8859104626d442c83430e1e205432d915129ba1fcc41b827d0a4a2d762b9859a90b30d5c1ac96d6903f12e495147cd897e0d6c2fe968c8f8b07d404c92f28f5f15ac34e466f86ae0d6c302866e8c07139427184df06ae0d6c30286070f6e1c543d641338c0620bc30188590266115c42686050fd61d0e29582f50c51180e0998457025600443d781f30e86180c3f187e90fca19343ee87c500d240143ec91650fbe5a241758fc306a91f163ee87e30c0a07cc3e687dd0fc618143e287d902860bf440787df26a207348b9480f86ae0d64b449635280a529cb6d47c586ae0d643e247cd86ae0d6480287d90f8b1aa49cf856f2dae1f7a301c13308ae04ac301884b105a1b1c42a87c506a20d54196828104ea207c3d191230ff91f160f9801106ae0b94173880f2a4e010c034909110720d94894916d04561ff41a980ab065a3672363c52905065b042cd46038266137c3e2852b0a7a0bd40cc84570256054c20a860305fa18a49c486071011180e1ad8f3f1b2203ac002862927121bd430186c68f8b0bd409981f30256579c1a88797065a02648f288128f5f04cc3d787c70f821f4c22b87cd0a560bd49c447af866204cc22b87af105a212c3f487c510725a243fe827506a51f169958353045608a489447af8266115c09584af0f4e1f8c3ee932b06a652f417281430f5e1e3c86c80430f7e1f7c9a591290d4a188c33d47bf86ae5a24848949c8f5f4cac1728011017655b40348fc322be1f9c0bb85830fb607648a747a785ea4caa3a1c4bb2ce5177e3d1883901425afa17cc33723950ad61ab8359191106067f08d0c82670d641ad82b50f7e04cc0cc81810bbe45ac263843b020e552c17c88508bbf06043df8133095e1054198932b26fe207c32785dda40a0c54871867b207e023e047924285f30d5c1ad82f902b64ba409a85c285f30be43f245bf865e438227bc35706b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc2f086a9018a096c72d427984f2106c1d48d32856b098cb4181e10a3e0ad42a385938cb60cf4860454784c60d5c848968901da03941ad87950fde117438a827b28fd147eb4181e70b02133c076820706ae0d6c3008605205e114c40c42b581ca176c10380ed06ae0d6c31382eb05ea147c15a88008a3f4d643ec433f84c603b410380e50a3e205441a85470986130432d833f0bb64eac40283bb8c0e0eea19fc65b067e43022a3c2070272151c41d85e10c9a1d3a2a3c0ed102a098c366865b06721eba28fc20708d6098c076838d0b86206c328880b0a8e147c3e785930cb61b3419c869b0bb60eea2c9c2072b46214a28fc0ed0a3e206a2a3c80b01da206c10385c301ca130c260939d05164d6c17582c906aa08843f2451f8312127e19d967088d70394233426384c604e41ae882a861f3fa467d427986b20d6c7cf83a91a55098e13c826301da03941ab835b28fe0ad638a845c84f3098c09c820701ca0d641ad916b04f20c3c235849f0d220ad4261939d054e0ac41758e7b074e3d0224fc46b061e0d6c1ac916b0272081c07290bb09864e7415282eb1d0e106c73f446b861e0d6c1ac916b01ca1302187c35b06b245ac09c80e509ca0c3c2ff966f0a390c3e1ac8ce102720d6c28f8339094a127ca83824d0562435a13cc263027209e4187846b0a3f129428ec35b09373b2420d8ebc88d704e41ad90bb06b245ac07284c3087a03940938460861f0d6c1ac916b0272039427285ff08d6196c15a83eb10164eac3e784c30966127a15ac35906b63aa41d38ec084f30d6c1ac916b04c604e4072835704f2196c15a846b061e1c549d588470936130c24fc3590a350c3e187849e8a373b1c1d38eaa893f098c1039425100511ae27280e5067204e41ac835b24e6338412691a321ae535c3e182b10966541a15ac27904c60ad42af830f0b310ad609c835b2176196c0728357056a202419c86990d5a114c0b18dc6856b196c1ad835922d60ce49d584c30d3d09e61318139040e0394272835706b617fcaea96b10bc21584767426384c60d6c30080e52a19098e076835906b6098c8b582830fb5098e131834304c60a1c3d1827d0a3a0ad409c84a5040e039424f82791eea176c1a78626856b081c13180ed0272129413e82870cd20d641ad87890c4a189c28f85930a360d3c35482b51ed63d6c23585c10a8e1e1c32942b581ca13941ac835b098649cc15a8f611ee2437c23587f88f13098c13e828701ca1e2424fc49f09851e262ed826301ca0d5c1ad869b0d5a52423c2c6b50d3514762ca82070a3a176c312451d8abe098c07283430d3e130c143827d093f0ad486f949c856b03b43ca882d0fdd098e103813901ca13941ac835b0bfe5754131916b2cde130413c85950c520cd41a7851c84f30d6c15a426389ca03942ff8207027203b41ac8821095617842b08fb11fa21d3c260864b090d04e607280ed102e09e4422826310820d6c1ac916b107e1e141ab833d093e1fd48c3813910621f4c3cd449f81ca03b440b8279108a098c420849f06b60d648b584c3067a20fcb44918f106248344da83e2893f127c86f87f4893f0cfc1ad835922d620fc3c29187027220c43e6879a84c70394076881704f2211432d835b06b245ac366833d0ad6430434e85db0986081c07280ed102e196c13193ab100e0eee175862684ff26d42d9427981ca03b440b866904fe0d6c1ac916b107e127c26083bb066209e21ddc0e501da0eec40b427f86b60d648b5883f093e19a42af84c11a3609fc1ddc7cb06761ed213fc08b02fa0cc40d440ed81da03941dd827f0f960d5c1ad83410f6a1ef4260474f89560e9c33c427f840e0fc413f466f9a424baa328c35706b61c54072845c87e3193ca6c427f81da0d5c1ad827f0e2a213407288450e9e2cc4429427f8ca20ca407683bb0faa0fc4103866f01ca21143a7885316622134354856f0f1220ec42c84c12cfa09fa3c4c49322691d3e07683bb0faa03941ab835906b659d4946465181da2044103852185d60d421f8c35906b6192c328928d10a50eee1f8832f02f6506c904855f01160eea1f8c0ed01ca14843c082070cde214c3a7856f226a20ec42c832b07e11e0625b84b310891d0e75087dc8a4303b4072835706b61ef228ec35909ef2ca47af83a51ee90fc600a819901360eec2af80ed02f64f3ca0d87a4877703940768199034f132468440ed81da0d6c951849107760fc40d3959303c2075407284df06ae0374a48853d0d5a1af4b6d846f8ad616ba1f8c08b23190eee076835b1fe6081c3e083bb0e861f1a0d3c0ed06b63fcc10381a70f1a579c3e041a781da4a8c248959302f20cac1f88107034d0fc619583f1002a03b41ad8ff30136081c237835105ea1e3a237c35b011a0d0c68343f181da564c0bc80e50f360cac9e743d186b20d6c7cf841d1b69098e10380e506ae0d6c1e84261850e0a0c3c740ed84c603b42b586cd040e03941ab835b2922117435e87150b5e4f0440540ed81da098a09ec09b04a903b60728495030619441ab8359229a44d41c984f72d1258d4b41809d03a603b441287f50f3609ec7f8918900860eb42b58ea281db19440c1846f01da1b3410380e506ae0d6c59883f10ad61174a4884670e2a18040a987890f02200c1308bc12d6614742908ff10dc2011c09e44f78ca21b3410380e51062) (q (ReplayFast.packedGroup 6 0x3b422d81810a3e0d5c1ad84411062138ca40947902da583a271c01507b911060c0851f002a0d5c1b283dd1d35005607280ed08b60d6c22c81810a3e0d5c00a96a7290251e40b6863b217620c441e83651d35005600a81a781ca03b422d851f07be5a240d3879b0fea3fc402a87e0834f0d7428f401581da039422d81810a3e0b941ab83530652005404c80d31d4218ec0d387e10f960b9c1958807102e050cb3641a781ca03b422d81a70992130c32c94dc834f0394076845b0302147cb3b84a90a3900560c08353065203b40fb80e508b6147c172801509c60d5c2208ea1260e4bcc31d85a704aa090ca198593034d11060c0835306520d5c84880ed01ca116c1ad84590a3e004402190890882146431d90bb106244a441e444181da0394367845b08821df49d3444181ca03b422d81810a3e0d5c5c98cd92ced03b60c0851f0022137c1ab806b01da14ec75040ed86ae147c008806b0302520407280ed0f520b9c3d686130a3e0d5c1ad871508be17ec17286cf0c92138c26f84e50f6e0044035818106b2169c751844100aa1e2c84887b306ca0e9c74c444186ae147c0c08ea306b20e9c62343eb8c2611aa1e0c1810a3e0d5c1ad8c4b07063a720c0c1810a3e03b42e0968905ca03941a7835906b60a043d487df08b2116c05196c30fc61f848b287d90c260f0435386a5088a11040e683eb23865a820c0c0e50302147c2e0968901da1e2c3c7879908b208ac11491290f3917067e181818a3e03b407287bf03020c4422c85c10fc6189e3ef8625a7021f5a2e0c18121e2039407683112a8609d4b6443118f5209d43d541818f7e147c07684e509c6137c1ab835b03021ea43d9822b04520b9c1c487ad06ca17020c0c2e503020394188913325de1af435790b30c920abc877431183021efc072845903ee116c055834d069e147c11882390c4a1f8c3ef87e10fb62cc43f284cb22ca1f648778143051607c40bc83108c4b0d3c1ac822b048a09247ae83a71eed060607284df0a7644c40fb80ab0302553412680dc8303137c29d9131069e169c123824503020d647f086f28b8720348b288488b831c543db4547979a208cb448ff10fe1147e28f80110f2e01a43ee828101ca03b43d882e505ce200c8778143052650cc40990e90f8d147e28f87dd05ce200a28fc0e50c260d5c1ad871501da0b9426f87b1104e1f748779543051643c422d8293104a204c1e8882b0a760a0c2358353065a20ba1e8c81301ca44c411883d1105e17e4a6e8659166220a21e8c32d06250e36a18915081db0f4428f8591071a03b40a982e501ca137c1ab835b05861c54309845f0bf60bcc29d8ae50fba1f6c23586490fd61abc196864f10b20d4c845949d22fe44ba28fc35706b60f4438a82c3093e0e34076815305e61f9c57287dd0fb6424409b96c321164e043eb80ab0b064c249fc86a30d4e1f041e0832b22fd127e0a9967e890f3f5c22f446b8d96519a1e8c2e905e61f621c6c38d05e61e3c02987dc871b0e34008815300ce137c1ab83d10a765274179874287a30e34878801102a6019c17280e506ae0d6c17482f31f861f643ee8c450e2a081cb6181e72d050e36008815300ce03b41ab968905d20bcc84587db15ca1e3c3ee80a306ca014c622834f18f20d043e0817b23a90d7e28180eb21710cfe35b869a84c70e1c72340ed85d20bcc3ec80e504c60bcc17280ed2cda0a4c09881df06b60d648b587e527a21f0419b877881db0bcc18380ec856b5a243ef426385e60ba41319689056a028c3ef42b5856a0ba417982630f265a24402835b06b245ac40581cf067e0e3424a91391d4e20441a783391ead0cfe89196a2856b054c17482f304c65a240e7835b06b245ac17280e50c264f6c84587eb0fca19348b9426385ca03941318613067e4f6c15a433f813a0d5c1ac80a101460d7c3f942b584c60b9419f82b50fae0274b4180a50fbd0d7ea1883d8867f1ffc3d280a506be20ea15ac26305ca0cfc15a87fb014a20dc1afd43110b10cfe0728613013a0d5c1ac8fdb0f220d4c05283290f3259a49ec42b5839e0d6c1ac916b056a1fe424b913928120e342b0834f0fe616642b78858856b09f413cc5732ae9098e1ac87ed014202943c988052c6a2164406856f136a09f42cc85611021081e30982e082731ab434d40eda1e21f6c149876881cb04e42528279027203b410380e509ca0d641ad82630bfe0cfc26084c922d6121c410864b0bc219e47d28d21083a06f46dd426384c60ad41a180e506ae0d6cb3a90c0867f0d641ad8f9f08363eaa15ac27902720ad415f83d0856b1a4c348866904f20d641ad833f1eb23e8c1ac835b04f20ecc68c813906ba0d7c131859101da005415a809b03320ccc39387650ac615141238e4c867f04e41ae835f0d261a44334827904c61644076801506b2107415f8d991b720ecc66082b50136066419987270eca158c2a282471a9d0ad607680e50132130c234969e84f304e42528279056a0d6c1ac916b1fe6564c32c84cb04c60d0c86085db0ad6078c3668207002a138c19f82430b06441c36485190c02189219fc2630ad61b3400a84df04aa026c4da96ac856b0d6c13c80e506ae1ef213cc263067e5a0c0f0809d06ae4244b44846b027203b410380e509ca0054271835b056a17fc26094910c0209e4045809b093e2084b6987950486) (ReplayFast.packedGroup 6 0x4a40e245c3882a10422e0ce6b061238ba2bdc01103ee15ec031921122d246e22bdc01101b6440c05491688aef0044a2e4575acaa4bba2a3c0112b610e3e2c693ee86d716f41c1850309e6007401481fb058a512c3848fff0e6e1bac3a6836b00b615d41c792168a3f111c89d44e5804613cc83944e3815a2a6a26fc62f0c721b2224fc1bd088701f404d43f38056140c10f92c287a344ec4eb91488783160ca5343bd8c1e145a1c8c45b09810d6e2c083598d9e191c2da43579d4e0e9475a43118642199a185c0110cbe198cab14301a96a31942e28ca8859b140c85c42b599b243b2132c08d01850986448953a8407123c24486590991069e492932b135d05fe0a7861d263d046666e83b31d5d03964588287050621f2026d65710c100561c183811905004600a801104c20e4200ac011002a0a0c1c840158722005415a804d002100561c883b9002a127c008859109be0d5c29d93490fb901362c8949c802b00442c8949d01560ee40088591002a039426f835707ba0134b3f83030a764de43ee404d809a440c3d840ef89e60d82026c17f01ca0d5c0218b4d0c8e0e0c1e04011834e046402680ef0722080c3d080e510561efc41b8011077a11642e1401180222f5408c804d01de069c1c882030022137c10c87a1293a4bbc3df82472651080e10184e30f2e004403483df02fd080e072801109be086400a83572122439413a87f10fda1fcc8d2831108b245943fb41a781de01340d382810a8d069e00880bb00d203bc0728357034e191c1408ea0834f013400880bb00d205fc26f801506ae0d646348c6b070231cc29d85a7074e31d20bfc01501ca0d5c5a6864718d903be02681190fce1f641c880ef0fba039422c87e322ca138c3ef40ef8f5204d400a815c809b004408c84df043203941ab81a708b2116c10187e70fba1f643f187e1009a42448728626809b04ec30587dd0efe00541ac835b0f1e459402680470fbe5a24b4187d7013a078425281d3088a110c2bd82cb059a03bc28183ed0fca45ac24795930fb6192c3f5830b02fe489436f903f0aee1b82101c1a70022046426f821904060c04132879705020e4600a835484cb00541c8821f06a9080e0d3811904060994180c30301c9099600884df04320d5c021801504ca0e4410f947a8407010c008811909be08641ab882b0a762ce410f8ea0834f046400a835706b20c0410183bd04ca0e0c79083c1034e169c2724391802a0d5c1c18df884cb004426f821921ca1f7440193830fe1080e18080110232137c10c80e506ae18fc323851f10561f743d8880321ca013c3f8820304ca38341168de284cb20ac87287f106ae424441181191006080c3c183910232200c10180e50c420d6c13283d11c3d0996101822d04c90e46072862106b20d6c70a8e211c560e3c1c884fb09da14b43ab83f30e95147e07286470022046426f821906ae147c84890e5167217043ef87d727021f8c22a835d0fc1170602b87ab04061eb228fc7bb00ae1f9a08cc0e505fe0462180c3010f52147c3d844e386b25a24b1a8fc286030c043cb80510fb90c0602b80530f1d046608c8301077b1f9c3dd80150022137c1ab882b00d614ec02b82aa86030464072835706b61c5427183bd040e43c4b4483008a3f01543c543bd83ce5a0c1ab835b0e2a0c06855801506ae147c18087a90f1e1f74b6183bc860300541ab82810f3a1e2c3cc83010f2d147e855801506ae51ec62087970fba01443d844e382320d5c1ad8715002201ac271845f01ca1b3c309801506b2147c06d85fb0c92169c99d451f81ca081c28e90f089c70044035835721220d6c38a813103ce4c1c271851d848e44c2272c3a71e55138e27187e30fbe18943ee44e3802201ac00a93f909c61ec441188270fe21f1c1a8815b014a066c8ea44e3802a0d5ca3d831100ae0572180c0570601110600e83d18b7652fa1e0c01506ae3c8a1dec05318d10c061b28c68855731a41c08c72834f00541ab818187060e1c794411983020aac08c80e50602050cb36943310261f1c19581a68233039422d82ab104a0d5c1ad8715104e550c87885830c260c04877814304020a2c1a58015002205c40b680691b1a44c4055863b023228ac1e842ab81ca550c878968908b60c04877814304020d5c1ad8715069600540088441077a05c403480ab2cda0f046c6863b02320aac2fc81f1252259dc3c08f8a878300541ab8359106220f41e08365013233d41d48f20877b1104072954321e2116c180814321b24274b4480e5002a0d5c1ad966d0782363431d83bc878300541e0444181ca0ab487743c18f96539440b418190560604072830106ae0d6c38a83c1002a03941ab835b08b605b442094f51b1a3c9431d83811e7d0f06072835906b645ac40e81a706520cb419588572a8e1f420d3c01506a1060600a835102860394180966d2866539a076c60b0af5005600a80e501da116c1ad84590302147c1ab83590882138c75083c10a32069c42c80ad27f215bc2cd94f50fa245ac874881c834f060428f835709c6069ca4044e3802a137c29d80ed02ca110407281810a3e0b941ab947909c6033c42c880f1fca1af42b7864909ca16642cd85290bf25af2272c0150fce0b9c40644e38a3e06041ab81a728f1110600a80e501da11640c0851f0882212441985710b3614a43f1444181ca))) (q (ReplayFast.packedGroup 6 0x282e84a89f397860b82268c2e50c42133422f8647082a28e451784d109da008c1b0872d0db241ec53c852c93af133c0ee92f908722a0c1ee85a707662e6246bc6d50e561cea429c033228921360ee805b15862a32425c6c30d62133c95d8a74908b137429d44398872077241ec19909891bae02d8a8d29822ed45a492cf177a079459f43ab899a132c55341e589e649b20eec3ab03ca1bac0ee883d14922dbc02d8a8d0d62133435f8429086a11945b28aab0c4219242dd95bd290a0e0c5ac46eb83ba10541d581e500b62a3435886bf0dd610a421a884b108a1924ade884d04522cb4310885315762ac42dd838320f1214e310822909e6206458f484d87561afc0f286b1108a1924ade81dd0c42213402d8a8d086a212c214883d082a133426788d711a62344429836515622e3c279923e92832adc5de910b1769215e27990c6909b077402d8a8d086a212c21486eb107a10541d581e5099a055c4268a2f157656f42dd894115611bae1d581e50d621afc3758649108b20f496546eb907a133423283ab14ce016c54681dd085229642dd95bd14a210d442584150c42215c42286eb0b4e298c1d383b314a62a0451b494187064b4483c48b18b7a0b149209001176120f60ee81e500b62a3421a90ae83bb016c54684cd0996077441e845e83bb07940f584cd03ba05dc22f483d824e130a1d5c3ab106628e235cc2f5128d0eae0f28519075607740f58177171107964eb8941145e28e402d8a8d0d721ac426584cf0046079415982b90d3222c420a842920be131c0cc883d022e18dc398877514c60e9c529483d81d203ac41e83a7178922c602d92df151907964eb88b1056e0ae4159805b151a1ae435881dd03ca132c4f948b1856e275c02d8a8d08660acc45849d7928228bc51c82b700b62a3426584cf25720acc129884b149e275c20a842914161dd439a86ff14560ea45ba4a2b899e132c95c819d022e03ac50dc3a91745282e1d48a5293af0adc129805b256e2a324a0c2a305660ae415b894104a6091c35886b90d32016c54686c303de07ac0ee81e50d7e132c267905f098e13042ae90c308521764082885892830acc0ee82b703ca070432382a3057207bc06c95bd2596054c4eb89411161275e5518a43165a2c2458984f3070649b24a0c05b151a1b0c35c81ef09960924804826129ba131a458c05b151a132c0ee81e503821ac435c8abe90c3510c4574859900e139a42bd07914cd2156110838724461dd2429ca6707062e72419c05b151a10cc419484d96de213456548518066434c22d806a909f094416042ef85e20bbc935484d82ae299a425c023003a28ea424d2e30745211e26d9146908b0e0c52b4497892e24a2421c023218921060ba84cd107f191c232483d899a132c59e92c1174520ee2928529125920de4a0894c906b0bd450548338c764352418c5b90b7616f48518b42905f2aac3238a2e89f30034034405b89f20e9402d46eb899e0f7227cd2bb105d016e02d84cf25e9016e41986c30d6216d41d284cf099620c41cd8b17106628e42688591076213b454383df0176034c5298387003a08b4298875d0dd6016c014802b09f120ce1d284cf099620c41cd83af175e169c5d048319062136c27087d2906320bc1d783a5175d20be26584cf20be0ebc1d88a948e0b10442e586550d35182e30591c9104a11142e28705255120b623c966690571b348dd482986620cb445f48278f4a1fc2412c60b26d1208e0ba950890430af4ad5481f8bde139a40ec6cd0ad61f0c2d9481b8b7a13bc33985450bd21dac38580e124ad1b1e91b822f0d8d20660ab923e87eb03ac20e83f4902f00f45bf4815832a199419a93a88dc34eac14987910dc1204e92383a10aae1a72408c1f321620702407c5a707b9203605a801690170d140c584bd2ce1090612084e68c4b12ec0c5862490134abc1ea9560900f142c28488058082005a401c30b0fd6065a400c6590d311ffe2d787fd8d7a1abc32447fb868e07223fcc50b0a751fde286953680230044b2747f580224c022a8c0110aa11fce00896628fe300448e847ef8022508a3f6c0112c591fae008958e8fd30044ac447e7802257223f2c0112b211f8e00895ca8fc30044ad947df802254ba3eec011234d1f6e0089502876b00441da456580221592306c0110c191f66008954e830f00440c347d7802245ba3eac0112ac51f4e00895668fa3004497b47cf8022531a3e6c011282d1f2e008948e8f8f0044a2947c3802250e23e0c01127851efe0088b0c8f7b00449e947bb80222b5a3dbc01117b91ed6008919c8be300442f847b3802248423d8c01124251ebe00891c48f5b004490a47ab802248023d4c0112301047e008811e8f4b004483b47a38022477a3d0c01122d11e7e00890f68f3b0044868479b802240623ccc01121251a8600886a08f2f00448354795802241923c9c01120b51e460088ff6828300440a0478f80223fd23c6c0111ff1005e008801689cf0044273478b8ba611d420947898d6e16d23b9c1e30ee51e1e2b996d08f070cf48c74781850654ca3bfc2ff2cd91df60a395cc8ed30ce4a6b474f802243ca3a1c43129411cde19b92fa8e4f0e149b3470983fa2e5214fc617053d1bce0c294288dc31ad41714693815a1cf2331c27b06a9194e0bd915c8ca34db42324627831612ec89b462583e6) (q (ReplayFast.packedGroup 6 0x2f861ba846497bb3e441c3838119212f6600e84ed2689098e5ec8263185d2f661c0838318712f56a32946e8e771cec78e4bc98d9e207c5e2c60d0c912d0e0b1816b03e1005600a8b429783534c67e42098c4613ac1044bbda5da4b325ddc17b24112ed68078d2697432e846824bb3971a2ebe35a846a974702149504ba1817e31f25cec1e103b21f640e04b998d9a1f2c2d742d984021b9c36482d9145e139a5cac4c709921fac9be473b8e763dda5c7c20309852e362fc8b8b8d961a625c4c18d03e12dfe10c87dd0f2207c25bdc00f0fbd2dd622a913a96df07845b2c1d903892d8635a86ab0c912d660dd81b303e12d463b7903d09810dfe223837e96930e149a2415182a207c25a1cf53070e31e23acc1f30eb12cfe1c38bee967b3d3c1c18c7c967318342504b2d83ee0372594d087164705940b881f08f471e8c1934b1f903e1ff258bc16503e12c4e3ee81f08cef19c433b8e96958f1fac5634b0d86920a64419801696132bb41704b038f1a114a57bc1db03da0372576c6ad0d7a16ca574c20705c2141c29b4ae58f6e16ca56fc27b12d5222e445827510f12b5e8a495431597141c29e4803801e003429a8802958f155c1d14ac389061dca55fd5430a7a141cae14abb82560b0255bc31b04a92ad63f5848c95630c7c121430b86920c2c1664aab85460acc9f84191832229d60c6801682d316049e2416182c205a44198a75013606b43504aa787b64072551c14702092a760ec917695370d2c0a181f09533142498a4a9580aa44aa546c11d0e9d2a260fb80ab03e12a1eac6951c95070e5c330959507b12a0617e943294eb20cc3d4809a94e30b3402d950094db00ec01b81f094d3078482e8fe714cf16141eb4a6388ee54aa3afc5bb07e91cee6d18c85045e0b947aa802b070a295c37186ed0daa1cd43af8739246e10f41dc84fb190a0e1408384ed0e7641ec59d8415084a107431085911ef63dbc7b385cb08c20f8c84b813f21b1295e015822f070a295a52cc4eb1ff5295e0ab801b00b9294e279910e94a31094394907101dd293e077872d0db241ec26a9078949b4c8ca8792ae949306b40f84a439486105c2108dcc948751cc6e94a3b810607c251cc64f065e56da40bc195064e0c94807939522d5016e02d881680cb016c03247f780b61fda26fc05b09bd28de02d9384945f016cb304a2b80b64d3a50dc05b17b1282e02d951693af016c94c499580b64d0a4c8c05b2025250602d929490a3016cafe484d80b64cf2425c05b28e9210602d955a907b016ca9a418780b6061a419c05b27c9173e02d85ce9063016caa8421b80b6086a417c05b224d203e02d95688f2f016c831476f80b640ba375c05b252d1b2602d91968d87016c80346bf80b6478a07ec05b01f91ac602d91988d43016c864462d80b61dba268c05b2141133e02d90a8899b016c35044cb80b6419a250c05b0f2d10e602d862c8757016c810439380b641021bdc05b20290d7e02d900a859b016c36441f180b607c2147c347031612f48da41ef80b6173c98241eb93222614b45899483bb016c40b837a80e74ab42ff405b80b601cc51c92330872133c26681dd25660e04541884b07522e2a02dc84d099e13340ee80732566016c54684cb03de2e3455b8833177a13cc21281eb08522ed42dd80eb051e119431085e70ed61d0442891e707ea0fdc56f836703f61d2c1ce839317410a3e0f7884d156e016c54681eb08522ed407581dd10662ef42dd842509e6008c26584cf02a6116c08a86f50e822144aaf853d07ee2b7c1cd84f503f64dec5d041eb909a2adc0ee884110662ef421284f300462d840f584cd0d7e117c86a81530c4248fc5da92cf167e0b7c4188b57223a0b1456f41ef83ba133c36181ef099610e4426883313ae0a3c1d582cd175e2a545638be125ba00842798b0320124b941cd807110a62f142a08ae90b760d7a166c84d10660a3c1d5843913ae0ecc27881dd0d8607bc26584cf153229a49588a8700464b74538900925ca0e742a28853151201bc53685bb05990eae1d3843907522a52147c4cf101d01ce0ee805b151a1334039828f07561174232816d082a10cc214815312810eae02d8a8d099a10e422e8465086610a40a984d109420eac54494c3153112865b294c316dd0eae01084d1099a119422e841500b62a342148153075628e427694c1218e4314250819d05522dea1d5c1dd099a11740f586bf075513460ee84cd08ca05b422e81eb0d7e28bc55583ab90a20b84a70428f80e643e40ee407383ba13440ba84d102a618840ee805b151a1bac22d816d00e60fa414794c1083a13c4279894117c210e495b428f95962adc20d8a2a80e7077426886bf0d621bac0b6845b0c92054c31084cf099a4acc0f584cb107a4b3c206840b05be038c00985b909c244741d1828f159620bc5588ab707562a7455a843903fe0b140168a69149a0084039428f899e13340ee92b3004652145ce8bbd16de2d445768bb3087207fc162802d15320a3c039c073235520f602d8a8d09962f2455d84f321fa008c2128669107a4312375c4d102a6016c5468b490c7628e42768a2f0dd6530421c884b14362a22268cb890c42016c54684cd09a2117c20a84350852282c55b8abb159628ae21c85bb14d2008483c4a0b83ba07ac35f8a2b290a16ec5058b64945707740f586bf16de) (ReplayFast.packedGroup 6 0x100a46fc52f02ba1cde09a8137141914be485890712264e0447344038e6e0a248f380d307b61b3c20185af0fe60a8c2be93ef103e1f9c3db8fb51a35100e39b82890b42237c31f845511da132487c86cf23ce159c30686210b22489c035878d006a4b4c1de87d30b72210420186e723e22c845e58abd17222f4c27584fb0442109429748df91be23b6124913091bf0a2406987370b420f6c8f392a10ace1834367845f2566489c28b87d3056e237c35d87eb11c7131c51648df9a661dcc7058b95174a2a2a39bc28923ce034c06b86cf0682237c2d794cb220e09542be87370485237e14480d30682237c22a82b706b5237e14485a10c6a0d04a7b80cf01a6035c02183db0d9e0b949e6845f0d7e47ac0bc818b0ee6192c124913106aa237c13a81eb11c645cc9c089b091c7267c88b88d291bf237c8b989ef222e238a46fc9e5222e237a1add3a718210a26144864722950a261ad82e50c8e0a22252c35106aa20dc13a941c8513151c02186cf0b2202ec88a85b10b6a57a42b3857f2946207c4768455099212941298288894b132425293dd11fe46944ff48eda3ce4fbc3ce94a30afe010c47685b10a8e010c1298591017642f45ca82889c1712449cb91f0944f479c3f583a085130d5414491ef095612b48d2893e85133edc7c18d231c2e382c01683a90442466c14448ed91da0d52252c4ab094a289a476c8ed133e09d44f248eda716445c4765153a10a4be48a9519f84b2507a8cec2970f39466606b80cf03e1134610086e70d9e57a43c4963d0022134432485cd2775099613282cc86731b3c3f942a78d9a0ce432d8ff50d3a0a9c2fe92ad032a130a8cbc32f2835463e366869ca30f172c082518184ea0d528bbc58329d945be1da8990a2d302141ce51659d3a0a828a7c429086a2a8a8a6d0791a35452e2d8914784a6036a89ecd090ce650d27c5c18b1f1544e61da863b1fe944de32d8ff4a25f1adc34e45658aca2eca895c121002d3e2e0f1877303123e2a894d1271906088c7045127845e089460f5119823a005a4efc9df0ccd443e07e8410a2172a6c04287b2a20b0d2487050f9a9ee04ba2b2c5650c1e11aa58fc57d0afe2c7a87bc201042a43ce37384d0a1e32eac957920f06ed16b635586b70b59241617982f5120943b659c853c971301ac5c48016a1c301ac0c88b22a1ab12542568928863b0c7407f82a0a1a30d2c3c8801703e203fc17150c98fca562a862c013254142e6969845ea16f261c9d689aea16b0ba44bd50b385264e42857c4ad094a249230cc6190a2d268e4d1920d137542ae246848f0852425a854d4f91e6d1f363e6801701fa1eda851c60d0615428614a8aa2a12711649fb508ba0324824843c92d05d624724acc49312b141eea5482e0a0f305fc2324719845e1c6283bc79102820c12839c4dd0bfd41c67c383811f7941ae0418b2323cd206600d88189c230e9c708506782561f3a688cd1117e941961cf8d26a0c70d2c2738e0d0d924eea82ecb2d23cd416e17f90538d9e1fcc90d85af0c9215f440f50418c3a053c17082a326d940be64283871eed408640084c8a033260c17589c2a02b3a4c1c38c42a0273a4c62182271bc1402e15482b305bd401e98382bb0566400686c875326753ff6a7083509ff7141c30f4ff983ee1f02464c82911913fde520838716493fd6366869899b7338c1c08cda966f4e8c85a48eb966e241417588ea84ff1b3413f4a239426288c89a8a1c9fe71b243ea4fed9c1a0b7a7f2ce0d22ad3f862a686669fb73fbc8f984529f8f38341714a2d906228b27e2c55d09cd3f0e0ed81e902ed3ed6a2b84c69f57434c9074fa581523e8e05387c09f3f318c1c18eea9f3b01f41ec4e9d86920b341c9c3931d393cae35a8f9c9bc731d41c18f2a971305045c44093819603443d880931bc5104e07e84129f3b15747064f91959e10ea7c5ca2f0ccd3e1636685ae9ef7173c84b47ff8d9e1ffa301c6cd0c053dc60ed81ed01b11e2635587889edf016c1be4f6b94da084a715cf611066065a10dc4d104351a163428e2a9ec3035406681f0951b076454690049ebf38341664f5b85fe207c3244f55869a09b480480371e41344e01b821896f700345bd4bf197e20e1c6894f5380b60de27a3c4c9098e10a48b549f193e2266a7a0c61305fe11aa794cf2910b53cfe2c1834d0d9e18341664f2985d221d2792c2e913053c8e46e937f13853c8626882189e27221c2f088849d57519400b48a9a8be22a2521c42314853aa652184251f8d3a7632f84e684cb467c30c84e6839f073c1324487890e119a436c86d265622ca516c5cf0875254e4a9932b14591b1e31186c69d331fac9df4e5b9baa0e1c60a4d2d883a10946964e4d81fa425a723cccb0836330a715c68f059938861d48db8998333241d38cc09b4b36946d6c423084a3d1a6d2cda5182710846c74c0b9816304c1c18dac98170e1c1c08c0a9c3f31b479c83851e45383630d861709cd378e0a081f09b8f155c1664db588aa26526d5c0fd0875114622884649a6718d432282cc967f2cfc6854d2b823a1eb2690c1d903ce2a340bb4d198f262e32686c8510581342663383831e25341e5f6838319e934160ed81ed01bd33769648464962f589c58b4c9183e60702647c6b30d8a16ba625ca4b070e2e02622caf525c22e0261ccf6507023d3a617d2c5022d)))) (q (q (ReplayFast.packedGroup 6 0x1eb41608245226209bc10a800d09b60e8480346eb939616c464789db06b6033c37587530a5e059459187bb098e45a468d46eb86b6272c37585b1019e035c90d8c8f13b602445c8816516461eec8b4933a9723479ca7b806b08ca1a8496987d1a3e6065a375d4cb2436323c1a087d104aa479c5e1806b21ca00d401893fd0dd64c7ca2349cb86b602442b38251049244c44e594f125da036c7b893070b5223fc5c88b970ea62e960fb915b1a5605da5cbcabd131e3ff478d838718cd2e463048f6b042a07dc59bc46504ca1ad47ed4abd983a2fea4e5c249226209442af835b13962af459b898f2032421ca0d87da966f489c35c89c9939237841128e92957b024455e8afb931e0d4255ed22714062af425289392a112af6346835494b701ac2328467006a18643e9861507f64b4a4f2c225164924e64f28938940737dc73b82211e35274e79c96431cf9272e91385470fa216840358035006211942338619288e1f4c30a931e933f07dc7d2915a931f274c4e547db92ea0bac4c6435b8122414c1298a030b42159c2af86cf01220d6c3ed8f71260e0944124860d178a44c416685db0bf60afc32584c921b2263c30491e9133e42545c98a23869e00524c7c4c923d219e44cf8a2311ba263c49790eb135d288e51188fd85e6232646488fc9447449c7b94a0d9e4a23723edca030b420f6c2b3809104922f2489892272cca0ef21adc5670d9e0d043068bc517921f6c2fd93f906b6422483f80330a2d280e3678091163e16d24ffc0a720d5279e2b5827e93cb09d4198832b13b124e613a8931065a24e24e9c3310656263a4e5d3b1125d271e14c8320936f0a6c19149b18492441a4d1c6cf134616841de8e9c934742f49d180108f1f2e543c7877293031a7c40084c2926b1aec0f8483790063d823e6cac308751e3e23e84c689c7029c05480170f1e101422e43ff966e496a1f9c83706620cac50a42c98fca005c2638daa854f1e747e241eb895619f2048c0910d9a15ac55382c901320fcc3dc81eb07fe0a9c201d0d321c90a9e1ff856b054e146404586cd05ca0ae4400869f0986124422b83510806138ca71935b1301138e1aa82750c7a4e242719163139518f64e9918d1269138e9c4836513cd100e3e68a2287ff0ed431e90c085930b24048856b1ee24bb498381eb22b62a2405383f304aa1ee415b8647177a557c153824287e70d0c04842cb81a609fa164c09102ea07ae2b58305031f0d0c2fc8603076a3fd2048c591017607ac0fb84030122557c1ff84e31362026404a905702820b242d185ab019a091c151853d0a12141c40389b705961dcc0c6818f1fdd0b2e0b78941020a1b9c8fa8b9114b62c841f98afa8593024420181eb13620ffc0fb84e32abe415c04c82b30a320b942c880bb220646f4682857b22a602ac7b589b704a6091c15194690642592ca0182c90596268c314860729c526de24891f12bf647a24d8c3ff08060acc048955f03d607dc06d915b25e6169c05387db2c9209541218f471a35244e489895397e60e9c5fe491387660ea464b47cda5fa18a43028a02876f020c12142cb9936385c10f8eb485933a447a88c811c0e0fcc722409183d6024404c83ff0592105420182e508ae094c1278247299644c4151832306a2244c3e689f1076e251ca718bdd04c647e4302813b10360b2a489c3630f9a0edc8b194e28f9b12941aa8275128e14ac9ad9389138d0ede4938331136d02460f583ff25da456c05382c90152047c1db81f709c64c1c22b837925e6036c20a815305ca02ec15982a30f5a038c08284290802586c04882491a35024619083510f9a2fc46058263003e067408a807101211f3625289f0876f0d0464842c983d605bc0b381f707fe138c20182e50f9a16c4a65921b191e244c0458099012a03347b084c9049e091c15c913105460c8c1db9491136203f410081970902254c0d384f72636538c4a382630c0e32cc1648309131d254e26484f712a60d7425249539266129413a8ea0876f532c19191e9099211741b18447076e0e2c27b89531d52069a4a9d1e9099212944f28953126657048b68a0893cb541c607822d2a590ede1db8ea9216e254c252852b1e0e18ac7b9881b1cad26c6a009491134b03f43d049138f9a07ac0b7891309920ffc0f581f709c60acc12a900f1a35244e1a0835a8f9b100c0f583ff04a611740b7816703ee138c7b894f122b64bb49798f6b05461eb40828b97088e18643e9452f86821f42201c30303d50ffe0ba81eb83d60c12144d36b098d07ae323852f080623fc36782e5220e242c297863f0d9e441c2d794ed2996323c20188ff05120f6c17280bb05660a8c3f387b71f6a26c406a80cd012a091c87f87cd064613dc4f793f708be01041ff813103d6244c46f89e5137a269489a898e83d720a40ae89ff0ce63b247c78e27043e07aa4ffcfcd1cb23b1c9708e2493df1e342238040936309549818d1a91db03f450d452f91da14ba489c8fd06a2232619588c88a5f0a242af840311fe0f6c17282b30492094c15192ed0642242c172899f08aa14bc4d8892f29ca263a297c2e51226237c29789e580ae1292489c2e51225267e4cf81a7136224bc46e90eb131d26c68b0932b123d267e1a884a506aa09d41ae893292270d5413a9161265624c2485c4ab095a24e48c0892e91ff1f6c9fc44038c8e) (q (ReplayFast.packedGroup 6 0x6ac29e850903262bb404a8099012211943c68453263e47cc1bad1f11e6d0c4607f81f08357064c04c823f0d9e14d40d5834d2262160c8728311049a16ccaaa85b7106e3cfa0d5c193047e14d436780950132022c04884a5154e0dd4537848d0b4603540668dab0c621ef474e898f0356116c29784c923d22df20d5c5350d9e18c474e898f0c7606ac84a89910dce1db45258b3307060b144b0916d12f114be16680cd01aa025404c8e9d0fd62f3a0d5c6bb165a1d2435d86cf0f1e1fac47691f103de117c21d8107035614ba6d5c193091a033406a823f0b4629bc1ba86cf094a2a9c29a8095013202445e3863113221d241278e9d0fd61e3c27b88fd179f05043e7835f1c5523f6179882911f923b622a878d11da114a5e3c6e7044608745204b2d8a6a1b3cad7908503ba18444018772891b29bc36784a5154e064c04a809928d216cc8de93ef051212348f8969b1f7129be36784a5154e064c04a809901a651a42d993ef0f7a1e745378247136e263c593cf67074e3d5a537c193012a08fc25286cf01a616cc553837527de420c4e5d055043a384470d47bd849e064a297c8bb05d224721bac6cf094a2a9c11f9083032614d404c80910f7a093c29785a30c623a741ba898f1e2a2d4c3a4899086eb24d44c887eb06e924d63738b0b043e291a1bac4c723e20dd23d1ce7718ce087c6fb452f832608fc123824f0f7a1b3c2528aa70a6a025404c80910b6646f49f787a30a5d1ef636784a5154e08fc0c98535012a026404880d328d216cc2be93ef049e091c27389b70a5f3c5c82a84e39272263a252c253032708fc2528403047e420c0c980db094a557c2d385ab29e64c1c7b880910a7a1424283879728021ef42338465166e14bc22984e304a91ef60fb8fa322b514be0c98f71047e036c2d584a50a7a1424aaf94f3260e0cd459b44a5847e064c06d83db0a6a53cc7b889910e9216ac2d3863111fe1e3c68d437598e23a0410f8dfe862308f48984193847e44748728193062209541ba955f0a7a1424848900f094a1d4c0fb80630a5e05945498d1b206a033c49a8288894b02441888193094a0952271c42d063610ac1604375847e0c4488e90e5032614d41ba85a304aa1b3c3188e9d1396090c2ac89910ee6035c2718aa7201e346c580878f0f7a47ac84a835d13ff42d446a49cb83260c4412a86cf154e403c00691e72112116c9d38d1a8f7b1ecc297964a89c7024425243758d9e095457b90bd0b661e749d189ff27f90c460c9823f223a4394048855f0ace167c2d385a5276e2bdc85e87bd06ea1d4c4fc96010a7a45042a38b2d0af605b428387970d62192c124831109c64064255867d138e263a271c9cb14310c46705845309c6040c18849cb88ba272c14c86b89433381410e8e8c93970c84160843313950dd611f81930ace167c2d385a5217a4474872853506ea428c2a38b951396263c50c49cb943224e467047bd847e169c2d2856701221ef48a086b128a91ef611f85a701220dd4a2a4193832608fc12880430a32164405d87bd0ea6538419a81f72c32557c0b28a930b56033c5938389048a14f44e586e714de269a593c1650a7a2c044e5c9cb0f2d2c06373821d134d2a4e3588d268f7b08fc29a86cf04a20d0431887bd1a36349c2d1878e8f7b08fc1548245068209443678aa70a6a064c05d87490f7a2c042d1899115172a2c1d783b115252a2e5e783b315152c0655385b30afa1ac23dec0430a321644264845b0f7a42544c886e7134e08741c48a6fa33e2c041d98a6e934f2c9c1d98a72933b269c4ce938112d123be17982e711dd064e11f825101222f1c1ed80cf1b56557c0c94e0b8992131c1fc84572a09064e99d839f0736479c0c98d2b162d36ae11f8535178e168c1ed825101224cec3a489911a572dac1d98a7a978f094404894fa8d63592482e839e894b53ecaff933a86eb14d42d38af70ace59241ba8b2d2122289c5e383aa86eb4a84b24905c86b711e495c423f81220d6c11f8099012a4e6c25286b106ea276ca65824723220c8c82f8cf50ea60ab43e74cf5898e47c47a286eb874e3cc2358c09120a60dd6129823f812208fc25286eb25da532c1ad832504aa414c06d83db201e4c1c1569000847f1bac06d83db260e4bb41ad80910b2202eca7885a904a209243589191064e0c843e992b911fe0abc156829916c243643d6823f002e1d4c263846506ea34ac7f48cfd17da2f045ec8cf49a57131c52dd1f118e23a041168f4293472484198899a8dd70d6c1a4809114b61bac2d880cf20a634ac3a946eba246489c1a4824913461bac3a980cf1a57018c8704a5b86b6024452d89db094a0954807933a97f71b3c3244a5ba246489c1a482490dd6033c2d089a321c2018c52d49a384921bac06782510ace0d2430689a3006a4382375c789217a50f2252c33506b72fec37580950132022c1ad8091094a53845cb824f0d7227243048014972f1d4c4c79019210e4c9408387ce894b1bac5fd809906b60244127824722622e5c30484a5131e00547fe44a5983a129449c94ce983b3c6c73b822d18cd2fee9cd86ea93971eec7f746eb86b6024437589cb174b267c3a949cb8dd64c1c0488ba513960d6c37588ff01222fec4c78ffd178250541c38c11876631d25fdc46708ca4c1c90d8c8f01222af4304845328ca10ac8f98acf085a) (ReplayFast.packedGroup 6 0x2a0e2c28a8295130d345444a8182862a0218ec5d506392e9610090f2972f144c1664b37883e48fa596c09126511c0e1138702962f10ac56a4b0985020d52565c7d30f3a145a553cea70752337a537d1ef095a12ac179892e93e702e40f849e79e5e3cea4edc25910e523b6b2688ec93973da42128d9a91db21f413d896891ab26bc9048924911727749c18a008fe70a04445440389f2026a1fdc5cd230d0f6e03594f7032e1a8213fc43521f1024604883db0c2609fc1fd809505fe24221fdc3db01220fec13f930722cd0fee04883db0c2609fc87787f287b702441ed827f07f6159c706939087f702441ed827f11da23521edc40304a6100c04889cb13b60f6c13f89e707f520de2d185ab0ee50fee1a580950f223d8404c846508ce20dc9b6818d2ac21e8438a821107f6091c80684e693cf02444ed858323ae559424687ae93b7024420180950f2209fc25285b09397100c1259131013209fc04888ed0b620cd441bc0d5069611940a7936d255e123441b49098f220b7a476c403012a09fc0488791094920de9ba8e2a8fe74c3c035440388061fcc04888370ace4c1c13f82fd1fd9100e41b8091080609fc46ad21b272120de3f980db07b64c1c976827f01220d2c41b856b0ace53c42d482510492383419082e3059a55841a5846526ea210433348378fe6036c1ed8091260e09fc201921b05c6558416f82b3106d1fce3f988d50ace024413f81751fc923563f98091080609fc90d817522ad1fce201827f0122479c0358bc30f224c3c907921b0c2e1f4a3d8c6d30e560d82297cf970752348a201c27f0122100c98384a59f5614f2201c091094a100c4298abe894b09fc04884a510a61942252c4a50122168c8eb806a894b4edc13f80910806214c907853c84ff02441a584a504fe184c29787b10132025406680d50f2207c407f87a120b61b3c2d1880305991ec6297827f094a0244309834b20b61b3c3f985a3059a1b2427385590f1f0aa412a452f84fe1b3c2528091233a16ca168d2390ac509fe252809104fe0b443c7921b052607dc29780d3055a4012297c1f70a5e456c05480a705461f02297c143069614bc80582548f1f09fc04890d3157d14be06791990f76020c3d894ae85a309fc2bd8295012109fe13f9091012212944ed83db15da0b4429792af223e08ec01f87aa8e5f337c1d98eb88a5f142417092c902960df2168c2cf05a241ea13fc72f01220a543d680950f221294151827f0a5e1e3a13fc0950f220d2c069827f16111e3e15180910e5e02543c88099094a0d2c2d8921b1ec20b8407f956105261e3a397c09105461cbc8698cdc8e5f0a8c252809124361cbc98382e12ac20aa441bc255201e45323fac00d042d1cbe5e1872e8f1f4dd40cb472f81221294151921b23ce1f5a268c9ad05ee2352252c78f094a02441a585670f7a1b3c397824d226202543c88e0d05c22f1426885cd01aa03343e9884d04221e823dec6cf0b3e3fca3c7c0910f1e1cbc04880950f22159c706856b06960a5414b82930f421f4c3ce82110f7a16942848b368f7b2f8428b47b98b3e1694285906284ff0344065803304fe07c2397c0910e5e1e3e0fb81430ace38342b5834b26660bf414a82930fa61e748a4857b042216a416686670eee1ecc7fc472f8122159c70684a50f1e1cbc1578bfa8f1f159c706834b0b3e16942d386c9276e1f4c28582e08e5f129404885671c1a15ac1a5829705261f4c3ce872f0b521e3c98382e10a2a2cda3c7c091178640ea397c091094a159c70693b713e6036a301c2f505e6242228ecc811d2208b47b944a581220b3c16885671c1a41ea246c46528ca1c5213fc0ff0f4106ae397856283273c9c1c18c70831f3cec1d78f368123064c2b5818f0c06100c0c9856b012206ac0c7860304fe1d4c246809501a603340a084a50f9d12360c9856b012206ac0c7860304fe557ca708343136a4fcc3a98ba504aa018c0678acb0a7a1dbc81a824300260a840b68b1705822c042fe835d06eb53344d6418f832615ac0c742cb876a08fe1a18b8c8357064c04881ab06ea025424682cb047e05043e789e7019a129629e811d100d08fe16581ab091a0dd404a823f019a0ff61fe853c891b064c2b58375035614d41cd42cb83260dd42b582ca8737093c68c437586ea02444cf848d06ea06acaaf94f31ee2064c2b586cd154e024425282cd0cb20e6c99d44a588ca557c3f4448d86ea06aca798f7122de064a1bac1ab032615ac048911d21ca08fc2d180d7019e0dd4aaf8acb0ede34ac2468b23076e0d0c12a448da3ce2e44121834704a90dd61da863b29b908fe4f3819283571ee40c9c1930a3a0dd411f857f035614f21bac23f210606ac0c980950132022c04884a506ea1d4c2469019210e12ac3c780d30f9e2e5c0a0810706923d840bc81a48f1f12340488193013206ac8438753012a022c2d986b30af6003c7fc80cb0fea44144c4898f2115123604881ab0ea607dc0c98095047e123406980cd178e1f3c0a0835f0a5f201c29e448d812206ac0c98753012a08fc2d986b32abe15ec0078ff901961fd482689ca86eb08fc84181ab03260254048837501a6033429e850907fa05040208ff887fb141c284846708ca1e3422983fd100d0dd60c9823f094a06ac04c809128d2557c29e8509091a42442bd90572806592c1ba448d847e))) (q (ReplayFast.packedGroup 6 0x7c2754c6bd1e553916af284609c43008c88648e5a9b60a0c13a88e4862303ec1884a4394863aa267bc6c10d661922187cfe9061e0e9467b4cc19982371e1d98e2099cb105c6b44cb99c8a4bba2abca270741046667281188aa7154c2ab84cb2ba52bde3658648944f154c6e34749a7de1d22358c5530aae34ca349c473081915d60118021197115560fa91e487ff4acc56c85890d2509fe4078f2082730d2c3098a2e81af01b47d2868d04fe382c2ba90e1278a1ac406b85550272479ca7b8bc30f5a0ffc0358031040e0f741ec83a1144e0d0c19a8341126e467c6958b01263228345558a938ac2465a513c25524ba45b457f91988d635634549457584fe382c2aa806d02723e948f394f717861eb41ff89e100d600c4103868d0aea0f7435887fd0bde1efa358ce0b1f4a1a342aa8bc300da04e40358031040e479ca7b87ad07fe278413f857507ba0ef41ec8a27233242d436086b304aa0af43244575a6f234948388e190a8f165498c427f9c16155403681391f4a479ca7b8bc30f5a0ffc0358031040e1a344aa8251049215d4870856d0a761834320863b09ba09fcaef83d907ba151a13fd4f70cb24644873869b054209fc16045478d1a2bdcac685470d62275c85c89368aeb255410387ad0c3a27847d585748c3b17e43658569178915d69bc8e191f690ffe3ef93c51ff904e6035803129ee01b43d68bc30aaa3e9434691e71c1614fc2ba813913c218743a9937926761d4c29f83dd08ca0f1430c90f304aa41ac57f83fe8c3b1a348b794a707b2187209cc5751c1614fc03594f700da1eb45e185551f4a1a3412889e11e621d4c9bc806d12aa1a348f38fab07ba0f64aef865908ca119ca4b91f3097204e49694f31a08211922bacbc30aaa479c0368f310aea4bbc3a9824926753ed682e9378955709f44b1461d87ba349a2aacfa50d1a53dc8f3806d1c16187415c82b305462f0c3d6965322da349c68d907d2ca60a8c159906b07ba1af435b89b50aaa1efc5558fb50bb141f68e683dc929b12b44a6461d9f4a1a34a7b806d1c16187415c82b3054609245e187ad12aa2574845907d0c8e15a430686cb077a1e643c985d90d360d7421489e8a0fb0b943468fab217a41f48a54651854619441824b55a6262d542118fcea17312b42974fa5a3ce01b4705918701ae3e9485c8ce5023201ac8c690e1278a0e844d3919f8d4212144c8518da3ce01b48c380d7233e3e9485c94fd19ca04648c6806b178600c410390951c162e6c35083dd144f2f0c8f3918d29ee0f141de8a270ab60e5c12a83350682065a513c06d178615d48f383a10c1a207c2738a27090206542ec925b0f1d42e603691871f4a033c8f38e0b2b022554128806b23da153caef8acd0c1a17e436586590d3611cc25c90b8a3571b2c5e24fa5a33e479c0358bc300623e9467294fd023245bc3a94fa580d600c401a8bc3233e01b48c380d7019e479c7058251049225548f6854f2bbe2b3470d91910cb21d4c58584651f4a1ab4132519fa33e339408c91e705660a8c5e1916d2ca5467e8c391e71c16467c2a792a12bbe0f1430e82b905660adc1518acd0c1a19a43658659059a29cc5958b0715422c3c8d3c19d136d1876151861d0609467eac0806d230e033c705895523d946361e1925124cd461e03691e7154e1cbc9508e0b2b022554ac6516f9c360b6c2ad878e9ebf0d2c7af48f585e60b9c47a505da0ba4c628b6d6471e9d33961d383a919c91d263a482cca2a715a47069140926f24dc14193e0a29715b4566890b09b62e542975141936a275a89ac4bd039137be6f78ecd1ada1394738513188ee104257fc31915fe0a82712c23d1c49449e15482bb2b75448e1a18bb2a23b184c3d5511583e2099c1034ffd8fbe3ff479d50f386520d42797c461204a58bc38a4915922a3cbc46c491585ea24526f7c2251bbb377469d84e51bdd43964cd898514722482870c4db0a7542de1578908a16b09141ff5091a81a23124f4c9e92989422e8f394f70fbe2782844c6731d6141fe4da85171a312aae1598255155606241db4a199432496a835c3dd07b23d3e94e95a124b52866ad092da86cb278450c898f1e2e38147a78e4311a609641b2896a943324e450c8f16a0bb09f44b082e9119525e63fe858b103d234e46982e912f1416e467832d11b940d613e897293ff49ec29d48ef91de27fa445c88b1325401e74384251abd40164c3832d135d40064d7833112493ff62f787fc9fe718bc31c8ebf945e15b26f3cfdb1bce089475f4de79a7610746f34fdb9abe107473f4955936a50fa4a1c943065a25527e2c1db038115462f785509f572b348f64fa588ce4c7ca238b909f47395c746483b9076256c295892a9f2f2b3c1604f8f925627048cb898a9eaf1efc1eb4f3b8f4a09c272bccdf1ace067472b461d80d6119430e930e92bb257489989b50ad93cc6a7b8791178654943ef4f2f85ee26fa482c90529bd3c968eb87ae9e3724dc19889f704ea270249bd3e104ea24da72ccfef1749395e7358ebb14a2359a722d2290066489c055826e9c4b08342734e1b9c1a1f5a708c79105b5382e048806c952313b454883609b571f5c5ecc6170c361f4c90d4bcf83ae07025e3c38117b10c2e367830a9033107c40c418783e6061a528c02314a1139621284e4936f1094a9e4935978e24d232fc65f136d) (q (ReplayFast.packedGroup 6 0x286612a925b053628620d4c18f01221b3c2d9879d0afa553480e946915da14d440e824f0351306e52188ee8353306c93281a9012e0e7c4f38b85a0aa0d3c59341a9811618ec0fc91f3212a23d45c28c27131e2cf47218f691ece38140ee867104b205e40d4891a984f08a410e8c27183e19cc6144b85a12a520498a8b8527c64fdc9f389ef08aa1764477946b217547ce73e87f31e2e263c414805718d9306e19a82470cbd300610e8c01183613946144f9d98a630fc2728c029c7f263c59e4cdd949629943398a60831f063c66e875297d3338c1c38be898d301dc7ce418f8122063c71f91f3299e52341ef8253178247d405f8c73070247bc1e18c68a3eb38fc8f9846525922af40488875110a216c30391fd070e18a28f9c18f1c7e2af4048887904a6477c1ef91cd0cc6259271fc18f0122169c8f990b51cfa11949648249208a38fc6fe8875110a216c439825911e547ce129818ea3df02fc1d48c6aa3bf2af40488789216a42a4a2a854f15ba09442b58249110e0c9c8ef51e3910e477e9d68876a3a32fb410f8ccca2db2194443919710ed3aae043916c831f02440c7921b0b620d541ef91cd0fe64c5c75583b317813aae1aa83df239a1fcc23291d100fa0f0c3c683fd1d56114a8e8d317074e47423f4c1bd0135156eb2e8886831f063c29e850919f653f48f18d070766378a0c7c24f0122063c12a91df0b56168c23283df239a4cec2ad929d24b61fa481e51e388ca0244aaf853d0fe61fa4284901b03ce4c7a8efc18f29f50ff605a942c831f063c04883df23be01f41e383fca3bf024423383df2abe11942d186eb085214f43f485092b2d063e57694690122119c232955f031e279c2148add209a415c25d8581203a07e4ad286b3089e566c0f84dad90ca0cc44434c139b5a304c6ca4c1198222fb28eac4ab0cf14746799838718d5466e439919b10f5473e25d904ca11f02040f84cff8d9220c4160470389da1c0a67dccfb07620ecc7a24cfb99fe0ebc67d5043a3c24644a7549539982055c4a94f97886a132279ac4c9091526262158f968dd726241d786ea96b72dac1d38b5a93133d141d28f34925314c44949043123d14c64c49208892f12bc24b42eb84f60bac4b04205957a02442c887f312ca25dc6208ddf1d0608147d2801d0052423c2984967818a46cc0508966a397025c3eb51c59066026a8e1c79329b92b4e8cf885a8fe71fcc56951bb86ba20d26fdc053233d243e6fd8a0c89a3243c268486385e60bd443151b98b063c928dac3af1e392b4e56988789bf70e9c6fd519f84f6232a8c6c1210999461e13d8970a2df00fc3eb41ab89e206ac1b0514b8332210a6fdce7b1bf6087c6354e038b061fc26fecc6d043e37f2506cc751c06087c74248c9a1a62b5a402d51b2b5d022604487c7100920a641488c891eb23d45064eaf874a3aba888c5590ccd1446ab08510a1f302441ef50f3ac7e2212873c3d907bd42e61eb80b5228942d6a278e7c97571e5c2734511a5920ddc5d5851105c109ce2c680b704e5331e42d82f711092f966638be5045e088c668508b8a16585283fc2cd0fee187a820ce0d05b93ff69dd90829f6b0ee495f4059803a01627d2c4ed09e23d2268bc01d0046301a663ccfd17da089c6664bcf83c209ca2f5c3110541013e6208e871cc6013c95e45e5832e016a18cc319032d134e2f584d30bc92f0e5369144974f15cc2cc4b738866132250bc1f101fa44c2209c4c7082610ea4acc4a9094e25624a1d41914ea0c8246fc1a1198d16164cd832d13090d961b2837c8a5f263c4a28527128d0f6e4a183310656285a06bc0d70a5d0d967f787f682bb15b43688a2e81af0ec468b40d183be2f3a035c0d700da01ac5e1809101a600d4068834d06961acc36283490d762a1c12982470b0a278404c824f06ba27a40ae83db08aa0d942fb869882bb01b4048858501a20d3406b89e106ba27a404c8937049e094c035803501a61b1454386bb0d660d2c02182e505720c1434c845502b9161606880d700da034c58c415da656237a068c0d700d601b406880911786022c350817902ba041c0d68585048e444446bd3c9126d0f6e29f83da8b0b035c035806d02ba0ab406882bb057e094c35081ad21f21054069824703710f6e3a9937887a70f4cac6858515b905761ed80d700da034403586a1006202445e1815d0c8e18ec103824f278a1cde160831d1321057646b806d01ae02641ed806b006a034c0488bc30086094c1278247222223944f0893718724c9c838810d13d211542fd8b730ce605741a7937882bb0b9431a82ff02ba41fc39b4b91926e04344f448d787b6035c03680d100d61a84018803501a602445e1824f11ae51e4323863b0c8218c49e2820705820c7416648d781ae2f0c03680d100d61a841ed82530062034c8f388d7057218d482a86b107422b7424092d3174d235e10390951cf90f6e46b83db00da035c04c80910a7e01ac01a80d101a62f0c23292c90ea64de44f0908b1f4a1af45c843db80da035c04c83da9f57153c56e48d781ae01ac01a806d012214fc0699479120a02645e1846508ce0f6c21e84151d06377c73c8d5f11ae40da1edc46501ae01ac01a806d01a22f0c8f3830526ea4db414983da9f4b08e48884f2b86220b02790caa11656294458341b99d1a3aec7358e2f10363ae20d8c1b90362) (ReplayFast.packedGroup 6 0x24403984930686013c7e1835b0b560cd454e90b10809124e19a83431f862a74b00955f08ae3fec16686670a7a142415e882d21cd01ce027835b00e62a7480d8fc30b56024429e85070a121e5c3828d11058241cc340865929c2124c3e38989a1e60bac8c347c7869e19ea249c493210e0dd4254876e892720d43b7849305ea0b9c507476f989a0e0c74f4705809e3f0c1ad85ab0b4e14f43cb864b0a0e01cc54e901b2162557c2d184570e0a0b042ed85fd08562adc38386b9210e263cadb90188e0b1c144c4885100260c441218255055e3e2421d47058ede199418dd2c1055e4faa039c35b009e2a747e190b10b5601cc1a183350636101629e85070a121e5c7f7824f048a1174a48847f080a022218dc073066a0d0c1ad804f153a3f0c85896012abe168c2d584571ff60b34333853d0a120af4416824f048a02243e38401224d01ce1ad804f1f8642c4b0085ab063614f428385090f2e3444160807320e61a0432c835b009e2a7480d85a72abe16ac04894910e0a004c121813c9a2352445678665286d0c6e0278a9d203642c4048831b058257142fe842b0a120d543f98d09076e1c1c55bc141020a201a1dbc7a3131d0c6e0278fc306b6168c2d58cff08ae3fec1668a9d2036169caaf8ab704aa0c6c1db4ab786b6557c0278fc308ae168c2d58cff1ff60b3455b8a9d0122409c1ef885107b219948264ab78b4e168c2d58091245e0034007809b156e214249ccc4307063a223e5c7930d31016e02d81f103ba02c400b45d58d9a1f2c2d9435b809e24e41ad8dfb184e14f4048850929c238148799087011a34421fec5d507f90d6e49c8e8b04924114128856b216a013c048835b02560afc73e8dfd11da3c4c79e435b96be16942cf8a9d19fe1f4c28487971eae0d6a613c341184d3a2ea7d8939809e022c129824f048e20746fd9469208a381c721893917771ae44c7908720322eec3ed46b98d7219ee33d8229043a307a721c1271801381ea1e8323055a42c249cce7d0f46263c78b47a392721e8a6fdd1490c2e141c3e98aec9bbb38348a4435ba1520d6ca2a4db5933225dc4cd95a3124133764d187f306a5331e383832103c2201a613c1271021300604b8a3b8282427203fc07f14752dae5ee83b317e129561d896848557335c1d88e80830306041554a47881e3632431c863198d28d682b89e6941b112451549538bfa40b2471d25b04a9063e3ce85b2809f063c367804f12a6159c5e286cf01222c7c40f85fb11c616d24a9c04f031e24a63678091121f4e1c2d748e3877a238c1ef48e9878e07c2471c36f08bd213e99c8f4d0cea3d12298c2f305ce23a224bc887065a21da1dbd28310a107ae18d91108353568426041399b3e055c640404f831e013c10381e7069614d40eb81df25923dbc36786132d9a024414b87d50f3a04e451390e70b65013e0c78091009e0d3449a863b03520ca41a890951e520d4c8cf805303d6169c52a41eb94c2093c1d98a34835324d41a680910352425479481eb0b4e2c646fd8a5483d71aec1a4834d171a23d466e8053233e416c58741a9926a1aec1a680911616291c5b68b530fe653745af85a716d619cc443805311b9013e0c785350d9e02440d485a30b4e18c431d89910942192c3f581eb009e425447a83b706520d0415485310576091482285d51e52125c33e919f00a6213c3ea85cf181e238c477484f944e0ecc4a945d584523002298c3b706520d4a1fecddd04463e721dbc18f012206a42d185350b4e18c4250804f11ea42540f5830b132218ec36782550ab21f542e78cff020e14c492d83b7048601fc1fe812d11de046461384a71e52467c0298159194604c40db81f087fb07e41fe4531a39a406caab8e0303ce2104092845e87fb0edc121800d00fe36d2027c1eb031e024429a81a90b46169c4c887eb0c62128431d86cf009e0d041fe82bb048a411499d8a270faa173c6c693eb11d90ff674283af098e3a02027c1eb031e14d40d485a30b4e264431884a106161b3c12a85590faa173c2ea8cff009e0484701925b2675013e0c7863b0c42013c1a8898f141a0ecc8e8404f9cee31047438e7f131e20a420d8057009d07ae127818f109e425436781a90b4e18c404885350b4626443f58cf501161284185863b03d60b041fe8f9711ea243c613898f0a62125c494891d058a381a487c90f1bc33a5c74a86711d21243e4149179288519ee6f08223188507ae47a864b0d9e18844288acf055a003c487834f095619ec0f5903f074e3d646cc881918f5243e84a90bb11de11541be8ea3074e4224745484f849e063c36781a90c62024429a85a313221fac67a84a10c76091c822884f05820ff44874cf5944e41321fec097024204b41ef801708be05360a683fc921f169c67a484f8116063c04885a30a6a169c31884a1061618ec3678851159e1b24156800f0faa363451396df0fe623b422a843b06fa3e246f18311227a243c04e888711ba014c06141a9831e14d436780910352167c129881d0ace428c30687bd103e0eac3f58e43212a3da4427812d1ecd3da61ae88ee9ecf07e426380d72572577c00680b1010a36d66da93d49c8739f485a80911bfa478a0d4c18f0d9e02442d9901d2a9a18ec2b7879d035253ec84a8d270716286415487b718523814469921723353816a408229043a3082614c44727ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30067df838719410cfe357833e97f30c4442847858d5a1e125f2d20f06092f6680b92b88c330dbc30c4bc98816425c862935297732e943cc48e995ba23a25adc4c925222d460b78c90835f06dc0d781f0948f1a0c2e98bb89433141c4eb49198696454a463c9190662231a464cbe311920e1c4b6cdcf033a34ba4acce59042d24fe4bb88d1132e582c4b249398b9e426a464cc81070e3dca259c4b3096224ba445c829131e218602b805110c121b68c8943706460c842e99336902f493410a8f6b063a2e92408c10129051ea604680c88e0b32fc1d48d988cf31ad435e86c104c918f62a7958a8acb577c26180d6884f0ea41d98fac830f082c0c343b7852642cc35a8322830f050c0c3909c8617080437381bb036629b410242cb8f524272102c1bb036628da0c7cc01102101ce7e4842508363722027c04f04a20b2a027c3b7009e0d6c0c7820500e61b3c2b282cb0ace2f1422d85db061643921dbc091009e0d6c0c7820500e62c7c3678349066a15941658567178a183422c845b09be2dcc81e95d1215e109c1ef91cd0c7a0edc1cd90152a0e400231ec16b066a2c7c367862f05623a7438383bd06e61f02213c073031e0ff658f811287d33e4c6494205831e01cc0488b1f040a1b3c027954306b60b2c2af856b0ace094c1288249178a2f245f285b5126a272422d85db0bde0afc15783bd0fee0f7c85883210c960f0c1ed866723d2080c33c83e9084e0b9c0ce893e859701cc829818f831e094c03986cf031e167c04885672146013c2d3856b06b60b2c22d84c901ae0c2c1db91cd2ab10c2e1ae8704859701cc027818f0ace116c29a881f0d9e167c851860d0fa615ac10289350756173c3f583fc831f0b2c039863b009e116c29a835b2386063c2d184c90ef5063e039863b0a6a470c027835b031e0b2c318845b06161c1440b82bb023a1fc431e48178c76116c22c8fc313221facae88bba8c7b0954264863c8e0b0244492887d135e457c4c3463da4b6346a249c27b123510164c2899b230624820c7c0730c7618c4027845b08b214d41028935031e168c18589910fd6574425083fd86b60ff4262867b10da0f6a0c7c2cb00e60814367901d2062063c69383fd14310b2e03982cb102e022c0398631009e116c22c85350122091c127904506b60edc31e85a309260c2c4c78939080a1fac3828990880b411404888ed2052101231ec091009e01cc82283b706b61b3c2d99469203a424c7038e3e880b263c04888c9080a09ec31e8b3112d9205e039863b0c62013c22d84590a6a08143678935048e093c3e5867b06b6205c2d1830b059a0f6c3f595d1098a21b64ac8ca30452088c6f44817809e0d6c102867b00e618ec29a86cf0f9616cca34901d2126381c70283f2876f0d6c66e420580e61b3c0278091040a205c2b585670c1a116c1db886d0b420f7c1aa8abd239a1fcc0c08bc107863fa48f78b5123c521b61db8205102e477a247c7eb091d205e10280730d9e013c29a85a70b3e15ac2b3860d076e2d7c166845b0fd6130485443b784a608121cdc35d11d90816102839b00e6013c29a95c508b2116c436816b02c6047470183b70576095415686b70afa1604a0987b7102e10321dbc86d009e01cc08e839b06b6380c15d82550a6a57148e186310616496cb6f83b706a121b6027835b009e2a74445901b065201cc22d85352b8a550c048834310da13246d2488b80e6013c54e809108b6116429a95c50d9e550c3e5888b203621b21cdc39b040b01cc36782048737013c0399543012214d412395c50736093c822835b08b2116c436888b02d6058c523807d16b620ca523c091009e0d6c04d488b948e0b02436c88b034e21b44768055188108168838073009e1b3caa181530b5e08142c09093030101ce027835b00e51ae663d83871eb90c6e6968e4680e701cc18d95490ad61b3435c4ab7927a421a1bac83506e91c0e9ef90b08d7302442d6cd9d07bd0c6e027807317b2309c38185ad01220c6c8799019210e12ac0468bf126c60f7c8af83c30fb63d1c55b431b80e6013c5ec8c270e0616b45f291bb07fa2fe409586b9049242c4190919108ae0c6a613c70300e616b40488abd299e52345e0818107be156c1e191ee8e07013c0398bd929c21c0a5eccbd922911c0e03985ad0122164455e8921134621e40468cfd17da33348aa870297f30ecca6a43fd85760af415483fc927b0bd4173893c8bcb0d94006800f0bc92eee2628a42956f34bc1c38bf8919321948bd88768b5b094c0278073119216b4366807314571f0c2d745ad809e42c403985ad0116091c12794cb24360c9c8a48bbb157a263c8da8f18941f4cac4b945ad809e01cc2d682531193024404d807700f2323c5a145ad84a616b404884428b5b01cc02790b1012223242d69549051123261ef87c78b02532c2d786cd05111e8e73b8c67017e33ca249c091247a48ba039c04f00e60d6e7218c2680e701cc15d835b0b4e013c039812b2c0216ac15f849321821a7c40086b52af6446ca48449386b6169c02780730256047470188c90a7a142424987c70a0e168c2d58091292228ac3d18db5131e342484390f32032457c3ed47a38d721e8cb6f47c7926a36d44c7870596e20e0c5254493809e04ac15685090a0e5804ad090ad292101ce0278ad700e510164fa887680e70d6c02785a30b56) (ReplayFast.packedGroup 6 0x1b0436286bb01ba0f744d3868d0a2e0f64545843308520d0c15485d92b3a131a8e8c25103be04ac97682bd03c607843dd80630686131c16480851a35470e3bb843aa377116c29f51b582ea46328b4c47b22d11b7627986dca33719cc5ee4849820221228c6c1f701b3024406c80da909302142408848902f205c4ea89c8a30b263c8c24847a19e211c7f6518586a21f6c80c9183156d0c661a58a9b06220c628bccf4318e20e147935153895a24da18cc083063103669f680d8a28f197c273513d8f424c1a893c349161e14bc59243d3966a02b41e988e907b12f2e1a48b7d0a5e2f2a3bbcad1258207dc20087770f65442e0658833171130fe3d080d892870c840f081df201a250c7a9804093e73b3c7398a511add2266303889892db3a447648ec71cde206c71841a3834625b21fcc3f90fd6442a171c79113e60b8a615cc2b1886314c40d8c3e995732ac11682211845317e65a83af195d2f6663183af18bd2f265e48bd8a23b1304948928f088e42aa20bc421082e3b0a888d1211a2609b2885c5cf20fd43c635e9008839f073c9e74e4384f6390a438c4ab10e12ee66508d29017e3aea343c6870cfe15a47f28ddd0b9a2ee2876c2110f55439e25584ad125d4396641821f1c112b5656a810494eb0c843838a7490bb09d442e488f84ea223a5cbc21529da3fbc5cb41a785ca0adc0d34cd990ea21f4443888521e632ca45cc27b12c1068e0d18cd8914322e48b088a0a1a30b3428b87eaa18b0b647f241a79486069a266c11b0999428e7988e96a12718345fd486190c220a2847c4bb288d07be8c8832103c207ba59cc56916713fce7f99278a11315a43458bc494b3089452c4c27897e309a821d00f20852bfe0418afe92ab02444aa508785fe447230cc5890c31291e2a68a468aab02642aa42c983aa0b22305c13b0c153d6ea7f90ec97130d245c44e2b81aa38aa6a0c1f72215280e3098f5a9047208c750481380fa204a4e4c9c9140529b6365935c893312644dd48df9b1a01cc1128d4083472f8c11681a311be342a45fc8bf189910b62168a6ca0f7040c2eb9028a07f18f484795de94b3188c52c502d89ba185c9dd50298e9e40763d29008a02f475c10586bd0fad17062e08e8c9ff739fc73b8e2d1cf65b7473144cd84021b9c26646798d5a19e27f4d0cb2a421e6a7e1c8cb05ee25c245fc22f1d890dae111836a80a3247c4348051117d3eb62f088b49147510c451832b10e13e4e811900916de026a7b4c2271a753d9e143949e994718247ea8ca29ea7197c4a1821109cd3d4675d86751d6922deb0388b713813cc673a8ec31c6a5b74758415d97c2057275fd41307b13a7e7a883811ee538161368271049a3422687c80d07ad288611d8e468a4f287c2938a2097c305d40354b1194820e0c588458f9d4a0e0c629415d9a0605720eecb351ea505761298e9f02ba19140ee86351ee23afa0eece9f1ee20774687815d0c6a163a0aec1dd1a1e05740b38e9f04a63da4a4c415d84a607746878ea108ca11345f08e9f1d423dc4232844d02b92f8674f8f7103ba343c2c7d4991d4215a47b383dd0b1e0f0c4eb8ce083bb3a7c8a381dd0c8e14fc0eec25104a62f8474f81dd1ee218d43228ebe97c307742b4860d1a1e3a7c1248d2f1ee20f740569253056e45045a8c937095a23220eec25104a63a7c70281f717c2343c9798b5125da07dc7b89307166a49ec0ee4e0584a62f847028e9f1a1e0c1447f89371e6200545f8819d056e302a798d2af1e6138161298e9f0f8a343c2af82e525da3e4c7028f6700293e4e8a88239230938164a389450a4a480a5f0c34317c23a7c6878f9303ee38141298b5182de302c00a92ed16a22fc47cec19d126d38167028e9e9f272f8474f8d0f060a24647c98253002a4bb4ada935913a93e4e74f824912b92f867b38e9f255e2f840b382531ed307dc7b892ed27f52f862b483051c1a3da404a80d5019a41dc86895f117c21e627b4d30720f53d9e1248d2c9eb34db48784e9f9a063a7a7a2d44128550de6a9880b3016e0de279ec32d13153c5e6e0838718193a7e68783e72932092474f82609e27544c7624cab9956087c7114e9fa23e0f946968b4c95ab10bc56a4ba197423a3270ecca1043e3872745c0cd23d93a264978e59923e395e25594448347067c0d18da09c8f1d3c135496d8a3a2f8c15a822d12d9390e046891a9a473ad469180bf193538feb6789709c0f590404d4d11a39a58dc1f045778aee1e0a455cd1105020a0c4554e0592ba09349794dfda23e4a747ea4dfb8846541a687c2491a1d37a64e1805f11b9373e0d7957e9a1f094c6874dc9a4ee49ecac2943f07b1369604b80169b3b0804373918c9a2321e414389969a1f34444ae8ccf93c253ba4eac9370656333ca4f827513a9333e1418aaa972b106c7474ab5a4f62b345ca8ab490ab343c5f78d0b199e13ac00e88549a5f447c5964d11857209446884a6d888e103a4f9ca6d05a627ca688c2e51a2234bc43c9541132d34be1408a7911550a164a2898f2c0e0a14a214d11856e0a8c6884d2da23e55843cd951f04d534461f38e5707ce3a3266fceb50762337a684c1e103b20702679c26d0f3609ac35e86b70e9e03dca2d4cdd8e9e4022666c0812541331e8c887070741328e957821329da00dc1ec4c938642077c663480d81622032613c1290ff5)) (q (ReplayFast.packedGroup 6 0xd741ed43d381220c641ee80ad02de07dc06c80950f9e2d0c0b184590966447c1bc858d07fe3f54118824b049a08f411c83d3090a522c4c8898f002a1012259c1f70632036404883dd015a05bc04a81290f9e0d7c3d08b4302f2058c083808b0b3612cc37dc84521c22162259c4b309922e1c891459b93c2166a259ca8907920dcc2598b39224512ce37d84b311ae3c4a37dd00111a90dc6555898a863325dc067837102860d2c0b7812903ee117413790250f761bec18c8a4c951328a4750497782de07dc1b8952702521174156902486e3300c1b880cf02ca02441ee8a89171120e64cc899712ee20e44b24c0386e20594067809107ba300c544c34d223e47343dd929d19450dc60b78091151224d40fb83dd01b2091c88f83711711267e0b7899e985702a47fc4a8981222a24a708db506a20d544da931b22a22782544c12903ee02441ee80d908ba051429f8c03069a2a2488f91cd0b1a092c126823d0472182465183d3002a20444c791a12921300e094816f01222f2e1ae8a9a86e307dc06c8095011604a40b793b5020e11740a2809107ba14fc7b081791ff20dc446b8ea097135384a494a9b8a7e149c1ba89e91d05268e5a98a9b14f5166e4b2899706a615cc5d3859b1346157c28c9122899f0f14267477387b2133e04284cf0ee52e1e3489088940328041aa4b798e4231fa1edc3db22520d42500c2e7140126764ce89929603268c1a9416f860605ba558cd6d1ed2300a40bc0830ee61564558416f857202440ae91b5048e093c094816716022a24048853f02de0b940fb8b8703e23d843d68b7906a2205c4e3852e970f1acc35d8699224e13248a98bca96f33adc6e08fbf084a27a240bc2e506a20a8c84c8816960305d49768247237a02441ee911f05ca0d54094809113c228a61ae89e892bb109440d495581220572419cc5507063b4a3e6ccb507063e52293c5272a711d1e0fb874701561eb4adc922728420b6a3a3d22900c61eec3e682190c121374289874708a51f36914812903ee409437d83111a822022293ca290a4d1d1e09481f70f76443a37dd5e520491b46048853e8d831a2434087728d731d1c37d45e58c7614fa267c485074109be964954308b906e633c8452825306e4137806303ee04a404c841386821f8a1ffc3791bf909be0dc8099231909a67fb8f20837307dc13481b90696050c419826f00c6032c06980170622091c0ba83f985be43c416d426f825609ba164c6ad0d6a4b5c8d0426fa94a06e604891bb04d2091c0dc826904de116c069809119720b24a709510859309a40dc8cb900c6133c04a811f04de07dc0a0845701962e243d080d301160b241fc81e30eda25521fcc0d30196018c0fb809103e20ffc4ea9478859330e434692b307fe2c3c59a426f82ea06e20eecc2b18a106e6134809520ce09a412384cf012205740ee826f03ee416415c841513c20a8c0dc426f84d2091c04883dd03ba447c66741dd88b6115c1348095028207dc048853f04de34140ee426f8122116c0ae816f05ca115c1348095099e05040fb83dd048e0ae488f86b9054609bc1a4881684df02441ee911f019a07c4164860904de328c10a94ed001e136c28986c107a60e8436887cc859307c404883dd223e14fc20a8b0112ba1b44164940106e60f0c1e48cb116f2104c2f283f9170d104e0ca865f082532c62948f1b06a925761ee911f12b92e1e4ea8f311c66206c7384b799d9632c410f8e28960302444ae82c9131e50041b98ab3a01a451a4aed0d7102f27541aa46b9812214fc0ae8015205e0f0c1d386b88eef0e0c6d346c18d3e435c25c8e2a83bb46f40ee8b4c87ff2b641ff84db2191016602c801d1565133e127826983ee46d413481e7014e02a4055811f21b2033c3d984cf052a0b6a267c09104d2079c8da86c10152029c08f81f708b614fc86c80ad08ae4acc3d980cf015607843ed8249138e25543bb82af0876257436884cf29c251e461c8817131d133e9bc84ce92bb14fc25c92b928aa2a9ca7089d51871255655d842b02091f6e5da8254899f27841f98e7684d31b048da81f70122115c8ad816d02ca09a406e84cf06961eec4aa87db23860b024aac919098d133e0fb80dd04d2456c22b8091099e1f6e2fe83dd24f62b646e444cf83ee09a48da915b0d82018c882816502da116c22b815301220b0454582490eee25744aa84cf0f762fe434584c6899f0b0429f876d099e2c949408b80899f008437384ed099e2a6c55b822506561f6a54dcb0b1f3a2aa2267cb8716a62de45568623166d09a68ad81650d8246d40fb825504d20d2c3dd83191fca08f442342698d82095411881f701ba46d4048845b22b614fc031910502ca09a42fa85fd055e1b448c284cf13923cec297941315361a3483544cfa452489c26787bb047a199a134c6c104aa08c40fb80dd236a024422d915b0a7e018c882816502da0b045458ce30da2461413489c90a5e131ca0a8b010f7509a6914826917f1338e04889b509720f7494e83d90d1a046254dcce307663b2a545cf9105810b6e16d82df0a26444a360c251231a47440fb86c115361eb40b2834b23321dec154914e8d8346348e881651512018c109809108b614fc22b91b503ee1b040f680cf03ba1cbc4f094fb1a4a41c470c859526391b068c691d102ca2a2403182130122116c29f81f71646) (q (ReplayFast.packedGroup 6 0x1fca0a8c15103df169c0ae41a3801e01a20bfc56b02b902e601780b882a3450c15c825302a105ce7ea83d903c207640f395db0435059e21d949082a30adc0ae85a90b42159c0a882fd060605cc0b3817f0c120f7c65183c711d240fc4a08773090219e4998417f82a20c0c17e82b702ba15ac17283df239a0acc12482a302fe4d040d1855b13e20d5448588c90925068e0d1835519560a04438417f87be47340b3817302a6159c2d0856b05ca157c24888e916b6105422b842902fe06646848a0b0fc60f641b983630fa616e40f791e306aa09ec4b5916312c107be0f787f30502228444c852b0c5107be2ba901315623cc400286370dfa1cc43b880ef28da14ac29185e682ff47342638f472b7620341ec836302fe45b44f8898f06aa390c59f417f83de1fcc0bf8947152a228a0f7c5272026251c54a83f282a30adc0ae85a90b42159c0a8856b03de0bfc31a8d3307be328c26782b304920a8c88f8cc71ed62e5c0fc8479268107be0ae815103de16a42d085670ad60c147af82d308ca4dd424688410fa6199c1089419002d07be1248a4c834f251c295898e82a30adc0ae85670b4216a42b582e502a20d04702934101a20f7c0d382ff1a66092415181ef08be102426041efad8e11540f791e306aa2b4c3f9897d22f907be1aa87f3050221744478057222d069e18284991ebe3834af889de82a30adc0ae85670b4216a42b5859105ca138c32882ff0c6a34cc1598249054609b41ef81f902a2117c30c87d30b9e069c521964d06a905462b385a10b5215ac21d8a2d08aa07bc3e98acb0cce0f2c1b9840109060542271c2e507be132426391cd082a126431086351a6640f423c87eb09ea0acc29984e310aa05fc721855a8a6715d42998e93202a2a42299c3f311162fa41d48c468a4f45b4451901289330c142328f5f081318643f54407914a227c45488ae87f318246518a0d08a50b5604681a4815302a404c8341177905fe872822d0442307a054c2d5056602a41518063060a594c7a783f902fe346a16ac09501aa03341598063060a41dc7b082a3048e0fe49b68a4d0e2a250c07e87d08153018c18280a9054634bc9768b2d239a16347128f251546101c20483fe815302ac06a824725de44cc16a86b7015105fe0bf92af26d9122e9578f58815302a43d2444b98a60e1c76641c78d5a3d8a094c1f5038e04840944413862a23e21fcc06308c90f4e2258e4c863319d433b8ece85b73b1c3398ec883d71b240f582cc859f00ac36b41f784b200b438641a997d60ecc631416fa042130a053d08d0a65018e053812700c6078c053816f013232420b7c341014d037e2108dbe812714fc87094ff13fe18344eb4063814e037c04980df02da037c03181f70826029a06fc0df014e026406d40df81be02640534145a73a06a2094c7ad035d03de35786b70d31037e053809127da494a06ed40b1d19033e3fb837c8197126449640a9859e082c4d285d8814f04a4048816f019e029c05480cb0dce0d241a68b5f1632087424540cb869a14fc0658b0b16d21a349bb89e081970d2c29383d2815307b488140a7819e05bc0fb80f7014e02ac83780df0af621341238cb8814f02a405380cb012a05b403180f7019e05bc0fb80dd063218ec1278f2b0af5037605480a701ee04a40b2806302de07dc048910b0915029e07b8129015205940318459019e05bc0fb8091217a037459a80a705b60c6487093c52c9226440a28d270cb22ad216dc59b06ba26720a2c4c30aca1dea054c0cf02de07dc06d80df012a02a207bc0cf02de07dc07b80ab20de037c2bd81650622091c05580df07f232e207bc14502de033c048853f01ee18ba054c0a90f8103de04a81f7028203dc06587b304060c4416d922681ef02540a081f70f9e46f4101857b1ed603dc16d462f812204a40b7862f02ca033c22e874704de2f2c41c46fba9c239f2317c145012a033c0b781f71856037a0a2c0cf02de04a40fb845d028a267c3a390bd04de2cd40fb80dd012204a454d84e50a4f0d74a7044e5a9f63334a2a43d38a7e0d2c293837516d10c661019087244d080e4e98e191d6e08946f240cf82de04a40a980910632188422c820302da034c067834d0692122c317863b07a62c2c5958aa10aea13cc2728b37160e103c58e462f8dce0d3467b82bd134608744f2448b8b360d744f4892521d2261a067c09106320f7410180cf02ca116424587bb07fd122e048831907ba080c0b281f7166a033c22c848b21c218c4320959f278a1dca245c09106320f74101816503ee2cd409480cf01a605b422c862102a61eec42584c3129e122c31786390b120af42f782550f7e205a2c4c6390c5e28bc3ca8ff30b1219fc26f448b948627a42ba8ec51d9235ac75e84ed166d0f4e373834d043a27a4554842516d9080e18c845902de04a40fb809101b2022c04a87cf07a60f74310834d03c624d43b6859b0df6211431d909b0916130c10183c314522c42245c6e70d76078c245894f16ce2d145df8bd3058a1c8237dc34d06ba27a47fb43d381220f740fb80d907a60f6e123911e87a702441ee80ad03ee05bc06c80950f9e0d7c0b186fb07a6024418c816f03ee036404a87cf057e0ab415d8253048e2d845c5832307b62784259c3f306a50f6e0fb831901b205bc129809502521f3c15f8b611716024422c8a892276) (ReplayFast.packedGroup 6 0x22c064445389e617a2218c071003e03a40ce8bd10ddd0cfe17982f511f50cde14b902c827b156498a84a10fd607ac7f64125827a098415f8cf3047208ec12380f3056e0ab43f69041009a01ac15d8107066e04843ec87f1104e005c35e86b70bb20cfc55e81252a410cfe0ad89ef12f90cde035828518ce1e8c6fb821f0ab504f613082bf19e608e412380f3056e0ab43f69041239a01ac15d8753024a0a1433d83e517423ca2092c261057e0adc09087f10b1614ec3fe40f3857e0aec15b85e5027a092434e8261055a0cfc19b87f101e60494a07823d2afe08ec21884e708a61424a4a4453856e179409e82bf0576092434f8bb328910cde09e82b7057e098415d82ad067e04949ea957f00d6503c21886550d3a1eac09780f501e60d34304826708a60cda09ec2b7057e098415d82ad067e04949ea957f00d6503c218813d0cab098415f82490f3222ac88f8cf31a5a142c98844318caa0a7c0e3869904923d52092c2ad057604943f88cdd0f5e092411e820f0d3e1f2c2738431038d0cfe3d2833f29624f1a3aad1af0ea920e660e822b0452320a418c5bb2569205e2fc86cb1301204e2d283ab0f2e183429e480780c605ac0b191c48ff7109452947e38a7e1f6e869804e8fa300ac1c1956e8f9f00cc1cd47c18c262bda3ddc23b053e38923b8c7c11e221dc41d98cf08ee31dc4768824f0f751f063b88ed104a21eee73a834f1dbd1dc63b889550ee2054477f47718ee233c41d98f108f6711cc94e477197c231943b88f0f048e1eccaa98eec8f6738f473a83830c8e434c29f8df5208a087c3cac25912c91dc673a8f110b2a2f84632822d0a320adc1598edf05ca2d3c1d783a71dfe3c2c77a90ff00fa588412383230ee2026c0d981bb1a661e545cc907703e2586c23984bb1b0640123cac07d01360f8c4df83c723f22d643c689b28ee30244054809917162512042c08516511d1e13280ce8e8718ec21985d50bfd1c3667789b719911b5e2ab80131435194632b9170840b026410245e58bca12fc32845e5868e121cb5580410bc9194602084870bcb448c233448784a615ac24387fb057e1942243c56b008205742b484bf2c721a2c243411b81ee3e1206cc509292101a608d90dc8083010412980690bca036234ec6ad2d750366020834701ee026403480d90d3a09843fc826c8d3b0104825809900d243840dbc3e7209a415206cc247008301041a384bf288d0106034834701b20724333804109c6024c0db80f70a7e1b2c3fc8b8d0d6a196c03681a32a8a570c6864041868e03640688d0900d201040f9909d218647dc32388070a71010603494590081199e0f18fc480830d1c06c80d1226a01a43339437008214e428394b280830d1c89a8667286e034468481c900d21fe402087e303b6024c5c686b52929199e03483470cce432c28585f91a3205fc1604667868e07240688d0900d201043f181db036e0b043338be50a71199e32382c0836f1a2434085f9107903660348347057e04840938651036e199c07b853b108a14fc284874308be12648f380d907ce343c3ed4667824e01a429d88450a7e5164049860f0e8607a4a4a4651868e41247ef833f04924024035925307ce098466f45d58d121a044188baa87bf3fb410c804e816f141ca484069812201a41ef856b068e1752034c6510ad6024433481990b02199c25f869d03c207640f680b7016a2f0c034882b009e0f2c1e382b90546086c36b83a71d4627ca36bceb11cd226dc6b2469d868e19442c086670d2e15ac36690510a7a557c28483d91636413412a46978ad644e2205c61f08164282333c5810ad61b3482883470d3a1fec3c988130a122dbc1ec4651857e15ac1a38ff5076a0adc09386438122434c317c06d009d18a60b6806a8c330e9c6bb449b81a620ba20bc417093518160798f608bcf2d8434b45ad98c631543398c648b37138ca8c457b80c60f9a2bac17d21b515be32390d28acb054c03545338b7a03a4617452780d6036a291c34b0ea508de2a2823689c7018c03544cf975a49fc54244998c222c0a0fbc50303ed12361d7969a88030e9c7be433783f2265209dc6af225d029604880a512522212052c0910c42029442d813b0b5e1b3443183510ab60ca424b8fdd05160a4c9ab8874827702449c340a5812204ec43e80a508ae21fa09dc6210122486c19b840105ca43cc8ab829310ee0fc409d4401866e024420a862124360d441948b9919b242cc8f14337882a57b2189c5b10d9e16b2052c091014a04ee44386cd1455029604880a5110a181490d94cb0cd20cdc2d7840110b6123443d813b05ca43cc8ab90b3051621dc24b8313244a0d4c118825b223e21ca246c0910b620ee41ef413b8ab604ec8f140a581221b3c88388730b5e160443d80a50ade44b443c4337812215bc44394cb066e12344324337910a1814354864f10ee04ee0c4888527560cdc43a90f3064a04ec9aa448d8122221430285830afe15bc90d932b0d520b94879864f26e24eea241c09126e5100604881530b221b3c442886325d24e248fc9117003613ac5a4921887bb00341cdc06b00c601a21b9c6430b5614fa134d0f907b907bea408fa282a307bc129815103b6078c0bf82b705720acc15181c117c20dcc5508a73161e067413443738dce0d241a687f31896263c10f822114b90b4e1a6821b8736)))) (q (q (ReplayFast.packedGroup 6 0xb3e1f6815d0e420b3c1f68ac907520ec46dd8dd3159a153c341868b0f2e3d6a167c677182e35c46ca8229003a375c1c382530492332c6ad80bf03fa01c49708dc51a8a0ea41d88dbb1ba6587c6d8802b0e4e0b3caf5843d01c60fbc20a86931b990fb62b78dd907da0ecc66543ed8ade37641f683a71b750fb62b78dd90c6616c41238d5b0a8a07f403e8dd709d219dc60b8d71045a164400e8387075e374c3a48db1284e20a427d87570eba0ee43a586d50e660e7491b836108e60fb46e64749878609a2319c07d0cee2b241238dc50b5620f428483c3149a14f43a48633009d20f603e80910ade376433b8c171b8a16ac87f82471ae22b246d88383075e374cb1087970a7a1fcc40791108adf35c441e8677182e087c11682291a8a375c2b78d94907b1c8441e8677182e35c405f82491a8a35c40488d5b208a276a41ec677182e35c405f809110f2092452683831b6120a6276822d2512400ca13461580fa110c30a814116b11d1e1e196170e8d19de4148d710cee375c34683811b6120ae5bd839a905335c4413c06b00c61fcc03580632ad6068c41346778cee3712413ce0311551c861298cca8cef19dc33ec4e30af601b233bc4e32ad6138c0d18e030b4e37646b884e300da13e410d83a707660ebc22d8dbb1996374caaf91cf013519c61e192748cab153c23990a728a2004c50d868b0b522b3216fc5a705bd1946255894c881310241324537a72614dc50c927a8c2b019c922802f00622d622d6c2010dce48f401b803b16b1161e306846489ef185474c449f9542107458e4319a04a0b6496442df81223ad418c864721a6385c16f91431936167c2d289f91f060e0c43c8d23049a39441368794863302442b3859f10563ad45db88130c960c648698e1705be127c56b8642893f3cdc75a855f20320d3c33e4319976e159c3ea831904a2167c2d28cff049218a4845804e8633167c5db85a50ace1f542e78fb30f7a3be431d8fbb0c420b0c39042df843a087c79b914319350b6e2e583d283bb079c16f8d1283731e340dc41259bc20c6416d40f3875e3aba06ece911cde0c2471840a38b0e1942025c0a3048e094c12782bf099a0adc156804b024a0bb406e84f701e60a1424f81dc89ef03741278247056e0ab402582ed024a13340358e77188216b444540dd849e091c15b82ad00960bb409284cd057e028c12980dd03ba13dc2d6860390520bcc4c745ad849e094c15f84cd056e0ab4025812528ee1a74484843527a913de17681250586399474a8e970b7a13bc2d6841509ee17a4a3b876b2a2a0384ab88e8e8b5b01acb20812f2afe1df484390cb051113de74b8e9509de39942de84150bd21dac07095711d1e545427b41dd81e622da06ec24f048e0adc156804b05da049426682bf0146094c06e861312124f540ee826120464f143fe41dd8cd210d40ee40dd8cd2093c12382b7055a012c1768125099a01ac05189150b5a0374142898f0a5e218462740dd81460adc156804b0b5a093c12384cd00d60afc12980dd0512474c13045ada196574c82042eda01a3d4caf94125812e3674708404b855a0adc266806b057e028c1238253049e209c301812501e60984026860902c20a1445b849f0096321c1148f2900a622aa025c04d05da11042de804b19023dd411485612631012e8668671190a08a4794804b00a65322220cedd0ce23b62176d0cd2a2a0bb42d68ed710661102176d0cd009a0bb4794828726310bb611482ed16f1127e32a849f1e29180e12982bf049e091c05184cd056e0ab4413860328ee10d4703460380d6180c47a8e7718823a1c7168e851cc6206c20a812f01ea271c445460380d6180c53a8ab30646003c6498b610ea64424144460383ba127ca8a90a30c063fec21a88ee8c07180c3398b9483bb077420a8e0683bb01ac0ee896d0cee222c74a44f780d6026c22193d509ee10544c7886103b9209e15b84cd057e028c129824f037a36740969049024a209c32a88ef09620b6c748482791ea1e8e74283af1d01180e20d8ec0899b1a6c09388068513310c73b8e931d2e08bc31189bf22b222120b0ca7501661d52051c2b701461a6c0b0804f099a201a051c0a3056e01ac6ce804e81470adc156824704a60afc051905308861b3c03594b70f6e013c84587a32046597a051c06b049e0adc156824704a6022c04d9027088648f4383807700f2013c890963b04264514a5d8337204a532c5cc83d90512218c0518fc304f6259a051c603014646cc11480c2851301ac14490ab14b62bea3f8c69b02c11e8e75489088d371a6c0de87a306863e5a3d1c69b086a1a6c0de82bf0d66094c0b74799886a04ba34dc799048e022c3b682bf0dce1aec1a486b3069a0adc15d869b0f462c2c5b68b5315e62cbc33a8259061227623d1c2470dce0d241a587a316562c1c5778b0f058a0c2433a89fc8f47091c37387f1058a1e8c12c834f15e91fc61a78b328f470d2c1a684ab13991e6659082b705762d9c1a78b7c8ddf1b9c1a4834b160e2c3c16294e28cab213c78f8f190ce23c722ecd3a50b961e72094cbbd25da4c1c09440b9824e02e22acc37923b902e622d8459031207cc031833b23ca430c0e28145081e05045058559208645ac260865b2346437c12680b9171618fc54e455983e60cec86191e50282282c22d8189038a051405a8b0c8943) (q (ReplayFast.packedGroup 6 0x1c94662833308e64b62168c2b7054602dc65d82d102020ae41f687010ce64a74169831b084211cc66242d388d20fb427785e90ed61d0493e8cc308e60ebc66242d1816e0ae415b83ed054616f41d98cba820302dc15b855f198102de05b82b9056e0fb438082b305460404123861905a2151440d8415061216f433984ef01be1d843b590390bc616443108fe90a7213d438493af1aca36cc141886d15550b461d38d4e820302dc15c82b707da1c0415181030c32091c1d38d4f0a8a037c3b092932071037e38580e10b7a495a05bc2b9056e0fb4380824705a202dc08080df0aa504062b1810108e6130c16882b3048e0ae415b83ed0e0219cc277855f00fa11ccb0e8aeb09c21044007926f0f1a417c26d85412c420fb42de821701320b4c1e7838b1a8e34ec6b183090a0613621c5c4c11fea0982169cb5905a62a82080c247016e0b4415c82b707da1c046a8881b0bbe36f205bc2b9056e0fb416885bd0566091c2b1838b0e0219cc277871b092202dc40d85e9153e1dac070874101fa354c97891db24f902de15b82b905661c042b1824705a21c6c1f6841b016e2a7c07e8d52816f0ae415b83ed083601f415987010ac6091c168871b2c4243fc2de81ff0ce613bc2a28309016e2bac23984e120be586c937841109b20f0c3c68f89020207c43738503155d02de15c82b707da1c0433984ef1ad22ae43a48d331b5202dc03984fb0b2a40aa05bc0b7254d1c6e1f686730abe1a7c2a98a4310da10846aa830906ba28522a9c81b0e350b4615b82a305a20ebc6be42d1856e0ae415185631af21d8c6ae90ff048e35242a281fd154a01f4b1082d101fa35ea168c2a3056e2a9415c83ed0e0219cc27785bb295a0b443b585910b2a1d2c6bf84f50aa6132ca9084e68ec72a941f68d83084203f46be4563882a1c0415c82b707da091c2b1876510361d8c54f8d570b22154c3b38d508ecb0adc15182b907da1c0420a82470ac619cc6a48d7f0a8a1e6481c87610eca1b543a884d30c420adc151955317c235d429e8c05070600ac9314799954a16442a98d790ecf413487f882d099614fa2b1c2a3048e105438082b9056e0fb43b385631ab91d9e1518247082a0ae415b83ed0e0216543b18d490a8a40e43b3873317c21dd46024763882a19cc27785bd103617a4168876b0a821d04826846924fa354c239871b875e3552380c2b9056e0fb415982a30e022f841d38d990e361d8c6d042d189de0b442f44763981235cc2de81ff0ec615141238d4c8ec7366c2778d61045a16543a48d9709f6470424e471b8e020acc15b83a71b320ebc6cf8d9b00fa588455690ff099614f41b987968e030acc15b86fb876632fa2e1c5e921f61dd226cc1ff09b21c043a880e30b86114a347c1cd236d139617f820684e71bec12487f904a60574139872116161a3a139c27304d60f8427246fb89c609243fc825325de3dc40ae87210d1f024c1554605a9321bea2b1c81b1a8d0f4e007839a85b703947d688b6825f181409741bf81d216f49634103874e040a0aac4bf097a50da088c0e90b7a1c6a081c55f0206109c68e410382aa3e641d78fa705b606640318153048e393c0818faf0866091c72785450f3236dc01184f10abe09a41f385910b0206fc7d0841d01d6044437c87630ac619a4a65928e837f10cc2e595a90b5d040e0df8f5d03321e646db802309e22ea421286731036297c7788fa104d2040c2eb8429101a0f4a16dc3af1f4e3e640aa80630d1d05567cc83af1f4e0b6c0aa868f8abe026c03c82690f8e0f9a0e9c2b905463ebc4ae8ef082ab0ebc7d381551f5e06fc7ae82b91e660d3c7564155875e3e9c7cc81bf1eba066416d87991b6e008c278808b175210943398a5f136e3e8477884290206175c208840f07a644fc223809d116624447bf80c30706055471080e703a50b6e7cc83af1f4e1e646db80d5019a0b6c04c868e85b72ea420a8425083a3ebc7d085cb05b6285a347cf9901a632541d78fa70f3236dc5d4855f109a0e0c1348f7f0792213c7d7885508523e842dd885910b61b2c34784651eba10f4698958307e921667d3855f175221542148fa1109e3ebc42c885b898e11a478287410ed634c41278f5c90b33ebc2af8859049e1a7242cc66900463e9c2788ba90d0a0b347ae864b1a62297c3b58741209e3c1242ac84f0992130c233928b0d961a14400484f88662dcc344868125160b32426cdb701763e640698c951d5a13c401183610e6a1bb44278f330e621d44426484f82ae55da426c0d31752157c15c82b301523ebc7ae86210ce6134a3cccba9037a21343cc860581ea1814813484d837a2ea440343d383760f4c5ac457580c6098224ec4ed284d04fe24e857480d304fc034439981620e620c6c18d138d212e07f8afe9083086426e901d042520f60da869b1491182e305920a85d70bd41754805869a44523f9d00d198d13de26e84f68e4f14244024665832a1994a1e40618bee0182390c7f301222782094c099025119e64bd92fd1359161e33c85868cef018c319c06b27f115be0ae8b868a4f018c29344e9a39a14548ee40fd95d611cc270961b08223e2407e43ed9b8a0b3e1678dd907da2b241d983a7075e332c6dd8dd321fe01f49309621182e1d246d884e91bae264429f44e9859e37641f68d7107df00742ca8b411f6a20a21bdc79306f5) (ReplayFast.packedGroup 6 0xebc1d390270f163bba004c0190036002c15182b90ee2016415182b90ee20064212800b09de3884004801b06c21cac38580070566191c0fe82471c6e39942a2823504b2434c6f841fd876633a202cc4ef084a210c1b087350dfe407c339920721f9002e00382a305721dc45f0808900320acc76e8c630036554c7cf8eeb09e610941b0802b0e561b5402c836d087a002a02cc42509aa140427f80b70cda1aa2005c0890546006415c8771000e0acc76e8be118c6006caa98f9f1dd600ac20c8f09084a13cc1b087350dda1cac36a870b0c8e12940cc85df048e38ec73981fd0a72002c07180eb02123c0c02c926b085209dc349843e8a7301bc03a809b1de602449318538894b109400d84f306c21cd437f901f10863c0c0a9842908c1106621284f306c21cac36a86750342106487e80b710861354903836c887f1c5c779400785460ae45f0808900320acc00384a51e1a318c3b884eb084a1dd439587410e6a1bfc3988751087e3c0c36a8387003610a431a864501c6425c2dc9485016e188433484610992054c8a546459c42431c0cc815302de1914230443f803603ac1fb901f295a11a421f44a585460ae43b886b90ce6001c3588be10112006415b84a518c22d1c00d86f10c4202a437c83b319d91be65a387710ce613bc081807d013606642e18a5f1e011bc687e83831dd21b763a48102894b0a8c15c87710d7219cc00386b117c2022400c82b7094a29140d486d70152188487e8381074e315c3a48c588daf008c52287710ce613bc1d38c5900fa026c0cc85c314be31722e1c42901f9129600c801b05460ae43b886b90ce613bc212838706c2170c87e872d09aa188436c91c7094a1ac45f0808905460ae415b8b070151129635c82a305721dc400c842500360e1c27783610e5a1b6433985c309aa471c87e86210b76001c736842909491ae61728350800f0a8c04482b3000e3b741d78ed8800f0a8c15c87710112001c33a86731e11001e151801901122f8415c87710d720adc5ec84eb00361b5c2128f0903420ec418d838706c21c3426b84d51c421cac39682470012001c38586d91ce638ec1168235244257aa36bc3af003613ac21285c3070e0d8426a872d0db2471c73746b99e0e0ebc78646b185461ac40448efd075e3be2358c01905460ae43b88be10d721fec39587410112576435885bb298252140a9862126421d7a35cc6b91df51ac615186b108523bda358c2a305721dc400c842517c202242d88efd1df61ac435cc38718b51ac650f85951cd5199e21486930026561a31ac43d088e48dc775461981c2496211bc30900ea08da0aec42502b9177e76e819d19dd158e7b98fcf0ce63f322a9c0eb0d711296233899305fa2804249c9930502229a245c2811ecd0e2e1ac886704ea21921acc28109250c160728e0311d90b4e0c284812c063f9a0d3c19d003e03a42de83092556045a0aec4f301d216f49424151990e294462a4089811225540a8408984a6149c124808900320acc15182b902ba06648a18c5b194231f461983090e5241b492c415d85460acc04482530492057400c81a70d6e160c1918be10a4e316c6248c7d17ea30cc184819d10d224c413b891e834f0a8c159808904a609240bf815d00320d64169878906462f8464e8c7d034e0fca169c3590a7a434c5f08411184209b462d8c4918fa2fd461982590612571a0f7c3f30e42310a044c01905660a8c15c82b700860b4c129824902ba05fc2b380d1177a05440448a4d1f8e0c142c081ee860b3424890848b03de30a43db41ef9a1244840e4819900360d644fc83050b4a054c6489291082a001437c86f103de1c847d141ef80864d8ca4c92691ca502260218bbd02a25b1c684912101a2199c0e481ef0e422d34a7f85a51026191cb0083d70d6a291c86984a52c2e3e2c082808906090cce62286e685a70acc124804305460b4c0ae817f012205441c586472aa614f459e833308230634649438b8122010c15982a30f12521c1918333931e015445142d382ba02440a882b30492094c02182a305ca05fc16983f3174221ac99588ae85a71fcc0b08721154d02de36e80ee80330acc00c80b70492037c15b82a3060601ac0ae809102a20b4a05bc2b9056e0fb405b82a31b0216f400c830300d6305406f8dd5158a0acc6d186211cb60c6ca5c8dd1082a106c31a86451b960ccc1c58db90d622baa1c5cdd51b46360412384108667375460a8d6f045a2b1466480bf0716371c23994510dad0c6e27583328033006415b8be1016e0c6c60a80df1baa0acc6d182a31b020ae472d82471ade35641168309082236e426cc7f3130910466ac830907da13ac2de870909f613f46d78a4d1a85006615c82b707da02dc06f831b1baa13ac5f08c15158a332400c8d6f045a02fc1c580a91cb6371c3a48daf00561f445a486e30b221b5492f83e2871716c406d8dc311050cce33a84210b850c6e4aa8be101be0adc15982a302a2057412482d39b821e241918d511b363c5c6b38d79181a0c24168c22d1309037e05b82b701be2f8460a95531b5e0e0c323853f21a6350c0488d6f043e21e405f8cc9048e3564822879481bf0adcaa9864717c205742d380df21a6359c1248101a08a1c8206fc777181902de1d982b7054602dc65d810105720fb4380867305a232dc2a2881b0612037c1d784150636))) (q (ReplayFast.packedGroup 6 0x54c21e883f1fa50406ad090d7098d02f615c80891f82011e0238019000e03a415c82b709e20ebc7648101017a04a4710841521762cac1d383b31d6203f46734129808e2f8415c844b2aa6163a05ec047057202f435c801903320674673809b00fa0e9c7584101808e0ae475d40bd817a0ae402383a71d621d2475d40bd857202f45f080892bb2011c35c800705663a945958ecd075e13ec7648101048e38d409483090a8a0e9c9d78eb103563b0a080c3b319cd02f60488d02808f02f432386d1017a191caa98519008e000c15c82e50202434c0a8821f0706383a0a8c62b1109040602388790572000c05e86470a7e087c37381010b56434c29e85070f2e0ebc1d983a71c4e334c70a847919e9040605e864717c20ae48698e1c817b02f40018387057202f45f08c010dba0fa205ec0bd008e0064001800701d2022415c82b72bb2091c0808151035208b42ca81d3814a220a0d4c103075e01f47e78fbf013606642e18fc91c41054615c8003008e02f4123810117c2022415b8091012a054408183af1f9e3efcb1080a921fe34ca0a8c22d0b2a265a080c6e717b64b8458240bd808e000c044801905660ae412a80bd2bc648ec33740bd80360ecc69b8b411a29011e35c8003000e022415c80bf008e34a427881011a6e16541c3866f0e92345405e88292bc23352080c08905660a8c15c864721a619bc7559652808f1ae4001800717c20acc15182b9048e011caa9864702020154869853f0a7a41142088151061227d20a8c3831c9504060238647048e14fc8698100822f191c5f082b3054614fc869853d208a10444e782771309011e05d8019000e03a404482b9056e576408b8bdb1f7e011c1d38faf00fa026c0cc8e21082a2d5407e8fc8808f0ae41238e5f0d720064001801b000e03a40ff8be1008e0fa43a4815103a5045e0018387022d054611b8075237d045e001822d01120ae4aec82470d72001c15982a3022e0c2405e87211a5a05441d38f8082a3091c26c41179caa09a488f8720817b15141848595045a02f459d87570e161b5411b82332512096c1df411190ee02444c5400b8116191c8698eab04a900261e1905680072f841598111000600241d9824717dd002608882b300062f8461685450572321c00c8007075e320404484f314960a8c15b83b3074e31f45f78c7b21fe01f4b10800918fe34cc00580a90135002e64384250b7a292c0ff8199037606cc0a887290dea1d043a5922d09ea10f41b38f6f18f100265f08003056604441d78c811496170a001c1110032001c0748be101120a8c15c82b705ca06a40048a6518be30f4011854500060e9c64c83b319422ffc00581170dea1c2c07092570b860c02005c3b300162ffa001c00900060e9c64c4003833a2ffc62f81990006002e20a800b181d000e62f8003035711cc21484c2800730f418480e9060232a4148871f0e8a000c91640098b7a13bc3398425075e01644db881b0012114c0cc8c37147e2f9c3b580e10e8249641d38307061a30c4619807d0136024406680d5035630d4827927c835701f44088aeb0d86438413141a9822200640038be101120acc15c82b70352317c33989b7048e2f8a0d4c11117c20ae40d4824707662ffa0d4c111000e2f8404482b9056e16f4277867303521dac2f48c0f0f66091c48941a982222f8400c8741048e0ecc1d38bf3253a1ecc2348f0517ed04460038be10112006415982b9196a32140888c3b035226dc39486750dea32b43a0824712264a743d984691e0a329a088c2b901122f8465a8019084a13cc0038a610566321415b8309034e49645fe871f01c21bf43b58729245606643108111192e01f404d80a9193d06a60ce824717f901660118425016d007e23984c2801729941d38ca101fa3262001c0e905221c7c37e85450006445c08a4009803e0674299400797c20a8c0048a45057202241598c550016001c00c81a917b20e9c62d86d718b2024404a90ff0a7e5884265400985460ae43b88019084a002415182b3000e002c0d580592aa6191c29f853d21a6164427a823503fa37cc1d38029043e3b849618eab1c7107f61c180088357001c5f082b30546554c41940598012014c02a800705460ae41598089001607f41b987710ce606ac02c8509046b0e0c73341fd8706554c77141ab85460ae43b8800b0ce60024029805505660224003851906e6016428581ab0d32196c13491cd233e0b9418182fd04f6015405d82690cf24734a68896306560e2a0d5c2b9056602241b980590a1609ec4b991cd04d1016629e87cb06062372004c01905460ae43b8800b000e0acc00480592aa6109400d84ef06c21cac36a8ed300560da491a857909aa140433580b680b3006415182b90ee2109400d800b09de0d84395874100121d7c36a80070ce643f405b862109ae135402c92351dca0ecc67581ab074e0ebc2c88ee11dce574c5754059aaa6001a004c0072aa60a8c15c87710032006c00580090ce60a8c15c87710032109405b84d721fa188400580070a7e16440d540098012066421e82a305721dc400c84250036002c27783610e621d44395874101120acc76980591dae03ac1fb94ad08d219a4263844080b30664151800b056607f4003864700560acc1518b3305721dc400c84250036002c27783610e561b5476a853f06e614f4048879724c6) (q (ReplayFast.packedGroup 6 0x166c04994ff09f2068c38285a71a1e4a82094c38f2265046e6b0824904a61c146cd874904d2365c88f83830e41045e2b5811a820316043939678819b08e40b040c19d6e13ec74d40bd89060f9a054c62307d9029e0ab819f0009008605e804301520084539824715de1b9c0018b0b0eda2c1c16280a7044a0d2c1a684e312c221d412f80c0817b02a40108a730d362a84373800316161db458382c5014e08940f481db069629040bb88cc8043029c37380a900062c2c112851903b6078c04580bd1fee008459582bd055e0afc06640bd815202f40108b2b057e1b9c0548003161602f40108b2b055e022c053822503b6078c15e80cd83821bba010c0210152000c58580a709da1b9c1048a59160e1d7456882ad0e66127c1b040bd814e1464054859b173502a605e80a9014e146436286b3069a094c2d78260817b02a412380a70a3202ec048824f0132138c05e8333149502f61a4834d13a902a600180a909c6000c05480a70dce088428c83490d8a1acc0ed81e3069a098434685af0ad60944413838104362dc48f5898e81531b9c100834d009e3dc413040a7814e2c9408b834f00062da2053c117014e1b9c1a4834b017a02a4045869b048e1db45778b0700060c2458582c5058225d417a863b13f502a605e89a701521c4c58c40bd814e0d241a68101017a238c26740bd800602f408080a9069a033413040bd82021db405e4101822e029c3738349069a022c123876d000604a40808259069e2cbc184896305022222094c00304a61a6c35d83490d660d34048806309c6026449a898f0d3217f411f893711ca27a4291810d1551045e05386e706960d3458781170116091c3b68af51666000c12c8b53043a0b144b04117814e2e040548a7f07662e0c3898b76817b02a40018a77017a29ea080c00315e202f457940cd811602a437382010d8a07b402785a70d1a13e45cf83d72541029e053824f0152033405e8251055229dc1d98b4a819b000c1288d2a817b1b9c1a5834d043a0b1445c8874814f029c05e824f14e502f604589a71632169c1d883a916422c5434a8acc8153138c7b840a7814e022c1288956814f093c5474089884a22c2014c029003a13b427e8387014d01d6048862e80df493c5e1405188661d2413483c907960144b12845d08be44ec024863b0c7218fc2bd804f15b22c8c26e86bb0b5e1a441e9911c80a309a41e487490866111c226836f0092014497f806f09be1a0424784c080df10cc35d9497251d01462198749088e09a41e4844d00922e3c1e5806307ce1d6435d924b251e1a442cd804f2aa6323a024c6c12521011e3408689174901162858ffc80331e742c1902d22ed002e311822f23f5001e0ab88568007011400586b90032000c00d800701120acc15c84f3084a011c681809100a226dc0df81a10336014c02b804910fa221c03a869f09723fd4440864b072a11c2028c019000e1ae400580510e3e1bf4198872880a31ae40058019000e0cb492c4047884a13cc9434045800e002c2de86b90032000c0288673008a011a02cc09100c62362023c6b9001601443398047000e16f45f08019084a016440d8103048e098c3a48e5280a3011c0058003000e2f84044801905720adcaec842500a201bc05e92590e3e038437e87330ed61ca43ba922b03322f5c310809b01523ef205ec047000e002c2de86b90006022400c8309048e39741c38045065e2942028c00b0032109435c80030036001c07481ff0112014403a8029017a0384920925905860c241238e490c12376a05ec42500361bd4395811500921fea03ac0e903fe1b4c36d86f50ed61c740ae405180560e0c3d84047800e002c35c801900062f8404482b92bb2011c028819d01d2109471081a717ba0e1c692842724763972028c5bd003603a469a8425070e0c6c7108361008a1cac9028618808f1ae40058673000e2f8400c8047234e19cc2de805917e21b749b140478d72002c33980070b7a000c00c8045870e016200fc4470ccd002e35c80190006001c07480890572011c022805100163f4c69c819d2bb219bc1c38e210762105420e8fd1003e3f2a005c0890572011c0228d3905660a8c005866e80a3011c04482b9008a0acc15b81c900321ae469c819d0006001c07480511fa657641c38e21083a3f2c7e0929b1a7219bc3a487b31f2a3984015843080a3022415c804505660adc68482a32aa6578c323853f04d2434cb2985a31d560f62022c0470d72000c0038be101120acc15182b900a2011409482471cc25b1c1848ecf00ea554c3e68117113d01d67e9838705a101160288101008e022415c80bd17be1ae400c80030036001c07481ff05660a8c18186471fa657641c38e21082a10742118fcb1fa203f40a28fb1048e39841848075013241d47678711045a1b7c467804510ed014608080bd0572022402386b900060acc151824700a2024406681291d9e191c49b8fd32d8a1d54116898e80a31ae400382b9008e02241238e61061204045ef800305660a8c04d807900ee25043838050825302f415c8089008e2f7c5f082b701510406023808905722f7c00c8007000602f435c81a11fa206641238e61061204a415182b30202132440b816f0d9a2f8415b853f1d9e122c7e980a9045a21da094c01b01d210542148fcb0b8a0a4438f86fd0e8a1ccc08a83f50eea) (ReplayFast.packedGroup 6 0x24448a82d10ac23a54297859c85a337a419f90e912bd0ad675089048567000c04a80630ea61e449c78091122a0264123824f01160ad448482ed0d7a44cc15942b5922a1d4c149829520520ace49b8289240a0cfc1b842a3812a1e440018063048e094c127829f05460b243eb92af263d0a8e4da8003066e018c151869d0fae4abc148879309ce3cbc2ae42a380c658ac230429f84a6093c0019477234242da148c51321d90a26141903484ff0244031806b0cf6417213bc091126e018c47a84b700d6097c33d920506e1097e47a832f0a62263a0e4c06b049e091c12985e50d9608fc2fc8801009e1ad435b86570cb60b04826826d04be02543eb81c884bf09841f390548393008435b8851063a409c07d8f611709066e0cf804f0132025c127804b04a6091c51d85e503360a240e4825f0ea60bdc370905a84bf067ca678e871d0a19cc4cd41c9937e236c4e185611d0a31440ab8d6e8337025c04c8a3b009e09840cd91cd04da1af48e5875307c6279a068cd0901a2072403681a31922282c94882a108662aea12cc021132108de35a8392825f008409742359bfa09a2119d35707760a2c2ed8144844b0cec06642218be6139a10dc02103e62c4a0fec013144107ee88f826883db000c3f141e98b0620aa0c6c18d0cbe40a20d5c6cd08dd069e124948a833f067c5f081a7239a067c03580630346380c0d541e383460a820edc02100c605c441741bfa4b63afa0d4c25524b604620d3c1a70352080c33e819e8357067c035806307ca080a0d4c19f00d6018c0d5804b034e076c0f481a9037e175c46f41a98042069c0d5825303b61ffc0cf806b00c6012c0f4839b005e16c4a8c921b2292532c12381a906ea0aa40b88b2303c617ac54584e104d22b74b4041e3a8c248f20d4c021033e01ac03181a303523a0c6ef8e871abe3a147168e7903f6151464483af0b7216ec74082a11cfe2c8c0ca8429286d076e0cf806b00c606ac1299519034e486c8a48247009606a40a982bd055e414c5cc81db03c6357c7318fa5104642fa0f1c5b12436532c0d4837529c217d43ce84330a2e2e4c27382a704d212ac24a839705ea28c20d5c19f00d6069c0d481ab219e076c31481e9057a27240f1859b03da414c58f83bd0bde1f4a0f6c3750866072415a893c83c701ac0318e8319ae357c73184ed033a03a40f18e2083d306a40cf806b00c6054c6f78e871abe398c0f281e3aa32208a0edc19f00d6069c0b681a903b606fc2e58de683b706a46f79006837f008420a819f00d6018ca8c81a3073600bc0ed81bf1645076ead487e70ad61f4c565860f0bfd06fe20a81a911be44c49f441ab8042067c1cd802f00d6069c59181ab243640ec425878e835700840cf839b005e01ac03181a32a3213e40d382491b56080c2d085a910a21994aef83d904d106a60cf806b02ea067c41380210356067c0d4868d00d6018c27c81a30736050401781db037e092472388910ace078c67e937907520ec40b88b231e663d0c4748ba283c700840cf839b005e01ac0d481db037e06ac10e8cd107520ec47098e231f562c8a0edc1ab0352076c10e83b319a1076e2af81ab035250520dfcf49043a38a20d5c021033e01ac12981a9035608747a48063073600bc1d38f330c2a0ebc7a141ab83523804127834f1c1106a6110822b033e1a340018827070237e20d3cbe1033f069c0d4822b033d06a60d481a7184a08740cf41a9834e08a40cf41a7834e067c11782231bd5069e60c8c4f044a067e0018abc82bb0084407827f001e214415494612cb505462468f9b074a3ee20a2c0030581046e4228f3b04c1037e2c091dd217100b606f8c09005a0574ab5402d9ac2037c6048d3f033e36840a2811b1b4616541108381005a054424e82590eae353436a8739074e0ee40d3419f81be30245f0819e834f403c6cc419f9a7e35846c2821d03f6037c604811b1b4613c42cd8d970a06067c12b87ed25523ffc0d384e70b721d342a285431a9a59546cc41a78a0a20aa0cfc0df181201ac69f8d611b0a08740ae82611b36067c55f85351311067e01080df181201ac2d1839b0a7a2afc0178b232b8a1cda06fc003023605740218d6101be368c1d98cbf075e367c1d38d991b3643fc010807d013606cc0dd8247033616b400b929f08e6067c1308f6b24361eaa0cfd009223e079c1cf810509b60a5410c40df9ac2010c0ae811b1b460ebc1d383b31b3e36646cd8cbf00fa43fc123809b008206ec0d980df033601bc2d6908b0f5e587414f9087052a12ec2ff82c08337591c027826082c3591c390415d8176046c6d181611b4235842ca84e3181208b40ae41618236368c37d86d10042046c6d18d9b012a0ebc1d38d9f1b3243fcb10899082bb2f1c6cb8d9b0236368c1d387491b3105163468d968237046c6048161028a367c1d88cbf24c2366a0a2c1451b360574348819f033650ec382419f804205740bf8b870d22368416085690d161a0c0b08d6113ae3d7c13286c920fe187c6cb851307023444390419b878a09a20b0c56b02bb046c6048d6102ba367c1d883a5197e36646cd824d0a9e19c487f80d31f2658146cb8da107021c820aec253004205146d0811b18123584382854f159a366c2c880910b4216a4124956b1a9a34fc110825902a2365c01a874682a34cd424e41458042046c60484e304a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1a281bd22561e1401b87d68073052c03b81d903c20d1425b8039037a048415287d90f0a2034171403985fe0bf40a5807703b207841a28145038a0a5425e84bf002e00e4722414b8296137c10d85e489bf0bf4243809720921e441c9414b82960e4c1299048899737ec672950687970f2c0f744418b0640b4a76804e885710ac53540d38882016e06991930282026c12b8268807b00f400781ad036a016a033c4cb00cd13660319496888301dc03c844089af18ec3f144d5a23e55621cfcb63073d13462a790a70026584a267c3070bfd097e2d5825f077d132e018802f107911e60de8435086204ba21fc0d3087e0f1c13443bf854614f215ac435056a0efcabd844908ea07c20b9c265081211e43f584750a2a05ca213c7ad0ced0216027945881030204042427faabe58042ff94ab084d05ce38a8172840b06ec0d9827f040903460cf84b705ca01ac0f983410b36010409390c305662b5c0c4818b099e132c23883912c020342267c53b278a14fc7f782588997062c0f084b7099602f413485ab07b23f9c1b686312abd132e534815089870bcc48344b780c601ac47f44b180c6024417982e711e108d625c8234894b1ed412c449f8b4e19f224ec6290fc5126e0818fbc8437050c10d448f84d60982245c77b078a035a238c1b30565095e1e58035043503961a0814480ab27a4072825708e10126476804911c20d5417989688093069c02488ed29dd01264ee848b034e22344b4805511da2c241a982e7138a050caa186132166032406389d11266022c04e832d06b654a419f89ed10a629b4a538048891b0d0c9998241076d122e0d3888d13d6579c4b444838a32067a0d3c471012227a40d3806311c211ce179835488e311c4b6282490156018c03593f90686018c40b846688e3069c055806300d64fe40488471121a0bcc4a84471834e018c14184711222462c4614471834e0bcc53c41a792d202ac031806b27f211c4492809113560d4426888ef034e26bc2b09409232e26a440a8986834f0d0c0d38919102d11c64929001065615dc4c341a7834e5b12237c3352d2503f60f0916914ce2b72032c1df02ca0192010c02101f9118e010885488a700842f5413d804204f2225c0210ca91026010840888830084594443f804218521bdc02106f510e6010853688630084403420580420812042c0210109109e01085d48847008424d441980421d0a208c0211025033e01080ce87f300841fc4173804205ca049c02101250fd6010858883d700840f542e380420b8a1ebc02121a10f4e0108b38878b008481f43bf804224e21d5c0211b9d06be01081ae874b00845fc4397804223a21cac02119e90e4e0108b5880b7008402d438f804233fa1b2c02106c90dce0108f7a86db00842ab431180420c420d8c02103610da60108a2686cf00848a0435f80421ef21a6c02123310996010826486970084342434980422d0a19fc02116450cce0108f6a86370084538430d80422dfa032c02100c90c2601087f6860f008426f4301804228da168c021145d0b3601089d68593008442842b58042173a159c021105d0a8e010879684ff00843504277804218b212fc0210871090e01083aa847f00841af41f180420b320f7c02103e1072601086cd0cb21e5a03ac64700e905760c48820827358042ff407f804201fc12140dd87d2466c00a40258006018c048808b049e094c12380950132138c151802501ba04e40e484c703de13242fd8b610ffa3e5c2149133058224dc390823f255e05745a680150d5a03541348e8b04be1eac7ec8a8315b907be001808b03dd08fe13b8791040d07be048884521c21fe41838e1b04ed072606e82a30132094c12780630122000c3658bb30bf220043fc8afd039104e68c884c70cb608fa06ec0250546138c04c8095048e094c12780630122522c0f788f501ba197c1838139069e09fa10ec229043a308a09cc091126e12dc03188e509c6420c159834f02710ace00182ad057e2d8419140dd89c6022c03180910006037415f82b3056a44cc3fc87fc856b23d449b908304be12dc2b1851d0a8e3dd2159d2ef04ed037603188f501220acc0a285fb0bde23bc18384b101ba2392159c003055e2b3c5458c1a83df000c3098791210e1dfc3eb890904160ab4472915301bb04e44c7894504520a242b08cac804b0a8c2718099012a094c1278003012202ec15980dd0c261e44843877f0fae2424012820b007e0abc3fc8ea1056a1324aec841507e607bc38c8e92856b0fcc3288e9081bb0acc15184e30132091c129824f00c623d415a82c9024a0afc15785fb11de12c4a838c4d1ad63b1406e886d02ae08bc46742c989c6018c84a94991d4240545268749033e3d1c4c742b580c6093c12982a3056623d4164809505690b2631d8124856b024429d85090042138c0318091278a42544c894812c423a2a159c2a3012a094c1278003136a2ecc11f948b1a32588428496d704d24152151c099012a094c127800300c61d4c17682a305a20acc48490250592118a159c09500c6000c3a9824f04a6026417682a305a2024427182af052a1a743d087d7007e432c15a42a3848e000c04a80630ea61e449c783070546091c001809500c61d4c3c8938f060e024448a809906020aca183c7a522650c0649b84b705110bb6123824f00060a4c17642d180c6) (q (ReplayFast.packedGroup 6 0x34f40cf8d4b00e207dc2a48d89070202040b04077874e3622028c4f106c2049420a83ed07660e9c1d78cbd1b12363c6c5807d2c4243fc0288307087e361c60380771b22157c6af859507de20a47c283b9073d01de12f8076824b176c20a8d8d18260ecc1d38cbd1b1200846c5412183c21dca03ac2e50032048482982e5003204843678567178a176c129855f006e0ff458f83410bf60c1c03a864b26823fac15895cf23aa23d2090c06b05ca013c090875300d604941728337255e006401b87d3052208444829419169a16a49ba8958824b00642d8921b03660484172809110c61d4c0358037036e06d4025807d12121eac1a082af0b5a049403480390956158c115862315a632bc0ab82ce824b049401c95d71bd106de0d981b50032532c0d982e50ea6048419b809705220a9a0d9c75302424abc00c82470492532c9d5925b229904861728753006e0d0410585830f7646e43ee9009028e048414a814d829a2d9200cc2e50032190a01cc2f505ee237200cc1bd00d60b94027850b006e06cc00c81bb041606dc11d8038836f1b3c40786130a1640240ee82d9036e51a20ddc6130376011200cc1b305ca01ac027879d052e00620dec06b05ca013c01b81d70366573c8ce81bb8c261b3c285880f05b21faca3481eb036f00240dac34104a906ce36781ad05ca01ac027850b042a45dc845823d06820e3c27341ad80d60b9402790d300d60b94027850b0d9e04b4090879f035a08548bb95550b6e422caae83ab1b3a08f43068f3f0fd609241b68d1a835b01ac172804f0c2604848dc82ad008905ce09b9360827b0ed412c412f849244ca08bceb7045e3122082c647009d034e46782e912e9033e048853a80f702449e24079801a45ba03ac26908be13043308172806348f401881168013000c129905304d200242d18c6904a60ce436782590c621fac0aa8dfd07b207840ec842300de013a033c25320a5016e19a829b028900f61059086802719245b0861321ed002604886cf0026019c01e8009036a06b418d86b700b6013c89d9561089e0f2a02dc2530d9e191c2d74009802611e43678091007a00240338253247a10c404d812f296e01ec03c84552916122489d8365009e0cd41528a74807b183c067803d2479004e00982530d9e024422a845b017a44ec03a85ae8027094c04880d30026003c813805b2a021b3c00780cf03e21f7419c80370b5e4c5432392310fd6013c08281eb1499034e0d986cf0122540406781f101a606dc29a90850c8e48bc98a804f07f204f452641b78d9e06cca80967a836700d401f804f060606ca023c03f006a011a0d9c03f006a011c22f41b18f3a4592004c3690011033e35a8611019d066e01783d882ab07c43f5836c829b2b540a240678fe2019c922414b8976569cacd81f908f607ba09dc4ad10e1045e01781b080ff0af431d9069022e10cc21b95c50276052c5f0864302ca05c4048955f055e0e6c159802f029a568480d807f02aa10442d38253090a035a0aac39b012248f412a414d8c76045c21984372b8a04ec0a5814d23e20b7a0a6c39b005e41a480d863b022e10cc21b95c50276052c5f08091029a05542ad87a304ea0e2c995889482ab0d541ac827b0502283a0a6c39b005e41a480d809109f22f8431d864302e20acc08b8433086e571409d814b0346065c56b85090afe010c2ed8ab7029a192c18f825501160554064817fa1e60b9c17a889c82ab055413a828105ea224a0aad019069e56da0a6c09109f2068c0cb82af04be0c8c54382471769052e5f0864302e21424283809109f2557cb00862505f207145b78fef106e3d5c20883a302a104ee2fe8117812218ecae281a30272141c28481c92a565242051c197056501de31d8ac12ba6548420c40698502461a023c14d04d1010673e8d670182312474d92350e7e28f201bc0030bca07cc0348041068e00dc25b8077057e063c86185f31732202c130961d0f4a1f7c05186f3048e594427380470f3501de00185e503e60d1c01b84b70d2215ac12983e7051e3fac245406980d2000c2f2406980ee01041a384b700d20a3c12a929d17320f9c6934069868e07cc09390c300ee045c0a5806903665aac03b8041068e045c09381f32186052c03481b302763e140c5961d05a60552034c14103e600dc0e281ef097a12fc344904d06da0e7426d84e1101a0abc03484490815052e1a384b703e6049c861814b038a000c2388a3a829701dc1a381b32d5601dc0208347036604ec7c2814b09ba00dc1238185205244fc0f981272186045ca95815580060a7c2658a9a8297052c1108036829701dc1a38247096e07cc09390c30282136c270865701460a9c2ae813b0f7e06cc1c98301016a0f8c82a41178bf200da03bc037096e1a4433f856b090e0f9c03b85f70bda0fd422c8bc906ad01de2b584b700820f9c0bf8037090e1a1c348860509f20d5c40595de8073099c1864037896e0d1401b80030082179408b8c27024e07cca94835b1922051486191e523ee055400b8033006a0f9c1378a690542349c2e88b87292100de00184b7009600dc1a284b7028a094c82492d5048e12f40dd91a300720e9480484530d9a098427081b68073094c82481bb036612dc2f282b3153900de1a284b7029607840ec81e7007200dc0a281c5052a20343a78041040a0c2c3e0819a806f) (ReplayFast.packedGroup 6 0x7947358005081e240421e8459206e434c6f240058046041c1478eb71d76017431b87511892006c00384291d6a02dc07380031cfa1f8c3108005014e134c0d0920881c310f4207405d8e62008c624801b00ba3aec062c00700460a3c0778eb72902021628f95530109017615c802309ae0222003c02300ba10540038ebb051e3adc31d81ec816f04546b340078bb6017420a8023051e3adc0038d67086a3ad41d78eb904a6337a02ec0c51ace01742af872f056e39f4012804a80bb3ae4129805d1d7603146b380231d66106c1478eb7056e39f4624801d0b7602dc33481f929023a6c07794b90e561cd407086ed05de55c414841f98a1214f4318864105a215b4082c249020a0d7cb1d40b79d663aec2dd80231892007420d8cdf01b602dc55394810a9e142498a8add2afa07bc1a481af03f1031602e800700ba3aec759841f01110176759805d057e10746b3405d800601747598023189239f408b82bf0c76359c0ab82af057e359c73e8e6b0b8a2d5c161883480bb017415f8d668113008c1478eb680bb3acc07580231892006c0018e7d02ae045437b86e500ba418475b405d804656b402e8c4880472f8473e86291ace031475b829d1cd6008c75d80890f9e3792011c6291ace0314035806302e2008c20a841d2a463acc0d18a630565008e75b8023051a55ac101429d853a0abc75d429d8c52359c0628eb70046109414687cf04050a461568e6a851f312428c801d000639f408b828c8413111c07c840d08ee1a4c2168e6b1d76146473e82091bca0dfc40683490e7a1ff4230401f803e0b146f2428d8a320a346b3828f2932166ca3c428f89da000c73e828f1d760abc73580e9218e41840a9806b18910a3e3118a4e851b13b414683610e621d4415682bf1cd63aec2de8003176239f2146c5190c525262003ceb3018a312475d84f3051a000c759841d01d6312473e800722365202146c6210c8e206473e40c580460314759826f1d7613cc14686210aca2cda146c0c51d6609bc75d841d09c6008caaf806b09f2054c0b8855308d20e841ab8aa708e2100a062c0c504df18ec03f853e818b2a5c5f08e7d09c63aec212956b073601ac0388abf005e0dd4b008f57067e10a422b884906ad0176a40926b1d35009e75b8c4902ae006c73582e501d2041ca4c84ed20c2079420e84152a463aec75985cb003e0b0c01380411d3610f468f926f0c4249cc82a402786fe111c924926f07a9007e73580e920c21054083952302ae079475d841d1d66172c15e8e8d0036000408786f50dee03843728723051a28f417d85c11d361884939801f048e349a000c157003603a40ce80010dc60384874828c8003017400080270189099e20a93e9215a105a132c6830d16033c1118569170e09941b340cf8546033a132c0631c1a1d4a111c2230457018c2b4858706cd088e111822b07cd097e6fe87208447088c11588ab1cf908ae34a86910d064302111c68b0d06088c1df822b26f21a0c3458309291a499c2b48ad904ca4c5457383cd04a65152115c56b04d20f9c11583c909c60602115c2cd07ce018c111846708ca114425c844d03025b6431e834c84472e1ca7f868304b108862cf813c8437082c3dd412583c21d3c1fd8124840b01ac03182490346391a0fec03b2022079c285914504321fe43dd9120838b09641df41bd8c8218c40aa41bb915a22bc3d3886a8367096429e41b1892a12ac4de4147a7ea046e0a3913c80e318ec00181b300d62b5c08d809103461b3c29a86290c6201c40de8169037501c636781b10fa601c457241bb836601ac22d862908b2046c04884f90d9e000c27081bd29fe06ec20782c1049e41920dec0030b6609441c741bb823602440d981a31c0618a4035845b08b2000c56b80430f6e0aa40dd83051b1a0d3c4e541bba17639f44ce82e714122f3444b41b382360586001804e8237058431481b30236359c31d81b30236018c01181a302a621143108ebb09e62cdc0388eb282c306cc08d853b0a1211640018845278a06dc0b08a9d1eae116c31d8e7d1892379475d8d67044610944ce41618236000c29d8509055a0afc73e8c491d3637940b08eba836f3484138411b80c64f140018575023620ac69041b38a7614249e290e1036606dc13091cd03fa09b4124824720c906de00185272b1a00941298a348367000c0d98527004a39f20d9c53b0a1201aca4080031cfa312474d8de50446234443c81571ace012c15682bf177205861b58e6a824b0a740a2407782f60c5a038c45b08b2425a028d5bf1e9900ae6c580511b2600ac2d38125197a01c460383a91b1206ec139402b9b22357c03b80511b2601c46038125197a362c0d980bf045a0ea46c4854f2c720584af5802b036d05866c581b300a2364c20a844b1b1901de0928cbd00a2364c0388c071b1616446af80bf045a0ea45e38076824b014409240779b0e1d246c4405180ee05840de8d17180e36441c380510e5a1b646c58d5f27fe06da0b0c1bd076632f46c581610ff200243f14161837a301c1d38d8903760ecc65e8d5f00fa05820ddc1bb1b1506f61d98cbd1b1606cc1d3843f1b1106ee1c181b78e92361a0d9c1b3197a0ec46c741b384a6363c1d78d92824b094c6c94071824a01c40354125893e362a038cd91024a01c46c341258d1a357a038c0631abe094cab58249197a))) (q (ReplayFast.packedGroup 6 0x1af430783d2831324ac034883b05ee480a0bdc92110ca24ac45d805307ce01b40bd8455107614fc64e417b90ca157c0e1891b124e58cc2ac892282e742bc256806308b601a40bd855f031224ac49093470ae2115c0b98922831315ac0bdd0d5215e018c22d865902f61b341df890e82f712b449084ad215e018c22d883b0a7e0f9c1d78fbc82e72484432883b12560f9c90e8559123504fe09f86a302e505e6172807502ef049c0c7416987ce00020afc09d2d6e34220aac2a1028904e617c847123c9047e13080a681830cd40604101820242ca032c1d700c9045635582368217076c0354029844e00a2018c4e3006101260d3804881d31ee484140e78006086a06bc6cb0bcd032e0a188468017160c888400780d6018c0d187cf09f2005c00380d700d6018c27c81a302e205b40ba80cb04a209243e782c12a320acc7238005001609842b38e1b063a10441a78c3881af01ac03181a302e205b40ba80cb04a209243e782c12a320acc72380631cfa002c13093790ace104455f831c8197035c06587cf04a609241cd8527001e391c06cc2610009035e2b5806b02ea01fc06583fd0ace024427c807f01961f3c58b9519037258f422e85f51595032e3e7806b0736001e33e85a102ea09a4003856b0103013c2a780810742032c208807f0c521ad432e847f0fd620b43ea80d88197024403680430a9e02041d085810abe02446ee816d02e2059406583c3078e16a41cb83d7067e102480d819f0c1a062c0ca848108ba45b44c7843b039e0af455b838b1ced032e2c080912a3902060488081009d0286183909280d3042c49680cb138601a44c680a1152626fa050c10b125a01a44c6817b0196270c1978091279e2212034c0e70196042c03488850122035a034c971021624b4050806923b1039e06589c3021624b411c80d706620244442912103b2079c05980af26560d4c17280e711b603a408f81770086073a065c10b125a045409c833d02aa221445a815f15b640cc11c817903aa077c065835505ca1da43a987a905aa010c84f415f822a05544df8885021638fc4964155827204544df815504fa15dc4b8415582720d5403182e50ea605269ed87690c36185c1204139931a042c496817b022a26fc1958139110a018c1a9835104fa0b943a989712d8a086c236413982164f3c4964115821624b4048888502721f2408a414782fa4f3a08ac10b125a024444287c30356045409cc98d0656043a08ac3430ad6164c32d827f231d040630d848c817f0434254815f06aa02fc080410f82f64f3a085c115006e042c4b8810f06a5042e08a810b137e00dc13c89c2822b042c08a41178956501a08ac9bf116a09f4031897100d61f12085c037138602440018885021601a42c1810f06a201d40f98341024e0d6c0218b7b02ca04544c6864f14fa45fcb5b8c90822b089458691e4821f0ca4b2c80cd22ea0a640598da51739042e0488885006e000c1aa835300ea59640f9835b024e010c25091e48203056c0e681a481df12a4347938c81d326641ae89ac81cf02ec45a85830f06054c06b8091110a01a44e1892d06620d448af8753131a0a4c19a80cc81af26fc4e1856101ad0386085924281af26fc49689c32ada2214031833128120d448cb89bb0ea620544c640d391b2220c0298996818b0d04a2340c183120a4c3bc40b7825a1552053c3e5000902261f38004810b21dc143898a80bb14c406940418cfa00d627186cf0a6a068c27c806d0c5218ec31880350b46096474e87eb00820b243e78abe808303940cb81da806b18c4271806d08b213e429a86cf006a01042d9857d20c9010631885350442090c3f58ac70722035a01ac58102aa0402013c5830afe16043fa93ee804753a411c8bce803f051c103401ba93e0d42005c2050e41001e01a819a800b001400384150002002c00d8ebb08423ad42128d67003e008c320864708b20ad473e94b7035a4f12011c005000e1054000800b00363aec2108eb5084a359cb00853f2abe42b4b0884750822415200dc63b2b8a04e4a9581c90a7d002e003801f000a1054000800b01f205246b3801b2abe548c2128ebb0bb2106200fc007000a105400f80f908ba006e000863b0035007e0028415000e103c0008023212e174cb00884504b2191c220400b8a12111c9188377001e425c2e9960102d20962000c005082a001c0008447081e39ac0058d671d6e008c624801b0572526473e851f022e007a000c00b1d6e008c624801b057200041178e7c8037359c00284251d750006002800b0046312475b8e9b070a359c00d8415000e0ae473e804102ae295c21e86e90856103c31b80e31cd6043c15e8e8d00020b140138de48017000c75b82bf1d7613ac0028415000e008c6248e7d00ba3a6c00586c701c239aa02ecebb1d6e10540038023293210841048eb480170afc75d85bd03fe3adc3118023022e13ac00380f9000a10546248e9b01820e14363800b24aa10f43ad87510bc60aec7468f510ce61a4c75c8ea7049215247174005811200146b380231892007402e86210c763aec27980c5055a1cc49388e6a80bb0174002849d1acd017600282b71acd00160118c49000a055c0018e7c800b017431b80231892006c00282af022a03a47354005800e008c1478eb7010a008c624801b1d76031439586d5051e3adc00394811d36) (q (ReplayFast.packedGroup 6 0x68c81d80592c0209bc0aa408f84a61f3c021808b033e51e41f380c90149016635786cf014e0f9c543401b803602e405f801b06a20b9448a80931356023c25380bf016e24ac05980590c260d4c13080c101fa262c8b0855f01a6095411d908681a7025c84340bf816e24ac047805911060cb44c580bf018225bc33193ab0d6a506414982e5121102fe00d80b991b225fc09a931900b203bc44140b7811e0cc404989ab0036236402c88832742265a059c08f0036236404989ab06820cd4495898b021a12d42df408f938200dc495801b11b2024c4d58059110643ac05f898b05ca052498c401b803624ac0b9808f065202cc4dc8093135619347d480b700d1023e04989ab003624ac0f98127011e270405b806907e217844c5910107760bb44bf40b7803624ac05c898b016626e404989ab166211644d9408f8036023a059c0591106006c495812703e600dc4e0818b016e0704045918912de40cc861898b02820cb40f7835102be02cc1728043059502de00d83411255006e02c88830332043c00d89b3012626ac06989c1224a02dc4dc40d381a6016408080e1263a0d52069c01b1366024c4d5805901a6048cb06897f01da26e4afb80d88247262c0698093135612a40cc80591106457c4e085f9293e438c08383431395034e02c83e68037034c4e0805903321164091931d06aa038400d412381a627040cc805911060404087c98b293e043a070c57704c1034e06982e52655034e02c888322be262c04989ab26de25fc22c8069263a32ca05bc059066203841a9409381a602dc04989c102462454995412381a6024c4e08331016e0164441932b06a64c74130915f13160cd411c83b681a724ac06988d903e6049c05b80590682048c172931d02ee115c4cb853f07ce0f4401941238126270402c835106aa0cb4130898b044a45d48f2829901663692069c92b016e01a402c888305ee034c4bf813501df45f44cb40d3816e01a417b809313820164069898b018209841aa40d3865a4dfa05bc0931382016444180c501a624ac8af898b016e462c4dc80e1abee0982069c45b00b20f9c04989c1018a2364069806d2c12326c4bf843508660d0407282931e7a31f2049c0591106024c1948347067a03bc49540938126038402c88830396196432d80371372527c0a3892a812703842fb84bf125612e44dc817d1256016444193cf0652527c32d8b8b012615ba077c10f1315038602c888301c223640628037125602340a59189293e15dc4b740e1800601640a980e100da034c1f38c6c81c3054c48a40b780b2220c4e0833102fa4572047c0371255016602c8137018a048c02c8659011e02dc07789ab00c617f41a194770396092448a86650035016605b892b01de016403189c1095e4cac98c813f137220544c58f8f147216fc18a84ef01c104fe19891ad23fe0eb42514137816e24ac09b918b138104de04780b701de26ac03183530652527c32d81cb122a0d52047c0b71256018c047835506a60b9448a93190652527c19895f326de184c149943122a227040229578811f124407789ab011e12e4091c9b9016e24ac02c80ef135617f41a1870f131615dc4b7817d02460d3c09b8107028a0a2c149897f2bea0974163413780c601ac02c934d027e4f22091c15b28e1023e03180b7125612444e0932b01de4c6419884c7102a262c7c78a3922f616fc18a84ef011d02de01b80b7131603bc4d5813703ea02640918426826f270432780ef1356018c25d89b9030645cc4d080ad0c6502de07780b7135503be02c806301de0b9498c84b7125643ac4c5936f026e26ca077c05909c612dc495801b021a4cac077934d138204fe045897f25da4d6209bc059026e018c875813f271a262c4dc8815263105ce01b89c082b7052c46c937f06a201a4172931902ae0d0c0358f4118fa1fe41f39459003d052e031888306a609842bb8653131503f6006820b0fad00cea3c8b4d073603f40a58b4d006600bc12982470b62123a07ecb4d02b600bc0358007067e349c07e877a82b70e6c5a6414b89c62d32088c4670a3e052c21d40fb8122092469680fb00c601ac95794590abe03140ad931912fe04444e082652d09056e031809111b251641b192c9136604dc22292190c0201a403c957924f60df207dc55f06c609246968173255e05ec2af8363049234b40b9806300d64abc13e815b0a224b24056896b026e111430082e100f20b740eb80fb187d056e13e855f06c60924696817300c601ac048905d12c204d40ad8351020e458c9cc896b00d211545c8809906522ef20bdc05f174e0d542cc806905d21a9c4b08207259204c4222896a82e7018c04888cb11ca2e9a088c0c50122018c46c80bb22c24cac1aa934d022224dc0838554825b45e43908e8081e31e14132869c819f472441280f10c150316030803715f212ac0678061092206c409689c102e6031444388dd0116266c02980c303a201d48be4173910e049c3138625065245544b9858306a20b94811824b1476068c66e412d910e04b446e862506524562096d607110e054c6f483532a820ca417288f5025a17ec847814501160a545718da5012e405c4b940cf896e01868738491095a4354857865902e622ec067806112a624841d78188819f15ac2af88bb0cb205ec49081890d9617dc067818f000619220c7c55f0312) (ReplayFast.packedGroup 6 0x1e619484e300c60aa4127930722ce01be47a8350808b007c048801a803f01e4022801f096e138c037835080f3011400f84b7012225149e5915080df018c04882e509622454179861301fa231448b811b22ce1dfc1458412808b0a0c1aa801f04d216348a88283096e018c47e8352803f007c53c8045003e12dc031828305ea0bcc4638352808b007c25b806300de0a0c179804511ce462c45e404580de007c14182e5096e018c2b9957506a623d447e8613066a0a4caf98045005101be53c801f803e075c04880ab096e01bc01487f909ca12c403c8c8b14224cac49d406f80c60244512894912060bcc995401f815600a4055809121c201ec00f9083255e01bc30982690c82048200fc09101f602ac25b84e30a76142400f84b1017503ee0558647005102ee04880bb230227da05dc091265624dc1aa40ab812212dc031891500f202ac995895b126e017a055ca3313ee09d402f407980c60244848403b8a3200a600180290076138c00f803b00f258dc3f6897880f302442718063005201e4062810704d202b46e440799d4242541aa402989c6024401d819f003623fc062862100c602ec05580030212047403c88f5212a158407d8028823b031427188ff0076067c05580030212018c048905d00f3184c3be84e500f244f2084c0910036138c4f880fb262e533c2b08288815700ec0cf84e311fe0314b1b92ef0fda0de4357850d0472207c7eb898f0d7100ee01d930d22764abc5268609089e0bfc9c7814080770314084803b09c63a8405588ff026211bc259403b89c6042475088ff018a053c06281090006138c75080ab11fe00ec108851304d202b408e877f22ce0a543d0900b035100ee28784db09c63a8403180910426425401d82692db21944a7e812d01aa0e5a055c4e311fe0244055927b029f085c10a803b0efe12ca084c0c5021202ac0a78091159a5b620a7c6af0a9653b42878a028157000c055812f0ffa162c2a841098006042427188ff018a018c098846f029e095411880e702a242541f98c1d0809053e15e8245029e44ca0a8c18104c60914301801482630f6c134411d89c64c1c01d8095210e091c42041098006041e271872117ba23fc0318181020e302ca5b810907d210dc22f93d509310426062809100c6138c47f88e5126e1c84084822900360a2425786730b7e005419a837082131c8460594b702b204c4b52843514de04ca083c09100c6138c47288ff126e1c840c080c50c422e440ab810d021217ecaec83e922a604cc263842908d2041c65283811919041e418958307ed00a67658c51005237b2062c0c501af000c06040c5936a191c06b85f900c60d0c062845f2592054c0a8869f06ba057a062c343023a024432385f9136a09642718063006e035c236865b02b65164132801f127e2a2c08380c522a624dc8718370818b03143b740d7936a024406b850b06f5035e36589b50bf2035c0018fd704d244ec05683d90a9e46aa06bc1550006035a0aac9b500c61b2c2fc928b28ee00dc0aa411d800604720aac34b02dd04764da84e30122055401b80d7033e11b4241815b0abe094c132930715d2057c08e84e3012212c42ce91530439057e0318091212a09ca0add45904b2196c32c86310d96522c1a596d924b60e5412a40d788aa26d42fc809122761fe43658013025e08d406b41558d9626d42fc834301e207c432c809108d6211427180370ff2516400f815102a61a7c133825304d2253c12f821d0239054e01b80630456118a0a8c063012201544778354829f01ec3fe414b9e9231d41168e84829314942948068828f040c99641419c4a58da09fc595003504de7f784ce826b001c0274123826a46a4119400184c2000208ec10f023a341c2848cf90e92588c99d82232c0a15340d9411d821e0ecc0918223023a4cbca2a85092236153c566835f009e2a6401f83de823b088c2d39605087249dc08e4123a9f63f8c3a48de2823b1534252410f99f642a40898713023a043c52a8bc0823b044c67d830f21520aac1f385a104921354390411385560c3c67d854f2c920924048810f21522cb4697925307861c848a98192821f001c67d410183460acc27c819681ff0d2408e819681e7077480440ef8c7609bc0f640eda34209da070c42f004103661f1815081472a74804407f903a0364051807f01c1028e06c8091006e169c3668003009e13e40d1806d02e20d0c40091370145038615c804e81b3434c069c5a30279030630e9122817f464431e83208173001c75040b783c2075411f80ff028902ce09e81aa804f434c84186cf066e1e744074011800616c400385b10022013c1fe856b004e1f4c28a803306b602cc39080048167083400294e11e7231b411689f0804f16c4008804f07fa15ac048802700664ccc3044027804e0d6c9998db4804f094c1288177037642d49998a04802358f40358003004e00440898bfb0b9a1102013c0b7004e00cc4824027804e02dc001806b0b62024470f887904a642d2013c0b7000601ac2d8856b0122067c12982510066241485a8c1d115e0cb4a2a8e7d0e42227c01380b2816f01ac0b092af0c12293489d8809047638940a7961d052e4e3c27b85f5291102ce11c9081223e09a42da40a783c24652049c0f30a35023e3e7867d00e214fa02cc7cf00961aac356824f0806091c8f0808f0006)))) (q (q (ReplayFast.packedGroup 6 0x1bc0a2802700e21f5c027960103c501be00880130b06553441587e280c7024491e90270736013c8a285830f5d0186023809100950116008824f0089011e0088045802601140238003009e51a4013405d809e1f8c84186cf2cbd011e02280132a9a07b2022c1e90b36004c6938629008a0aa412a925b05361e74543900e808b01ac0098d270ef60244077814501ca0cd40b882b308f6040201dd519006500e600985b2803b53841728905003a4b2401c87cf150100e6a7082e5003a4dbc022803b065600e200ec091003a2414005804700861174095805d05ea00e4064808d124207cc09c80370b09017622e82e529c2241402383d102860f0404884f9008600740058353179a0ca450e80c701923fc404e89e3011a0f644a586252c39011e48294e102860b94a19803b08ba04ac858890529c2002c874804521660a4c19a95dc808b261417a8a128077248417a894a8073002c1a9401d90f20bd445640138ad600ec0228581007200741ec81e700ba16a42d380030ace161c009880d01f22f54b5284371789004e128801d008a000c02e803b00d6013c65182530b0200e41ec81d903c23f542d485a70382011c5b9801320f1011e12980450b0200e400e83d903b207840e0803b00ba01ac2d3809100c602e4023813b05020182031c00b19c100ee02280030b0200e400e83d9016a02c488c800715390076003805d0b4e00e400e80b9000606041288a22803b153c022805d0b4e1604001855f001600740508b610c96176c01d8251057e018c0bc8b730ca222fa01dd1d513350076022805d0006013c2a785a90b0200e400e8063120a538401d81431ebe38347f6833720c642cc7f0829504220e6400b4063808a017400585a7077200e40018c411d0639e468b84ed25121b54129872b06c2043c80384d11fb50076022805d0016169c1dc80390b22000c0318c411d0639e400e84ed251213ec36a825104920ab415f872b0eae57e405f8e8706c214b42f08a1480c7011402e83c70a9e16a42c0890502d6058c1a494e1078a12147af405d808a00e4001967900ba037c03f808080bb001401c8032808f04cc1c38f8c800b002c0024045800e159c01c80030492013c0228269169a167c2d281c50a1603a484586b505b203ca022c00b04d2001201cc0030072558409a4039800e160401c80030b4a071488d854d020900e60018039255e013a01cc58100060de48e6836f0c1200442d48318801f00cc005c025000622ac0058827009d002e45587210072002c022805c801700e48698669001600e44828721001e018c995886b28c6011a031c00f001600e44828721050227c41a894630b09003e45580110e421aac007403991561c843678039001e004201cc7211156002c2c1853504b204f408a805d007201d4031887905e6217a031c2811242457c4c24047a75a227a01cc8ab0e42160c12c8535022a1fac09e800b00da00e422a83ff04d251a412990b5080d00e636784c1021e002401c400b91561c842c18047016622ac02386cf0e42002c2f780ef0fc2003e4d881fa801722ac023845b09261b3c390858321ea58c4031800b101e4ccc5b087d50f9e08f4546901c80171b3c87a845b08b2160c10c800b1a26003c4d8837304b2200c3f583491775018e413943280bb266c14088ae808f22ac390804729c2209c54680e72241011e41388ab0e4201141ad89f1050206ea022c58321a606aa01dc20d218900e61299030804b007c01c804301b600e4021801f0122026404a8005237a094c1278247008a0e1c1c1803b004a011c7b28fbd075e3edcb10832713a9011e00f80910ff201c404880390086007c9dc80030ff22ba402280630a7a1d4c284932e804b007c1298003004a279a022c0390086094c123824f003e00148de80950132024439092ef226604a43fc86b709362c9c193822d263500ee00f8d2d2266447c7c393d7080100e6271801f01b6007c001802518d900a600e8360803f007c26c801f0686000c00f803b005208ac1298112805300ec00f803900c6119c13480ad08ca024407884e30d3e00a425c804501aa02541888c3f0f1a011c98f404584d2011499d83c304be0d52022c53f03022f043a48fe28077007c01c806304d21194048853f122a1d4c0128905204a0524156803b0d3e051c1e190788077007c4da84b709c602442af812f04562d442ce4039818a007a014c69f086a051200fc039005212dc00f803b008a017403d9151131e3a2202ec92f012224dc13c891a8077024402e851913fe00ea02ec029007100ee001801f007612dc02e804500de263c03c897305122d7203cc239031901be031801f007600e402e804509c61e1c4b9806f0c2603f408d916709ca0a543d080e704a900ee1988039008a158408b86a50076165a01cc01f00d2017402284b700c601e446e8de900724dfc144898f019a0a4c091898280f3007c034805d096e018c0488079131e0cc445d805f05ee24dc06682930246247203cc01f00d212dc031809126fe22ec99582e5219a0d4c47280ab071a01e2055c063096e007c034937f117612bc995864f07e2177202ec045003e0ca419a805d0156395c02e8329003e018c79140ab80c601e6467937f00d1017603c80ab065212bc9958335008a138c03182a9049e4c1c8b3944500b902ae03c84b7066a0ca4022801f1cb1) (q (ReplayFast.packedGroup 6 0x232c7e18053234a4dfc4b0832d2756258a03bc059007a003c034808d00e2246c04e80130a324d6c4b0804300d6232c7e1805326fe18ac1c4867306c6000c6f1407180b200f4046800f00d200d48af932b12c60b947e182eb21660a4c9b786b5064a032c3814059813a004c01a807f173100d603b8071068600f4046805922be00d2038c27b00e1016603b834100b100d603b8335006901c6007807706820cd41a18059006a00f403880a1016101c6007806900e20c54300860705164e440454077850209d41a18341001e01e403787a700c901c632786a904b6460a011c4570045016648d827b010100f64b9827b00b100d64b1827b00f5008e56f808e801f00d404e8003001e008c2f787a5060d003e01180710d6e003c3f6803d077a207a01ec035001e41f401a800f239a01c40cf86b704e207840ec836300ee09b40f38805003601ac005948d11a62b84055400f80e200d401e800f16ea0352007c03d001e00d401740af802a01b409f873a80bb017400d400f8046003c19a82af0199003e060802300e202bc01e85c90d6e04dc985800e818301c40118661103e1454007403d8046447c11e803d09d2207a057c071175d01de01a80af00ed021605d801b010a460c02e407780e201da057c45906f215ec8ee4077806a036201ec0350059008e01180710ffa01dc88f9009015e00f43048269001d01de01a802301ce182403880d2804700d403880c10176067c3fe8b6100460214327827104da08c400d8247048a2e744c7807700b9036622c837901ab00bc00740d3805a003a038c0350ff200d48e6802f00e10326135879b00c3079c092405d850e020201ac0130d9e0ce4022800900c2034c2d1803500ba000c3188259009e1fac064405d808a002403085a301de00d4069801306721b3c323863104b2017402787eb03d6420c12a82d72015032607785a3002603540ee9121047609140a2836d1a3610d406484c481ab07ac3c740a9815200aa068c09b2289031e15b80c70c8218a402785b30d6e160c01340c983fa06ba063c6290fb5022689d80df007500960128088818b00940884085804a021205ec0250179030e01282da817f00942d640bb804a22da025c025009502e60128442816b00947a240b3804a0a12058c0250ab502b6012817e8157009479440a7804a36b2052c025092d02860128862813f009445a404d804a013204ec02504c1026e012923c813300948134095804a026a048c0251111023e012887e811b0094439408b804a21d2040c02510c901ee012887680f30094433406f804a2252032c025112501660128886808f00944374041804a226a017c02507c5001e01280d8800301ac1cd802f09c613e4a8c8007008205d43e78001008e00c480d819f1b56029402c809b00ca208c66d808d156d019603484e307160234175950a808f010403287cf09c609848e683e5008d0196271804102d100061cd802f09c6001c02081750f9e414c032827107ce0002032c7fd0bde3cec3df811e808305c40ba816d0f9e166c55f8065008200c4047406589c60acc077853f0a7a00c42bf8507008a16ac41b806f00ca196c080406f8a0e15fc07785ab106e019418e8fef066a0512020c39b0f9e138c038923d0081007e0378bef18fa007c1d98c8500260f9a037c07900de0e9c63d406f8006319c037801518fa007c03e8c430136165441c8179003501e61298c8480df01bc2c88c7d0ff2007c1f28c43239a1e02037c00318ce01bc001804f0026321463e90d300120ecc5f7406f80361fe433d406d800620e2031c0130149010e17e801d8286018a00cc00b06aa006402282e5003a034c1f5401980de00640a1804305ca018e01894328033002c036806f00c6002c367861300860b9400c86490bf60d4c22f832d26de23dc179898480df002c031918b160201640378473118101be00590ef052612ca031c99b0016018c261835480c701644cd800b00860b9c0318a072c1a2a042594059803a010e0058354800b00b4002401580863d941d980151a15010e7bb80131eca00b601283e6802b016408183af1ee600b43a48014805b007c02c83af1ee6040c03e87e9005a13c404580431ef203847b680eb083a026c0cc8e2080b33ddc009801f049a0f84749911f04c1010e685804304a63dda021c01f048e012c08183af00fa3dcc04d962123c2007c03e809b033200b421284f304d20f0c1e383930f2200545288e211db603ac5678f6c802b10fc00a40318f9e024470581a3024e07cc09c8031157e018c03740319c1607cc04882b303160e6c0179519024e04e40b281a3002616440218011033e00dc0e98e03007602f40d880a7037e01642a081b501160e4c01880c31bfe3c9c720809f03ed01be07796010542039202cc0111c16059400980910076160418985af00de095c1a0806d00b206a2037c1710122004c189858103465464159806d020220341ec847b172501b600e835480cb07c4561847d02cd018e01d858100c600242cd8a8680c700d4030403b84d20112018c061012200740458013008601b4a8c806507361f3c01d8171005e00c413480bd02161afc0c580a701da03440d88e9f092e0d3c0644061802624a2023c68d001d011600880ef0006011c0099469008a00440318061048e4782030c047002201140308063012e004c57694690122) (ReplayFast.packedGroup 5 0x2dc0858d208033006400482830502011a00cc00900b9004e00784670096000400180768023002402a400d804a00260018001001a0024009804f0022051c021811880230034000804f002201141348ca3070e0062008c00d002600240008912801b0004001804f007600341e192af002201c4304913b079e03bc00180010b0244848d8806300d6007494e400d8076000c00880df078e142c0008581001a44840438020801b004401d850b000600042c09145001a00860de87e2802300ec2c080650d9e000c00480130022002c00c802080230004008800900262daa010d4e129f9004601d83c3002100768ee820d262a147c06281872162115c79a400980120f7404a8009000600c2004c003003a0024367803900421adc2c18027009d0086033801d8026007401480231d0a008403e83a71cf50086010835b012900a603a8020803b00a40278021003a115c89d803b017a31a401740298022008400e804f08ae0222010c04f21a6008401183db00750086232804f003a105421e8021048e2932010c0131d42006447580171d0a3a0c73c84f12ae600a200ec46700ea1334858801d009e034403a84cd009e4abc858801d00423a8404d80190425007600e81f30666013a03ac583048e012c051402f812a014c03a40218046160c81180950046160c811805308cd005e00b8c750042004c0178c6c8043005c63a82491882007e88f8022802f01fc025807f00560e9c1d78c6b18e231b400b8415083a00846374017803e0e9c6358c6d00fa0ebc63880bf002e038c87f9621010202540cc8d17005613c48864081ac3e060428581b2803f013c00f8c7701de020200fc083003e093c03f4083809e0ecc3398bed074e31ac620807d012a014cb2385e5016902066398c41033e04fa03fc55f182101e606b800f0d2e009203bc1f3276901c600980c680df003480b406d801e027a035c0132a99019600985ae80c7004ca344059801e030a029c127147501260938349010603d43f28191032d00d60098249004a00ce011911f001e002c29f8d2d005e00ca011c003004609ec007803500021f8a01ac02304ea018c04e4023801e01240328023006a027400182f5002601645cc806f00d6002c2958053002a0d6c198807880d7012401a809d002601645cc806f2996003c032802300060bd4035806d02960cb41988673012201e40ae8f4b045a31da02cc00f0092008c04e800321a6019417a807f00de013c029c031265601e2024c2810045010e00790d2807b0bc4091402380e2246c02c803d013a004c046800f00d2002c03b94cb00a6010c4b082eb0a4232cc1968049019e008a029c069011a))) (q (ReplayFast.packedGroup 4 0x22a023c035001a0804014802301ce002e00f801311e6011404582830015011614082870035010e7968f4b00a23402020c057006500ee007800c8073007c00640278c42009a019c013001900be19d8239005d00c669080fe805f001c12a40278a56009a016c00f208e008a014c0072c51009e0a4801a80130024019402580120212002c0090009006e004801a8043002402c401f801201b2009c00900990046004853e8017002402040078016094c01b80b9000e00240094007801600dc04c80230016001c1238cdd0be250ea005c009048e0034011911f001e00441278253009603247f480bb0002558406e800a8023004400385f5048e094c05c80992052008c21980928023001c2fa85fb055e091c127804b00220076011800c802340a480e818503ce0532003c247049e094c0258011001a001c01b8097055e008c00782b9223e03248398b630bfe415c2e380611212210485280bf00a61d4c3754007801a091c12980950172001c006801100461fbc81140078012132400f8006802300240088024802700b482a40118012003c011801d0026091c127804b000605147f4801120f601340368019021a02a4039401d8012004c123824f04a6012c0078023000605140648fe9003a50ec2c587a500b60a5c0598609214a02ba00eccdd2012) (q (ReplayFast.packedGroup 3 0x3401d8011002600541a7802b002e33f4007819d06b60062004c001048a002401d80111d4234b400e400f8082003a009c027003d003e019800f00260bdc01c4013803600d4aa0835506a2008c053802f0149003e1a18037006601e403482f70036017c9bf954100460064195857700f5002e0058003000200340118d2106920aec15680cd008a003c0958127057e012c01a80290462012411d823d00de00c405680170026434c01f820f0086139c010869f0f9611dc0e34013806a008c69081b7005a03dc0cf8024801700340238035055a0aec00180010052003c011823b1c22007c00987530016011400b821f007a) (ReplayFast.packedGroup 0 0x50006002c00380010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39344 : (runProg 6 (evenMask 217) (s39344,get4 s39344 0) p39344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h40 h48 h82 h86 h88 h90 h96 h100 h102 h108 h112
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u176 := (R (R u48 (R (R (R (R Z2479 u16 16) u40 40) u44 44) u47 47) 48) u64 64)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s39344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5610 u100 100),Z917,Z917⟩,⟨Z2116,Z6732,Z2116,Z2116⟩,⟨Z3018,Z7340,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z4779 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1199 32),Z6060,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2339,Z6835,Z2339,Z2339⟩,⟨Z3209,(R Z7508 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z450 65),(R Z5014 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1430,Z6342,Z1430,Z1430⟩,⟨(R u49 Z2608 49),Z6981,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3428,Z7620,Z3428,Z3428⟩⟩,⟨⟨(R u15 Z633 15),(R Z5245 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u34 Z1821 34),Z6522,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2840 127),Z7105,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3922,Z7775,Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4512,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z977,(R Z5772 u100 100),Z977,Z977⟩,⟨(R u34 Z2153 34),(R Z6772 u40 40),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3071,Z7387,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),Z4847,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R Z6114 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2357 38),(R Z6868 u40 40),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3229,(R Z7536 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5063 u84 84) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1494,(R Z6386 u88 88),Z1494,Z1494⟩,⟨Z2661,Z7015,Z2661,Z2661⟩,⟨Z3561,Z7652,Z3561,Z3561⟩⟩,⟨⟨Z690,(R Z5289 u84 84),Z690,Z690⟩,⟨(R Z1922 u102 102),(R Z6604 u40 40),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2888,Z7125,Z2888,Z2888⟩,⟨Z4040,Z7805,Z4040,Z4040⟩⟩⟩,⟨⟨⟨Z139,Z4664,Z139,Z139⟩,⟨(R u86 Z1058 86),(R Z5974 u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R Z2210 u44 44) u47 47) u171 171),(R Z6794 u88 88),(R (R (R Z2210 u44 44) u47 47) u171 171),(R (R (R Z2210 u44 44) u47 47) u171 171)⟩,⟨(R u108 Z3114 108),Z7430,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z4911 u100 100),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,⟨(R u90 Z1337 90),Z6158,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6893,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7555 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5128 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6426,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2700,Z7062,Z2700,Z2700⟩,⟨Z3697,Z7677,Z3697,Z3697⟩⟩,⟨⟨Z718,(R Z5311 u84 84),Z718,Z718⟩,⟨(R (R (R Z2002 u40 40) u47 47) u167 167),Z6662,(R (R (R Z2002 u40 40) u47 47) u167 167),(R (R (R Z2002 u40 40) u47 47) u167 167)⟩,⟨(R u49 Z2929 49),(R Z7155 u40 40),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨(R Z4124 u84 84),(R Z7832 u40 40),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z167,Z4748,Z167,Z167⟩,⟨Z1148,Z6022,Z1148,Z1148⟩,⟨(R (R u108 Z2291 108) u112 112),Z6815,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3164 127),Z7488,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4959,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1392,Z6272,Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z6955 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z7597,Z3327,Z3327⟩⟩,⟨⟨Z593,(R Z5209 u84 84),Z593,Z593⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6468 u40 40),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u38 Z2767 38),(R Z7084 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3810,Z7711,Z3810,Z3810⟩⟩,⟨⟨(R u79 Z748 79),(R Z5470 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6712,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2977,(R Z7309 u88 88),Z2977,Z2977⟩,(R Z4228 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4448,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z5625,Z941,Z941⟩,⟨Z2128,Z6737,Z2128,Z2128⟩,⟨(R u63 Z3031 63),Z7350,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,Z4801,Z244,Z244⟩,⟨(R Z1205 u22 22),Z6080,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2343,Z6848,Z2343,Z2343⟩,⟨Z3215,(R Z7513 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z460,Z5034,Z460,Z460⟩,⟨Z1452,(R Z6352 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z6988,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7628,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z647 79),(R Z5253 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u164 164),Z6532,(R (R (R Z1843 u40 40) u44 44) u164 164),(R (R (R Z1843 u40 40) u44 44) u164 164)⟩,⟨(R u127 Z2849 127),Z7110,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3966,(R Z7781 u40 40),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4572 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z987,Z5850,Z987,Z987⟩,⟨(R u108 Z2163 108),Z6778,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R (R Z3096 u44 44) u64 64) u188 188),Z7395,(R (R (R Z3096 u44 44) u64 64) u188 188),(R (R (R Z3096 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4863 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6122,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u48 Z2361 48),Z6873,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191),(R Z7540 u88 88),(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨Z498,(R Z5068 u84 84),Z498,Z498⟩,⟨Z1500,(R Z6396 u88 88),Z1500,Z1500⟩,⟨Z2666,(R Z7021 u40 40),Z2666,Z2666⟩,⟨Z3613,Z7657,Z3613,Z3613⟩⟩,⟨⟨(R (R Z695 u16 16) u142 142),(R Z5293 u84 84),(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6618,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2899,Z7139,Z2899,Z2899⟩,⟨(R Z4056 u84 84),Z7813,(R Z4056 u84 84),(R Z4056 u84 84)⟩⟩⟩,⟨⟨⟨Z150,Z4684,Z150,Z150⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5984,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u108 Z2218 108),(R (R Z6799 u40 40) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3119,Z7459,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z379 u16 16) u40 40) u136 136),Z4920,(R (R (R Z379 u16 16) u40 40) u136 136),(R (R (R Z379 u16 16) u40 40) u136 136)⟩,⟨(R (R Z1363 u31 31) u155 155),Z6166,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6899,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7563 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5154 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6440,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z7069,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3756,Z7685,Z3756,Z3756⟩⟩,⟨⟨Z722,Z5440,Z722,Z722⟩,⟨Z2009,Z6672,Z2009,Z2009⟩,⟨(R u113 Z2943 113),Z7160,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4160,Z7841,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4756,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1168,Z6032,Z1168,Z1168⟩,⟨Z2295,Z6820,Z2295,Z2295⟩,⟨Z3177,(R Z7493 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),Z4979,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1400 32),Z6288,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2542 49),Z6960,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3355,Z7602,Z3355,Z3355⟩⟩,⟨⟨Z602,(R Z5215 u84 84),Z602,Z602⟩,⟨(R Z1787 u33 33),Z6482,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u86 Z2788 86),(R Z7089 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3823,(R Z7717 u40 40),Z3823,Z3823⟩⟩,⟨⟨(R u79 Z752 79),Z5491,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,(R Z6717 u88 88),Z2083,Z2083⟩,⟨(R Z2990 u26 26),(R Z7316 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4248 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4468,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z5651,Z963,Z963⟩,⟨Z2134,Z6744,Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R Z7370 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4810,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),Z6092,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩,⟨Z3220,(R Z7518 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z481,Z5041,Z481,Z481⟩,⟨(R (R Z1468 u31 31) u157 157),(R Z6366 u88 88),(R (R Z1468 u31 31) u157 157),(R (R Z1468 u31 31) u157 157)⟩,⟨(R u113 Z2634 113),(R Z7002 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7632,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5269 u84 84) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1875 38),Z6586,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2859,Z7115,Z2859,Z2859⟩,⟨Z3992,Z7794,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4624,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z5868,Z1023,Z1023⟩,⟨Z2169,Z6785,Z2169,Z2169⟩,⟨(R u108 Z3105 108),(R Z7407 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4886,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),Z6136,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2365 38),Z6881,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3251 127),(R Z7545 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,Z5090,Z512,Z512⟩,⟨(R u32 Z1516 32),Z6404,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2670,Z7032,Z2670,Z2670⟩,⟨Z3637,Z7663,Z3637,Z3637⟩⟩,⟨⟨Z705,(R Z5298 u84 84),Z705,Z705⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6626,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R Z2908 u88 88),Z7144,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨(R Z4084 u100 100),Z7817,(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨Z158,Z4704,Z158,Z158⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5996,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u108 Z2225 108),(R Z6804 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3140 63),(R Z7470 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z390,(R (R Z4927 u84 84) u100 100),Z390,Z390⟩,⟨Z1370,Z6242,Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6929,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7577,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z562,Z5175,Z562,Z562⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z6448,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160)⟩,⟨(R u113 Z2733 113),(R Z7075 u40 40),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3771,Z7701,Z3771,Z3771⟩⟩,⟨⟨(R u15 Z735 15),Z5447,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2024,Z6696,Z2024,Z2024⟩,⟨(R u113 Z2953 113),Z7168,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4180,Z7851,Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z6044,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2319 u47 47) u173 173),Z6825,(R (R Z2319 u47 47) u173 173),(R (R Z2319 u47 47) u173 173)⟩,⟨Z3194,(R Z7498 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z426 1),Z4988,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z6298,Z1404,Z1404⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6970,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3375,Z7609,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z609 108),(R Z5220 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1809,Z6498,Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z7094 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3848,Z7722,Z3848,Z3848⟩⟩,⟨⟨(R u79 Z757 79),Z5501,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2089,Z6722,Z2089,Z2089⟩,⟨Z2997,Z7321,Z2997,Z2997⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4492,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5706,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2143,(R Z6765 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z7380 u40 40),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4832,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1267 90),Z6100,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 Z2352 48),Z6862,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3225,(R Z7531 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R Z485 u26 26),Z5056,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1490,(R (R Z6374 u40 40) u88 88),Z1490,Z1490⟩,⟨Z2647,Z7010,Z2647,Z2647⟩,⟨Z3555,Z7639,Z3555,Z3555⟩⟩,⟨⟨Z671,(R (R Z5275 u84 84) u100 100),Z671,Z671⟩,⟨Z1912,Z6596,Z1912,Z1912⟩,⟨(R (R (R Z2883 u40 40) u64 64) u184 184),Z7120,(R (R (R Z2883 u40 40) u64 64) u184 184),(R (R (R Z2883 u40 40) u64 64) u184 184)⟩,⟨Z4020,(R Z7800 u40 40),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z5958,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2181,Z6790,Z2181,Z2181⟩,⟨(R u108 Z3109 108),Z7414,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z349,Z4903,Z349,Z349⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6146,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2380,(R Z6887 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3255 127),(R (R Z7550 u40 40) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z524 15),Z5101,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1533 90),Z6416,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2695 u84 84) u114 114),Z7036,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3644,(R Z7670 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z711,(R Z5304 u84 84),Z711,Z711⟩,⟨Z1977,(R Z6642 u40 40),Z1977,Z1977⟩,⟨Z2912,Z7150,Z2912,Z2912⟩,⟨Z4104,(R Z7828 u40 40),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z163,Z4732,Z163,Z163⟩,⟨Z1130,Z6008,Z1130,Z1130⟩,⟨(R u108 Z2278 108),Z6810,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3153 127),Z7484,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4934 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z6250,Z1382,Z1382⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6948 u88 88),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3320,Z7584,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z5186,(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z7080,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3794,Z7706,Z3794,Z3794⟩⟩,⟨⟨(R u79 Z744 79),Z5453,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,Z6704,Z2029,Z2029⟩,⟨Z2961,Z7172,Z2961,Z2961⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4774 u84 84) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1189,Z6052,Z1189,Z1189⟩,⟨Z2329,Z6830,Z2329,Z2329⟩,⟨(R (R Z3198 u64 64) u190 190),(R Z7503 u88 88),(R (R Z3198 u64 64) u190 190),(R (R Z3198 u64 64) u190 190)⟩⟩,⟨⟨(R u65 Z441 65),Z4999,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z6322 u40 40),Z1414,Z1414⟩,⟨(R u49 Z2596 49),(R Z6975 u40 40),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3415,(R Z7614 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z618,(R Z5239 u84 84),Z618,Z618⟩,⟨(R Z1813 u100 100),Z6510,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2823 63),(R Z7100 u40 40),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3868,Z7731,Z3868,Z3868⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5508,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2110,Z6727,Z2110,Z2110⟩,⟨(R u90 Z3004 90),Z7334,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4432 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z5611 u100 100),Z922,Z922⟩,⟨Z2121,(R Z6734 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3019 63),Z7341,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4781 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1200 32),Z6068,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2340,Z6836,Z2340,Z2340⟩,⟨Z3211,(R Z7509 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),(R Z5018 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1436 90),Z6344,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2610 49),Z6984,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7621,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z634 15),(R Z5246 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u34 Z1822 34),Z6526,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2841 127),Z7106,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨(R Z3934 u100 100),(R Z7778 u40 40),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4560 u100 100),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z978,(R Z5781 u100 100),Z978,Z978⟩,⟨(R u34 Z2154 34),Z6775,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3086,Z7392,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),Z4848,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z6116 u88 88),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2358,Z6870,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7537 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z492,(R Z5065 u84 84),Z492,Z492⟩,⟨Z1495,(R Z6388 u88 88),Z1495,Z1495⟩,⟨Z2663,(R Z7018 u40 40),Z2663,Z2663⟩,⟨Z3582,(R Z7653 u40 40),Z3582,Z3582⟩⟩,⟨⟨Z691,(R Z5290 u84 84),Z691,Z691⟩,⟨Z1923,Z6608,Z1923,Z1923⟩,⟨Z2891,Z7126,Z2891,Z2891⟩,⟨Z4044,Z7806,Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨(R Z1075 u81 81),(R Z5976 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R (R Z2212 u44 44) u47 47) u171 171),(R Z6795 u88 88),(R (R (R Z2212 u44 44) u47 47) u171 171),(R (R (R Z2212 u44 44) u47 47) u171 171)⟩,⟨Z3115,(R Z7437 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z4914,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨Z1341,Z6160,Z1341,Z1341⟩,⟨(R (R Z2396 u102 102) u112 112),Z6895,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7556 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5131,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6428,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2706 49),Z7066,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3703,Z7682,Z3703,Z3703⟩⟩,⟨⟨Z719,(R Z5312 u84 84),Z719,Z719⟩,⟨Z2004,Z6664,Z2004,Z2004⟩,⟨(R u49 Z2930 49),(R Z7156 u40 40),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z4140,Z7837,Z4140,Z4140⟩⟩⟩,⟨⟨⟨Z172,Z4749,Z172,Z172⟩,⟨(R (R Z1153 u31 31) u151 151),Z6024,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6816,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3165 127),(R Z7489 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z406,Z4961,Z406,Z406⟩,⟨Z1393,Z6280,Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z6956 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,(R Z7598 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z595 108),(R Z5210 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨(R Z2775 u22 22),(R Z7086 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3813,(R Z7714 u40 40),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z749 79),(R Z5471 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6713,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2987 u26 26),(R Z7311 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4232 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4452,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z960,Z5636,Z960,Z960⟩,⟨Z2130,Z6739,Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R Z7363 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4803 u100 100),Z247,Z247⟩,⟨Z1235,Z6086,Z1235,Z1235⟩,⟨Z2344,(R Z6849 u40 40),Z2344,Z2344⟩,⟨Z3217,(R Z7514 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z470,Z5035,Z470,Z470⟩,⟨Z1453,(R Z6354 u88 88),Z1453,Z1453⟩,⟨(R u113 Z2624 113),Z6989,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z7629,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z648 79),(R Z5255 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,Z6572,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7111 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3976,Z7783,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4580 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,Z5851,Z988,Z988⟩,⟨(R u108 Z2165 108),(R Z6779 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R (R Z3097 u44 44) u64 64) u188 188),Z7396,(R (R (R Z3097 u44 44) u64 64) u188 188),(R (R (R Z3097 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4865 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1321 90),Z6124,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 (R u38 Z2362 38) 48),Z6878,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R u127 Z3248 127),(R Z7542 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z5070 u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u32 Z1503 32),(R Z6398 u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2667,Z7023,Z2667,Z2667⟩,⟨Z3632,Z7658,Z3632,Z3632⟩⟩,⟨⟨(R (R Z697 u16 16) u142 142),(R Z5295 u84 84),(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,⟨(R u38 Z1932 38),Z6620,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2902,Z7141,Z2902,Z2902⟩,⟨Z4064,Z7814,Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z152,Z4688,Z152,Z152⟩,⟨(R u86 Z1110 86),Z5986,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2219 108),(R Z6800 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,Z7460,Z3124,Z3124⟩⟩,⟨⟨Z380,(R Z4922 u84 84),Z380,Z380⟩,⟨(R (R Z1364 u31 31) u155 155),Z6168,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6900,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7564 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5155 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6442,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z7070,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3765,Z7686,Z3765,Z3765⟩⟩,⟨⟨Z723,Z5441,Z723,Z723⟩,⟨Z2010,Z6690,Z2010,Z2010⟩,⟨(R u113 Z2946 113),Z7161,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4164,Z7842,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4758 u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z1176 u88 88),Z6038,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2312,Z6821,Z2312,Z2312⟩,⟨Z3182,(R (R Z7494 u40 40) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z415 1),(R Z4981 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1401 32),Z6290,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2543 49),Z6962,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z7603,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z604 108),(R Z5216 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1788 u33 33),Z6486,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u86 Z2794 86),(R Z7091 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3842,Z7719,Z3842,Z3842⟩⟩,⟨⟨(R u79 Z753 79),Z5492,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2084,Z6718,Z2084,Z2084⟩,⟨(R Z2991 u26 26),(R Z7317 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4252 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4476 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5670 u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2135,Z6745,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z7374,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,Z4811,Z275,Z275⟩,⟨(R u90 Z1262 90),Z6094,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 Z2349 48),Z6855,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R Z7519 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z482 u26 26),Z5046,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1469 u31 31) u157 157),(R Z6368 u88 88),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩,⟨(R u113 Z2635 113),Z7006,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7634,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5270 u84 84) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1879 38),Z6588,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2866,Z7116,Z2866,Z2866⟩,⟨Z4000,Z7795,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4628,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),Z5872,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2174 108),(R Z6786 u40 40),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3106,(R Z7408 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z343 79),Z4888,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z6138,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u38 Z2366 38),Z6882,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3252 127),(R (R Z7546 u40 40) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z513 15),Z5095,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6406,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2671,Z7033,Z2671,Z2671⟩,⟨Z3639,Z7664,Z3639,Z3639⟩⟩,⟨⟨Z706,(R Z5300 u84 84),Z706,Z706⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6628,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R Z2909 u88 88),Z7146,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z4092,(R Z7819 u40 40),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z159,Z4708,Z159,Z159⟩,⟨(R u86 (R u82 Z1121 82) 86),Z6000,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2241,(R Z6805 u88 88),Z2241,Z2241⟩,⟨Z3149,(R Z7471 u40 40),Z3149,Z3149⟩⟩,⟨⟨Z392,(R Z4929 u84 84),Z392,Z392⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,⟨(R u49 Z2511 49),Z6931,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7579,Z3317,Z3317⟩⟩,⟨⟨Z565,Z5176,Z565,Z565⟩,⟨(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z6450,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160)⟩,⟨(R u113 Z2738 113),Z7076,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3773,Z7702,Z3773,Z3773⟩⟩,⟨⟨(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143),Z5448,(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z2025,Z6698,Z2025,Z2025⟩,⟨(R u113 Z2955 113),Z7169,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4184,Z7852,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4769 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R Z6046 u88 88),Z1181,Z1181⟩,⟨Z2326,Z6826,Z2326,Z2326⟩,⟨Z3195,(R Z7499 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),Z4989,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1411 32),Z6302,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6971,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3376,Z7610,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z610 108),(R Z5221 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1810,Z6500,Z1810,Z1810⟩,⟨(R u63 Z2815 63),Z7096,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3849,Z7727,Z3849,Z3849⟩⟩,⟨⟨(R u79 Z785 79),Z5502,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2099,Z6723,Z2099,Z2099⟩,⟨(R u90 Z2998 90),Z7323,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u81 81),Z5707,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u34 Z2144 34),Z6766,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3062 127),(R Z7381 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4835,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1268 90),Z6106,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u38 Z2353 38),(R Z6865 u40 40),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3226,(R (R Z7532 u40 40) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z486,(R Z5058 u84 84),Z486,Z486⟩,⟨Z1491,(R (R Z6376 u40 40) u88 88),Z1491,Z1491⟩,⟨Z2652,Z7012,Z2652,Z2652⟩,⟨Z3557,Z7640,Z3557,Z3557⟩⟩,⟨⟨Z677,(R (R Z5276 u84 84) u100 100),Z677,Z677⟩,⟨(R Z1918 u102 102),Z6598,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2884 u40 40) u64 64) u184 184),(R Z7121 u40 40),(R (R (R Z2884 u40 40) u64 64) u184 184),(R (R (R Z2884 u40 40) u64 64) u184 184)⟩,⟨Z4024,(R Z7801 u40 40),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z5960,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2187 u98 98),Z6791,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3111 108),Z7421,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z353,(R Z4904 u84 84),Z353,Z353⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6148,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2381,Z6888,Z2381,Z2381⟩,⟨(R u127 Z3256 127),(R (R Z7551 u40 40) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5124,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1534 86),Z6418,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z7054 u88 88),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3647,(R Z7671 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z712,(R Z5305 u84 84),Z712,Z712⟩,⟨Z1989,(R Z6644 u40 40),Z1989,Z1989⟩,⟨(R u49 Z2920 49),Z7151,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4112,(R Z7829 u40 40),Z4112,Z4112⟩⟩⟩,⟨⟨⟨Z164,(R Z4734 u84 84),Z164,Z164⟩,⟨Z1133,Z6014,Z1133,Z1133⟩,⟨(R u108 Z2284 108),(R Z6811 u40 40),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3154 127),Z7485,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4935 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,Z6260,Z1388,Z1388⟩,⟨(R u113 Z2530 113),(R Z6950 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7585,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z588 u16 16) u44 44) u140 140),Z5190,(R (R (R Z588 u16 16) u44 44) u140 140),(R (R (R Z588 u16 16) u44 44) u140 140)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z7081,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3797,Z7708,Z3797,Z3797⟩⟩,⟨⟨(R u79 Z745 79),(R Z5465 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2066,Z6706,Z2066,Z2066⟩,⟨Z2965,Z7305,Z2965,Z2965⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4776 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1190 32),Z6054,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2330,Z6831,Z2330,Z2330⟩,⟨(R (R Z3200 u64 64) u190 190),(R Z7504 u88 88),(R (R Z3200 u64 64) u190 190),(R (R Z3200 u64 64) u190 190)⟩⟩,⟨⟨(R u65 Z446 65),Z5000,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1418 u26 26),Z6334,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2597 49),Z6978,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7615 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),(R Z5240 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1814 u100 100),Z6512,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),Z7101,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3869,Z7732,Z3869,Z3869⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5596,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,Z6728,Z2112,Z2112⟩,⟨(R u90 Z3007 90),Z7335,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4440,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R Z5615 u100 100),Z935,Z935⟩,⟨Z2122,Z6735,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z7346 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4782 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1201,Z6070,Z1201,Z1201⟩,⟨Z2341,Z6837,Z2341,Z2341⟩,⟨Z3213,(R Z7510 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z455,(R Z5019 u100 100),Z455,Z455⟩,⟨(R (R Z1445 u84 84) u96 96),Z6346,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6985 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7622,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5248 u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,Z6528,Z1828,Z1828⟩,⟨(R u127 Z2846 127),Z7107,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3946,(R Z7779 u40 40),Z3946,Z3946⟩⟩⟩,⟨⟨⟨Z88,(R Z4564 u100 100),Z88,Z88⟩,⟨Z979,(R Z5787 u100 100),Z979,Z979⟩,⟨(R u34 Z2156 34),Z6776,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R (R Z3092 u44 44) u64 64) u188 188),Z7393,(R (R (R Z3092 u44 44) u64 64) u188 188),(R (R (R Z3092 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4860 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1317 90),Z6118,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6871,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u63 Z3238 63),(R Z7538 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z5066 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1496,(R Z6390 u88 88),Z1496,Z1496⟩,⟨Z2664,(R Z7019 u40 40),Z2664,Z2664⟩,⟨Z3598,Z7654,Z3598,Z3598⟩⟩,⟨⟨(R (R Z693 u16 16) u142 142),(R Z5291 u84 84),(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6614,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2896,Z7127,Z2896,Z2896⟩,⟨Z4048,Z7807,Z4048,Z4048⟩⟩⟩,⟨⟨⟨Z146,Z4672,Z146,Z146⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5978,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R (R Z2214 u44 44) u47 47) u171 171),(R Z6797 u88 88),(R (R (R Z2214 u44 44) u47 47) u171 171),(R (R (R Z2214 u44 44) u47 47) u171 171)⟩,⟨(R u108 Z3116 108),Z7440,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u40 40) u136 136),Z4918,(R (R (R Z377 u16 16) u40 40) u136 136),(R (R (R Z377 u16 16) u40 40) u136 136)⟩,⟨Z1343,Z6162,Z1343,Z1343⟩,⟨(R Z2397 u112 112),Z6897,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3261 127),(R Z7561 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),Z5135,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1545 90),Z6434,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2707 49),Z7067,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3704,Z7683,Z3704,Z3704⟩⟩,⟨⟨Z720,Z5436,Z720,Z720⟩,⟨Z2006,Z6668,Z2006,Z2006⟩,⟨(R u49 Z2932 49),(R Z7157 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4144,Z7838,Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4751 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z1154 u31 31) u151 151),Z6026,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6817,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7490 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4963,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z6284,Z1394,Z1394⟩,⟨(R u113 Z2537 113),(R Z6957 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7599,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5212 u84 84) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1770,Z6472,Z1770,Z1770⟩,⟨Z2781,(R Z7087 u88 88),Z2781,Z2781⟩,⟨Z3814,(R Z7715 u40 40),Z3814,Z3814⟩⟩,⟨⟨(R u79 Z750 79),Z5482,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6715,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2988 u26 26),(R (R Z7313 u40 40) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5642,Z961,Z961⟩,⟨Z2131,(R Z6741 u40 40),Z2131,Z2131⟩,⟨(R u127 Z3045 127),Z7367,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4806,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1256 u26 26),Z6088,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2345,Z6850,Z2345,Z2345⟩,⟨Z3218,(R (R Z7515 u40 40) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z472,Z5039,Z472,Z472⟩,⟨Z1454,(R Z6356 u88 88),Z1454,Z1454⟩,⟨(R u113 Z2632 113),Z6990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,Z7630,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z656 79),(R Z5256 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1873 38),(R Z6576 u40 40),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),Z7112,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3980,Z7791,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4584 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z5852,Z989,Z989⟩,⟨(R u108 Z2166 108),Z6782,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3099,(R Z7399 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z335 79),(R Z4866 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6126,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u48 (R u38 Z2363 38) 48),Z6879,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨(R u127 Z3249 127),(R Z7543 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z5071 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u32 Z1504 32),(R Z6400 u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2668,Z7026,Z2668,Z2668⟩,⟨Z3633,Z7659,Z3633,Z3633⟩⟩,⟨⟨Z702,(R Z5296 u84 84),Z702,Z702⟩,⟨(R u38 Z1934 38),Z6622,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2906,Z7142,Z2906,Z2906⟩,⟨Z4072,Z7815,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z154,Z4692,Z154,Z154⟩,⟨(R u86 Z1112 86),Z5988,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2223 108),(R Z6802 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),Z7462,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z383,(R Z4924 u84 84),Z383,Z383⟩,⟨(R (R Z1366 u31 31) u155 155),Z6234,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6920,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7565 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5156 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6444,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),Z7071,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3767,Z7687,Z3767,Z3767⟩⟩,⟨⟨(R u15 Z731 15),Z5442,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2015,Z6692,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z7162,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4168,Z7849,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z4761,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R Z1177 u88 88),Z6040,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2315,(R Z6822 u40 40),Z2315,Z2315⟩,⟨Z3184,(R Z7495 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z421 1),Z4983,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1402,Z6292,Z1402,Z1402⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6968,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3359,Z7604,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z606 108),(R Z5217 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1789 u33 33),Z6490,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z7092 u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3845,Z7720,Z3845,Z3845⟩⟩,⟨⟨(R u79 Z754 79),Z5493,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2086,Z6719,Z2086,Z2086⟩,⟨Z2992,(R Z7318 u88 88),Z2992,Z2992⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4484,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5671 u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2136,Z6746,Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z7376,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4812,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1264 90),Z6096,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6860,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3223,(R Z7520 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z483 u26 26),Z5054,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1470 u31 31) u157 157),(R Z6370 u88 88),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨(R u113 Z2636 113),Z7008,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,Z7635,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5272 u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1880 38),Z6590,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2872,Z7117,Z2872,Z2872⟩,⟨Z4004,Z7796,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z5954,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2175 108),Z6787,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3107 108),(R Z7410 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4901,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1327 90),Z6140,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2367,Z6883,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R (R Z7548 u40 40) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5096,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6408,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2678,Z7034,Z2678,Z2678⟩,⟨Z3641,Z7665,Z3641,Z3641⟩⟩,⟨⟨Z708,(R Z5301 u84 84),Z708,Z708⟩,⟨(R u38 Z1944 38),(R Z6632 u40 40),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2910 u88 88),Z7148,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z4096,(R Z7820 u40 40),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z160,Z4724,Z160,Z160⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z6002 u40 40),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u108 Z2271 108),Z6807,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3151 127),(R Z7473 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z394,(R Z4930 u84 84),Z394,Z394⟩,⟨Z1376,Z6246,Z1376,Z1376⟩,⟨(R u49 Z2515 49),Z6945,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7581 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z567,Z5177,Z567,Z567⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z6452,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160)⟩,⟨(R u113 Z2739 113),Z7078,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3774,Z7703,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z742 79),Z5451,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2027,Z6700,Z2027,Z2027⟩,⟨(R u113 Z2956 113),Z7170,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4771 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1187 32),(R Z6048 u88 88),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2327,Z6827,Z2327,Z2327⟩,⟨Z3196,(R Z7500 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z437 65),Z4990,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1412 32),Z6306,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2594,Z6973,Z2594,Z2594⟩,⟨Z3412,Z7611,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z611 108),(R Z5235 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1811,Z6504,Z1811,Z1811⟩,⟨(R u63 Z2820 63),Z7098,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3854,Z7728,Z3854,Z3854⟩⟩,⟨⟨(R u79 Z786 79),Z5506,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2107 u33 33),(R Z6724 u40 40),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u90 Z3001 90),Z7331,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4504,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z975,(R Z5766 u100 100),Z975,Z975⟩,⟨(R u34 Z2145 34),Z6767,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3063 127),(R Z7382 u40 40),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4836,Z300,Z300⟩,⟨(R u90 Z1271 90),Z6108,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2355,(R Z6866 u40 40),Z2355,Z2355⟩,⟨Z3227,(R Z7533 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u90 Z488 90),(R Z5060 u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1492,(R Z6378 u88 88),Z1492,Z1492⟩,⟨Z2655,Z7013,Z2655,Z2655⟩,⟨Z3559,Z7641,Z3559,Z3559⟩⟩,⟨⟨Z688,(R Z5285 u84 84),Z688,Z688⟩,⟨(R Z1919 u102 102),Z6600,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2885 u40 40) u64 64) u184 184),Z7122,(R (R (R Z2885 u40 40) u64 64) u184 184),(R (R (R Z2885 u40 40) u64 64) u184 184)⟩,⟨Z4028,(R Z7802 u40 40),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z5968,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,Z6792,Z2189,Z2189⟩,⟨Z3112,Z7422,Z3112,Z3112⟩⟩,⟨⟨Z359,Z4906,Z359,Z359⟩,⟨(R u90 (R u82 Z1332 82) 90),Z6154,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2384,Z6889,Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7553 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z536,Z5125,Z536,Z536⟩,⟨(R u86 Z1535 86),Z6420,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z7056,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3649,(R Z7672 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z715,(R Z5306 u84 84),Z715,Z715⟩,⟨(R (R (R Z1999 u40 40) u47 47) u167 167),(R Z6652 u40 40),(R (R (R Z1999 u40 40) u47 47) u167 167),(R (R (R Z1999 u40 40) u47 47) u167 167)⟩,⟨(R u49 Z2921 49),(R Z7152 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z4116,(R Z7830 u40 40),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z165,Z4736,Z165,Z165⟩,⟨Z1135,Z6018,Z1135,Z1135⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6812,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3162 127),Z7486,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4936 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1389,Z6264,Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z6951 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7586,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z590 u16 16) u44 44) u140 140),Z5191,(R (R (R Z590 u16 16) u44 44) u140 140),(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z6464,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2750,(R Z7082 u88 88),Z2750,Z2750⟩,⟨Z3799,Z7709,Z3799,Z3799⟩⟩,⟨⟨(R u79 Z746 79),(R Z5466 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6708,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2966,(R Z7307 u88 88),Z2966,Z2966⟩,(R (R Z4216 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4777 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1191 32),Z6056,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2331,(R Z6832 u40 40),Z2331,Z2331⟩,⟨(R (R Z3201 u64 64) u190 190),(R (R Z7505 u40 40) u88 88),(R (R Z3201 u64 64) u190 190),(R (R Z3201 u64 64) u190 190)⟩⟩,⟨⟨(R u65 Z447 65),Z5001,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1423 90),Z6336,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2598 49),Z6979,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7616 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),(R Z5241 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u100 100),Z6518,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),Z7103,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3902,(R Z7769 u40 40),Z3902,Z3902⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5597,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2113,Z6729,Z2113,Z2113⟩,⟨(R u90 Z3010 90),(R Z7336 u40 40),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4444,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R Z5616 u100 100),Z940,Z940⟩,⟨Z2125,Z6736,Z2125,Z2125⟩,⟨(R u63 Z3025 63),Z7349,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4783 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1202 32),Z6072,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2342,Z6838,Z2342,Z2342⟩,⟨Z3214,(R Z7511 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z459,(R Z5020 u100 100),Z459,Z459⟩,⟨Z1447,(R Z6350 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2622 113),Z6986,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7627,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z646 79),(R Z5251 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u34 Z1834 34),Z6530,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2847 127),Z7109,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3954,(R Z7780 u40 40),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4568 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z5822,Z980,Z980⟩,⟨(R (R Z2159 u44 44) u170 170),Z6777,(R (R Z2159 u44 44) u170 170),(R (R Z2159 u44 44) u170 170)⟩,⟨(R (R (R Z3094 u44 44) u64 64) u188 188),Z7394,(R (R (R Z3094 u44 44) u64 64) u188 188),(R (R (R Z3094 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4861 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1318 90),Z6120,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u48 Z2360 48),Z6872,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3241 63),(R (R Z7539 u40 40) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z5067 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1497,(R Z6394 u88 88),Z1497,Z1497⟩,⟨Z2665,(R Z7020 u40 40),Z2665,Z2665⟩,⟨Z3602,Z7656,Z3602,Z3602⟩⟩,⟨⟨(R (R Z694 u16 16) u142 142),(R Z5292 u84 84),(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6616,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2897,(R Z7138 u40 40),Z2897,Z2897⟩,⟨Z4052,Z7812,Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z148,Z4676,Z148,Z148⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5982,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u108 Z2217 108),(R Z6798 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3117 108),Z7458,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u40 40) u136 136),Z4919,(R (R (R Z378 u16 16) u40 40) u136 136),(R (R (R Z378 u16 16) u40 40) u136 136)⟩,⟨(R (R Z1362 u31 31) u155 155),Z6164,(R (R Z1362 u31 31) u155 155),(R (R Z1362 u31 31) u155 155)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6898,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3262 127),(R Z7562 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5136,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1546 86),Z6438,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2717 49),(R Z7068 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3706,Z7684,Z3706,Z3706⟩⟩,⟨⟨Z721,Z5437,Z721,Z721⟩,⟨Z2007,Z6670,Z2007,Z2007⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z4152 u100 100),Z7839,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4753,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1167,Z6028,Z1167,Z1167⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6818,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3175,(R Z7492 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z411 1),Z4965,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1399 32),Z6286,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6958 u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z601 108),(R Z5214 u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1773,Z6478,Z1773,Z1773⟩,⟨(R u86 Z2783 86),(R (R Z7088 u40 40) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3816,(R Z7716 u40 40),Z3816,Z3816⟩⟩,⟨⟨(R u79 Z751 79),Z5486,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6716,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2989 u26 26),(R Z7314 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z5645,Z962,Z962⟩,⟨Z2133,Z6742,Z2133,Z2133⟩,⟨(R u127 Z3049 127),Z7369,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z265 38),Z4807,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1259 u26 26),Z6090,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,Z6852,Z2347,Z2347⟩,⟨Z3219,(R Z7516 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z480 u26 26),Z5040,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1456,(R Z6358 u88 88),Z1456,Z1456⟩,⟨(R u113 Z2633 113),Z6991,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,Z7631,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z657 79),(R Z5257 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1874 38),Z6580,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2855,Z7114,Z2855,Z2855⟩,⟨(R Z3984 u84 84),Z7793,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4588 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5867,Z990,Z990⟩,⟨Z2168,Z6784,Z2168,Z2168⟩,⟨(R u108 Z3100 108),(R (R Z7404 u40 40) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4867 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6134,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u48 Z2364 48),Z6880,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),(R Z7544 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z507 u66 66),(R Z5072 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1510,Z6402,Z1510,Z1510⟩,⟨Z2669,Z7031,Z2669,Z2669⟩,⟨Z3635,(R Z7660 u40 40),Z3635,Z3635⟩⟩,⟨⟨Z704,(R Z5297 u84 84),Z704,Z704⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6624,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R Z2907 u88 88),Z7143,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z4076,Z7816,Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z155,Z4700,Z155,Z155⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5994,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u108 Z2224 108),(R Z6803 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),Z7465,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z386,(R Z4925 u84 84),Z386,Z386⟩,⟨Z1369,(R Z6238 u88 88),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6921,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7566 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5173,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1617 32),Z6446,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2732 113),Z7074,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3769,(R Z7698 u40 40),Z3769,Z3769⟩⟩,⟨⟨(R u15 Z732 15),(R Z5444 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2016,Z6694,Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z7167,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4172,Z7850,Z4172,Z4172⟩⟩⟩,⟨⟨⟨Z194,Z4765,Z194,Z194⟩,⟨(R Z1179 u88 88),Z6042,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2318 u47 47) u173 173),Z6823,(R (R Z2318 u47 47) u173 173),(R (R Z2318 u47 47) u173 173)⟩,⟨Z3186,(R Z7497 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z424 1),Z4984,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1403,(R Z6294 u88 88),Z1403,Z1403⟩,⟨(R u49 Z2546 49),Z6969,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z7608,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z607 108),(R Z5219 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1808,Z6492,Z1808,Z1808⟩,⟨Z2806,(R Z7093 u88 88),Z2806,Z2806⟩,⟨Z3847,Z7721,Z3847,Z3847⟩⟩,⟨⟨(R u79 Z755 79),Z5494,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2087,Z6720,Z2087,Z2087⟩,⟨(R u90 Z2995 90),(R Z7319 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4488,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z966 u81 81) u84 84),Z5692,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u34 Z2141 34),Z6747,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3057 127),(R Z7379 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4831,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1265 90),Z6098,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 Z2351 48),Z6861,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3224,(R Z7521 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z484 u26 26),Z5055,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1471 u31 31) u157 157),(R Z6372 u88 88),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,⟨Z2645,(R Z7009 u40 40),Z2645,Z2645⟩,⟨Z3553,(R Z7636 u40 40),Z3553,Z3553⟩⟩,⟨⟨Z669,(R (R Z5274 u84 84) u100 100),Z669,Z669⟩,⟨Z1911,Z6592,Z1911,Z1911⟩,⟨(R (R (R Z2880 u40 40) u64 64) u184 184),Z7119,(R (R (R Z2880 u40 40) u64 64) u184 184),(R (R (R Z2880 u40 40) u64 64) u184 184)⟩,⟨(R Z4012 u100 100),(R Z7799 u40 40),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5956,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2178 108),Z6789,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3108,Z7412,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z346 79),Z4902,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6144 u40 40),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u38 Z2368 38),Z6886,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3254 127),(R (R Z7549 u40 40) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5099,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1532 90),Z6414,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2694 u100 100) u114 114),Z7035,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3642,(R Z7669 u40 40),Z3642,Z3642⟩⟩,⟨⟨Z710,(R Z5302 u84 84),Z710,Z710⟩,⟨(R (R (R u38 Z1948 38) u40 40) u166 166),(R Z6638 u40 40),(R (R (R u38 Z1948 38) u40 40) u166 166),(R (R (R u38 Z1948 38) u40 40) u166 166)⟩,⟨(R Z2911 u88 88),Z7149,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z4100,(R Z7827 u40 40),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z161,Z4728,Z161,Z161⟩,⟨Z1129,(R Z6004 u40 40),Z1129,Z1129⟩,⟨(R u108 Z2272 108),Z6809,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3152 127),Z7483,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z397,(R Z4931 u84 84),Z397,Z397⟩,⟨Z1381,Z6248,Z1381,Z1381⟩,⟨(R u49 Z2518 49),(R Z6947 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z7582,Z3319,Z3319⟩⟩,⟨⟨Z579,Z5184,Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z7079,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3793,(R Z7705 u40 40),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z743 79),Z5452,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2028,Z6702,Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z7171,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4772 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,Z6050,Z1188,Z1188⟩,⟨Z2328,Z6828,Z2328,Z2328⟩,⟨Z3197,(R Z7501 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z440 65),(R Z4992 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1413 32),Z6316,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2595 49),Z6974,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3413,(R Z7612 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z612,(R (R Z5237 u84 84) u100 100),Z612,Z612⟩,⟨(R Z1812 u100 100),(R Z6506 u40 40),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2821 63),Z7099,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3866,Z7730,Z3866,Z3866⟩⟩,⟨⟨(R u79 Z789 79),Z5507,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2108 u33 33),Z6725,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3003,Z7332,Z3003,Z3003⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5771 u100 100),Z976,Z976⟩,⟨Z2146,Z6768,Z2146,Z2146⟩,⟨Z3068,Z7385,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z302 15),(R Z4839 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1277,Z6110,Z1277,Z1277⟩,⟨(R u38 Z2356 38),(R Z6867 u40 40),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3228,(R Z7535 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z489,(R Z5061 u84 84),Z489,Z489⟩,⟨Z1493,(R Z6380 u88 88),Z1493,Z1493⟩,⟨Z2658,Z7014,Z2658,Z2658⟩,⟨Z3560,Z7642,Z3560,Z3560⟩⟩,⟨⟨Z689,(R Z5286 u84 84),Z689,Z689⟩,⟨(R Z1920 u102 102),(R Z6602 u40 40),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2886,Z7124,Z2886,Z2886⟩,⟨Z4032,Z7804,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z5970,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2203,(R Z6793 u88 88),Z2203,Z2203⟩,⟨(R u108 Z3113 108),(R Z7427 u40 40),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z365,Z4909,Z365,Z365⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6156,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2393,Z6890,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z7554 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z539 79),Z5126,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1536,(R Z6424 u40 40),Z1536,Z1536⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z7057,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3651,Z7675,Z3651,Z3651⟩⟩,⟨⟨Z717,(R Z5310 u84 84),Z717,Z717⟩,⟨(R (R (R Z2001 u40 40) u47 47) u167 167),Z6658,(R (R (R Z2001 u40 40) u47 47) u167 167),(R (R (R Z2001 u40 40) u47 47) u167 167)⟩,⟨(R u49 Z2926 49),(R Z7154 u40 40),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z4120,(R Z7831 u40 40),Z4120,Z4120⟩⟩⟩,⟨⟨⟨Z166,(R Z4741 u100 100),Z166,Z166⟩,⟨Z1141,Z6020,Z1141,Z1141⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6814,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3163 127),Z7487,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4958,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,(R Z6268 u40 40),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R (R Z6952 u40 40) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7587,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z591 u16 16) u44 44) u140 140),Z5192,(R (R (R Z591 u16 16) u44 44) u140 140),(R (R (R Z591 u16 16) u44 44) u140 140)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z6466 u40 40),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2753,(R Z7083 u88 88),Z2753,Z2753⟩,⟨Z3800,Z7710,Z3800,Z3800⟩⟩,⟨⟨(R u79 Z747 79),(R Z5468 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6710,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2976,(R Z7308 u88 88),Z2976,Z2976⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4778 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z6058,Z1192,Z1192⟩,⟨Z2338,Z6833,Z2338,Z2338⟩,⟨Z3208,(R Z7506 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z449 65),(R Z5013 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1424 90),Z6338,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2606 49),Z6980,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3420,(R Z7617 u40 40),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z632 15),(R Z5244 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1817,Z6520,Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z7104,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨(R Z3906 u84 84),Z7773,(R Z3906 u84 84),(R Z3906 u84 84)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5609 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,Z6730,Z2115,Z2115⟩,⟨(R Z3012 u114 114),Z7339,(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z4368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39344 ok39344)
