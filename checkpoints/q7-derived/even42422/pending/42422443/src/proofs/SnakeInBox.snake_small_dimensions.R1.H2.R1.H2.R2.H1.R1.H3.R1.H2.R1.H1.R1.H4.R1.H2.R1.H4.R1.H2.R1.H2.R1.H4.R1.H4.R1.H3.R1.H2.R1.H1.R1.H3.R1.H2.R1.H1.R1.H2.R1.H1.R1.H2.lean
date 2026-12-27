import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s18349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123157785346106) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8560172049193664806954) (lf 1417261) (lf 1417261)) (lf 123709890978005) (lf 8657969249)) (node (node (lf 95118293082253) (lf 1004411577950584844) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 8560181066288524214332) (lf 12416639145) (lf 12416639145)) (lf 15638257831) (lf 3359055)) (node (node (lf 1237015) (lf 122608700719172) (lf 1237015) (lf 1237015)) (lf 860241) (lf 111225898279995991999184976) (lf 92368640737296)) (node (node (lf 86441664369572614215221262) (lf 882786895388868628) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 64327672045637) (lf 16712114409) (lf 8855220874082240544808))) (node (node (node (lf 4630618117) (lf 123159530176596) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 1044936275599491120) (lf 26941189349415) (lf 26941189349415)) (lf 778319) (lf 3244301)) (node (node (lf 13892706443) (lf 1099000914557960212) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 8560226106682844512324) (lf 138001394393259) (lf 138001394393259)) (lf 132506789388457) (lf 3490145)) (node (node (lf 7896026202252887867526) (lf 1044957723190165586) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 131405666967695) (lf 16846332147) (lf 123154966773776)) (node (node (lf 15369314437) (lf 8560181044298291658772) (lf 15369314437) (lf 15369314437)) (lf 16443416725) (lf 16980598971) (lf 131952670539816))) (node (node (node (lf 13356032135) (lf 123159127523406) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 1044943972181000240) (lf 62125695688749) (lf 62125695688749)) (lf 942181) (lf 3522847)) (node (node (lf 3422773267) (lf 1004413778987139114) (lf 3422773267) (lf 3422773267)) (node (lf 1135011022429847708) (lf 9003002014245277368400) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 15772246187) (lf 3482023)) (node (node (lf 12550643867) (lf 8560054939110678544396) (lf 12550643867) (lf 12550643867)) (lf 132506252353681) (lf 13724936103172250566740) (lf 131951596797976)) (node (node (lf 127005875314855) (lf 828753594659766310) (lf 127005875314855) (lf 127005875314855)) (lf 14430150809) (lf 139105067049149) (lf 116559775957036))) (node (node (node (lf 11476787339) (lf 136355548954736) (lf 11476787339) (lf 11476787339)) (node (lf 133053122240658) (lf 1099005860212703280) (lf 133053122240658) (lf 133053122240658)) (lf 7852564549) (lf 3178809)) (node (node (lf 83418980732527781374738436) (lf 122607492759602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 125358554259588) (lf 16175194347) (lf 3383707)) (node (node (lf 86322065875085) (lf 8560136003903971360780) (lf 86322065875085) (lf 86322065875085)) (lf 133605092925651) (lf 7986798647) (lf 119857237147676)) (node (node (lf 128105521160359) (lf 1044926380263669798) (lf 128105521160359) (lf 128105521160359)) (lf 121510733439131) (lf 2105591) (lf 8855419035764380090414)))) (node (node (node (node (lf 1106053) (lf 1753174) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 9003001993354556440618) (lf 33538124898317) (lf 33538124898317)) (lf 139103322218709) (lf 17249018097)) (node (node (lf 774704907479523466) (lf 1099000914021089292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416524441) (lf 9002947960054632546364) (lf 12416524441) (lf 12416524441)) (lf 16577781927) (lf 3162451)) (node (node (lf 5838675991) (lf 1004423676470984774) (lf 5838675991) (lf 5838675991)) (lf 128657491869899) (lf 141303419314385) (lf 8855220860888101011472)) (node (node (lf 1237135) (lf 1044916484390125588) (lf 1237135) (lf 1237135)) (lf 14832804051) (lf 16712016057) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 990895278289027120) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1827023) (lf 3293461)) (node (node (lf 7600842263877932630150) (lf 1004410480183771174) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126002723126591642) (lf 8560280149878373056580) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1080992019110461608) (lf 3228003)) (node (node (lf 101715094462613) (lf 122610311331932) (lf 101715094462613) (lf 101715094462613)) (lf 8781650092016033906830) (lf 16577880243) (lf 6346436649659320827928)) (node (node (lf 15302197380) (lf 936830093601931284) (lf 15302197380) (lf 15302197380)) (lf 134704470204565) (lf 9298289549712696230074) (lf 95669054717996))) (node (node (node (lf 204817) (lf 123159530176596) (lf 204817) (lf 204817)) (node (lf 26941055115281) (lf 945870276460675120) (lf 26941055115281) (lf 26941055115281)) (lf 1892581) (lf 3309867)) (node (node (lf 12013707411) (lf 122608163455024) (lf 12013707411) (lf 12013707411)) (node (lf 17248526521) (lf 9003002015344788996178) (lf 17248526521) (lf 17248526521)) (lf 13429788193594314408036) (lf 3309941)) (node (node (lf 14698111115) (lf 882782497342357516) (lf 14698111115) (lf 14698111115)) (lf 1080987069898670224) (lf 139104933028053) (lf 138548666662936)) (node (node (lf 1035923583082487942) (lf 945847186716229670) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16711852185) (lf 1153060609606975708) (lf 131952938975276))) (node (node (node (lf 1155085) (lf 9298140914424935563348) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 882806689282687032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443547845) (lf 3522875)) (node (node (lf 117108257235091) (lf 1044957721445335096) (lf 117108257235091) (lf 117108257235091)) (lf 126458200178887) (lf 16040943823) (lf 3539327)) (node (node (lf 103914386137229) (lf 882782500026875916) (lf 103914386137229) (lf 103914386137229)) (lf 133605092909203) (lf 16712130775) (lf 113260167282716)) (node (node (lf 32438747504683) (lf 882798990016774186) (lf 32438747504683) (lf 32438747504683)) (lf 9224371956933029675162) (lf 2056431) (lf 1490998)))) (node (node (node (node (lf 1204359) (lf 2031736) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 936846584397054000) (lf 59927477755949) (lf 59927477755949)) (lf 9298167940976811344028) (lf 2105569)) (node (node (lf 5301723147) (lf 1004400583371014164) (lf 5301723147) (lf 5301723147)) (node (lf 1116994424628641944) (lf 9003002003250161090620) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7584161895) (lf 3424599)) (node (node (lf 10268893319) (lf 1004418179181199434) (lf 10268893319) (lf 10268893319)) (lf 1053962173398212746) (lf 140753663492304) (lf 113259361976336)) (node (node (lf 2214830105) (lf 7748461254658811691028) (lf 2214830105) (lf 2214830105)) (lf 121510330785941) (lf 8389615707) (lf 138549740404776))) (node (node (node (lf 1105927) (lf 131956428636256) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 909834881834975280) (lf 131403384971431) (lf 131403384971431)) (lf 12987084341976450695200) (lf 3424537)) (node (node (lf 114908697059469) (lf 1004418176765280294) (lf 114908697059469) (lf 114908697059469)) (node (lf 68723570745373) (lf 8560226107782356140102) (lf 68723570745373) (lf 68723570745373)) (lf 1925227) (lf 3178861)) (node (node (lf 101165338640532) (lf 134155384815724) (lf 101165338640532) (lf 101165338640532)) (lf 5436465169) (lf 9224480056519836713138) (lf 6715389545532692463640)) (node (node (lf 56628003282983) (lf 9002956945263654748180) (lf 56628003282983) (lf 56628003282983)) (lf 14430134471) (lf 68727329366109) (lf 116559775957036))) (node (node (node (lf 2885787659) (lf 119861129461846) (lf 2885787659) (lf 2885787659)) (node (lf 91882494582086001678942224) (lf 1098992666072973360) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1990887) (lf 3522863)) (node (node (lf 12013756563) (lf 122610311200816) (lf 12013756563) (lf 12013756563)) (lf 2097340) (lf 13429788191944845590572) (lf 3424633)) (node (node (lf 51129237069845) (lf 76973062094860) (lf 51129237069845) (lf 51129237069845)) (lf 50033618231379) (lf 1135043461982863588) (lf 94568469331996)) (node (node (lf 3288670247) (lf 8560118003799113007142) (lf 3288670247) (lf 3288670247)) (lf 1117015867253227672) (lf 1139548161054572732) (lf 9298140892434703007788))) (node (node (node (lf 9887652997286160605194) (lf 122610311200831) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1107986675685277846) (lf 936849884811231288) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 7449944167) (lf 3227973)) (node (node (lf 117108257235077) (lf 1044957721713770556) (lf 117108257235077) (lf 117108257235077)) (lf 1035945575865442438) (lf 16040714415) (lf 83572547584016)) (node (node (lf 846763051944411276) (lf 8560036929110215540756) (lf 846763051944411276) (lf 846763051944411276)) (lf 1089990970954113170) (lf 16577781943) (lf 123155772080156)) (node (node (lf 102815948431499) (lf 1044928579018031146) (lf 102815948431499) (lf 102815948431499)) (lf 53332555817045) (lf 1958111) (lf 119858981978166)))) (node (node (node (node (lf 106501) (lf 123159127523406) (lf 106501) (lf 106501)) (node (lf 11611234445) (lf 97863783039024) (lf 11611234445) (lf 11611234445)) (lf 1826911) (lf 3318163)) (node (node (lf 9731956871) (lf 1004418175557320724) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550600218) (lf 8560181070686570725444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8121032745) (lf 3375457)) (node (node (lf 14429642899) (lf 1099000918181838922) (lf 14429642899) (lf 14429642899)) (lf 131405666967755) (lf 7986896947) (lf 131951059927056)) (node (node (lf 6509830169) (lf 7748515297854340235284) (lf 6509830169) (lf 6509830169)) (lf 16443482325) (lf 8255135803) (lf 116559507521576))) (node (node (node (lf 11208351879) (lf 116560715481146) (lf 11208351879) (lf 11208351879)) (node (lf 130853629149326) (lf 1044942872669356080) (lf 130853629149326) (lf 130853629149326)) (lf 17248821469) (lf 3522845)) (node (node (lf 13959831692) (lf 1099000915765919782) (lf 13959831692) (lf 13959831692)) (node (lf 12684992669) (lf 9003056051943247773766) (lf 12684992669) (lf 12684992669)) (lf 16040943819) (lf 3285391)) (node (node (lf 6107144219) (lf 9002677717688710758412) (lf 6107144219) (lf 6107144219)) (lf 7583965201) (lf 112434676557187077582389332) (lf 95667712540696)) (node (node (lf 100617059377319) (lf 9003056024455457079316) (lf 100617059377319) (lf 100617059377319)) (lf 16577650839) (lf 114852675792889672658288700) (lf 138550008840236))) (node (node (node (lf 9597722763) (lf 131956025983066) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 1098993765584617520) (lf 102816619585683) (lf 102816619585683)) (lf 7852597349) (lf 3359031)) (node (node (lf 1220629) (lf 134155384815664) (lf 1220629) (lf 1220629)) (lf 15302557893) (lf 7584211023) (lf 3391869)) (node (node (lf 85835946946058649289785356) (lf 8560117989505461846028) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 50033618214931) (lf 1135043461982748884) (lf 100066027552796)) (node (node (lf 7046832169) (lf 8560172046994641551398) (lf 7046832169) (lf 7046832169)) (lf 51133398278219) (lf 1007727) (lf 123156980039726))) (node (node (node (lf 95117487743115) (lf 1004396184787566604) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524279136297) (lf 7305793462074738245692) (lf 66524279136297) (lf 66524279136297)) (lf 6912794663) (lf 3162443)) (node (node (lf 954848893111279762) (lf 1004417079266902084) (lf 954848893111279762) (lf 954848893111279762)) (lf 663623) (lf 62129722695761) (lf 9297843639466133225488)) (node (node (lf 990895282651824268) (lf 8560054943508725055508) (lf 990895282651824268) (lf 990895282651824268)) (lf 51132995624981) (lf 66528306077753) (lf 94569274638376)) (node (node (lf 1053944579064430763) (lf 7231970447087142141994) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 68725987057749) (lf 8658067569) (lf 1523770))))) (node (node (node (node (node (lf 155653) (lf 131953878499386) (lf 155653) (lf 155653)) (node (lf 33538393350187) (lf 882798992701292586) (lf 33538393350187) (lf 33538393350187)) (lf 123709890977949) (lf 17249050865)) (node (node (lf 6346382602072256233604) (lf 1004423672578670604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639129) (lf 891816087560699964) (lf 12416639129) (lf 12416639129)) (lf 16040911047) (lf 3440975)) (node (node (lf 1677910035) (lf 1099000917779185732) (lf 1677910035) (lf 1677910035)) (lf 58829979639883) (lf 111225898279995991998988336) (lf 8855193839290336739344)) (node (node (lf 1269911) (lf 936830091722620948) (lf 1269911) (lf 1269911)) (lf 51132995510293) (lf 136905641238713) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349391) (lf 101162317971504) (lf 26941189349391) (lf 26941189349391)) (lf 1843423) (lf 3293453)) (node (node (lf 11745222791) (lf 1004400584578973734) (lf 11745222791) (lf 11745222791)) (node (lf 1126003273486450858) (lf 8117513256112264724548) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 136905372803241) (lf 3514795)) (node (node (lf 1253401) (lf 122609640243282) (lf 1253401) (lf 1253401)) (lf 131405532684431) (lf 16443662547) (lf 131951059927056)) (node (node (lf 11544100996) (lf 9002902902068126203924) (lf 11544100996) (lf 11544100996)) (lf 134705007206597) (lf 16846315739) (lf 136350717116456))) (node (node (node (lf 891803995751956615) (lf 131955220676686) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26941189333009) (lf 108858899480624) (lf 26941189333009) (lf 26941189333009)) (lf 942183) (lf 3162407)) (node (node (lf 5570453523) (lf 1044957720505810986) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 9003056057440805912656) (lf 516155) (lf 516155)) (lf 1126030764498567338) (lf 3506545)) (node (node (lf 14698127515) (lf 765688909715030028) (lf 14698127515) (lf 14698127515)) (lf 131956429430990) (lf 139104933028083) (lf 136349643374616)) (node (node (lf 100617059360903) (lf 846767993437683750) (lf 100617059360903) (lf 100617059360903)) (lf 16711950551) (lf 141304224719037) (lf 117659287601196))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (node (lf 133053390676114) (lf 134148204101680) (lf 133053390676114) (lf 133053390676114)) (lf 16443580645) (lf 3359035)) (node (node (lf 10182981044251920580612) (lf 1099000916571226162) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 5839118407) (lf 16175194343) (lf 3408255)) (node (node (lf 103914386186389) (lf 846753703007846412) (lf 103914386186389) (lf 103914386186389)) (lf 118211795902611) (lf 7986667575) (lf 123155772080156)) (node (node (lf 15637881001) (lf 9003056034351061729318) (lf 15637881001) (lf 15637881001)) (lf 121510733373595) (lf 2105583) (lf 9298140893534214635566)))) (node (node (node (node (lf 1138821) (lf 1785946) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 1044928579286925354) (lf 59927477723179) (lf 59927477723179)) (lf 123709890928797) (lf 2105593)) (node (node (lf 774704907278172292) (lf 1004393986301149204) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711622825) (lf 8117513251714218213436) (lf 16711622825) (lf 16711622825)) (lf 15503777959) (lf 3227987)) (node (node (lf 5838659603) (lf 1044957722384859206) (lf 5838659603) (lf 5838659603)) (lf 119860593516682) (lf 140753663541480) (lf 100065222246416)) (node (node (lf 1826967) (lf 81371108605972) (lf 1826967) (lf 1826967)) (lf 14295916741) (lf 9445854497302812360888) (lf 117659019165736))) (node (node (node (lf 1220741) (lf 123159932829786) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122137102) (lf 1044938474622779440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1843297) (lf 3326229)) (node (node (lf 1187857) (lf 1004411579695415334) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 9003002007648207601732) (lf 1548349) (lf 1548349)) (lf 1117020816129425576) (lf 3260771)) (node (node (lf 10268893333) (lf 1099000919389798492) (lf 10268893333) (lf 10268893333)) (lf 1712209) (lf 16846315731) (lf 92369177608216)) (node (node (lf 15302230148) (lf 9002947938064399990804) (lf 15302230148) (lf 15302230148)) (lf 9003002017000365523092) (lf 2072701) (lf 100067101294636))) (node (node (node (lf 335889) (lf 131955623329876) (lf 335889) (lf 335889)) (node (lf 62125695672361) (lf 990906273405468720) (lf 62125695672361) (lf 62125695672361)) (lf 1925349) (lf 3326251)) (node (node (lf 14161191059) (lf 122608700391472) (lf 14161191059) (lf 14161191059)) (node (lf 1540280) (lf 9003056058540317540434) (lf 1540280) (lf 1540280)) (lf 110016824881924623630630956) (lf 3252619)) (node (node (lf 14698373275) (lf 891789696731316236) (lf 14698373275) (lf 14698373275)) (lf 1080987069898670224) (lf 136905641205973) (lf 9150666008041444212760)) (node (node (lf 1035927981128999046) (lf 1044926379994775590) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 16711950489) (lf 1153060609606975676) (lf 136350985551916))) (node (node (node (lf 24740957921293) (lf 8265123247394833252438) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617327796375) (lf 9002893914660080746552) (lf 100617327796375) (lf 100617327796375)) (lf 2007269) (lf 3350935)) (node (node (lf 117108525670547) (lf 1004410481660166204) (lf 117108525670547) (lf 117108525670547)) (lf 117661570228358) (lf 16040943791) (lf 5756068777307456864272)) (node (node (lf 121506572181645) (lf 8560181039900245147660) (lf 121506572181645) (lf 121506572181645)) (lf 1089990970954121427) (lf 16712130743) (lf 116558702215196)) (node (node (lf 10994736874783114616842) (lf 891806189405732906) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 9224371956933029609626) (lf 2056415) (lf 113261912113206)))) (node (node (node (node (lf 1204363) (lf 2064508) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 945853783786012720) (lf 59926672416781) (lf 59926672416781)) (lf 1135030266232520860) (lf 3162371)) (node (node (lf 5301723143) (lf 1004410478975811604) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 1044938474891575356) (lf 1531963) (lf 1531963)) (lf 66528037642341) (lf 3440987)) (node (node (lf 12282175639) (lf 1004423676739420234) (lf 12282175639) (lf 12282175639)) (lf 1695823) (lf 1990771) (lf 116557896908816)) (node (node (lf 2214830097) (lf 9002839851673342902292) (lf 2214830097) (lf 2214830097)) (lf 134704470319301) (lf 8389615675) (lf 100066832859176))) (node (node (node (lf 319495) (lf 138553498501216) (lf 319495) (lf 319495)) (node (lf 131403384971407) (lf 936856480001851440) (lf 131403384971407) (lf 131403384971407)) (lf 106390194929471084095471648) (lf 3490073)) (node (node (lf 9731948684) (lf 1004423674323501094) (lf 9731948684) (lf 9731948684)) (node (lf 12685107373) (lf 8560280150977884684358) (lf 12685107373) (lf 12685107373)) (lf 7315742795) (lf 3244397)) (node (node (lf 1269787) (lf 666609713886167052) (lf 1269787) (lf 1269787)) (lf 62128917192783) (lf 2007157) (lf 7600833261072361553944)) (node (node (lf 56628540203047) (lf 8560280123490093989908) (lf 56628540203047) (lf 56628540203047)) (lf 14430134423) (lf 68727329366077) (lf 117659287601196))) (node (node (node (lf 5033271307) (lf 123159664394326) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 990907372917112880) (lf 1466419) (lf 1466419)) (lf 1990891) (lf 3244337)) (node (node (lf 14161240211) (lf 127550328660016) (lf 14161240211) (lf 14161240211)) (lf 2097336) (lf 13429788193594314358828) (lf 3449251)) (node (node (lf 33537050976269) (lf 1098955282677366796) (lf 33537050976269) (lf 33537050976269)) (lf 63227757764691) (lf 1135043461982863572) (lf 6715389547731715719196)) (node (node (lf 3825541159) (lf 8117414160427787976742) (lf 3825541159) (lf 3825541159)) (lf 136353804877976) (lf 1153060609204125884) (lf 100067235512366))) (node (node (node (lf 9887652997285959254020) (lf 127558314950719) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107986675685179542) (lf 9002956965054864048184) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 7986815079) (lf 3260741)) (node (node (lf 117108525670533) (lf 122608163848252) (lf 117108525670533) (lf 117108525670533)) (lf 7047012421) (lf 8855513644349823500462) (lf 6715299469142098378768)) (node (node (lf 990878240020267148) (lf 9002758786880050085908) (lf 990878240020267148) (lf 990878240020267148)) (lf 1744981) (lf 16577650871) (lf 131951865233436)) (node (node (lf 102816082649227) (lf 93465736511530) (lf 102816082649227) (lf 102816082649227)) (lf 68725987057755) (lf 1153058960071049438) (lf 123157516910646)))) (node (node (node (node (lf 172037) (lf 131955220676686) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 846777889042399280) (lf 103915460059277) (lf 103915460059277)) (lf 794719) (lf 3326211)) (node (node (lf 11745239183) (lf 1004423673115541524) (lf 11745239183) (lf 11745239183)) (node (lf 103916399648939) (lf 891820485607211076) (lf 103916399648939) (lf 103916399648939)) (lf 136905372803303) (lf 3408225)) (node (node (lf 12282159239) (lf 1004423677142073424) (lf 12282159239) (lf 12282159239)) (lf 114912858300559) (lf 8255332403) (lf 138548129792016)) (node (node (lf 6509830161) (lf 8117450179329202356244) (lf 6509830161) (lf 6509830161)) (lf 14832803989) (lf 16980599027) (lf 117659019165736))) (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (node (lf 130853629116558) (lf 107759387836464) (lf 130853629116558) (lf 130853629116558)) (lf 17248821457) (lf 3359007)) (node (node (lf 1204243) (lf 122606955397162) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 8117513262709334491216) (lf 16980091053) (lf 16980091053)) (lf 16040943787) (lf 3375473)) (node (node (lf 6107389979) (lf 8560036924712169029644) (lf 6107389979) (lf 6107389979)) (lf 132506252353743) (lf 13724936103172250681428) (lf 100065759117336)) (node (node (lf 96218610196615) (lf 1098959680724369428) (lf 96218610196615) (lf 96218610196615)) (lf 9076798001593970114710) (lf 114852675792889672121417788) (lf 100067101294636))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 120953527566384) (lf 133603213631667) (lf 133603213631667)) (lf 7047258181) (lf 3424567)) (node (node (lf 15944596496403) (lf 1004410480989077554) (lf 15944596496403) (lf 15944596496403)) (lf 14228693124) (lf 7584210991) (lf 3416479)) (node (node (lf 85837127537679366701088780) (lf 9002839847275296391180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12470512453668972429395) (lf 2023543) (lf 1277980)) (node (node (lf 7046897705) (lf 8560199068592405823526) (lf 7046897705) (lf 7046897705)) (lf 67626072694859) (lf 974959) (lf 131953073193006))) (node (node (node (lf 95118293049483) (lf 122604942131212) (lf 95118293049483) (lf 95118293049483)) (node (lf 66524279136281) (lf 8117450201319434911804) (lf 66524279136281) (lf 66524279136281)) (lf 16040927463) (lf 3244363)) (node (node (lf 954846693886673028) (lf 1004418178778546244) (lf 954846693886673028) (lf 954846693886673028)) (lf 860231) (lf 62129722695729) (lf 85771570872336)) (node (node (lf 221207) (lf 9002776801278559600660) (lf 221207) (lf 221207)) (lf 64327135158341) (lf 13872528070710259515448) (lf 94569274638376)) (node (node (lf 1053937981860438154) (lf 8560136020396645777450) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 53332555767837) (lf 8658067553) (lf 113262180548666))))) (node (node (node (node (node (lf 155659) (lf 1687630) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 8560181056392919564330) (lf 26941055131661) (lf 26941055131661)) (lf 139103053766869) (lf 17249050849)) (node (node (lf 702640716170477700) (lf 1044957718492545036) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16711622839) (lf 8117477222917199183932) (lf 16711622839) (lf 16711622839)) (lf 16040911015) (lf 3457359)) (node (node (lf 1677910023) (lf 1004413780866187334) (lf 1677910023) (lf 1677910023)) (lf 1486246156383641610) (lf 111225898279995991730552880) (lf 94567664025616)) (node (node (lf 1269903) (lf 945837291111579668) (lf 1269903) (lf 1269903)) (lf 64327672045589) (lf 16712114361) (lf 102265856147496))) (node (node (node (lf 10000375941) (lf 138552693194836) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 882808885621522480) (lf 61026184060967) (lf 61026184060967)) (lf 1827035) (lf 3326221)) (node (node (lf 13892706439) (lf 1004403883113906214) (lf 13892706439) (lf 13892706439)) (node (lf 1126003273486450842) (lf 8560235113882099269700) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1117024664621465828) (lf 3539297)) (node (node (lf 3825410069) (lf 1099000918718709842) (lf 3825410069) (lf 3825410069)) (lf 8781650092566125297806) (lf 16443662515) (lf 138548129792016)) (node (node (lf 15302230184) (lf 9002920916466635718676) (lf 15302230184) (lf 15302230184)) (lf 121510330671253) (lf 16846250203) (lf 138549740404776))) (node (node (node (lf 204807) (lf 117661971955796) (lf 204807) (lf 204807)) (node (lf 62125695688745) (lf 1098987168514752560) (lf 62125695688745) (lf 62125695688745)) (lf 942187) (lf 3227943)) (node (node (lf 10134659219) (lf 122606955888682) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 1098992666073202768) (lf 516151) (lf 516151)) (lf 68727060930605) (lf 3178869)) (node (node (lf 14698111123) (lf 828739301008605196) (lf 14698111123) (lf 14698111123)) (lf 123159329751184) (lf 139104664576213) (lf 138548666662936)) (node (node (lf 819750800968704134) (lf 882796790993518630) (lf 819750800968704134) (lf 819750800968704134)) (lf 15101255833) (lf 141304224522429) (lf 119858310889516))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 8117504239017405317170) (lf 31339772796967) (lf 31339772796967)) (lf 15638241477) (lf 3391803)) (node (node (lf 10182981046450943836164) (lf 1004410481391730744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 47834057990151) (lf 16175194319) (lf 3441023)) (node (node (lf 121506572230805) (lf 7305793435686459179020) (lf 121506572230805) (lf 121506572230805)) (lf 133605361361107) (lf 16712130803) (lf 131951865233436)) (node (node (lf 127555698237606) (lf 828755793683021866) (lf 127555698237606) (lf 127555698237606)) (lf 9224371956933029675210) (lf 2105567) (lf 8855446057362144362542)))) (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 882803388063301680) (lf 59926403964941) (lf 59926403964941)) (lf 1135030266232520916) (lf 17248952545)) (node (node (lf 774704907479523460) (lf 1004396185324437524) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622809) (lf 8560280145480326545468) (lf 16711622809) (lf 16711622809)) (lf 9076870068535266164902) (lf 3277139)) (node (node (lf 5838921751) (lf 122608834936902) (lf 5838921751) (lf 5838921751)) (lf 128656686538890) (lf 132507124957392) (lf 102264245534736)) (node (node (lf 1826959) (lf 1098959680723877908) (lf 1826959) (lf 1826959)) (lf 16443416787) (lf 8389615731) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 131956025983066) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 103361341259824) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12987084341976450695248) (lf 3375385)) (node (node (lf 3288473613) (lf 1004413778718703654) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860077) (lf 1044942872938086468) (lf 68723570860077) (lf 68723570860077)) (lf 1117024664621465768) (lf 3309923)) (node (node (lf 12416393367) (lf 127558314983528) (lf 12416393367) (lf 12416393367)) (lf 6510223439) (lf 16846315699) (lf 6420241640352802766872)) (node (node (lf 1368103) (lf 8117513229723985657876) (lf 1368103) (lf 1368103)) (lf 12618104422856248672278) (lf 68727732084829) (lf 1409068))) (node (node (node (lf 335897) (lf 136353669906516) (lf 335897) (lf 335897)) (node (lf 62125695672337) (lf 1044949469739221040) (lf 62125695672337) (lf 62125695672337)) (lf 1990885) (lf 3359023)) (node (node (lf 12013723795) (lf 122609103093808) (lf 12013723795) (lf 12013723795)) (node (lf 17181409464) (lf 9003056064037875679324) (lf 17181409464) (lf 17181409464)) (lf 13429734148749317144620) (lf 3375481)) (node (node (lf 8043618171440365453450) (lf 936825693676109836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 131956429430928) (lf 139104664461525) (lf 92369446043676)) (node (node (lf 1035927981531652230) (lf 1098969576328527910) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 136354475983060) (lf 9445872513900345000124) (lf 8855392013067104190508))) (node (node (node (lf 80999653353768227677749252) (lf 9298239996915272777818) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968418983) (lf 891813888537444408) (lf 135801968418983) (lf 135801968418983)) (lf 1876165) (lf 3547567)) (node (node (lf 86321931657349) (lf 1004411581171810364) (lf 86321931657349) (lf 86321931657349)) (lf 126457663250566) (lf 16040911055) (lf 6198790635077291409424)) (node (node (lf 121508719730837) (lf 1044912086612508684) (lf 121508719730837) (lf 121508719730837)) (lf 981902380739747986) (lf 16577880279) (lf 117658213859356)) (node (node (lf 10994736881380184383498) (lf 936842186350526506) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9224371956382669815962) (lf 2023663) (lf 116560447045686)))) (node (node (node (node (lf 80273610948740) (lf 116562057658446) (lf 80273610948740) (lf 80273610948740)) (node (lf 59927477723149) (lf 990889780730806320) (lf 59927477723149) (lf 59927477723149)) (lf 1135028616763703452) (lf 3260675)) (node (node (lf 5301985295) (lf 1004411578487455764) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 7674737355146901635140) (lf 33539064487979) (lf 33539064487979)) (lf 8121098345) (lf 3539291)) (node (node (lf 14429659287) (lf 1044957722653294666) (lf 14429659287) (lf 14429659287)) (lf 100949364644900102929432590) (lf 7852679251) (lf 117657408552976)) (node (node (lf 6509830173) (lf 9002857866071852417044) (lf 6509830173) (lf 6509830173)) (lf 117112149942421) (lf 8255332411) (lf 102265856147496))) (node (node (node (lf 581639) (lf 138554572243056) (lf 581639) (lf 581639)) (node (lf 96218677297294) (lf 945863679390810160) (lf 96218677297294) (lf 96218677297294)) (lf 12987084341976450596896) (lf 3391773)) (node (node (lf 114358941237388) (lf 1044957720237375526) (lf 114358941237388) (lf 114358941237388)) (node (lf 12685107357) (lf 9003002008747719229510) (lf 12685107357) (lf 12685107357)) (lf 7315742763) (lf 3309933)) (node (node (lf 1946378259) (lf 7231790286609372577804) (lf 1946378259) (lf 1946378259)) (lf 7584096337) (lf 68727597867109) (lf 7895981166252251250712)) (node (node (lf 10847144907794660253702) (lf 9003001981259928535060) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 16577650887) (lf 68727329235005) (lf 123156845821996))) (node (node (node (lf 2885804043) (lf 131955757547606) (lf 2885804043) (lf 2885804043)) (node (lf 1378164161762451474) (lf 1044950569250865200) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 133056612319460) (lf 3162419)) (node (node (lf 14161436819) (lf 127550328922160) (lf 14161436819) (lf 14161436819)) (lf 1613893) (lf 1957999) (lf 3506553)) (node (node (lf 51129237020685) (lf 7231952416195958210572) (lf 51129237020685) (lf 51129237020685)) (lf 63228026200147) (lf 1117027414004498644) (lf 94568469331996)) (node (node (lf 7046766631) (lf 8560136018197622521894) (lf 7046766631) (lf 7046766631)) (lf 136354475983000) (lf 1056891) (lf 1425454))) (node (node (node (lf 9887652997286160605188) (lf 1004384090159480844) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1107986125593821334) (lf 1044936275868319800) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7047274567) (lf 3293509)) (node (node (lf 702645114753925252) (lf 1004411581708681284) (lf 702645114753925252) (lf 702645114753925252)) (lf 581701) (lf 1974385) (lf 83572547584016)) (node (node (lf 990895282651873428) (lf 765693303735009300) (lf 990895282651873428) (lf 990895282651873428)) (lf 51132995625029) (lf 9150697582724241866934) (lf 136349911810076)) (node (node (lf 129205167055019) (lf 1098971775351783466) (lf 129205167055019) (lf 129205167055019)) (lf 53332555816989) (lf 2105473) (lf 131953610063926)))) (node (node (node (node (lf 565253) (lf 138552290541646) (lf 565253) (lf 565253)) (node (lf 12684992653) (lf 882806686598234160) (lf 12684992653) (lf 12684992653)) (lf 778331) (lf 3178761)) (node (node (lf 13892722831) (lf 1044957719029415956) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648923) (lf 9002902928456405270596) (lf 103916399648923) (lf 103916399648923)) (lf 132506789404841) (lf 3440993)) (node (node (lf 14429642887) (lf 1044957723055947856) (lf 14429642887) (lf 14429642887)) (lf 131405666967751) (lf 7718199347) (lf 113259361976336)) (node (node (lf 11611218053) (lf 8560172037099036901396) (lf 11611218053) (lf 11611218053)) (lf 16443416773) (lf 16980599019) (lf 119858042454056))) (node (node (node (lf 11208417415) (lf 116562057658446) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365801) (lf 1098986069003108400) (lf 26941189365801) (lf 26941189365801)) (lf 1153045214564942032) (lf 3440927)) (node (node (lf 3422724115) (lf 1004410480452206634) (lf 3422724115) (lf 3422724115)) (node (lf 16980091037) (lf 8560235120479169036368) (lf 16980091037) (lf 16980091037)) (lf 16846250187) (lf 3441009)) (node (node (lf 10537361555) (lf 765688905688498188) (lf 10537361555) (lf 10537361555)) (lf 123709085573265) (lf 13724918087124272316500) (lf 1245208)) (node (node (lf 127005338443943) (lf 8560054953404329705510) (lf 127005338443943) (lf 127005338443943)) (lf 15101255893) (lf 114852675792886373586534460) (lf 102266124582956))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (node (lf 102266796662930) (lf 1098999263142838320) (lf 102266796662930) (lf 102266796662930)) (lf 7852630117) (lf 3506487)) (node (node (lf 46731190542357) (lf 1004411580500721714) (lf 46731190542357) (lf 46731190542357)) (lf 15302434948) (lf 7449927727) (lf 3539325)) (node (node (lf 85837127663781805736280084) (lf 7231970430594467725324) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12470512453668838203410) (lf 8121147479) (lf 113260167282716)) (node (node (lf 12416524455) (lf 8560235097389424853030) (lf 12416524455) (lf 12416524455)) (lf 104576584825608357357961242) (lf 115457138689183988937637950) (lf 116559910174766))) (node (node (node (lf 86321394720901) (lf 1004406080392364044) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524279021593) (lf 8560172059089269456956) (lf 66524279021593) (lf 66524279021593)) (lf 16577798375) (lf 3260747)) (node (node (lf 954848892909928580) (lf 1004423676336767044) (lf 954848892909928580) (lf 954848892909928580)) (lf 663621) (lf 62129722499121) (lf 6346436645261274316816)) (node (node (lf 221199) (lf 801722100888240148) (lf 221199) (lf 221199)) (lf 46734814781461) (lf 13872528070710259417144) (lf 95668786282536)) (node (node (lf 1053944578930204810) (lf 846770195682263082) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 68725987057693) (lf 8658034801) (lf 116560715481146))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1736788) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926672416811) (lf 8117504234619358806058) (lf 59926672416811) (lf 59926672416811)) (lf 121510733455517) (lf 2105597)) (node (node (lf 774698310208405636) (lf 122604942622732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107875993) (lf 8117504244514963456060) (lf 101717107875993) (lf 101717107875993)) (lf 16577781959) (lf 3490127)) (node (node (lf 3691192343) (lf 1004418178912763974) (lf 3691192343) (lf 3691192343)) (lf 1486246157188947978) (lf 132507192074449) (lf 95667175669776)) (node (node (lf 1826971) (lf 990873288056373268) (lf 1826971) (lf 1826971)) (lf 64327135043605) (lf 17249018089) (lf 1376296))) (node (node (node (lf 1155205) (lf 119861129461846) (lf 1155205) (lf 1155205)) (node (lf 61026049810471) (lf 936852081955274800) (lf 61026049810471) (lf 61026049810471)) (lf 1827031) (lf 3178773)) (node (node (lf 13892968591) (lf 1004406082137194534) (lf 13892968591) (lf 13892968591)) (node (lf 1126003273486385306) (lf 9002956971651933814852) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9150666052579048063144) (lf 3162467)) (node (node (lf 10330428900450345598996) (lf 1044957723861254236) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8781650092566125265038) (lf 16577880275) (lf 85772107743256)) (node (node (lf 125355869667460) (lf 8560226080294565445652) (lf 125355869667460) (lf 125355869667460)) (lf 134705007206549) (lf 16846119099) (lf 95669054717996))) (node (node (node (lf 2751668241) (lf 119860995244116) (lf 2751668241) (lf 2751668241)) (node (lf 62125695688721) (lf 936859778536783920) (lf 62125695688721) (lf 62125695688721)) (lf 1594336947366314084) (lf 3162411)) (node (node (lf 10403094675) (lf 122607492284464) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 8560280157574954451026) (lf 516143) (lf 516143)) (lf 68726792429613) (lf 3277173)) (node (node (lf 12550627467) (lf 846753699786522636) (lf 12550627467) (lf 12550627467)) (lf 131955422773392) (lf 139104933028069) (lf 119856968712216)) (node (node (lf 1035927981531660455) (lf 936839987327270950) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 15101239449) (lf 139104664395965) (lf 123156845821996))) (node (node (node (lf 13624500363) (lf 8265123242996786741326) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 7748515317645549535288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1908965) (lf 3506491)) (node (node (lf 86321931657363) (lf 1004411580903374904) (lf 86321931657363) (lf 86321931657363)) (lf 118211393151111) (lf 16175194287) (lf 3506559)) (node (node (lf 103914386186381) (lf 8560172032700990390284) (lf 103914386186381) (lf 103914386186381)) (lf 120410819158163) (lf 16712130791) (lf 138548935098396)) (node (node (lf 1400875) (lf 846770192460939306) (lf 1400875) (lf 1400875)) (lf 8191345281055680184474) (lf 2056439) (lf 102266795671606)))) (node (node (node (node (lf 1138823) (lf 1966192) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 891810587452260400) (lf 33538393350157) (lf 33538393350157)) (lf 1008927827197329564) (lf 2105585)) (node (node (lf 1171471) (lf 122605479002132) (lf 1171471) (lf 1171471)) (node (lf 136901614182553) (lf 990895279363031100) (lf 136901614182553) (lf 136901614182553)) (lf 1908841) (lf 3359063)) (node (node (lf 10268893331) (lf 1099000917913403462) (lf 10268893331) (lf 10268893331)) (lf 128657491845258) (lf 140753663541456) (lf 1179664)) (node (node (lf 122056126677134) (lf 7231952420594004721684) (lf 122056126677134) (lf 122056126677134)) (lf 14295916693) (lf 8389615723) (lf 131952670539816))) (node (node (node (lf 1613957) (lf 138553095848026) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 891820483057057840) (lf 96218744414351) (lf 96218744414351)) (lf 12986944728738600452128) (lf 3408153)) (node (node (lf 5435957261) (lf 1004417077253636134) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860061) (lf 9003056050843736145988) (lf 68723570860061) (lf 68723570860061)) (lf 1117024664621449384) (lf 3342691)) (node (node (lf 12416393365) (lf 1099005867393450088) (lf 12416393365) (lf 12416393365)) (lf 7583965263) (lf 16309182643) (lf 94568200896536)) (node (node (lf 30239724216359) (lf 8560235087493820203028) (lf 30239724216359) (lf 30239724216359)) (lf 12618104422856248573974) (lf 70926889558109) (lf 113261241024556))) (node (node (node (lf 9740061028098951397380) (lf 138552693194836) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 62125695639569) (lf 114356457701424) (lf 62125695639569) (lf 62125695639569)) (lf 1925351) (lf 3506479)) (node (node (lf 14161207443) (lf 122609640030256) (lf 14161207443) (lf 14161207443)) (node (lf 17181409464) (lf 1099005860212736104) (lf 17181409464) (lf 17181409464)) (lf 13429788193594314407980) (lf 3408249)) (node (node (lf 1286173) (lf 1044912086343614476) (lf 1286173) (lf 1286173)) (lf 1728595) (lf 9298276040563618513108) (lf 92369446043676)) (node (node (lf 1384489) (lf 8560090982201348735014) (lf 1384489) (lf 1384489)) (lf 123159665344664) (lf 1153060609606779068) (lf 9298113870836938735660))) (node (node (node (lf 9887652990688889487364) (lf 122608700391487) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 828762948696850582) (lf 8560226100085774745656) (lf 828762948696850582) (lf 828762948696850582)) (lf 1892455) (lf 3178821)) (node (node (lf 117108525703317) (lf 1004413780195098684) (lf 117108525703317) (lf 117108525703317)) (lf 126458200121478) (lf 16040911023) (lf 6346364587667236257808)) (node (node (lf 121508719730829) (lf 747678905225494548) (lf 121508719730829) (lf 121508719730829)) (lf 1089988771796639890) (lf 16577880247) (lf 119857237147676)) (node (node (lf 102816082665643) (lf 990885382684278826) (lf 102816082665643) (lf 102816082665643)) (lf 1810525) (lf 2023647) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 119860592590926) (lf 1089541) (lf 1089541)) (node (lf 12684992683) (lf 1044932977064558640) (lf 12684992683) (lf 12684992683)) (lf 1135030266232471708) (lf 3285391)) (node (node (lf 9731956875) (lf 1004413777510744084) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550665754) (lf 8117459212916736180292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584161833) (lf 3318163)) (node (node (lf 12282159251) (lf 122609103372362) (lf 12282159251) (lf 12282159251)) (lf 114912858300615) (lf 7852679219) (lf 123154966773776)) (node (node (lf 2214797329) (lf 7305793440084505690132) (lf 2214797329) (lf 2214797329)) (lf 14832804037) (lf 8255266875) (lf 113260972589096))) (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (node (lf 130853629149350) (lf 990899676335603760) (lf 130853629149350) (lf 130853629149350)) (lf 15101305041) (lf 3490077)) (node (node (lf 13959831694) (lf 122606687453222) (lf 13959831694) (lf 13959831694)) (node (lf 16980091067) (lf 1044943972449714246) (lf 16980091067) (lf 16980091067)) (lf 7181262891) (lf 3342701)) (node (node (lf 3959660571) (lf 8559955859918876213260) (lf 3959660571) (lf 3959660571)) (lf 6510223377) (lf 68727597867093) (lf 95667712540696)) (node (node (lf 10847144912192706764806) (lf 1044916484659019796) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 14430036119) (lf 68726792364093) (lf 131952938975276))) (node (node (node (lf 5033517067) (lf 123159932829786) (lf 5033517067) (lf 5033517067)) (node (lf 1378164162030886930) (lf 115455969345584) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 7315726437) (lf 3326259)) (node (node (lf 7748434236364146507923) (lf 14966161456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1459221260487139332) (lf 7584211047) (lf 3187075)) (node (node (lf 51131384569877) (lf 7305739392490930634764) (lf 51131384569877) (lf 51131384569877)) (lf 63228026216531) (lf 1135041812513980628) (lf 95667980976156)) (node (node (lf 3825606697) (lf 8117450189224807006246) (lf 3825606697) (lf 3825606697)) (lf 136354475966616) (lf 1007735) (lf 116559910174766))) (node (node (node (lf 86321394720907) (lf 1004393985764278284) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 1098979471933669432) (lf 1515577) (lf 1515577)) (lf 7047274535) (lf 3342661)) (node (node (lf 7822122132367603810436) (lf 1004413780731969604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7047094343) (lf 62129856946225) (lf 9150269686876188377104)) (node (node (lf 990895282651873420) (lf 7231889370199221420052) (lf 990895282651873420) (lf 990895282651873420)) (lf 64327672045651) (lf 2039929) (lf 138548935098396)) (node (node (lf 837765199746654346) (lf 9002839863767970807850) (lf 837765199746654346) (lf 837765199746654346)) (lf 68725718605853) (lf 8658067577) (lf 138550679928886)))) (node (node (node (node (lf 1409392645) (lf 117661971955796) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237196) (lf 936849882931986480) (lf 103365704237196) (lf 103365704237196)) (lf 778327) (lf 3178765)) (node (node (lf 11745222795) (lf 122605479493652) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 8117504248913009967172) (lf 103916399583387) (lf 103916399583387)) (lf 136905372803301) (lf 3473761)) (node (node (lf 14429905047) (lf 1004423677276291154) (lf 14429905047) (lf 14429905047)) (lf 114912858267791) (lf 16577896691) (lf 116557896908816)) (node (node (lf 15369347241) (lf 9002893894868871446548) (lf 15369347241) (lf 15369347241)) (lf 14295802005) (lf 16980599003) (lf 123156577386536))) (node (node (node (lf 13355901063) (lf 119860592590926) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365777) (lf 936857579513495600) (lf 26941189365777) (lf 26941189365777)) (lf 876645) (lf 3490079)) (node (node (lf 5570207763) (lf 1004411579963850794) (lf 5570207763) (lf 5570207763)) (node (lf 139100905906333) (lf 990906274479308880) (lf 139100905906333) (lf 139100905906333)) (lf 16846250155) (lf 3457393)) (node (node (lf 10537361547) (lf 6936741460621285212172) (lf 10537361547) (lf 10537361547)) (lf 132505178595473) (lf 13724936101522781798484) (lf 116558433779736)) (node (node (lf 100616656707719) (lf 801731996492890150) (lf 100616656707719) (lf 100616656707719)) (lf 16711868629) (lf 139105067245757) (lf 113261241024556))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (node (lf 133053390700723) (lf 127550597431344) (lf 133053390700723) (lf 133053390700723)) (lf 7315693637) (lf 3522871)) (node (node (lf 10182728842672787832836) (lf 1044957721042681906) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 125358554259588) (lf 7449731119) (lf 3359103)) (node (node (lf 85837127663781805736280076) (lf 7305757406889440149516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120410953392339) (lf 8121147447) (lf 116558702215196)) (node (node (lf 15637749927) (lf 9003001991155533185062) (lf 15637749927) (lf 15637749927)) (lf 138003542139091) (lf 2105595) (lf 136351119769646))) (node (node (node (lf 95117487743109) (lf 1004410478438940684) (lf 95117487743109) (lf 95117487743109)) (node (lf 11511308765289750265880) (lf 882808888305942588) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 15638257863) (lf 3293515)) (node (node (lf 954848893111279748) (lf 1044957722250641476) (lf 954848893111279748) (lf 954848893111279748)) (lf 860229) (lf 62129454063665) (lf 6420223621556246741008)) (node (node (lf 188431) (lf 828743699055116308) (lf 188431) (lf 188431)) (lf 64327135158293) (lf 16712130793) (lf 95668786282536)) (node (node (lf 1053944579064422538) (lf 7305793452179133595690) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 68725718556701) (lf 8658034785) (lf 119859250413626))))))
set_option maxRecDepth 524288 in
private def p18349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e23381a896231aac34c494383021aba223c6b9088d1ba62fd86e787fa2ef2372c37b13011b8e4a78a5f041a27c2370c6690d491b6e06a852f04c51b662dc845d0b7518d60ca86348ba700942e946d796fa0722369c41b16211b2e1078942886317fc21846c18bf22d42351c45d164d15fe13d857e8b3b16745984697896e2d2a057c20d015d1a1e307850e8cdb183416940e580460392114c2c7045110ce20d843284d30b14134422b858e08aa116c2c7045918f6336863c8cd319b4334465f8cda197a328c66d0ca1060635181808c6f1a8c31b466b8d461a1a003c66b000d189633586248caf19ac32b46238d2e188a35fc6c10d7d1a1636086848d231b4c34846c78db61b62332c6db0cc91aae37086aa8c371b8430d468f8dc21a3a340c6e10d01198e37086628cb31b8432c46b98d721b1a33dc6cb0cf5194e36586528c431b2c31046a78dae1a9a309c6d70c251a2636b86888bbb1ba42ee46df8dc61772357c6e70bb91ab637285dc8d571b7c2ee44478d56111a354c6a9088d1a9e35384468c831abc223463f8d5a111a0c0c63f030118f632081808c7718f40c0461b8c760602003c61b000d185630a80068c27184c003429785860a5a14cc2c305310f7620e83dc875b107c1d643af883e0eba18ac42106292ef620d8430885b106c216442f883610ba5b9c4b716e52d1e2978b46966710945994af180520b72232c46515e12c160158b0495f300b457c432988520ca21f2c42507c90c9e21483268777109c1dd43ed884a0fb21f4c42507d10f9e21283e687d710941f5443d884610f25ddc46b169119fe014867e875300b41d44bb9816e00e40e44635883610c434d86db0c6a0b0c09b8b1102be023c03480b2976f049c5dac69d0c631b4c3184bb389ce08e2253c463094e2ec622885508cb71b4c32d4baf89ce142a5d6c6750d9118a631486c89757010424582f083e3028c04f8014828f051c0f845878136161a5d4c13702b92a8e1bf8aa2974f0e1c1bf8aa4974b17fc1fd8b9b032a1a940ae86398cda18e221ac41b08692e8e213842307992e8624084aa973f138c270845484df044c1374b9d8d3a1b4636986d09737106c0ca83fb086105e6040817896bf11b45af4ac9936a2aac1be8ac8973317842f385c8972f180c2e54b95947a26341be8a589727130422a4b91830604c2325c66b0c952e3e0c58130971b109c21183d097171094213836a9713122424285f2970f032c1b74b318c062cc25c2c607059d2dee23f82ec92c705040bb49518982019c0fe494788d606aa49fcb7b170124f649e8943127e081c4b1494395a2080c4a1493d927a251c105895093fb083c4fe4b83846e13be27784eb08a92e0602881ec8c8f08343234b7f8c220b4a5bec1dd04e207325bdcafb0c3d218e01580f490b3216443183f310bd24ee0ec81d112752de64e281d514712dde0108b6e96eb148429282a296e7015c0f64b71843a2d9a5b7c45f05ad191e22f84b500a200840f6864705ad19d634b867496db11b401781a896d711ac2a846298d2e18a25b4c02703452d9e01381aa96cb171c5b1c3990aa52d8633b862b8cd618aa5afc02f034d2d7622784510b512d6e225844d0b512ba62458ae896b3181c2e74b578c220b425aac2bd16a7181c1684b5189b6131428145d3810201ec2e98039002902be02880ae969f11742d984d0969b10a421382f09697015c0f546558dae19525a4c02b03512d1e06a837084cf0b141334b458076029c1784b4384322d0601381a6967f017c185464d8dc2193259ec69b16771b6c31a459b8b3a166c22a408d813602da044c0890016023259cc05f06192cde305828505a52cd602f830e9667168c1b283e88d431a8c3504b3189c217ca597c52f01aa0982596c09b01652c8e2238b2309a103961c380bd01c92cae273850e9653180c2e44b278b621342057c019015e01ba592c44716471ac436b86a6964312cc2664b1f896a08342664b1d853e063a58dc4d1162f19c4359c6cb0d65191e58b86468c2f185c363853e963315cc08f82708cf319e458bc6d70cdd2c562308023070e0b5a589c37f017e0392588c195030210c431d86e10d3118ce31986a30da92c3e1d080f8961b1394287458789ce08ea2bfc2c5020e157c13485118afa196437086cc81ff119c0d240f981fe003407c44d380ba020a267c4a50afe161c2f9443f89a610fc2674129960e063c09480f48a1b14342f18510961712cc2684b098982019c1864b07818e03140c74b0583ba068a569c42909e20ca22e9c16100f6063c0628ad28ba317442ef85d295a7021400a816115a52c0e01f80149603046c0c7432588520c9257fc5dd0a0a1b7c37086ba95fb1b5c33c4afb8dae191a346c6170d192be61cf82da95ef11b416e4af589a213342fc8504875311a41d4467f88ca0b721d4c3a905bd186630c867e95e717f42bd4af1873e0b7a321c6d70c852bbe065838f01f92bb603e81728237046408e8014822f046c08b801495d70444087801495d301040e54ae7856a0b422acc0c904c1154e2ac844d0aa527f6109820513f92b9627f84fd14e92b8e064852504c12b8609f8143061d2b7e0c2817695bb114412d81cc83e3177c0f882a695b32b6456dc335065e210256cc85f066e1c8a56bc5e515ab00e4569c03d031d0b8601482e095a30854108820b1279) (ReplayFast.packedGroup 6 0x230c10684b511e2337466d8373074a0e9c47f892f16ee2c5c5a74cdd898201a42f585e50b96087c6634bf98b5624b40a78bf899b7108c212840c89831094214806709820c4266ac5c708212d8649680d919aa2d8447f8cdb19ba0e5c0494cdd925e01a42f585e5030e249c0b985c90b621dda66dc39d01252d8600f80bf06fa2d845bb4cd5884610940a7815502a6249c4788cd5125e171c2094cd582aa249c0a7837f19b60554493814f0846109420784b119a9336e211842519b316ac2094cd79972248257bc64b07a90b7e0178af681271094214830b0612002c22582de81230244049861299ab0e5c47f4cd388d62d9a668c423084e15dc1ea4ccf884e10945a34ccd884e109421482e905d6113c0078310999717ac2f285c90576331a314c6290a7d2c6e2f282d2896310942148b3f06122c2444284b1118624b4106845f16362dda663c02b128d2d865b080e0998b33142f885e50a153316211842710a6331c19a842308523312664c38706fa24bc65a8920998f109c42a4cc586862472661c2bf0b9d33065e28504997f0bac174800908920b7265ec0cb06e132ee2f282d09973109c2128cb2996f03244314cb58a462e2a659c0cb06d932c60b68410910322045d58876995f12cc63ec45f18f9146e28d859304ad32b614682d28d8301043604cab88360fe429b8431173a15ea654c28704e531e60298c78994f11141ae4c99964a32621f2c34f07de0f941ec8846994b13041874ca3886e0d0a650c05300dd327e1a1809d01653276096818e993710340a18416993313e42664491892213325c0c4b5041a2e0264bc33d05d9308631580e28ca715cc61046458896112418b82ed04a3003c18641b5836a09443298644992b009407e8c938026022a648c6ab191f1b342be4c8d8026021a645c58516c93226061851d06b9321e1d186ae990b001412b46578b0a1552320c5850aa5015612b86570c8100de1cd8af4800f015401b800699070f641ae444388860952640c00f010d31fe0068013010931f616b8b17099931ee25a86a298f30f641834c7780e60fdc5854c758d6a188c6324c738a460dba638c0bf01c531be2c084a48c9715dc29e44b7896e192c5b94c6d88922d9a319c633024d31ae35c853c98d315e44084c6788a61542632c05100dd318e21b834c98c3130403381fe98bf002416e4305896e0c1262ec1dd1691316e00682de8ca3113c18643a3884202540c042d988d20b62170c46907460b82232c02d08c9177632885dc98b30cfc05b4c57805e315623682de98a7038c314853c98a313ec2664c4f80a201ca626c4630aa9312e02e81f6970f0ec45c34c49876211fc1774c47819603ea622c5170a79310e23581a885870b0c2c986aa86d311441768369077531063078bd8987f1824251850a8a5314b429445bb8b2616ea61ec437068930ee3068341087913be2a2854d09dd30e62f085ed0a152c0e0c780cf160530de04b8099002930d62b8827498670ae41684c318ac604341344c2f85163092616c23b09d6178c5734c2b856207a45f64c29820e18d2613c3fd02bd0eb6084855d0759290652082f51471309630582d290b70fcc42d46a5886a308c32fc65f0d492cf60ca813907ea2cf45de4c2384f6041c2af82689843047c1dd40d38aba15ea067c0d3019e063a60fc35f07a93076194834298370024007808a8cdb0a043364c1982820a9a56ec3c705bd12be2ef850e84d72b7413544ad895a112425740e981d203c400a4c15982a051412e41b7806606da607c4f1181d30565978c1504bd305e25f81fc982b14b41f446858d0a1a7a5a8c3f903322d42609c0c904b92d465de8b510b71304632f85dc96fb17ec5be41c3847606ec0e18290981f029c11d462f802203d20acc62f02b12f8e5f18682981b184421e41b985020b4c2f085e3037118e631c815e95eb04bc07c41b9837208ec0c4827283df0acc0f744d78c3e188c35386b509ae2bd423986aa9787029c5e14c0b8c4a19da604c0eb07a1301e5a88bbc980b061405b4c0388d60692600c44b03f507be0f782d097ff1a6421a4beb826e2faa5fec081165904f609e813f00292fae1578bea84d709ac1304bfb827a03ac0ba4bf980e62fde2688bf58c4a1ada5f9cbef06992fc623381df174114a629485f297df183c16846dd805606aa14bc19308660abc14b443387fa17ec21941ef83de177c2f182a7030a1b725f6c13717d7164c14c4be981da039c00a4be783d20a625f2c6ad17c71a441d74be18c222f62014c02905b513ae11a823b09d607f25efc0b317bb06240984bdb812a0c525ecc28905a52f5e03f807900291b661f683eb06be105a2b0c21d017113761718563021a0eba14bc593026e0b0c1fe85fb032a106c34c869b0cc62cec3638299052e05740af85bb0b721b6402884b50a2e02f426686b115f6195435381eb04aa158426e86aa97ab00341304bd3804a02125e8c099016d1b760f782388c7318e436e4bcf813a02da5e6c1fb05512df65be8432978f050c1f546c189160bba35dcbc70a0505f62c986c109b607a435d864d0cc605f41144bcb813608e259ecb3d02bd2ece04d8bb29793118c255462f967618ba5e3cbc5086905f60be8298978b1a843614bc389e208e25e0c47f09552efe10e8b6896fb16ec5a8c6c70d352d2e33a863e8c97192c3204b318056)) (q (ReplayFast.packedGroup 6 0xd664548bab11e9042e4818b6111f6000c029845906ee0f6428a886f08320e4c1ad835d02160d6463c867d0c321ae431f853908e211cc23a85ad0b5e2f921c9c68b0cf60c1c1acc4b312010d5e213842911722eac4874355884e109465e4353825e0f521a8c0ab09ea0d22181c00315f20b9617f88fc824717942f78ba301210396213842908ee11d44598bab121100c600180e507260ea423483e511fa0084001845b196a247c0298427084a10a40918845108e20f416b835706b20c0c33786130d4e00c417286288247048c010800308b632d448f80530be21794211842712520d4c1ed835106aa214c216850b10a910b625988710846106421484f509f2180427d891b085a0d2434c869f01561afc26b8ca086a712cc22d8427084a2144183835315fa186435884910c7d0f9623482ff196a01a42f58423030e109447d83d907ca215c1fc83fb10ba1dbc0bb82bf198d140e5e2850288d332d4488891311ee0dd42f585e508461094091884710921f041f983f5109e330c3b5439398f60242072c3a11136225c44f805306e6000c213842508ae12cc23488990726148c449837100420b5c006866f0cee19c457e86250d660c1c0728201128d11a62598373000631e457e866f0d622ddc44984690c7a08043e7463d8966115c31dcc51111d18a62378b4d12111856292851b8192098a091c201198d03960298c76800f313c6058b6e8007001c07283a1113a000c211842702460f542c2812511d10f3e2128429167d011628a86291625001e00388ff008a12c449380e507162484208891d084a10a459f891507b20f3a258c39719b910462f885e5084610a42858342879f1094214883f08460cb442b4045800e23fc022891501260e5c4938885030e0e7c44e817302aa109c21487690eda3334171890a808b221400c800711fe104449780030246014c1e7892701220e2c1cf8921113a14541ec80bf06ba01143468614879f001c47f80030246108c2138397079d10461b980e58006048c048c423084e0f3a003c92f000e0dcc5fc4007803a24bc23082d70ce61ae400385150a7a000c4978007012203641a782d5024615dc5c680e507550f765ce857c81cb108c28a846105ae19cc35c86770c561094589853f029e3362048c92f000e145423082d70ce61ae40018123113a03942bb853f012219e449340e5925e001c28a846105ae19cc35c8539012222742d58927084610941cd840c812316c44964007812224bc23082d70ce61ae433786550cee000c4398427083210944908b4711be001c5b0889c800f145c315846101ca02f429f853d032204e428d825704aa0fdc1ee82af020e1a4c34a865b0cd218f4611800717d90246497846105ae19cc35c86770c5619bc32a800310e6109c21284b112422d1c46f85170822249c5b0889d01ca02f429e819102a2095404883fd0a7d0246211842708321094214886b10ce04341d680910d2218ea208c92f0ce61ae433b862b08c221a42d58389084e10945a388df084632e4208889d029e0392434c92f084e10945a388df0a2e14fa33cc39b171912c6497846105ae145433986b90006048c211842715ed000e2588915125a12cc43488ff11e2249c664892107b20dd466b8ae3125e14541ae800500060c1c33c8b6e95c7332449088f1124e12c448a83d910d223fc1ba892d19ae322446f8cc5113a32a45714cd789661a2c346867b0ce60c1c0008b6e9953331444e8bbb10d223fc39e818b084e17bc2148ca917560bd44854cc590d223fc4788927199224841ba892d004602fc6624cc991e2249c496886911fe109c2128b4711be2d8444e8023070602f4662c6a316dd316e10e8cd296c30e3c65c48f198b619dc315886911fe331444e802311e20dcc5b04cc5873623c262dc8f106e624b443488ff16de008c1cd889c97f30e1c1bd8cd7113923c6496886911fe33142f585e508461094206840f029e23c4442816b02de22742e58023199232d45b78847124219dc1ac862b01c123c62128423081e1034496886911fe117c25889150966014c0108bf9042a0af447848698bd61794211842519b6316c434840d081e0af42e54cdd8bd617942118425081a103c0b785ca974704bc2c58ba290d3316c5c5892119b624bc49684b1122a17ac2f28425124e17241bb83d90b6221a262dcb8b1242336c49784b1122a24b42f585e5084a0e5c49385c907b216c442e4b8b87161094213836d1716113462d4cdb8e7a0e741d48c7b971e16145d146178c2e19ca638c80d0eb60fd44054c21817a038a5b0c38918e224821cac39519711f3e01781aa896312c43e789209187083463d47cf884e1094214830b0612004c22983708d47308433b44b1884a10a42588b3f110912c626088c30e7a061c0348b61113a24b410684b1124e336c3518cdd02ee0ae4663892f0b620ddc3e74cdd8e7a13045b0889d125a12c449386a300561794212842901fa004c188844b17b206a2351c8c306e6083425a85e519ba24bc35186b50cea2ddc47f8bd916d933762f28bd91775336e39e8b61113a12c42f585e50b9e172466382bf07420a3e0c684c10be208e45dd846b0056062c2f78425085203f4009801101920c4422784530dae155414781e489632d8444e8423084a336c0b68cdd081e16ac1b983a5096223fa66ec423084a104a66dc92d0982) (ReplayFast.packedGroup 6 0xf9417d83e2881f0f941f183e506022a521f1c3e315410f9617e82ff05ea2ac21f1c30105f22a621edc18707b314a413143cf885202740c743a987ea2ef21d3c2bb16a50e7e274845480cb01941f1830e872b01740fe43938bc617a42e443918c1632b21aecbdf06b701f403b835995d604c21abc19502b9034e2ff80d286ab145c12a435187e61d22188c5250aa10c1e23581dd03510c0e00581aa85ef0f646538c7882af055c1ae82f7115d0afe22681a8851f11ac32b4157891e00c41ac846d02ae049415f83a906a1055e1ad835907160c0c1cb828f06ae0d541b9848f0062006c06c85e50bde2db40ab81dd057e2e3c2c585790e85055e017846d060e22ac4598157199a189c456868919050a3e1ac839d06b5055e18380e102ae05540d58311043a0a3a1adcc5706b30bfc213842906b10c1e05f80bd06b60c0c29783068623109c214831086bb123c208435b884e109405d80bf06e20c0a1aac427084a145428b8303168e0c1e2138429060d0d4645581dd16d90c464768bab114d0c1e46e8bab11450c0e213842911622eac48342e588da2bc215fc4270852239c5d588a4851f109c21488808317080c110869680db01740fd4031806201b423585e502172dc4168406d81ca000c1c98031096201b2072c06d006205ac2118425081e0e6c036403180da00c443a839b01ca2c6c085816d15e9042e2f585e5084610942e5840c81cb1794216406d8bd61794072806d1996173a036c0e5006201b458d810b197617c42f5818d0bca061c10e816916e22efc582823b0582112c2268bd90502218c2ac80131799042e00185f1031a179421184251106221c2d885b7111221f42358cc7042e317411c88790a1621ec43b822109f61f841f987e481270984154406d81ca00c400185f10bca142c03680930316042c091888283171794212886d09f6221c091c21d05a1042e0498201084e109408584fb110e0f6c10e8219079e23cc462891702462d1c1ca835511c22404289829508b612da085c423084a2162049c201084a10a443d88d711a2087410c8457119222ec0498b3f1199024e25a8b0b00ae1ac457d8afd16e60c1c14a83d9118e333c467406d8be21794285800316362c1436e844b089a11b41aa82e5031a17c411d8423084a10a4184806d0216024c091c91707b2248a085c7d110da09043f1406d884a233403688ce81cb00c400185eb0bca109c212842910ea0d7444f889b08ae039445085c90b622cfc44b84b310ba0f6444c8b471122145c35486b30215039644d889f006221d400185f10bd61794211842519a608742e7888f0a16024e27d885880db0f6442e40318062130400183a708ae01b41ae888d096a0394049837307120e641cb8899114211a444940e580060e9c036803109822234072809385fe024c44940e5913612d4106835d08ae0dcc07288a1073a224c5bb86710d6618ea072c4b5041a0afc2d888930716106444c406d80060e9c018839f01ca130403682ff072217ac0c388fb0a2a147448188db07ca0a9c30a406d8722115c2608423084a10a417f88bd06b623ec028820d096a0e6c1818c990c3e1ac447c840d081e16ac0a7801909960d4403640e5873e130407288bd0982000c1798ccd117d0396106839f0006115c2608b61087e062c07288fb06061ac409188ca81cb000c1cf8b61087e062c25a820d08ae008407284710a260a3c49283750a3a191c47182930a350a3e23583a1051e155a0c5c4c1000617c40c6818b0bde1094214846f08ee11d41ab846b07420a3c2ab84530a4a0c440078b4d115608e436b4471804212d410686a90d4e2c8c310866f189e0ffc5bb40e58056000c212842901ca24ac23583a1051e155c28984530d520c443108013189e053c07e443f896a115c21f82bf01ca247c1bd84698a2a2d2c5bb443f896a083422b88fb06b623f42d884198a2a2c8a15fc38111862c5c5bb428f998e17ac2f285cf057e0a3c07c43a780060e9c018439f873e024a0dac22103690f6e213842908ee11d420c43a7999a0bec48643a58cee18946324303896a2bec3538b810a3a145414988db0c2a240a091c901117a12d46284053819203d2018c01900620f6c02985330736048a029c05307b600c4001893100560e9c62a82ff1201014e1ed803100060c0c0298373074a0e9c48c88d9120613ec1098cae80a710fc2f28053085a2362029c4b300a6115c21184250426314435a862308e110fe2f28919085b0f9416843038be21794285800308ae00c41ed8391085a11a423989110606233428a802b09f6315447b837b0f9a0b5c33786710d4e1acc25a843f118216cc10b88ee88e7000c22b8423084a12cc23986250d6e13445a78c510b5632c4464447380a6108c212847180e6053c2074469885a0f6c0188423084a084c10a88c902da103a216c03107360f6a20cc90d175622da1f2c16d084610941d38cd487230e4465c43db86a60b7c44943a9884e10a462f82ea8217132427d888e8063000c018889b112e042c1c9c2ff11250d76213842908ee11d44458bab1129042e213842508522e2c44c83d90216225442882e3107d042e2138429197d00c6018810b073e048a181c427085211dc23a88ad17562412085c0310606042c1a9c2ff0005042e0018423084e23dc481810b0aee15e41a988e486b7109c214847708ea))) (q (q (ReplayFast.packedGroup 6 0x23c3c6841b033210bc34c8793020e186c3c281370e990d5e44587b503322254217817b020e1a6c1ab875291471a0418a83d7185e21ee3dc823d0f2119ee2f182d30bda0adc148811f053a19ec1dd435796760d5a18ac1a10f5a228c43d823d062a12843954563812a0436086856290f7228c43d81a0914706843d684e7062a1284451823d0f0d228e026877c862b225c0d0831511430d04286487b89ce1cda18ac31510f61a022ddcc070b7521ee3d6823d034222843c346818342139c3ea43158e7a20340d084e7065621ec61785e305a60a0413b87d5033217ec21a86990d021a7436881a109ca135440887e9100a01c404a82fb062921ee45181a10f5a139c395823d0e6d158e171856310f50d7e1ea835f07ad228e0268786853b17c42f6863f05da09d4008803b05392286250850c893f127c286489f80da07ec03080b28ef3163c2ebc1b300a9132e397804d0ef10d7e1af8652855b066426585370bae0ab244bc8970e1d18ce319857a913b157c161489b89ca0d1244bc897047e068427380490e6d22662ff8434912f012439740a9802600440544895976e10ba448c11f04e91bb61f68389082d09263768249047a1c1a376c701047e1df235fc6bf04960934376488f866a1402446c76501ba208a445c75101ba1ec2444c241049a1c1a443c2850b15221611e87da853b0a740c74501892a1402441c2c50ac63044618487b97c60c52084c10910f52206083826690fb094c13346a58bfe1a9243dc2e30aba0eba352c1990d4921e6300843482b306440ac8126888f111c29f417f82fe0c5243bc703031d15f62af827b0af921d660f83d690e7047c139487196aa154a437c39b02d921b655682f5156d16de2db8a0a8a231444618486b8c6a0faa41fc83f0fc905760bd815c90d31f9441f87e50496093c38247e58fca1e3a41fc7b704921c623f2c779049a1c023f0cbab168a08d23e9c2ed014608d23a4c7d1049a1d223e8c8110de209ec38541a183421e062f182d28e9320443fa827b0e811c865728a7109f629ba384c1d903a2274237fca7505fe29a234fc39705b51a2e02d87488cf71b6c13a44eb89d60934120824b0dfd195e0a582a88c7f01040e44629813e1a7a191c5e90bc619ea0d0c6570a721eb4225844903420c8c345883f0c5213cc0138bbf0162077431f823486470c8c3e983468e07061439082348c6b052c0a182c089d713ac381823d0e1113ae11f82490f010c8e233846d089218d419181dd09d51ade01f83b705dd0c8e233846d089a11242f885ed0346002400683e305da0bbc1db832309e2063c0e4829d078a09d4148429d853a098a31ac28b0786068c00482ef07c5068632b853908ce11ac23687ad089a112c2f485f10bc61f440ee81a10fc21f945ec8281051618a405886b710ce01b4394818f055220c408082ab0bd2178c42982c10b920fbc4088765100617fc31a485380ee210608d83d48fcb14e43d6846d08ce195c3e881dd0d161f86275834b0fa713c43a1c719047e1f6a275c4490e3208fc3ed83e309d61d0a3e8c46708da11240d18b69001218a43e98703047a1f4438447d3847e09243c087d189e20d2c17683e28e8713c42f882f1168a003c3a147cd8fc21f4232bc5390f5a1f340d081dd04ee112c22485e30fca2f6414088530c521f4c41f86568fa71a2c195824110d220443e9873710821f62434c68b10cf13c41a14853849a1c3a275c4f10be20edc216800f014613aa428c70b0de21c5c40888418abe0664300849507b920fe19e868a8fcb1eb414587cc8fc726741f289b88fc313fc27e89b68fa326a427d89a68f9f0d0c05b47cd8496090412681a300122da4233846d089218a437f84f105da0d1c1f1476d8abe041c4a147698bfe066421a474982ce020a3a1c03f09d713ac58e82348e53016c0b3808a8d17112c224868a8e430a7c03184ea8e3b0a7c0fe46ef8bfe0f7235fc6ef049e1ca235bc5f104c2097c14e80cd031d195e32b84f282db05b407c46a9832a0f7234fc05d04691a5e5db84348d2b0adc1314693960e03d2314c6290d1b0624059468b811a02dc04e84f28cfb0bec17f8a9a8cf710242e446798b322c42334c7a7048e1c1232bc6150c7f0e5402e82b5011518f60b780888c77033c1b843dd87ba10d2314c44b089216b405983cf013613ca03ac39907ad01c62af857c800301d400080708c4307444f145018bfa140230cc55f192114062af85010afa1b4435e4615813608d22f7c589095916de17f8a028b5f017404345ad830a02ca2bfc319167114e62f182d08a5f145c294c0bd04ad13e617f895c89d30bfc53f44d78056068a1aac0bd06a901161bf8044895f17a425741c38146070a265c5f7195509ae01e826a8993065461342ad8bf62d420bec2ad02f90f6e06883da875306541d443a3858e0e8a218c41b086113062ff857e83d708340f544b18c1e0b4a170c2e1096112de1c78b868867065421940e581b203920abc157116912462368b7083d7014425a81ea81fb2c1c07e447588f611f42f942678abe099a239c46703c911c602e8059047111be0a183e888d317b42f48531173d10fe01f82ea86d3004408c8368885b120c17644198076063a198c4190e420cc44204419866e0cb438e441188220cdc19a872288231c8419c885e881f02640c743e587020e1c4d943e3881e) (ReplayFast.packedGroup 6 0x1eb443e868f034220c45a982b70bc60b4c13b8b550b5608f416385e909aa17b420d81990bfe1d943c7880302b613b40f4813710461fd42af810701b6206c1cf854502661bcc4164133883619e41d440db8abe0b1c04a83a30c9e1b54357822d00e215ec2ca85970366116422340d38a8a1e4a060c0d310fa03045f782ab0bc60b4c13b84e5058e1eb40d085e909aa036c0998ae7103220cc40087f3084217dc5cf81e90b26157c36f86ad0cca1b4414c868102762084203882a82670b044198293055609dc27284d50bee1d8c40c87f30322108404a8b9f0abe041c28981330c6615ec36a86cd0d9e0e8c09a86c702a2131c2de41338a0220845cf851309ca206404a84210bee13542998535026a1b34038830105f604345ed88290d060d8432d886908d1036e2f187ad047a13b43c640d381821a3c41840c181a617fc0cc887d0d1e178c26a880f09ca0b4c5f782770556030416080db02661fdc40e82498abe0cb41ee843505f61a12099c4e309ca13840cc82c7034217a426a82ad026617fc20d8455080e05745de869904921ffc44e87f0849317fc20d85910d56157c3f4415d87e6202a099c5ff08361fb43fe88150abe0cb41618bfe81b721f43d6823d0bc60c8a060c68f101e138427284e317de0aac2f182d304ee1eb411e81a10bd2135457380db0ece0a4c2ff819908360b1c156875f0eba1d6404a855f020e11542898133177a1a7434c865b0da21aac30d8c23110201c42bd858f018206cc22c805482670fbc1f9876102960d941f440db8bc62b9c276874c81a7053c2ff87ad10fa08f4163868f02b206842f485e304920b4c16882770582056c06d84e109ca034c5cf8133104a20743fb8095020e0574417814b06ca0fb4181830c82bb0fd409c86d2826717fc0a782c1055606641fe8bbd0d3a1a6c32d8b3b02ba04cc26480690b5905762f4889f0552094c44087e881a7138c13b85ff033217a42f682810f221e241fe8b9f177a096c34e87850d221b443c580d3069e0eb206dc14f0bc60b44160829305560b4c13b85ff0332106c16384d5106a1e3c1fe84ed177a05743fa869d0d32036c2af81070cb61b44355857b1846099c2c6858f0a6a175a124c7ad047e1a3c0ac87430e221f4444782488e2313942ff819908361eb411f81a109aa1c6c124871107fa2e7c04a8bbd0a261a7434c86d10cc630ac447870b0abe1de4038488f8bc613b243ec1590fa9219e5dc827490a30b0c34c415b8bfe056a41fc20712811a3e0ac87ad09df09043ea417b897607e20adc19907f613bc06e8b9b0d1e083c34d817b1676056a0acc73d10220564273880e8dd71fd43b28835104614062fb850082b305640d086ea8e9703743ad46a986d20d84354470d898a204a37bc32f10091afe3f581090fdd14060c880dd0a6e18ca191c4ed0f0d05663d6824d09e2178c26a815916aa0b4c13b8851037220fa0acc6bf0e961bdc5bf827716ae0aac3d6824d09e2135443382b70e161c4437d870d020e0cbc280813704260c8c0ac80dd0e25219e35f874b0dee2dfc13b87ad049a13c426a883f8e161c4438d832f098a14023a5c7ad09ce06e43f246f78f5a093438b46f3880a0d9460a85308d7f219c35f46eb96ce2cb235fc83f09ce1eb435f874b049a1bda35fc4e7107e1d042ff84f109ce10ac56c883f0f5a178c26a824d0d7e06e424a86f30abe0b4c13b888f07ba13140ca86ea8cf719ec1dd4869820e21f241fc83f10cf023421584e710cd134e01384d2907f139c41f80490e3121462738868907f13c4273842b15b21eb4126883f037210ac3e88850907f06840d246f993fa24f2277c68f02f61be2203c40709dd1be606e8ba48dd71be45aa86ea8fcb1f94125883e91471624286489b865a0b8c21a86858d0a2f6a44bc555112b114422984f28ef315ec22c81348cb317dc08441358abe041c16385f70322196430d86ab1846099c09a87788c67041c2af863290f7062405b4785823e0d8413a863f0ca50d3e1a787848f8f04541e647b58be202cc03e816700ee2c023cdc02501e918c625d806c82bb06445de869d0d3618c459d815d024d1cbe23d84a489db0a04169439f89da0e7a340c5f70a6e15ea277c36508dd0c8e277832282131a0408447058e0a1cba3c9c3650a611e1629985308ea72d9c05c470580921c12354c25d0a611a3e0cc80dd176e2e6a340c55d0d1e323a33dc36107ad152e445872e89bb148c2aa449f828605ca14ec89b0a19068614e81a109ce1eb41df823d0fa90efe620878686af17fc354429d853a1cf218ac06103f50a7644b81a1053a0d0424f81a1112e0a741a08c3b17de1394273844d08920c54204850d07a612845dc867a862b068444b83150d020a741a0850d094221ea14ec1a1053a127c14e81a1112e2fbc27284e7089a11243a9850d09422ee433d83d4853b1a042f182d303420c54272832b06ae0a7461782850a960efc26e87c7047a1e7a26ec1990bd2178c43d85c907de10bc34e86910f5a08f43cb879309ba1e6a14ec80d0342139c272889717de0d5c3a98b55056e17a42f1854d0b920fbc224844d0bc60b4c155829d10221fe43ad87e90bfe30a214ec3d507120a0408f829d0ca51d4e18a881286af225c0d0832b0d020b1c2f182d304ee2fbc15585e911462d5415b83d7185e0a142a385c907de0d5c11e8b690166)) (q (ReplayFast.packedGroup 6 0x2d5c5bf84e70d22085c23381ca8d232dfc342c1e301fd072e11b8239007207842408685050a072a347c5891781147e290851f0be51a160f08ba08d071684154468181d603cc0f845678c1a0d0459545658ace159422a467b85d2042433cc4870be519ae3088c3286730ce40be466585ea28f232dc12f16fd13c6360823b09e204222eec37507022b2a282c0ed01ce07c40c7813f17d108ae21082c709be1774115415b89b217f424a85050d7a1b0c348815a8c9f044c098415b8cd6056a324c2f908fe1292281c503155d18fe228817e8b7b16f451b8a5d070e261a319c383146918b651b8a5306fa261a016c02d05b5186e2f485df0a150ebe2fe8335075d166e24e84a10b35180623f84a88bff326c0b8841684d70334135417d848205f2204c6050811175e13d888086d315b41b445d58ae621ca2e7c48b0c7d15fe25c857e885b0c74216432d8b9e2b6c19688428b9f2b6c42f450395960df44dc43a38a060e8c5ca45bd8b7a26341c089808b7b0e141c18a3c8b77141c05c45978d1a09ca242c485038d0d9e30083668b2b327c05c458d944207544e044f389060c74279457b85fe25522b0ca2105fe2872182c2ff05ea2ae202bc057060906ce0d986488aab263c4c9837b132114d629a838706fa29ca29aca6b06fe299a281cb9506fe0e1c51a4501801a324a17cc50105f228ca280c44705f30be417e8a2e89ff194c1ea43018602131e52684c185fe28ca180c30105fa28e224bc87b180a02dc1e7817e88eb290417d82ff145d10f61eb83cd022a0eea204c409087911a624c849710c101be25a820d00a22fdc037444785ea28fa21aca3b05ea290a217c9e7041a28b2104c20915a227ca203c7c70261101606e819104f618ca1fbc5f107bb033c1b643af90f2125466043ad935a0dec4cd43a987760f521d1c6e513090e7e17a896a872f180435d43678a0610ba1b2c3d706c60f521b0c4330dc22faa086c14502190c661cb8c56861312e418c830881a7178c5ec80d2869f10142e440d381a61cf219bc3b30241034e02480d2864717dc37342ad855a203a181c403178d034e069870e85e71f64123883085cf31fc3cd419b833617fc19b83dc80870b9c02142ad848e1f52129c4ff098106ce311806e82670ff42dd4123813a0cf405a411980ea173a086c3ed07d60d9c20b410b8026098a084c48305d1034e03885e301a6158416840d3821601c40cf82f3021601c40cf819d05ba0424091833d055a0cac09984d50bda02cc0478189013230dc06a80cb01a609dc0ee8275023220440d9873d0bfa125435f8809021a201208cc437077a204419e88950aaa0e4c05981890bda09d42d681730bd2025c13383eb013210b4156873d0dd6094c1a7880a81a717b406986d703c90426181813300e217b408483d30776062408c811d17ae02ca084c10b00e206740cf82dd0606048c19e82ad112a10dc09985e90bc613541de8323043a16b461982d309da0e9c1f4827710220cac0d9873d0bfa094c24a8109069f1d6c1fb8812864717a42f885e30b9e2dac1d58323010202c434943238bd216b4059821f15be025c25d8cb705c50c0e091810b067a120c0bf84f30166112c179cb7116ad042e03882f30bc6067c08542f38172327c091c07105e6178c09142f380e202e41a0813301660f5427184e50bda06240bf867b033e2e7a171c21f054a07fa0d9c1b30fb50ab62f485f10bc611d4397844b09e50a661fb8856826b17a42f885e30269099e25c830c84b72aac56682f31569094e24a8ab305ea2aa2124c52516d508fe02d8059031d08f62f88231046621da116cb55011105ee2f8817b062a2c720bfc03b05d9056e2ae82e302fe0eba0acc4bb03f501c60d0807103490546031818e826b2e240e641338bc62f62069c47b090a0792038c5e317b201c2060c161011501c639e81510f5a21f411e868f0f1e04cc060807102a221f434780d30bc6102421e833d077a0cac2f184d509da06ca060c0c10267054409a88108183056403885e301a606840a885e90ea60cf421b88970b9101c60a887ad10fa08f4347878f00e204cc06080d30342102c0d58b6702b504ce09980c181822042099c5e300e2034c16881a10ea6034c0d083d3086e04cc0d5815b8dba16b4576413381621ed2038c8110bc6034c16882c105a609dc27681a102a205642f4807102b604cc22984bb045904ce2f184ed05a206842f485f102660cf42798451045a07ec14f800f002601840c783bd024108b60d58b67001a16b404941b3908621542b1883682b7054434786ea82a305444084109902e0424413415181a601c41a0813383421d4a06dc00f05d9034e0ac87ad0e1e08fc3ea40718f5a178c26a887d058e08f406085ab16aa04d427282d316a609dc15582b700e21d8c40c878d10020644210809509da07a409b87f3020e0e8c30d86670c5a0a6409385d501ba036a038c0c116a60adc2f182d304ee04d42728b550f5a21f411e81a109aa06642ff878709da01c43ac82490eb901c626a84e5036607a42ff8199083616ac16385e90bda056c09b8151045a157c0998071102e2e7c2028c1501a501c608385ff0332106c16380950746186c36a869900e20c0444c422d89ca17a426a85ed0fd6226c5cf87ef0a8a1aa20a8c7ed02a220520d9c5ff03321fec12487e682a3041c06d41358182) (ReplayFast.packedGroup 6 0x9e4288459789da0a0416584730bc22dc42cb44cf88fe1ada08ac115099e04c2216c09b02ad00f60c68003085900e601e803902ad172e00980fa8b3b03f40b08156875b0eb42ce89b1070226622cec37506ee267a1d6c3ad136915ae0318156861b15ac443430b861a0c2c25e83e88a4f0bfc51d403f929e0bfc4a44003800600fa241c0030905147e00186928a3b000c3f74505800632720a8c00302a10f7600183dc87b3000c1ec44cf8006141211fc003047d10a60018526884b000c28f4423800619ea207c0030d8503f600180fc87e7000c20743ef80062c0a067c003019d0d4e001859c8633000c5c442e18006174a12bc003099d04a60018128831f000c583418d800617ca0abc003031d039600185270c75024600181610d250116001803f05d900c628e825680072c6c01881e306a60c6401888cb031a17c40ee823b03c6055c00185e5008a142c1f787db044222f410c806d08962d9a022c03103c60112018c429006218bc5b6804590fe000c2f8818d0bca02cc465850b07de02b438c40318c5e10a4018800301ca024438885eb0bca009c1708bbf18860fcc48088eb0b96240c22b85b301221c442118425082610340a78389008a23ea351c21916d118be1a9842988ce06a40138589031a02cc04887110be2179421484ad187a143a18cc09106321c422e6c0090c5d136600481c8800f0834003448195fa1a2417b429985320ff43b7442788ce077c5a44001808e00021aacb150cde195405e851706aa118458a81870ce609ec63543f3803a006c449425584ca09521f8c4810951039632780e487df240427d88ca86a314fc2228b4e830f2c5401186a28123108c4068879084e0fc4212809106a21e74617804d07e502461f883ef0bd617940c382bd0b9a05d41d08090884f33441f8c4250e8e21e41f884d90846109c1e687478e8e21e23cec85b10c91d1e1f7818701de05d415e887c87e71e941f9879c87e31d1c1fc83f110b91d1e42783f3108d0d461a8874687eb0fd43bb876f87e61dba1fac3f507fa217243ec423084a05760ae881290f3108c2128c708fcb0a6441946c580123202327c4670c9d07b628b845d0b6612d429f86c515f619540f647e188da1b723dac1250f69185e23083810b62185c5b7415d82ba203214cc2990ec508a611485d917cd10663078b0c807f00fc20c476d827a05ca33cc0a50029197603b807d15d5193e0f18b48818317942f1818f15ae044c57584710399016e02d80c08a5717b42f1858a8907120c33c434f81fe142a02ac0bd0a2e0152099c1950265066e2af819a847b167c1a7417b847a05ea1efc52b07bd17ee141864e85b30e7416c41338bf604ca0bdc4bb02f5107e10087e484d3107c441422597861f820c0cc11184504ee2af8107058e107409d81810eda1974112826890430a2c4104877851a154a205c40b02e521ce1d886c088f3027462c41b582d6017c5e94035806a11e40e881b490d30bd417d8a7c89b30a3426c485f85fe281242bc56b04e50b3e15a82ce906310844184499877215d20cdc49904f2066a34bc1990d2d21561a683e288632ed421848498c0e0b4a421c60d0682143a41bc2af175120c626f8c868127024c160482f86860d34194c09d065120a60c385f2904f182c16848218c160b3205ac2af0169207610d8b2c90370a0c08987f504e1206615d8b5689b30af45c2439789b20e5a32fc2fb152d175e0538ad289371124228849b0ecd0c8e0cc83230cbe175a40bc60f05060b4a401c7a90ef609143e4480187fa06545be47ff897e0a840ff47fb8f12093c38947f58bc20b4a3f9c88d0e8114c62ef85308a8f303c13385468fe3112c63347ef8d7a0b242f94547961208da2a1c5430a8e11523f5c2b90595043608684128fcf027404b830c8fb311c404547d189ce034a14ac21900d907b614a8c8503d91b2e04d823a84130aac49e86cb041115ce2b988908ca3298c4a9820d13e9155653b855512b51916228844d09490b76322831705ba0024005865105d91f1e14482ca82bf04dc157815e8ccf08840f5463788a2113425544c985762fba05acbeb026e0d84333832b0c6e02d403484c88f6b145405f8c528f270acc5ab478d8c1e0b323c5c5a116b1155e22484510aad155610689f6850b182c142415183ee01840a843df87be0daa29ac5350aa91b96372880684ab030c12a47859816000222dc45f08b611845674779889e112c2524767973e142a039c01f02a601ca07ac013001603d23b0c5811791158e26f85628ebb12d426847538ed6213c1fe88488e230b7c388461380a2184a388c8fd084e10a417f82f5000605244844701868a072c1a346f38c1e142a375c143080605d20a4c47f05d105160a481448c730ae45f745b98c7216e2142c285059d11be290852308dd052e0a585a7054905160a280148dcb1b9435d88648dcf16941f646e58a6e204a2d2c5a30b4a1152370c4e5064915b621e847d0ada1152041c027010503de00880f68dbf032407d42558a3a095236ac02f08da06aa367c0671949122e020848a8d9b15a42c546c7801a3232361cad503991afe4ff82fb1401122e24582ec86c70d8c0f846bd8542305a35dc53710211ab63568701009a1bc2356c04900961caa355c73d00921c3a293c52b0a4e17ca354c60f175d072e30781cb175d1a4610b86848397)))) (q (q (q (ReplayFast.packedGroup 6 0xa620e0c1f703f2002c22581aa8253021c0418203040204a4169860705820704102c395049622120e0c2d30bbe02cc2d6820103ca08142074129810e16b434683cf040e020c6178241010e020c3468201040604a415b8151038212544074129810e16b434683cf040e020c6178241010e02e42d6868d079e0d0c10082030592020c36a8289058202cc04c8129064a083c17581c106c612541de87f28253080404180870daa16b434683cf0dba04a4224804502710d765bf834284831f7c1208860849b1b740b1824c861b00344a3429991121d0a135c28b0b15083e1c582a10d49081e04382010daa0694224804506490816107844908a21e7415441c1838220fc4b641c1840a084c50540878106080c10083b7038213ac1408b7f004e316c345826b01121b1c31e808702d2017c2488b7105a608fc2fd844d0bbe047c1f5820684d7182c18641c1876e020c1018201004e316c2488b6916e21ca414084ed0b2e070422585e10bbe181c0df806d04d60ad403b816f02d20d7408b82250dae1b6c14c83ab0e8214d441142998106090414c873884d71ca404582c1047e09ac15443b7876e124410143b78402009c10183c30d1616bc043823f16e2112409c83b707a3000c17743c384060804013872916d2020c5b88449081e079414483c3044a112c03686b702710f0e5b8844d04022da461780270e5221ec05b823f186e022c15a816f02d2097c60684f8873f00e40e243958efa09043c7414d844a08fc0a6438b8012003c60081aa86c71be417f86fa864b19f410981c285331cd439042538716315a094c02b0dba112c18a8128844b02c40ab420f862a113c20740838402083c59b80710de608945968083083d083e1128083040608045af820f15d2303c38181a5049b1124022420f841e070e0e182ff073d08e61e1823180060baa112c20301062efa107c20104262d7c33e420786e20f420fac5010f35070e4b282fb12cd06f61c183ac83770eb41c38ac8822b0ff43ad409f88a607f2041c6a90406080408a80830daa070c0dc8713185e0ad45aa81e500e206f40dd823903ea027c5ee8722813f08040388239013e331c3408be904a61d242aa41f5840201c411c809f0312061436a8203004e316c5b8816903e211341ac825f0e92035c0fa825306c6089409c41f593ee081c53b41f3804e021a0e1c09b17961d1c05941398d7e081c33e4083822a08040dc871303ca06ec617813916fe080436a8bc3040601c411c8185013e0b4c04185e10bbe181c16082a9165e1c8c2458bdd01d210f209cc781179504561008139185e080c15a86d5072a254403881b9165a070c5bf81e5037608bc3918115064a1b0414c4139838607940e18b7f04021b540dc8203037a1c0426981f30a66331c23581ab00161af40fa8bd907222e4409884070bea181c5b286b716d62ccc33e821304060aac4088139049a1d9459e882c83eb08c41178b7f040608042bd87490c16063421285650ad22e4c0fa86c115a60b041a58549041e1bd437f41f3840206e40e1870109a606f45bf86d503e6147c09886b710a9147e5bf857b0e92182c36686c110a907ce100822f040600ac0f9851e8e471d242bd47018462080438041f397b207cc30382c08a3f00ac28f4701965a009c3ec41c384060804145807103ba08ec04f86bd0d960a240e18c0f05921b54352870107c51c6e22784e8849b0934262871a8deb1bd4126806b0ee51bd639187350de91bfe49b82ff126915ee2bd82130dfd1fbe01385ae8f9b0e341474395872a2dc229ac3ad024a14d23b1c0cf06dd1c4e0ee828b00e208da37dc979040a24da37cc935040a25da352c48305d915c62b8899d05ea26822b8c2ff05f6265a2b7c5710ade11520f9c1f3053e2bac0ab429995a60d2a0c9c5bf031904e63b188330e2e20ac0c985f7053204e22dbc4bd031913e61b280d689d3114c2ba439588960e521e8c3ab07a111c60098120859b033c1d5425384a61c4c126882284a71aec41a824d0e35084612986a4841f1bec12687f28407080410180ff041e08041018b5f16d213e2107c20104062d7c5b4820e840716dc0f1878d0402080c37c84e90b6e119c0d5800b03f6113c0f182cc841f0844107847089d3080c10086d509d21f342db846703be06ac607800916f60bd43f745b789d2080c10086d509f113a6165820f0422080c10086d503c611c64b482ff12d9080e1008b67089611c403684670daa13a410182110b6d11c61008b670342009c238808704022d9c0d086cb108f077416547ef9506084c4af47cd94fe084c4ae476f92aa0bd44ab44e98ede13a417f87cc8cfb19f443646bf8d7e0bd442f44f989d2084c27c896089d313a454943a986ca0ea22c5c5650b151f6e09581568e6321a43988a78864b0c9424583e28af715ec4ac47cd840e27ea3cecbd503551dbe4fc820714fd14ae2958c3e8e8f06845b34735824a1f32399c11702ad1cc617f8a808e5b0edc17542cd859a182c2524719847e021a2dcc0c9002904e609c85910b711bee38986f101ba1bea388c93f18c91b0e398872d0e66158c39a4693828a0fa233dc4b1095918ee2f085ed0a1d07fe22781fe8c5f215c139847d0949033606681568be73194309861e896712cc22e8515164a2c822f8c59f029917ae286867f0171179624b82f88ba70cfc5864511835e) (ReplayFast.packedGroup 6 0x42c0fe413b8b3204ea08fc2c71061035603887ac80db1494269403589420e9c08f83410a1a047c01a858916fd00d608f85670682210c23d85eb00da047c1a080d51086159c43d847b0c762ee413a803481ab047c1a088430bd611ec2b3806d023e30ec25088430b7602041a080b709c21f9c2578c0501322f5c06a83ed082a0f1c30685d30c7611ec2b38bb9006a21ec26c80d50776123c139827710221cf440988050cb2202201ac03516fd047e1b28267102e2fbc25083c304362ecc0408299067e099c15982cd023e1432166c4a10566099c1e1821b176601e403f808105320cfc08b83690892047c14c833f04ce18ec433411f87aa047c2b985cf059a0d7a1f5c11704e10d7e1af814c87871a342d683c30532099c61c861b04ea183c596831900721b5a1ecc01f0be50f0e133833f05321a342338369878612aa1b2cb3704cd0a661338b3704ce205c14c42bf857e146a0dec379037a2a9a14cc47906ca0cfc14c4365867e128430782d1056602e41b2850707b2003459343658942099c30782d105661b6c28584e30b5a011427f433f84ce0a0425842cd87aa0d943294267806a12c212dcca117ea2c820a2c7090b1900d625083a7006a0d040a285eb1142162424e849710861f4417c4145806a0d042b3850d091e162414883c510221e1c3ea87e91012204c2af85f70a21046612e836904bd00d601a880c8107166c08c403597de128410e803480db034c2f2403d828a005420982cc806b00d40f18035007a0a2401a842b07aa183c05c833f094202cc0ce819f186e0da43b3403d851600d625083a717de2efc2758479007a121431b848f085609dc250806d09ea02ac05c80b30b5a2cb41958099073e2dec3488b6b0c7200d41e088111012157404140358856105c12d86e514ba28244ef8035156900f614c82df094213ac2d680b3012e00f404c863908f20f041758b2d073e01b40558bef06e610ac27a82170c361bcc13383fb07d60fd42668c43002e11d40e1867d0d7e319430f862515f619dc3338b6f13ad00f616f8299007906ee56481bb15460eb212dc42b07f100f661c861b0a1a10ac24283cd08f202cc2d680970946105c2a9860f0de600f413386d907ea1b9412d44eb852212162c484a10c120b4425188a3085601b427a80ab0a16186c61c8baf09c2121414c82df042e16b4059803d0fce0fec1f583f50b0a13ac266c37308ea19f40e186bf04b612d422e84cd0d621ad457d86750cce2ddc4eb44eb95ea19f42b881c30d7e096c00f84b518ca188c22e86b509990fee376841287f31d4c1fc83fb0eed05e62ff8178894718e4250449b8b36063208cc60302310d4e25186031872126c29583530a8513665e88b7a823304645cb4133855e04ca269c52301ad12fe2738484839300e40e444a180da1eb224cc59f031911c663a8b1e87a315cc2e786528457120c1e84095812a08aa20fc4250a9d01b6036841e885f009407e436f834a068c22484d886af006c3da429f80061cb40ab41e183861afc106867c812704e42418093053e0112036c06d04022da40f04299977e2fba104ca2b05fe28920fcca2b03aa270a0f0c1e10c3630e4036820116be01c42d6860f053107de4a28a23042a286a06dc20900e210bc49e409383f207dc22780da80db2fbc6178c4108e21434100806d06de11c41a080270e5208941ab861b09622dc4226828110a6024a1abc36f004e0804238872918720b7c038860306ad11c61b78027040212840d5441f8c1e21ec60283f30bd612bc03885d30d4a0be2049c50101250ede4f48949041a28ea1b7c1e1187202e416f85ad00e2183c1abc6f30bd20a6601e8474842730dc05941e184020d3a0bdc0710ca1054603889e5144608344a2406d80da161c27384b103c21bca036c20109620a040a8863100da107c6258687089e114c14f84990449054610081510de61a340bd4151896209dc30782010272123c2dd80b90d1a210c0c6832b02a2156c15a808284070fd43f2408390221d6c1ab880c80c7018c38e4071840201c407f808280e330bc04181e3040201c41b783b70532020c101846703be1b7411d8c0f01462f740dc830d0daa1d245bd821286df0edc1b74187870e061a1dbc20101060d3e34284b085330a6404182010d0a309214cc083069e0a64256434f88e2182404183b70532080405c8507069d11c610080710532020c2388509069d11c610080710d0d0ede1008299076e020a20fc05d0c6214721e1cba118690ede2338b40872b08041ae429985320edc5bf4299872a0a642ca43b783c6020a1cac0830717078c258436f89de203a1b1c87b010d0d7623386dc864b04ac043430d88e62dc2150c22500b7009402d42998106080c2338b708497179c12542138ede084c53482f514d909361b28c36827312fc09c424b898615ba120c11b02ad083e2d386568343180c2854087847e022a041c0870106080410786090a160684120828b034909060d281ab03ca002459b8134841f021c10080710de5081e007847082730a840fc412988520dba043c0830532021c34685ad079e02e41ae8201040604a45aa808701060ad434681510daa16b41f983cf01720b2409c8343049a01143528173089e114420185a88253020c0948298840b0c3434a41298106081409480870b5a1a341e780b905020d72094c0830252)) (q (ReplayFast.packedGroup 6 0x30405c854d0246328c1e2812f18ae044c09680ef085a07341fc427d8376201a0adc9f114c2285c51c8a5f13120e1c0f640ef818203bc602833d04fa00d40e684ad025e06fc1d38c9b02b509f60c280c1005202ca077c185006a0734256812f018216b4014828701de023421b815b900e11a419f40ef806a07340c285ad050e0f140608029025e301421d843701de06ec40887891046207c40a827d02b503be0c280ee850f00d43e741cd985e0a1c04e809b0132025c0c481bf018200d4144813116fe0f34015819f0b722bbc58c81cd03ca2dec3bc856c839b07342458489087901be2b881c3003e01ba143c1bf016601fc03c828906b2030407e425992e227741be89d8837f0e4412c8b69037d09660df80c10512096405b8c9517b9096614481bf016203042178be1080d06fe0df83cb0a9906fe2a68b7f0a9a0f1405c8437037e04bc059809d0136030401a86d518060f0c08941bf97c21532089c5bd022504d635d87b881df033c0774113907a212c422815b1099044622d845708ba2aba077c763112a04a2074c49504b10306060855501022da4060855500fa03bc03b828906b103062aa80c101d20a0c5df82ca81d303040898555047e00d4143813101d206fc0f284730c5d030606082cb07920f042aa813500f201fc57582df006a0a24256811107920a2416f81350aaa030403f80b10432120c0d482d1074e11342ef80cd05460c62241c035095a08243988ae908d2120c4ea432585fe2622186c45d09a22c5c58a4135826a04bc06082ca826b0f1c0608555004e2da40d58467089211341868bdd02620d6460d86b7019a017c43d8035068613ac0f2848702690c362aa811585122da2088cc0509dd03062aa821d018103c640981151019030606080f1064a1552060c5650aaa04c4087811117ae15945c88bdd0aaa009c5df81ab061a2f6422480c08acf203c16687ad00e210d2277c4ef07c515961448bbf0aa915760ad88048ab716b427743fb838615c400f83fa80df19f4182845d00dd0fee0f086bf03860fec33e406f8cfa070c03786be8aab0f1c2a6454f8f5e1ecc3d585630f4d0e7e2d68b2d073d153601a859486ff1f0c3e587c902b61efa068c0cd062a034209fc13f15c21c6c1bf4549947a27a450681ed1475151e5148a5d14b628540f689ee8a8b05ac1734543804e06a22a0c1d514c114ee5438ac1157e29940f68a068a73009438c453586160f9a1bac38106ea2962296c1d5139114ae12187d4894f160c25343418bc20d0228fc5930b2220ea250c1d113a90b8607582e0893b294c1bd8a5c84b3128424e414784b2051a105c3f30d8907b610581ec89770ad44b14233897608ca09dc27b027505e6040817884d7182c1354261804a167200ac0f301d60052068c26101a2097a28ec0710cd21eda243c48702960da228dc06b0f5908ce11983148a2300ac07e450783aa25ba281ca510b6a292a0a3c147002913fe050832689e3199452244ef879e08c2246c04307a9091e3a086f1048e1cda053cbc30919028e27880a3014e0baa246c48d091611243e942378a7208da276c28d051212b2275c0b1183907c60f88234855b0ab438744d9886e06ea1bbca35147a0ddc51b448797861b3c2eb41718c5a0de431941658b5a121c0b840f78cbe2aa2063c16501ed00f601e8224818b1e6c17380c5018e0892269c173013a328a246cbc309162e0c31f8234890f03ac079821287bf136c35740a1814219e21a0c5e309190196032834084570f7c243822b07c20f720b2c16502ad133600585ca897b2a8455e837b158512e660985590a5a3062259c11704e912be1d8836a894729ec17f8a8c894317745528377155d12765668aa906f62b1a24ccabb15820dec54f40f7801203da18cc8130eb60abc3fc41c5897a2ce2007c1c7063216840e381c5073e0c6400780110be10a7601a829c891f140c5d389af06f62672182c305153a0bec55742cf859e09e2243c18504551166006826280c301842b5435f8af21164197425185d20bac227825086830c6c0ab411d86822cd2021c11d00850296038898b12ea0834499406780ce0d7a021c0a5008503fe0e780fe890707443c3444188ee12ca21fc4b518f910a60758161000600521d6c5450a9a11521b5c42906d509ce2458272819b033413041f780e207da1a2c035068909ce2ea82e9087e121c1394397831a120c2ba43858a82110429d40d181a20a9a177c0cd04c509e613c82ee86670ccc1cb427996ba120a0b3c16702ad092e2f6824a848b11245d841bd902209e4408878304f61caa0c7c757048a1dca07dc18f01f506ee0dd83ad070a06f213ec7d7048a208a13cc27d04f11216312867705ad11e64c083751309033606880cc88d311a43d084950f4510ae166878e86ff0d04187433f8fc60dfc19f44258c0e126220bc89508490d0625c85b680470d04011802112650fee25a871087f31e1c3ea8245101d0fd63fd882287cb1bdc40743c380e2200a1c1c60b186509e613c873a86ff1f8c1f2838315990d7e2a3835e86ab0e1c1aa4369978625442eb4365831a1b2c3ff435f8d9e052c6304357988a14f428a8a128683252400f8980867f2abc1c28aa8865f0dfc1ab42cd8e1a1eb215fc0710dc5056e197815a800f0084003429980560afa133c2190fdd086e0ca86e882170a6c22682170896) (ReplayFast.packedGroup 6 0x52418e8256822b078c593411188ce078c34740fd958613ec56240f583b21882079c593055e2002078c38b1661004600680110d8e1db2023c73f0e3e011c3cc40eb86ee0dd424e40e98b122e82072c3450685035e1458352812303a401580c105a2182c04880d7012e026404d8c370b72032c07240d7816601dc0b08240812303a4168860b005603ac61b80b70122035a075c0e905a2182c5ab80c1181103a615c84d681cb0f4414840d781820f4a067c1990862049a062c38f188d0246060802b012203ac1488c370c1602cc01b82d0813f30bc2a98014812303ac07980c1186e02cc04880770e65024e58783a110e1022e12e825f0026027a033c17d1049016e15582770f19014e21b8345194501160ec84a0807b28f417f8a60806f05a4062402d985e0052014c5e10a61005601e864f005202e4014854d005200f4060801501f22cb401b8035024600b401581ab188e02cc224844b02fe0c5402d816d03c2011200ac0290a9a2d5c014803d0b5a1a3400a8037007a00ac0d5844b0052030407a8053165a07ea029c0c1007a32dc2e68037005606ac22487e103ba00a434685ad05020b240ab83cf011e014c11e854d0b5a1a0c30a832b192e0ef40f080c1006a1f2c1bf86c30eaa1f243d487c50f76033c3de40538b5a030465b828103ba185416082a90bce153406088630196173401581ab08921a341958c970776034200ac3f3002a02ca01bc0290b5a00f4060803703ba087c015819f00a603e42668c470dbe05dc5fe806701fa016c1d3840c80b716b421b817680a703040b28863196e2d5c1d3821f019603040b280f515f2019c2d682d1165a177c07e82a5021a080c18c8093041100de01e80c1006e0ae407c4015812e005201bc037006a00a42ca4037805200f40ee819f018216b43468157012e026400a8863019632dc195886f042e025c59681230d1a16b418583bd006e0342022c7c10f9603a43e44037849609d2014c03d0c9e022c01e8037018207d403b805b004a21ec10583cf002a00a40d58449008a0f8a01bc03d0182020407c8373004a014c045887b180a035c01a821916ae2d4c1e7832d01e200dc29d408b81ae00f401280c101620314048815700ee046c5ab808a81af00f40608169043a07d201ec1e3007903463f488051012158c3ea40cf832217f409d40878bb61bba037c80d066a203a02cc4370b7900f602c806f004e0774043828105a2177c2f186cb007a1b540d5844b089a0a54068837301ae1eb403880ce81af0354104403d985e009c0cf8219007a301443d80b7079e30dc16885df180a0a9c43d8b57018213e408c83d4807b2d4c5ab803c819f152417f815a807b2bc405880790102030401a834307aa046c021803c819b030401a848d0685021e02c80c1185e01765ab83d680b301bc01380c10922016402e8087075630bc606824d016d021e02e8059018230bc60683d680bb01640378491043a009c0ee80c1065602c402e83ab019e30bc1408729010e089403b8c2d02360fbc045833d08ea01c42a7408b81820f52043cc1b066e021a02ec06f00b22dc42268449092208740138c2f0162030408a833d07a61ca411280450222046c0dd807701ad016602c806f16e2113410e802702de0b041408363018202c40668c1b0a02021c045812100ba083c20a83bd082501660378491043a009c02c8b990726052c1d5819d0162033c5aa82c9056e10940a683b301c9052e037821d004e052c0cec87b16aa021a0a5c06f016201645b8844d0922087401380c102960cf43948225053e04440dd8b5501af1cfc06b807108e9052e0608c2f07ad04461d9876280b301bc10e802702de17142e0808b00b202dc0378027043a022c0ee86290e522dc42258491018200d41128281040e0ee40c680d509e611d2049c071151a2a444e98a8f150a024c54540f7864a2602049c4fb088101be0378b570a9901be04985ad00de102c2a6406f85be1a3405982c9165a0a04617809303ba06740a5854d077a156c07b806f08e903de05582c1037e0a4c1fd406f80e20dcc055821700de19f4182857103861afc08885b1003e319424280f6829716b4346814a833b1a3459680ab0b560e9c15b81c10a9a0ef42ad806e82970f3c05c80351945045606083d6812730bc04940d7911615c2049c0c107ae2d5c05c8c5701820f4c1eb833d0166025c59684370876035c0a586e5022a0ec404981bb02f61f020a5c0ab0b5617241c987ff0b3e01bc257827c81af03041eb80b301720cf41e98c570d1a16b40ce8c37074e0a043c9811901ae0ec408ac6e5060903be2c0814a818303bc060823300fa084c077823306b6045401a84ec822b08cc130811501de020463684968427039c109426184660454060802907c508ce08a80b883ff16144384115846607fc0778081022908ce0ff80ef016201dc03e80c106b2197413041ff846604ac0ff423381de00d405985ad09a5084e32e8c3704c107fe07780e701da07fc150821283ff03bc0408212837f025c0fd8233089e114c2ba83648297191462640fd829607fc37340ef81fa06fc07781cd843a0b2a07ec0b9072203bc5bf80ef037e030401a8343080e153404e807f01f903be14680ee8227141c4c440ef837e03bc06083a710ed03be08980c1005203bc01a81cd095a04b411285430892125c1f14113806a))) (q (q (ReplayFast.packedGroup 6 0x319465089bd13b6085c4a88293053614bc4e74095804201c40e78bbb09ae278407a8b770cee19cc33886250d721acc63289bd042e029c0224069807200040e781d703b207440a2806912e200ac5dd80f506f603144ee406985aa03641c38259029a03d2002c039000a0dcc00081cf127607640e88027177e310c07a8123070e25c201cc001039e07640e88b6d13b100160008071039e24ec0ec81d1004e2efc4ea89e10346310c35180f5137a16cc0f684b5139e00e418689708003073c5b68b7902960574000894f177e1a8c0138b6914be07e44f88c43040212d40a4815b0b6600e418681128003057452f806903f2073c5b68b79029608545bb86770ce619c431586250d721acc00081131776029c0a44001800a054c000406980d205744e581cf16da2de40a58a5f16ee19bc32a80af012a27c415f80ba812b073c0d1800b034a112c26b81131806057408581fd02660254149852881772ddc33b8625003a012c63240af96ee19c435986770c4a19bc57d845f0066234c46a801d0402085c4f880af0c8e12d40f5843f0eba184c1498593044e06c42fc80bb15fe1a9c28c851304c6285a0aec1cf16da0bfc5bc414d8a461f320a5c37302ba05140b08113070e0df40a4814b029905860ae8145039e00ac5dd814906f603140a6415d83b6074c4e5414d8a5a29520a5c523051d031609780c4829315044e64133937e075450b4123804a00a4060813301f5045e16383de80db045c6698027011a30dc0c4818500da048a090c28b0241048e2c28121874e2daa08bc027019200b40d48449186e02740c480c102fe209c1688b570bc20ea2064cc5b019200b45df40c998b608740138c37013606145b88bbf022e1124090840e811b023406481230267023416540c98182052c663408d808e009c61b80c90162025c01684d703522efc224808d0182209c16882910bc20522091c09b004e30dc06480990312087436e811708921fd436b41218242025c09187f507d5048e1368c2f031203045bf83a882430274245411796d22d9c233802d03c904262bc801881bf02f406f4101876231ca01cc0390182020465b40fd83c61624074c4ad006a017435640e1858a1862053c2150b6611741a8409381261114186409594c2145c50b409388ba14fc5d68b76811b02345dc4085856e1e2a039c1370bf20b1c09986d309fa088c1b0406180c207ea02ec07300ba1bcc272810918822db423a807b80f61324258805d0de6139428680e5078e19046208817097e0efc1c886e501e901ee620805d0de603545b684e509c601cc0d1800905e211d2039c05d0de60f1414e405d80f601cc1a78bef056601741c884b104ee310440b803503960cec3fc88130f0e20143f4808500961c1a042c8110abe164c2fb81af09be02541348243078a1c5203dc3911022310440b80350f0e1c3c3f4819b101901ce620860f0a1e138c1c884670955017625883a70d09016e01a833080a31f74425871f109e1f0419c8838800b007c0398153000a038200cc2df133e0bfc4dc846700a2006417a89a308fe12a4252898d01aa085c410405192f6016c4b982df133e00744dd898d00e20bfc11089b900ba0bd44d180a700f624e402881eb015a06ca03dc2df133e263417f89b90032119c17a89a308fe129403887a9043a208202ec46705be267c00c84a908fe01ea02dc2df133e006417f89b900af119c090401989ea26ec4c6807100ae24e400c80ad00b626e4286845705f6268c17f899f05ba096c4d2405b89ea26ec4c6807100ae24e400c80ad05be267c02e897b006a0e2c04286fd042e265402d899305ea04444d140858716119c4c681d103ae25cc074899280bb117c238405785ca017423389bb010a2694013898d00e213d44cf838b08be2c840d38b430d6208744bd8afb15fa0bd44ca80571346062c189848b12e501764dc82e500b90216172808500ba26e2042c467004e19fc1c581a700be00d44cf82fd135602142848c3280f70bd44d1405d85fe267a023c3a1025e07fc07c402984ce00a4023812b0a71011e0148b6900ba05a466386dd089a0d7436a8c2f008e2d5c2ac83d706e601ec104815b05fe152203dc05d02d200a45b4807b17de147203dc847046d01760448029804a087401c87c700ba0314014405d843a00e43e385448053087401c804710421f1c0498028808f0a041654029843a086401c87c70246087410c85d100ba0dcc01c87c716ae067c0a6802501b20b9c0b0807b0fd6011c5fd842905a20b8413b864f068217d42ef85e3005203f422a84c30616028427f8157065604040ae8547048e1a5c179871680bb00e410e88210f8e017207ec5a507da06d41f4404782d600941708bfb03e100e60b6821d007205dc1658383052100e60b6803905ce086410e802500f60b4408b85e10bbe09d460c82988073087410c816d0a8611241428b5716da2cc45dd814d004a05dc0b5816105c20b445aa80390392311c2ef869317862b641a4804701fa1b94544404796ae0d2402380eb097a07643d240fd96ae0d2428183f50d76126407e885882ef0b9c0b6c12f0399056e50b8a5f13e207b4530414d843a2fba0a5c081161d0526259827500fe1a32068c3e501a104ee0a082b502e9049e0cc8332824712e465b412183be0fc208cc46318dd032e23f80cb096e0ec41b6844d0b46) (ReplayFast.packedGroup 6 0x960628a511492011c4c1802b013628cc1bd84c1149a193c2338a4f004a25345bb866f0caa023450881a9084e0e2c077408d8c9e287c12a8427138d0096014808d0049026e0238af91305011e06280d918ae0382003c047130611ac2a1809b000d036652682ff01b1031606c82d5098e031417c40ef88ce0be400f8467146611fc05d80d1165e29442bb8a49003a11841bd85150a7a28cc364867505ad007e17c84cf0c5d001e4a6801f0b0a053452480bf01de292c1bc82d9149611ac4a68a33149e2dbc003875b0cde27b45aa84810aa2291c23786ce81df0534524858507322d8c5aa875f06fa036662b8a328137253406c809b02a6292c6458a2681c328cc5248a5108c2038417c80e388ce11fc06840e18aee16241978a1e81a703744e381df0602293413b80d918ae0bec51f839d10e6034a06eca1104ee02f40e781ad04ca0794239838b0036049406786270cc2038c13f83730aee315c32440d78aa61aec00c409b81362532069c983143e2934528835f1491032606480b681a312ac1c584a4819f190c32a8443036d031623f80bb82320e2c3b040b5807225fa057c387147102b609b81e9045102ae0ee85ce814f029c18840a981e203ba053c2bb0a4a081204dc155130502562e1819280cf05c423c862c80a30e340804011803a0b5a004c2cd101d001661281bc80070b7c3358009012a0cec06083c7078a10ec0088005086e0cac001865b07962d542a984d900a217ec09d87b10136175c033409b966a113c04d40518cb6002406083c7078a10ec008800516aa0f2c2a984d9012a0cec21b800302e612ec0288309027e0f6c40d40518bae014204dcb3509d2047204ac009018201741a3400587ba0dac190834709ce0012008c009087610dc32d83c5078e03040a186eb093e025404d812d0a0a08fc053812905720042053c3e7063614d204dc00908760b4a04ac5e90afe0c0a033c7d70ffa019c4114009801201741e58be10959002600183c718ae0f8a002c3f701520db2001c3c50012001421c8b550806000c5738278801300141e284030872196c1e580090bf604fa004c65b0306001421c83c516aa100c0a082790262002434f8437012a06141e3822b07961b84144887709da11a42478806812b08c4174842302822d72002c3c5181a00140c2831f046100161e28c0d000a10ec1e38b55012a055c14f80030a0a043c18e812907ce0b3a04acc0d08760f145aa8141028602541748b5d08450256606843b078a2d540a0814304f20c7432d83c700120b6c1ee83cb012a107c13e4095981a0c7432d843b078a2d540a08143079611345ad85fb072d0116022876a804b030407d80250165021e03884c506cd01ee00c85791311016e02d832c80e70174276404d8f0e0304026405585121cf402a8b5500f601cc4078b550eb60a2c40885fd010e201c20285330059021e01c83bd0812202419e855c80e70a2c408808700e6203a043c19903221dc2039c277007201cc406407b85021fa2039c3af092a0cd4043405585121aaa01cc0d50072025402a814f00e6029a01cc09500720e9c02a81b903de01ec617873d0fd2204440987f90b2600d440785f9015a079c04d875b015602d45ab880c815b157c162803901362f0c5e58235100a13540d68421030102ae04a881d00710256355807b80aa0a2403d803900e202540f787ac812b01c43d6839110221fac02a8bd90c0e17d45f080390372030440787e91026104440687f90eb6157c20d80f3086613dc42840938122203a02ac78700aa0136026873c80ab1e1c04880c100a9024601a805d0d55020e2c48c2480ab1c3c127880e8073024c03887ad0122015401c80d7102500e602a805d01a6025415d8819010600e204ac8130123015402e860f006a01c404880930e1e1eb43ea873d101a18e40cb8c2f16ae19b43ad80d310220acc3f4850f0bee1fe42af81070676164c09b811f10090246048809380aa00d4387852b0f0d02460488c2f1021024602a860f006a13d4038857701a6143c19580910e1e1eb431c82b30eb60a5c3fc409197de015615680710f5a024402a8073810201ca02ac0550eb501ce15c816480ab0fe4060873d185e204440780d5074e024402a8b7f0f2609dc1408813092a17f4039851f0faa1fa440584db083a0382039c3bd0802303419e80d080ab20341d38813032202ac03883fd04361f5434c869b0cc62cec02a87e905020b2c15987f900e62fac0af8837020604141ec405584361a7436884db0d421a641fe841b0bfa09ec191855f020e08442be82c315e6045c06784770926163c02a409180e21eb404883a70125024605383c3012a0e9c15c866b0fd602440bc40a780e230bc0538b550aa6035401687ea814f30bc06087510e4e1dac3ba83a70eee14dc07c85530e96006204ac18f0e9d024e0a780c1008a030407c809300321b9461783f88127154c2ab8c2f184a2cdc25381c700d300043c340458e7a037440340399872180c24d850a804315fc18b800501ca071414f83b5087620a2002c31704a100060348039000a00840008071039e076405681d1012603d46018045042e27844de83a516ed01160ec81d1015a02544b88071008a054c4f0878516ed024e00081d903a200e40028069015a02544b88071014e01144f085b30125029e01089e116ee19bc33b86550c4a)) (q (ReplayFast.packedGroup 6 0x1d401886dd09ae04ac001844b08e6144403080ab102100c603882df01ed006e09280710036005c00e806f00622ddc33b862b18420bfc15f805d142d00c64a78c6912a5005e03882df00de28e46348a3c801b01bc038820108d6251c5b286d5014e003400b806700ee28e400f8949130228dc5068125017a3084313865515fa1a2417d8a2f00a228d417b803114620a4c4a8406786e61374033407780e2080436a80f700e201bc00e8201128e005c5b786770c5611ac053812518420bfc50b406f872201d2008c45d00de1b2433a801080df11740388c45070a0d5c26285b100de0e2450a4061845e018203ac73d00cb012401b402d805a012c3c8405f80120072003c05f01fa2dfc032800680df0244411400981220022036c0910e5d00d6048803480bb085c03640218122008200ac091078e005202bc091002900160488004803b007416f8a3a803b024402b82d5003a0bf417f8435000e297c04a805d14c6295c230837b0a2a0b5c33986b90c96038a02bc05700de03f452f406f85be149a02bc2df0122262c511852714be02545318435099e28ec092846700ae061c1aa862f017e28645978a5680db0a6c04581c1021606e40d240658656027c037405f85be0c02022c28b008901561b980a08017002c02a405d871e032a02dc0a306d101161c88044808f042405a4015802a011a029c0150e09011600a86ac805300540144043802a1b12020c015011100ee00a870a806f00543874035802a0d1a016c0150e4900960578806800b0014631400b899200d401680950c060354354805d004a2d540d084e309c20eb407c86d508d61d9c0d585230016056406d80a50b8e019c0224035805a025406a805d004a00d45aa81a109c613841d680f90a960204499402d805a0684272861b1652014c286402d80ba026a012c4c901190086002834c8027087401080890042316c10e80290daa2d9c01280d5089a05bc2de802d0026017c11f880707560ecc1b8886b0bbe0b4a016c21d004207ca012c021043a08b2010c005019202b200fc071076d005600a8b7f000a007c5e7805a803f007c002c025007200b4020868d0b5a0f3c01082df006e122c13981e5000a158201bc2df004211d2016c2ab008202cc047868d0b5a0f3c5968037007601d419580c1059200e439e806d005a20443cf877b00ca1dfc3b482b7057a1a643ca80430eb500b6020868d0b5a0f3c596803b006a0154016406d8592010434685ad079e2cb401b803b006a0e9c3c3802d805a105c5b54041802a0102032c0c10e7a00e401a878f0f3e10ac09387968083009402080770162059c03e803b00ea030442040419092009403a832b006a1d6c406880f1026087403c87ac806f008400081cf002a009403685e1177e1a342d68b2d073e09c40e4836f089211441598459035100860418035095a01d406083d7017202dc239844b05a6178c03a80c1006a00842a6887310ea2cd44174021817202dc239846308960b4c2f185df10920b2c16f8075018200d4072854d013a00dc1d583d50082008402f8065023601fc2b3404180ea05bc209808707da04340208bd70c6902e604a802c816f01d40128b710a9902be3a5873c800b030400240ad80ea1532018c0c3006102ae0bd8579057d026634282ca812b026400a80950595026604a8b5717e62fbc04c40a980961e22050c5ab01ad027e20c805a81370e2c01a86ac810302043ad40958b0202ec122847d08f60252026ca61015e2622001c12f0fd604bc04d80e701da04ac0b181570182028406a80030962013204dc12f05950266208801e812f02f413280ce811b00d41164087806a13aa040c51b0e1d01e6158819507fa131404385d9100101d6308806d802a0b4a026c34b009901a6072805b000d013656c8006808f10441a680068087193433180ac804b0b2c00ac025008e086410e82d10bc62f2c5ab806d016e01fc4138079008600542a1844b089a030414880e50bc60f54026865307a202ac066814705dd013606083d510ea0ec4187832880870094023821d16ae0b7c03680b701ca0b442ef808100fe04544138219074e03046218121060e148c5ba807507aa010c34982030632128a023c0250a9a02e419e803505be16b459680b3012e011c01c85ef08ea02ac0344025804a2da4669802c804b1a1416f804d004a15343088b570166026405c833d0d0a0bb43528449089e16fc0d2826b002901362a680b3013202e419e8b2d0b5a1a1416f80d508ea02ac17582ed086e08e41d88001077a0914075809f0f31011e1d38035051600b412487f116d6148420b82c905c500ee617804c805704d43d84025807211d200fc039000f00ac003801f004a011c2638389076232cc1f084b708a21adc624803b0fb6031a023c025088e28ca015c00704a600aa00fc00704a6007c015c983008e1304526838b03be078c4e38a1f01de037200fc02b008e0e2c2328a33000e0e3c52584670c9e015c0548a1f138e29441c0801f01de284413287ec808f001c12984c1149a0be4233811109621802012c253000f00940238a51073a13045268581000e19ec012804714a20e844c18007143e0e742608a4d03be0e2c07780d2800f00940238a51073a130452681e3000d011e52485150a66009416f8a330982007452680e113060e6c5258617149d00ae5268af90981) (q (ReplayFast.packedGroup 4 0x132a002c039000d000e1008003005200140068075025e04ac0fb81510dba135c22581e500c601843ed400d84ee2124038820100bd00161ca800380ea080436a80050402000c6018289012a01c42b0400584021b54038801500e2001c038805700e2016440340038006001413b8012800b000c0138071000e00141008041008604f40ba400380060034008807105be00fa008c071003a085416f8208801b000c1008098800701bc13b807100220034071800300ea00bc56e8bdd00d201b401083268007003400180710402008c07f807100de2fc400e8019003e017400b401981c601c404a82f50032252c02e820d13d5006617a80e3141e0d542784017824a01c44a48a0d138a025c019861d0c4e013c03580de801b0044001807104ee003416f801b009a0e8c00b81e505fe0bec4398a2e802f08040d240118006119c235846d00de01c400d804d18d200f2001c071003a000c052805d002e119c236846b1302006403d8010802f029402e80710006007413b803113120034023801700220062018c27700e201d45ee80a500de08045f8800700da034411d847d0272063421d8020800701bc038820104ee000c5f884670dba24cc052807512de0174137897d04ca015401d87f700d62d543ac40038402000c663800c80070dcc037820104ee) (ReplayFast.packedGroup 3 0x1006e000c00280490e7d00160028be1001900160018037000202a2001c00d078e01d2000c003001a001c000881100ca00145f0800a800b0034000802d0012003400388110126125435d800300020dcc2a980050e9a03a41ff800e8013012c01b4003801a00e4003800106e6154c001866b00560024531400f886e2b32006c03900ad002e3a2837301f215dc0128054800f184402282d28003001421b8b570c0a001c1e28005000200345aa808505760a0c144803500b6003a003c00d0576002c003400180020aec00180528003003415d828900e6000c000877a801b181416940078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18349 : (runProg 6 (evenMask 217) (s18349,get4 s18349 0) p18349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h80 h82 h88 h90 h96 h100 h102 h108 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s18349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5528 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z7450,Z1076,Z1076⟩,Z2375,(R u63 Z3272 63)⟩,⟨⟨Z287,Z6068,Z287,Z287⟩,⟨(R u96 Z1425 96),Z7702,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u113 Z2624 113),Z3680⟩,⟨⟨Z512,(R Z6564 u118 118),Z512,Z512⟩,(R u36 (R u4 Z1837 4) 36),Z2880,(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),(R Z7085 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2153,(R u108 Z3111 108),Z5219⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5568 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,(R Z7509 u88 88),Z1130,Z1130⟩,(R u63 (R u15 Z2421 15) 63),Z3375⟩,⟨⟨(R u79 Z341 79),Z6168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,Z7751,Z1482,Z1482⟩,Z2686,Z3762⟩,⟨⟨Z562,Z6664,Z562,Z562⟩,Z2013,(R u113 Z2943 113),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R u82 Z906 82),Z7142,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u108 Z2178 108),(R u127 Z3154 127),(R (R Z5282 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5792 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,(R Z7536 u88 88),Z1186,Z1186⟩,(R u49 Z2511 49),Z3467⟩,⟨⟨(R u1 Z423 1),Z6320,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1551 u90 90),Z7829,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2745 113),Z3830⟩,⟨⟨(R u79 Z647 79),Z6943,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2076,(R Z2991 u26 26),(R (R Z4976 u26 26) u90 90)⟩,⟨⟨Z952,(R Z7308 u88 88),Z952,Z952⟩,(R u108 Z2272 108),Z3213,(R (R Z5383 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5814 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7565 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u49 Z2549 49),Z3581⟩,⟨⟨Z481,(R Z6444 u118 118),Z481,Z481⟩,(R (R Z1763 u97 97) u102 102),(R u127 Z2834 127),Z3881⟩,⟨⟨Z702,Z6989,Z702,Z702⟩,Z2112,(R u63 Z3036 63),(R (R Z5110 u26 26) u90 90)⟩,⟨⟨Z1005,(R Z7395 u118 118),Z1005,Z1005⟩,Z2328,(R u127 Z3249 127),Z5500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1084,Z7485,Z1084,Z1084⟩,Z2386,(R u127 Z3295 127)⟩,⟨⟨(R Z297 u102 102),Z6100,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u96 Z1437 96),Z7717,(R u96 Z1437 96),(R u96 Z1437 96)⟩,(R u113 Z2635 113),Z3697⟩,⟨⟨(R u15 Z519 15),Z6588,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1918 u97 97) u102 102),Z2902,Z4810⟩,⟨⟨(R u79 Z751 79),(R Z7092 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 Z2163 108),(R u108 Z3117 108),(R (R Z5228 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5573 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1153,(R Z7518 u88 88),Z1153,Z1153⟩,(R u127 (R u79 Z2447 79) 127),Z3418⟩,⟨⟨Z349,Z6256,Z349,Z349⟩,⟨(R Z1499 u95 95),Z7763,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2696 u100 100),Z3769⟩,⟨⟨Z594,(R Z6696 u118 118),Z594,Z594⟩,Z2029,(R u113 Z2953 113),Z4921⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z7156 u118 118),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,Z2182,Z3175,(R (R Z5318 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),(R (R Z5798 u38 38) u102 102),(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨Z1194,(R Z7546 u88 88),Z1194,Z1194⟩,(R u113 Z2525 113),Z3524⟩,⟨⟨(R u65 Z440 65),(R Z6360 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1645 96),Z7839,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2774 u38 38),Z3848⟩,⟨⟨(R u79 Z659 79),(R Z6949 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z2080 u102 102),Z3003,(R (R Z5028 u38 38) u102 102)⟩,⟨⟨(R Z966 u81 81),(R Z7314 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u108 Z2284 108),(R Z3224 u118 118),(R (R Z5387 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z5846,Z247,Z247⟩,⟨Z1366,(R Z7650 u118 118),Z1366,Z1366⟩,(R u113 Z2575 113),Z3596⟩,⟨⟨Z489,Z6484,Z489,Z489⟩,(R (R Z1812 u97 97) u100 100),(R u127 Z2846 127),Z3886⟩,⟨⟨Z714,(R Z6999 u118 118),Z714,Z714⟩,Z2125,(R u127 Z3050 127),(R (R Z5157 u38 38) u102 102)⟩,⟨⟨Z1025,(R Z7401 u88 88),Z1025,Z1025⟩,Z2344,(R u127 Z3254 127),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,(R Z7494 u88 88),Z1091,Z1091⟩,Z2397,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u15 Z315 15),Z6120,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1444 u90 90),Z7729,(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u36 Z2653 36),Z3719⟩,⟨⟨(R u79 Z543 79),Z6608,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1923 u97 97),(R (R Z2911 u88 88) u118 118),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R u15 Z759 15),Z7112,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2169,(R u63 Z3127 63),(R (R Z5234 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5581 u26 26) u90 90),Z88,Z88⟩,⟨Z1168,(R Z7523 u88 88),Z1168,Z1168⟩,(R Z2477 u44 44),Z3434⟩,⟨⟨Z383,Z6272,Z383,Z383⟩,⟨Z1520,Z7779,Z1520,Z1520⟩,Z2700,Z3810⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z6712 u118 118),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,(R u36 Z2037 36),Z2961,Z4939⟩,⟨⟨Z924,Z7162,Z924,Z924⟩,(R u108 Z2217 108),Z3194,(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5802 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1205,(R Z7551 u88 88),Z1205,Z1205⟩,(R u113 Z2531 113),Z3543⟩,⟨⟨(R u65 Z449 65),(R Z6388 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z2778 u38 38),Z3860⟩,⟨⟨Z678,(R (R Z6957 u88 88) u118 118),Z678,Z678⟩,Z2084,(R Z3013 u90 90),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨(R u4 Z976 4),Z7340,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u108 Z2291 108),(R Z3228 u118 118),Z5411⟩⟩,⟨⟨⟨(R Z271 u38 38),Z5938,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1390 u95 95),(R Z7671 u118 118),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u49 Z2595 49),Z3635⟩,⟨⟨Z500,Z6524,Z500,Z500⟩,(R Z1817 u97 97),(R u127 Z2852 127),(R (R Z4737 u26 26) u90 90)⟩,⟨⟨(R Z718 u80 80),Z7065,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z2135 u97 97),(R u127 Z3062 127),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨Z1057,(R Z7408 u88 88),Z1057,Z1057⟩,Z2349,(R u127 Z3260 127),(R (R Z5516 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5562 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u82 Z1108 82),(R (R Z7499 u88 88) u118 118),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2401,Z3326⟩,⟨⟨(R u79 Z331 79),Z6148,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1471,Z7738,Z1471,Z1471⟩,(R u36 Z2667 36),Z3758⟩,⟨⟨(R u79 Z551 79),Z6628,(R u79 Z551 79),(R u79 Z551 79)⟩,Z2006,(R u49 Z2927 49),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R u15 Z765 15),Z7131,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 Z2174 108),(R u63 Z3140 63),(R (R Z5278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5673 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z7528 u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u108 Z2492 108),Z3458⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z6292,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u96 Z1540 96),Z7795,(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u113 Z2738 113),Z3823⟩,⟨⟨(R u15 Z622 15),Z6900,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u36 Z2049 36),Z2986,(R (R Z4957 u38 38) u102 102)⟩,⟨⟨Z948,Z7171,Z948,Z948⟩,(R u108 Z2225 108),Z3200,(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5808 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,(R Z7556 u88 88),Z1273,Z1273⟩,(R u49 Z2543 49),Z3572⟩,⟨⟨Z459,(R Z6400 u88 88),Z459,Z459⟩,(R (R (R Z1759 u97 97) u100 100) u102 102),(R u63 Z2814 63),Z3874⟩,⟨⟨Z692,Z6979,Z692,Z692⟩,Z2096,(R Z3017 u90 90),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨(R u4 Z989 4),Z7359,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2300,(R u63 Z3238 63),(R (R Z5427 u26 26) u90 90)⟩⟩,⟨⟨⟨Z276,Z6044,Z276,Z276⟩,⟨Z1403,Z7688,Z1403,Z1403⟩,(R u49 Z2610 49),Z3661⟩,⟨⟨(R Z508 u90 90),Z6544,(R Z508 u90 90),(R Z508 u90 90)⟩,(R u36 (R u4 Z1825 4) 36),Z2871,Z4750⟩,⟨⟨(R Z723 u80 80),Z7079,(R Z723 u80 80),(R Z723 u80 80)⟩,Z2143,Z3086,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R Z1071 u81 81),Z7434,(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2360,(R u63 Z3266 63),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5529 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,(R Z7451 u118 118),Z1078,Z1078⟩,Z2378,(R u127 Z3292 127)⟩,⟨⟨Z294,Z6088,Z294,Z294⟩,⟨(R u96 Z1426 96),(R Z7703 u118 118),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u113 Z2632 113),Z3683⟩,⟨⟨(R u15 Z513 15),Z6568,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1885,Z2883,Z4781⟩,⟨⟨(R u79 Z747 79),(R Z7088 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2154,Z3112,(R (R Z5222 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5569 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,(R (R Z7510 u88 88) u118 118),Z1132,Z1132⟩,(R u127 (R u79 Z2437 79) 127),Z3378⟩,⟨⟨(R u79 Z343 79),Z6244,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1495 u95 95),Z7755,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2691,Z3763⟩,⟨⟨Z565,(R Z6668 u118 118),Z565,Z565⟩,Z2022,(R u113 Z2946 113),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z7144,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,Z2179,(R u127 Z3162 127),(R (R Z5283 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5793 u38 38) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1188,(R (R Z7537 u88 88) u118 118),Z1188,Z1188⟩,(R u49 Z2515 49),Z3498⟩,⟨⟨(R u1 Z426 1),Z6340,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7831,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2750 u118 118),Z3831⟩,⟨⟨(R u79 Z648 79),(R Z6944 u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2077 u100 100) u102 102),Z2992,(R (R Z4977 u26 26) u90 90)⟩,⟨⟨Z960,(R Z7309 u88 88),Z960,Z960⟩,(R u108 Z2274 108),Z3216,(R (R Z5384 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5815 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7566 u88 88) u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2569 113),Z3589⟩,⟨⟨(R Z483 u26 26),Z6448,(R Z483 u26 26),(R Z483 u26 26)⟩,(R u36 Z1770 36),(R u127 Z2837 127),Z3882⟩,⟨⟨Z703,(R Z6990 u118 118),Z703,Z703⟩,Z2113,(R u63 Z3037 63),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨(R u82 Z1011 82),Z7396,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z2330,(R u127 Z3250 127),Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1085,(R Z7486 u118 118),Z1085,Z1085⟩,Z2387,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z298 u102 102),Z6108,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 Z1438 96),Z7719,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u113 Z2636 113),Z3701⟩,⟨⟨(R u15 Z525 15),Z6592,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1919 u97 97) u102 102),(R (R Z2907 u88 88) u118 118),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),(R (R Z7093 u88 88) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u108 Z2164 108),Z3119,(R (R Z5229 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5577 u26 26) u90 90),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1154,(R Z7519 u88 88),Z1154,Z1154⟩,Z2454,Z3420⟩,⟨⟨Z353,Z6260,Z353,Z353⟩,⟨Z1500,Z7765,Z1500,Z1500⟩,(R Z2697 u100 100),Z3771⟩,⟨⟨(R u108 Z595 108),Z6700,(R u108 Z595 108),(R u108 Z595 108)⟩,Z2030,(R u113 Z2955 113),(R (R Z4923 u26 26) u90 90)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z7157,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,Z2187,Z3177,(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),(R (R Z5799 u38 38) u102 102),(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1195,(R Z7548 u88 88),Z1195,Z1195⟩,(R u113 Z2526 113),Z3525⟩,⟨⟨(R u65 Z441 65),(R Z6364 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z7841,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,Z2775,Z3854⟩,⟨⟨(R u79 Z660 79),(R Z6950 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2081 u100 100),Z3005,Z5054⟩,⟨⟨(R Z967 u81 81),(R Z7317 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u108 Z2287 108),(R Z3225 u118 118),(R (R Z5388 u38 38) u102 102)⟩⟩,⟨⟨⟨Z261,Z5853,Z261,Z261⟩,⟨Z1381,Z7651,Z1381,Z1381⟩,(R u113 (R u82 Z2576 82) 113),Z3613⟩,⟨⟨Z492,Z6496,Z492,Z492⟩,(R (R Z1813 u97 97) u100 100),(R u127 Z2847 127),Z4733⟩,⟨⟨Z715,Z7006,Z715,Z715⟩,(R Z2130 u97 97),(R u127 Z3051 127),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨(R Z1046 u17 17),(R Z7402 u88 88),(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2345,(R u127 Z3255 127),(R (R Z5513 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1092,(R Z7495 u88 88),Z1092,Z1092⟩,(R Z2398 u102 102),Z3317⟩,⟨⟨(R u15 Z318 15),Z6132,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,(R Z7730 u118 118),Z1447,Z1447⟩,Z2658,Z3737⟩,⟨⟨(R u79 Z544 79),Z6616,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1977,Z2912,(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R u15 Z760 15),Z7117,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2170,(R u63 Z3128 63),(R (R Z5238 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5583 u26 26) u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1171,(R Z7524 u88 88),Z1171,Z1171⟩,Z2478,Z3437⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z6280,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u96 Z1528 96),Z7791,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u49 Z2706 49),Z3813⟩,⟨⟨Z618,(R Z6887 u88 88),Z618,Z618⟩,Z2038,Z2965,Z4944⟩,⟨⟨Z935,Z7167,Z935,Z935⟩,(R u108 Z2219 108),Z3195,(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5803 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z7553 u88 88),Z1235,Z1235⟩,(R u113 Z2534 113),Z3547⟩,⟨⟨(R u65 Z450 65),(R Z6389 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z2779 u38 38),Z3861⟩,⟨⟨Z688,(R Z6958 u88 88),Z688,Z688⟩,Z2086,(R Z3014 u90 90),Z5075⟩,⟨⟨(R u4 Z978 4),Z7349,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u108 (R Z2292 u100 100) 108),(R Z3229 u118 118),(R (R Z5418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5942,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1392 u95 95),Z7677,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u49 Z2596 49),Z3637⟩,⟨⟨Z503,(R Z6528 u118 118),Z503,Z503⟩,(R u36 Z1821 36),Z2855,Z4738⟩,⟨⟨(R Z719 u80 80),Z7067,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2136,(R u127 Z3063 127),(R (R Z5162 u38 38) u102 102)⟩,⟨⟨Z1063,(R (R Z7409 u88 88) u118 118),Z1063,Z1063⟩,Z2351,(R u127 (R Z3263 u95 95) 127),(R (R Z5517 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5563 u26 26) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R Z7501 u88 88),Z1110,Z1110⟩,(R u63 (R u15 Z2411 15) 63),Z3327⟩,⟨⟨(R u79 Z334 79),Z6156,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1478,(R Z7739 u118 118),Z1478,Z1478⟩,Z2678,Z3759⟩,⟨⟨(R u79 Z555 79),Z6640,(R u79 Z555 79),(R u79 Z555 79)⟩,Z2007,(R u49 Z2930 49),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R u15 Z767 15),Z7133,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 Z2175 108),(R u127 Z3151 127),(R (R Z5279 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5675 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z7529 u88 88) u118 118),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u108 Z2497 108),Z3460⟩,⟨⟨Z406,(R Z6296 u88 88),Z406,Z406⟩,⟨(R u96 Z1541 96),Z7819,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u113 Z2739 113),Z3826⟩,⟨⟨(R u15 Z634 15),Z6929,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2064,(R Z2988 u26 26),(R (R Z4966 u26 26) u90 90)⟩,⟨⟨Z949,(R Z7172 u118 118),Z949,Z949⟩,Z2241,Z3201,(R (R Z5343 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5809 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1274,(R (R Z7562 u88 88) u118 118),Z1274,Z1274⟩,(R u49 Z2544 49),Z3575⟩,⟨⟨Z460,Z6412,Z460,Z460⟩,(R (R (R Z1760 u97 97) u100 100) u102 102),(R u63 Z2815 63),Z3875⟩,⟨⟨Z693,Z6981,Z693,Z693⟩,(R Z2104 u33 33),Z3018,(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u4 Z990 4),Z7374,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2312,(R u63 Z3241 63),(R (R Z5428 u26 26) u90 90)⟩⟩,⟨⟨⟨Z281,(R Z6048 u88 88),Z281,Z281⟩,⟨Z1404,Z7693,Z1404,Z1404⟩,(R u113 Z2621 113),Z3665⟩,⟨⟨(R Z509 u90 90),Z6548,(R Z509 u90 90),(R Z509 u90 90)⟩,(R u36 (R u4 Z1828 4) 36),Z2872,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u15 Z731 15),Z7081,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2144,(R Z3094 u44 44),(R (R Z5199 u38 38) u102 102)⟩,⟨⟨(R Z1072 u81 81),Z7441,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2361,(R u63 Z3267 63),(R (R Z5524 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,Z7458,Z1079,Z1079⟩,Z2380,(R u127 Z3293 127)⟩,⟨⟨(R Z295 u102 102),Z6092,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u96 Z1427 96),Z7708,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u113 Z2633 113),Z3684⟩,⟨⟨(R u15 Z517 15),Z6572,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1894 u33 33) u38 38),Z2884,(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z7089 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2155,(R u108 Z3113 108),(R (R Z5223 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5571 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1136,(R Z7512 u88 88),Z1136,Z1136⟩,(R u127 (R u79 Z2443 79) 127),Z3380⟩,⟨⟨(R u79 Z344 79),Z6248,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1496 u95 95),Z7756,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R Z2694 u100 100),Z3764⟩,⟨⟨(R u4 Z579 4),Z6672,(R u4 Z579 4),(R u4 Z579 4)⟩,Z2027,(R u113 Z2947 113),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z7151,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,Z2180,(R u127 Z3164 127),(R (R Z5284 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),(R (R Z5796 u38 38) u102 102),(R u36 (R u4 Z150 4) 36),(R u36 (R u4 Z150 4) 36)⟩,⟨Z1189,(R Z7538 u88 88),Z1189,Z1189⟩,(R u49 Z2518 49),Z3501⟩,⟨⟨(R u65 Z434 65),(R Z6344 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7832 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2768,Z3842⟩,⟨⟨(R u79 Z657 79),(R Z6947 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z2078 u100 100) u102 102),Z2997,(R (R Z4978 u26 26) u90 90)⟩,⟨⟨(R Z964 u81 81),(R Z7310 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u108 Z2275 108),Z3219,(R (R Z5385 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5816 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,Z7614,Z1343,Z1343⟩,(R u113 Z2570 113),Z3591⟩,⟨⟨(R Z484 u26 26),Z6456,(R Z484 u26 26),(R Z484 u26 26)⟩,Z1783,(R u127 Z2840 127),Z3883⟩,⟨⟨Z704,Z6992,Z704,Z704⟩,Z2115,(R u127 Z3045 127),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z7399 u88 88),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,Z2342,(R u127 Z3251 127),Z5503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,(R Z7491 u88 88),Z1086,Z1086⟩,(R Z2395 u102 102),(R u127 Z3298 127)⟩,⟨⟨(R Z299 u102 102),Z6112,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u96 Z1439 96),Z7727,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2645,Z3703⟩,⟨⟨(R u15 Z531 15),(R Z6596 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1920 u97 97) u102 102),(R (R Z2908 u88 88) u118 118),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u79 Z755 79),(R Z7094 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u108 Z2165 108),(R u63 Z3125 63),(R (R Z5231 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5578 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,(R (R Z7520 u88 88) u118 118),Z1155,Z1155⟩,(R Z2475 u44 44),Z3432⟩,⟨⟨(R u4 Z365 4),Z6264,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1509,(R Z7766 u118 118),Z1509,Z1509⟩,(R Z2698 u100 100),Z3773⟩,⟨⟨(R u108 Z601 108),(R Z6704 u118 118),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u36 Z2035 36),(R u113 Z2956 113),Z4937⟩,⟨⟨Z917,Z7159,Z917,Z917⟩,(R Z2212 u44 44),Z3183,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R (R Z5800 u38 38) u102 102),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1198,(R Z7549 u88 88),Z1198,Z1198⟩,(R u113 Z2527 113),Z3536⟩,⟨⟨(R u65 Z446 65),(R Z6372 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z7850,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R Z2776 u38 38),Z3858⟩,⟨⟨Z669,(R Z6952 u88 88),Z669,Z669⟩,(R (R Z2082 u100 100) u102 102),Z3008,(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R Z969 u81 81),(R Z7319 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u108 (R Z2289 u100 100) 108),Z3226,Z5400⟩⟩,⟨⟨⟨Z268,Z5867,Z268,Z268⟩,⟨Z1382,(R Z7658 u118 118),Z1382,Z1382⟩,(R u113 (R u82 Z2577 82) 113),Z3620⟩,⟨⟨Z496,Z6500,Z496,Z496⟩,(R (R Z1814 u97 97) u100 100),(R u127 Z2849 127),Z4734⟩,⟨⟨Z716,(R Z7034 u118 118),Z716,Z716⟩,(R Z2131 u97 97),(R u127 Z3056 127),(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R Z1048 u17 17),(R Z7404 u88 88),(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2347,(R u127 Z3257 127),(R (R Z5514 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5559 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1096,(R Z7497 u88 88),Z1096,Z1096⟩,(R Z2399 u102 102),Z3323⟩,⟨⟨(R u15 Z320 15),Z6136,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,Z7734,Z1452,Z1452⟩,(R u36 Z2664 36),Z3741⟩,⟨⟨(R u79 Z545 79),Z6620,(R u79 Z545 79),(R u79 Z545 79)⟩,Z2002,(R u49 Z2920 49),(R (R Z4820 u26 26) u90 90)⟩,⟨⟨(R u15 Z762 15),Z7127,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2171,(R u63 Z3137 63),(R (R Z5249 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5585 u26 26) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z7525 u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R Z2479 u44 44),Z3452⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6284,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u96 Z1529 96),Z7793,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u49 Z2707 49),Z3816⟩,⟨⟨(R u15 Z619 15),Z6891,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u36 Z2047 36),Z2976,Z4946⟩,⟨⟨(R Z940 u17 17),Z7169,(R Z940 u17 17),(R Z940 u17 17)⟩,(R u108 Z2223 108),Z3196,(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5804 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z7554 u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3553⟩,⟨⟨(R u65 Z452 65),(R Z6391 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1712,Z2806,Z3863⟩,⟨⟨Z689,Z6972,Z689,Z689⟩,Z2089,(R Z3015 u90 90),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨(R u4 Z980 4),Z7350,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u108 (R Z2293 u100 100) 108),(R u63 Z3232 63),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R Z273 u38 38),Z6032,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1393 u95 95),(R Z7685 u118 118),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u49 Z2597 49),Z3639⟩,⟨⟨(R Z506 u90 90),Z6536,(R Z506 u90 90),(R Z506 u90 90)⟩,(R u36 (R u4 Z1822 4) 36),Z2859,(R (R Z4742 u38 38) u102 102)⟩,⟨⟨(R Z720 u80 80),(R Z7068 u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2141,Z3068,(R (R Z5163 u38 38) u102 102)⟩,⟨⟨Z1064,(R Z7410 u88 88),Z1064,Z1064⟩,Z2352,Z3264,(R (R Z5518 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5565 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u82 Z1119 82),(R Z7502 u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R u63 (R u15 Z2417 15) 63),Z3351⟩,⟨⟨(R u79 Z335 79),Z6160,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1479,Z7740,Z1479,Z1479⟩,Z2680,Z3760⟩,⟨⟨(R u79 Z556 79),Z6644,(R u79 Z556 79),(R u79 Z556 79)⟩,Z2009,(R u49 Z2932 49),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R u82 Z902 82),Z7134,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u108 Z2176 108),(R u127 Z3152 127),(R (R Z5280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5789 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1183,(R Z7530 u88 88),Z1183,Z1183⟩,(R Z2504 u80 80),Z3463⟩,⟨⟨(R u1 Z414 1),Z6312,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1542 96),Z7820,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u113 Z2743 113),Z3828⟩,⟨⟨(R u79 Z645 79),(R Z6932 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2065,(R Z2989 u26 26),(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z950,Z7304,Z950,Z950⟩,(R u108 Z2269 108),Z3203,(R (R Z5354 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5810 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7563 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2546 49),Z3578⟩,⟨⟨Z472,Z6416,Z472,Z472⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),(R u63 Z2824 63),Z3879⟩,⟨⟨Z694,Z6982,Z694,Z694⟩,(R Z2108 u33 33),(R u63 Z3024 63),(R (R Z5107 u26 26) u90 90)⟩,⟨⟨(R u82 Z998 82),Z7385,(R u82 Z998 82),(R u82 Z998 82)⟩,Z2318,(R u63 Z3247 63),(R (R Z5474 u38 38) u102 102)⟩⟩,⟨⟨⟨Z284,Z6060,Z284,Z284⟩,⟨Z1414,Z7694,Z1414,Z1414⟩,(R u113 Z2622 113),Z3666⟩,⟨⟨(R Z510 u90 90),Z6556,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u36 (R u4 Z1831 4) 36),Z2875,Z4768⟩,⟨⟨(R u15 Z732 15),(R Z7082 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2145,(R Z3096 u44 44),(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R Z1074 u81 81),(R Z7442 u118 118),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2364,(R u63 Z3269 63),(R (R Z5525 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1080,Z7470,Z1080,Z1080⟩,Z2381,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z296 u102 102),(R Z6096 u118 118),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1428,Z7714,Z1428,Z1428⟩,(R u113 Z2634 113),Z3686⟩,⟨⟨(R u15 Z518 15),Z6580,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1896 u33 33) u38 38),Z2891,(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),(R Z7091 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2156,(R u108 Z3114 108),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5572 u26 26) u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1142,(R Z7515 u88 88),Z1142,Z1142⟩,(R u127 (R u79 Z2446 79) 127),Z3412⟩,⟨⟨(R u79 Z346 79),Z6252,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1497 u95 95),Z7758,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2695,Z3765⟩,⟨⟨(R Z588 u44 44),Z6692,(R Z588 u44 44),(R Z588 u44 44)⟩,Z2028,(R u113 Z2952 113),(R (R Z4912 u38 38) u102 102)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z7155,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,Z2181,(R u127 Z3166 127),(R (R Z5313 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5797 u38 38) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1192,(R Z7539 u88 88),Z1192,Z1192⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3517⟩,⟨⟨(R u65 Z437 65),(R Z6352 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7837,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2771,Z3847⟩,⟨⟨(R u79 Z658 79),(R Z6948 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z2079 u100 100) u102 102),Z3002,(R (R Z5024 u38 38) u102 102)⟩,⟨⟨(R Z965 u81 81),(R Z7313 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u108 Z2281 108),Z3222,(R (R Z5386 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,Z7646,Z1364,Z1364⟩,(R u113 (R u82 Z2571 82) 113),Z3595⟩,⟨⟨Z486,Z6460,Z486,Z486⟩,Z1809,(R u127 Z2841 127),Z3885⟩,⟨⟨Z705,Z6998,Z705,Z705⟩,Z2116,(R u127 Z3049 127),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7400 u88 88),Z1023,Z1023⟩,Z2343,(R u127 Z3253 127),(R (R Z5509 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,(R Z7492 u88 88),Z1090,Z1090⟩,(R Z2396 u102 102),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z300,(R Z6116 u88 88),Z300,Z300⟩,⟨Z1440,(R Z7728 u118 118),Z1440,Z1440⟩,Z2647,Z3716⟩,⟨⟨(R u79 Z539 79),Z6600,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1922 u97 97) u102 102),(R (R Z2909 u88 88) u118 118),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z7108,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,(R u108 Z2166 108),(R u63 Z3126 63),(R (R Z5232 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5580 u26 26) u90 90),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1167,(R Z7522 u88 88),Z1167,Z1167⟩,(R Z2476 u44 44),Z3433⟩,⟨⟨(R u4 Z366 4),Z6268,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1510,Z7767,Z1510,Z1510⟩,(R Z2699 u100 100),Z3774⟩,⟨⟨(R u108 Z607 108),Z6708,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u36 Z2036 36),(R u113 Z2958 113),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z922,Z7160,Z922,Z922⟩,(R Z2214 u44 44),Z3189,(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z162 4),(R (R Z5801 u38 38) u102 102),(R u4 Z162 4),(R u4 Z162 4)⟩,⟨Z1201,(R (R Z7550 u88 88) u118 118),Z1201,Z1201⟩,(R u113 Z2530 113),Z3542⟩,⟨⟨(R u65 Z447 65),(R Z6380 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z7852 u118 118),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R Z2777 u38 38),Z3859⟩,⟨⟨Z671,(R Z6956 u88 88),Z671,Z671⟩,Z2083,Z3012,(R (R Z5064 u38 38) u102 102)⟩,⟨⟨Z970,Z7329,Z970,Z970⟩,(R u108 (R Z2290 u100 100) 108),(R Z3227 u118 118),Z5402⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5914,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1388 u95 95),Z7670,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2594,Z3632⟩,⟨⟨Z498,Z6504,Z498,Z498⟩,(R (R Z1815 u97 97) u100 100),(R u127 Z2850 127),Z4735⟩,⟨⟨Z717,(R Z7054 u88 88),Z717,Z717⟩,(R Z2133 u97 97),(R u127 Z3057 127),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨Z1051,(R Z7407 u88 88),Z1051,Z1051⟩,Z2348,(R u127 Z3258 127),(R (R Z5515 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5561 u26 26) u90 90),Z35,Z35⟩,⟨(R u82 Z1107 82),(R Z7498 u88 88),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R Z2400 u102 102),Z3324⟩,⟨⟨(R u79 Z328 79),Z6140,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1470,Z7737,Z1470,Z1470⟩,(R u36 Z2666 36),Z3756⟩,⟨⟨(R u79 Z550 79),(R Z6624 u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2004,(R u49 Z2921 49),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨(R u15 Z763 15),Z7128,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2173 108),(R u63 Z3139 63),(R (R Z5277 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5622 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z7527 u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u108 Z2491 108),Z3456⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z6288 u118 118),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u96 Z1530 96),(R Z7794 u118 118),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u49 Z2719 49),Z3817⟩,⟨⟨(R u15 Z621 15),Z6898,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u36 Z2048 36),Z2977,(R (R Z4952 u26 26) u90 90)⟩,⟨⟨(R Z941 u17 17),(R Z7170 u118 118),(R Z941 u17 17),(R Z941 u17 17)⟩,(R u108 Z2224 108),Z3197,(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5807 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z7555 u88 88) u118 118),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 Z2542 49),Z3561⟩,⟨⟨Z455,(R (R Z6396 u88 88) u118 118),Z455,Z455⟩,(R (R Z1737 u33 33) u38 38),(R u63 Z2811 63),Z3866⟩,⟨⟨Z690,Z6973,Z690,Z690⟩,Z2095,(R Z3016 u90 90),(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u4 Z987 4),Z7358,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u108 (R Z2294 u100 100) 108),(R u63 Z3237 63),(R (R Z5424 u26 26) u90 90)⟩⟩,⟨⟨⟨Z275,Z6040,Z275,Z275⟩,⟨Z1394,(R Z7687 u118 118),Z1394,Z1394⟩,(R u49 Z2598 49),Z3641⟩,⟨⟨Z507,Z6540,Z507,Z507⟩,(R u36 Z1824 36),Z2863,Z4749⟩,⟨⟨(R Z721 u80 80),Z7072,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2142,Z3071,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R Z1070 u81 81),Z7433,(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2358,(R u63 Z3265 63),(R (R Z5520 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5566 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z7505 u88 88),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R u63 (R u15 Z2420 15) 63),Z3372⟩,⟨⟨(R u79 Z340 79),(R Z6164 u118 118),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,Z7750,Z1481,Z1481⟩,Z2684,Z3761⟩,⟨⟨(R u79 Z557 79),Z6660,(R u79 Z557 79),(R u79 Z557 79)⟩,Z2010,(R u113 Z2940 113),(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R u82 Z903 82),Z7136,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u108 Z2177 108),(R u127 Z3153 127),(R (R Z5281 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5791 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1185,(R Z7532 u88 88),Z1185,Z1185⟩,(R u49 Z2510 49),Z3465⟩,⟨⟨(R u1 Z415 1),Z6316,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1546,(R Z7828 u118 118),Z1546,Z1546⟩,(R u113 Z2744 113),Z3829⟩,⟨⟨(R u79 Z646 79),Z6935,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2066,(R Z2990 u26 26),(R (R Z4972 u26 26) u90 90)⟩,⟨⟨Z951,(R Z7307 u88 88),Z951,Z951⟩,(R u108 Z2271 108),Z3210,(R (R Z5382 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5811 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z7564 u88 88) u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u49 Z2547 49),Z3579⟩,⟨⟨(R Z480 u26 26),Z6440,(R Z480 u26 26),(R Z480 u26 26)⟩,(R (R Z1762 u97 97) u100 100),(R u63 Z2826 63),Z3880⟩,⟨⟨Z695,Z6983,Z695,Z695⟩,Z2110,(R u63 Z3025 63),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨(R u82 Z1000 82),Z7394,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2327,(R u127 Z3248 127),(R (R Z5479 u38 38) u102 102)⟩⟩,⟨⟨⟨Z285,Z6064,Z285,Z285⟩,⟨(R Z1418 u26 26),(R Z7695 u118 118),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u113 Z2623 113),Z3668⟩,⟨⟨(R Z511 u90 90),Z6560,(R Z511 u90 90),(R Z511 u90 90)⟩,(R u36 (R u4 Z1834 4) 36),Z2878,Z4769⟩,⟨⟨(R u15 Z735 15),(R Z7083 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2146,(R u108 Z3105 108),(R (R Z5213 u38 38) u102 102)⟩,⟨⟨(R Z1075 u81 81),Z7444,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2367,(R u63 Z3270 63),(R (R Z5527 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18349 ok18349)
