import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408135) (lf 8707773004689676255240) (lf 57349)) (node (lf 270363) (lf 1134999476013858856) (lf 11946328114) (lf 270363)) (node (lf 141300197728441) (lf 819747496258879528) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 945860934504169484) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454791) (lf 3211577) (lf 7305757406889440149516) (lf 92918464454791)) (node (lf 127005875314855) (lf 16644595832) (lf 7674755359649806499890) (lf 127005875314855)) (node (lf 59929625469003) (lf 136347495530540) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712109) (lf 891817740988891178) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13892968591) (lf 3342685) (lf 8560117993903508357140) (lf 13892968591)) (node (lf 131403384971431) (lf 113259361976336) (lf 8117513256112264724548) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1080969471202000960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 990900782491205702) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 1044942872669356068) (lf 5838675991)) (node (lf 16711622839) (lf 117653516156952) (lf 16711622839) (lf 16711622839)) (node (lf 1126020317460381850) (lf 9150566958536455831630) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329235005) (lf 9127100424) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3522833) (lf 666609718449569804) (lf 1597575)) (node (lf 1237135) (lf 131952334995500) (lf 120958896275516) (lf 1237135)) (node (lf 11953940565911115702338) (lf 117659019165736) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 828743701672427540) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3178821) (lf 8707773006888699510796) (lf 11476770955)) (node (lf 57727112224777) (lf 981897979403911246) (lf 8117414170323392626744) (lf 57727112224777)) (node (lf 44535523139655) (lf 116559910174766) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168874) (lf 13556768842) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 114908697043081) (lf 3342697) (lf 936830094138802196) (lf 114908697043081)) (node (lf 133603213598867) (lf 7896161305839299887120) (lf 8707908148962381332554) (lf 133603213598867)) (node (lf 5704818709) (lf 16912449612) (lf 5704818709) (lf 5704818709)) (node (lf 16712130803) (lf 945870283775557712) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825410057) (lf 89620666875928) (lf 1062977062656868388) (lf 3825410057)) (node (lf 138001394393267) (lf 9150341751067296202780) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 630578720997998600) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606779068) (lf 8560036922513145774088) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 93467883945996) (lf 4630683653)) (node (lf 1581217) (lf 878307492667850806) (lf 13288505414) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 1116988373152940076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 93464864047140) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 42334217707533) (lf 3342667) (lf 945837291111481364) (lf 42334217707533)) (node (lf 32438613270539) (lf 1135026965952036954) (lf 8707809059874974351416) (lf 32438613270539)) (node (lf 62127843434573) (lf 131953610063926) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1044940128856637490) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3342709) (lf 1062942977795899428) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 954855485616750616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 1062977062656868447) (lf 8121131113) (lf 8121131113))) (node (node (lf 8043618171440365453450) (lf 119859854393368) (lf 8560118003799113007142) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 113260167282716) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181671584) (lf 891817738707189768) (lf 17181671584) (lf 17181671584)) (node (lf 2105535) (lf 114358336749576) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 127552744914956) (lf 11208302727)) (node (lf 1368103) (lf 927847087293972544) (lf 127558113624156) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 954868679756480556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 127550328922148) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3342675) (lf 120956211920916) (lf 1171471)) (node (lf 59926403964965) (lf 9150287701274697891856) (lf 8117477222917199183932) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 119859250413626) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419314385) (lf 936852082962071612) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981046451145187346) (lf 89620667195420) (lf 945853783786012708) (lf 10182981046451145187346)) (node (lf 9076653868811560468630) (lf 12482723864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189121772027928) (lf 1135023662652096588) (lf 189121772027928) (lf 189121772027928)) (node (lf 8389615675) (lf 666607514057605128) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 927831143905607708) (lf 129753781469226) (lf 121506572230797)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 666609717040283660) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 8560117987306438590472) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155655) (lf 3260681) (lf 8707854069482969071624) (lf 155655)) (node (lf 778267) (lf 1335340) (lf 111063023042616) (lf 778267)) (node (lf 1153027620231151776) (lf 7084387486198430908456) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906709733) (lf 1044912086343999500) (lf 15906709733) (lf 15906709733))) (node (node (lf 756683911430455428) (lf 3440955) (lf 846753703544717324) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 116559171977292) (lf 909824989048946738) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 981901273039798316) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1044940128319766570) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 3195235) (lf 8117450179329202356244) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 131951059927056) (lf 990899677946413124) (lf 1071961176664260750)) (node (lf 7852433491) (lf 9150512907644345892928) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389332) (lf 1044943972181205062) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 89619861962768) (lf 108859436351524) (lf 14429642899)) (node (lf 12953526441) (lf 138546787221528) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 9298276019115222040654) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 882780298319003656) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335443) (lf 3178773) (lf 828739301008506892) (lf 1335443)) (node (lf 1318945) (lf 138549404860460) (lf 108864805060676) (lf 1318945)) (node (lf 97926681115943859833552900) (lf 138549740404776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 909808494965243924) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3293509) (lf 8560235083095773691916) (lf 11476885643)) (node (lf 128105521160359) (lf 1135020368882270286) (lf 8117450199120411656248) (lf 128105521160359)) (node (lf 114912858300615) (lf 138550143057966) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211051) (lf 14094426194) (lf 7584211051) (lf 7584211051))) (node (node (lf 7674566190327676371080) (lf 3342701) (lf 8707908119275567382548) (lf 7674566190327676371080)) (node (lf 12685041813) (lf 9298122862643030704144) (lf 8707854109065387671632) (lf 12685041813)) (node (lf 64327672045589) (lf 131955220676686) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 1062963868517261392) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 107214597963800) (lf 6567806593440074252326) (lf 6107144219)) (node (lf 138001260109995) (lf 1116978477548273692) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 105012487553032) (lf 16980353237) (lf 16980353237)) (node (lf 1056891) (lf 6789167505832317108232) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 7674611223571009454092) (lf 13221568645)) (node (lf 352291) (lf 864793393975787578) (lf 127556905664586) (lf 352291)) (node (lf 963883583311200390) (lf 100060658843692) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 103360468844580) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 81371645378580) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 1135043458626453624) (lf 8707908139066776682552) (lf 90068884532267569981440010)) (node (lf 1513271052884099148) (lf 963870381587398710) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856946281) (lf 882806688410271800) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 3219847) (lf 13153894436) (lf 12013707411)) (node (lf 101717107957927) (lf 100059182366744) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 138554572243056) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032761) (lf 630578717038575624) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129237020685) (lf 138551552344088) (lf 8560199068592405823526) (lf 51129237020685)) (node (lf 68723570745373) (lf 131951865233436) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 936823495659749384) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 129751499767816) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 6936777489418304241676) (lf 11208417415)) (node (lf 56628540153895) (lf 1135012670153392192) (lf 15570206824) (lf 56628540153895)) (node (lf 1053962173398212802) (lf 622636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 765703202493775910) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3277145) (lf 7305712375291212873748) (lf 5301723147)) (node (lf 33538124849165) (lf 9150341744470226436112) (lf 8707854098070271393852) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 1135009369000869946) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837136) (lf 891820484734795844) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537312403) (lf 119857706909763) (lf 882806686598234148) (lf 10537312403)) (node (lf 66524816023607) (lf 1116998268757737496) (lf 66524816023607) (lf 66524816023607)) (node (lf 104575551798932480008470554) (lf 1080983764853276748) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 6567707497755597504520) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638221) (lf 981874339434151964) (lf 8560136020396645777450) (lf 103914654638221)) (node (lf 516143) (lf 11274649640) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 765688908842614796) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 7305757404690416893960) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1062924286635638792) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 113260637044780) (lf 127555697705016) (lf 86441664369572614215221262)) (node (lf 581699) (lf 864783492532666408) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 81370236092436) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3350935) (lf 8117450174931155845132) (lf 1138699)) (node (lf 31338833174565) (lf 119859854393420) (lf 936846586813218866) (lf 31338833174565)) (node (lf 59928820162573) (lf 981902372551442476) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630956) (lf 12819251250) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 891794097865015316) (lf 10035389073414974177288)) (node (lf 63225878470707) (lf 963849490866470928) (lf 8707773038774536716358) (lf 63225878470707)) (node (lf 51132995624981) (lf 9150666030031676768320) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 936859779543466058) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870385950048390) (lf 963859940119330832) (lf 1044949469739221028) (lf 963870385950048390)) (node (lf 1531963) (lf 1135020364117164056) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 8855419057754612645974) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067180221) (lf 990866690986508296) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3424537) (lf 936825693676011532) (lf 872488965)) (node (lf 2214797329) (lf 107214061273134) (lf 120959433146436) (lf 2214797329)) (node (lf 125357547602052) (lf 8855364989270316662824) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243881) (lf 945837291984273428) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3260743) (lf 8707908114877520871436) (lf 1155085)) (node (lf 127555698237606) (lf 1117009268907638868) (lf 7748524324844804292664) (lf 127555698237606)) (node (lf 131405666967695) (lf 105565330604086) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 15570821224) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155217544) (lf 3457393) (lf 828753594659684388) (lf 936836693155217544)) (node (lf 12349489300) (lf 10469212184) (lf 1062964968565866578) (lf 12349489300)) (node (lf 117112149942421) (lf 119860995244116) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 1335320) (lf 103365233573926) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 837755297698627612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763703452) (lf 12818907144) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007727) (lf 8560054936911655288840) (lf 1007727) (lf 1007727)))) (node (node (node (lf 882786900221427845) (lf 3162407) (lf 101164465455116) (lf 882786900221427845)) (node (lf 1466531) (lf 981886984287633466) (lf 120960238452816) (lf 1466531)) (node (lf 1663051) (lf 12482723884) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 108858027065380) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86321394720907) (lf 3244369) (lf 97866467393556) (lf 86321394720907)) (node (lf 129205167022219) (lf 864770297587499024) (lf 7748515319844572790844) (lf 129205167022219)) (node (lf 1513271052884082704) (lf 8855392018564662329398) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 13577380161132323242064) (lf 990893079467360312) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013756563) (lf 3506557) (lf 14093533220) (lf 12013756563)) (node (lf 135802102669479) (lf 116553870049304) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254360342678) (lf 981897974504865868) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410315186360) (lf 6789032397843495747592) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127537679366701088780) (lf 819744752848519196) (lf 101166478721066) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 963856087936237596) (lf 12685107357) (lf 12685107357)) (node (lf 942115) (lf 990866691188293640) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 7453286321284087955464) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 22541129293831) (lf 3162419) (lf 7453313345080875483148) (lf 22541129293831)) (node (lf 88858040197222780681601030) (lf 14227767331) (lf 7453313365971596410930) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 14630469676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 990883183862710310) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3391835) (lf 8117369114535909539860) (lf 9731956875)) (node (lf 11068316684945203691532) (lf 95667175669776) (lf 7453376426261984362564) (lf 11068316684945203691532)) (node (lf 133605361361107) (lf 116561118134336) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986913395) (lf 990899676537126980) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 734172510832263184) (lf 990893079265738788) (lf 117108525670533)) (node (lf 35737953443865) (lf 14227767320) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139091) (lf 7896161339924160348238) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 7453151213295266594824) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 8707800044979138199594) (lf 121508719730837)) (node (lf 1564847) (lf 981877083783659560) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 828739303625916428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 846751504521461768) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 7231790286609372577804) (lf 1597573)) (node (lf 1564833) (lf 117658683621420) (lf 108864268189756) (lf 1564833)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 12819005460) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5033517067) (lf 3473729) (lf 7453376395475658784780) (lf 5033517067)) (node (lf 57728185999399) (lf 138549404860492) (lf 8560280139982768406578) (lf 57728185999399)) (node (lf 59929625468941) (lf 7822257252446690033710) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 13154115652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3178857) (lf 909808496374530068) (lf 79724190736521)) (node (lf 12550856883) (lf 7896134284241535614992) (lf 1044943972986585158) (lf 12550856883)) (node (lf 6241820741) (lf 14362001484) (lf 6241820741) (lf 6241820741)) (node (lf 8121147479) (lf 1044946171204460618) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 1116982327450206224) (lf 1044950569250865188) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 1135039055815114776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043788) (lf 9298276037806919712880) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224522429) (lf 6272640657369000624136) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 6272640659568023879692) (lf 1409392645)) (node (lf 12953329821) (lf 1116999921649516590) (lf 115462009143366) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 837765192095219756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 1044916484390510612) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42333143932939) (lf 3195211) (lf 801722100888141844) (lf 42333143932939)) (node (lf 127555698237576) (lf 1135024766928781398) (lf 909828287583830072) (lf 127555698237576)) (node (lf 1071971074416656526) (lf 9150449851752004452406) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194287) (lf 1564788) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3178869) (lf 11408850980) (lf 3422724115)) (node (lf 31339772796967) (lf 819747494782369816) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960574963860) (lf 119861129461846) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147497) (lf 1044956066809110620) (lf 8121147497) (lf 8121147497))) (node (node (lf 14698111123) (lf 113262784528408) (lf 114360350015526) (lf 14698111123)) (node (lf 35738222026781) (lf 864776895462899740) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248788689) (lf 828737104602660872) (lf 17248788689) (lf 17248788689)) (node (lf 115457138689183988937637950) (lf 103363220307976) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 111060070252556) (lf 4765048839)) (node (lf 10773348923201055662114) (lf 1135009371618508858) (lf 120960372670546) (lf 10773348923201055662114)) (node (lf 99740291233317385855918146) (lf 1135009369000722476) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465768) (lf 115461539381284) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 79174300680324) (lf 3195219) (lf 108861583835156) (lf 79174300680324)) (node (lf 1053944578863022218) (lf 7084252365015470014480) (lf 7453376421863937851452) (lf 1053944578863022218)) (node (lf 131955422773392) (lf 7822284280641524072506) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192074449) (lf 105015709433912) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 3408255) (lf 950308) (lf 1220629)) (node (lf 7010591510958326464662) (lf 12214255640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 963886874261880908) (lf 5839167513) (lf 5839167513)) (node (lf 140754200363192) (lf 8117197971152999383048) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 85837127663781805736230924) (lf 10940022812) (lf 111062083518506) (lf 85837127663781805736230924)) (node (lf 16980123837) (lf 9150512887853136592924) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 1062954524547579912) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 801715508247674888) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740061023700435124228) (lf 3359031) (lf 8560117989505461846028) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 14631329882) (lf 7748524321546269409330) (lf 100617059377319)) (node (lf 44535388921869) (lf 113254932774956) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 801734198536060970) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3178845) (lf 7231952420594004721684) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 837748700628860944) (lf 8707773037675025088580) (lf 11142328850567594852390)) (node (lf 8929206034056162730178) (lf 136352327729216) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 107764958265412) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 107212047745040) (lf 1062952873400696868) (lf 1237015)) (node (lf 11511308765289750265880) (lf 16643981336) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138003542139035) (lf 8855401038958056620110) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 8707529810309797806088) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 11275624488) (lf 114361155321906) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 95668786282536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 891789698409218060) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 8560181037701221892104) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3457287) (lf 909801899304763400) (lf 90117)) (node (lf 270351) (lf 100066497314860) (lf 103366441533496) (lf 270351)) (node (lf 869299194305118368) (lf 8855256902879259574312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 945832893937762316) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 3277113) (lf 7453331359479384997900) (lf 92918464454789)) (node (lf 100617059360903) (lf 16913031292) (lf 7748542335944778924082) (lf 100617059360903)) (node (lf 51132458688525) (lf 138546787221548) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478797) (lf 909820589593149482) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 8560136008302017871892) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 116557896908816) (lf 8707809066472044118084) (lf 131403384938639)) (node (lf 1744981) (lf 1116998268757835840) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 990900776048754758) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 864780748316999696) (lf 1062957271447273508) (lf 5838659603)) (node (lf 106115288719529) (lf 119852807847960) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 9298140911126400680014) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 801715503818375176) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204363) (lf 3391763) (lf 747674506507878412) (lf 1204363)) (node (lf 1564823) (lf 131954482479148) (lf 127555966140476) (lf 1564823)) (node (lf 11953868503918561476612) (lf 119858042454056) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3195205) (lf 909804098328018956) (lf 13624254603)) (node (lf 57728185999369) (lf 1080977171206242382) (lf 7453367412465659838520) (lf 57728185999369)) (node (lf 61028197556295) (lf 117659421818926) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554371817700) (lf 13959299135) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114909770817677) (lf 3244397) (lf 8117513229723985657876) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 9150539902853831098384) (lf 1062960570519355466) (lf 8929061901273685835922)) (node (lf 7852433429) (lf 116562057658446) (lf 7852433429) (lf 7852433429)) (node (lf 16712130791) (lf 945870277333106768) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 107212852920344) (lf 127551134302244) (lf 84626873552489231146975240)) (node (lf 103916399583387) (lf 10469343260) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 666607515869544456) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 8707610875103090622472) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 6567806579146423091212) (lf 4630814725)) (node (lf 1335331) (lf 13087719478) (lf 114362765934666) (lf 1335331)) (node (lf 127008023109831) (lf 1135002771930857516) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1564708) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957888517) (lf 3391821) (lf 990873288056274964) (lf 24740957888517)) (node (lf 58827831877675) (lf 1117024662070427760) (lf 945857084602859576) (lf 58827831877675)) (node (lf 44535523155985) (lf 136351656640566) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 1044932977064927282) (lf 16040714415) (lf 16040714415))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 11945787428) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 1080956277062172696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 136354072559706) (lf 5839151175) (lf 5839151175)) (node (lf 66528306077753) (lf 127556167565416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 131954482479128) (lf 7231970444888118886438) (lf 1286173)) (node (lf 35738221912093) (lf 116558702215196) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752254009504) (lf 891787499385962504) (lf 140752254009504) (lf 140752254009504)) (node (lf 2056439) (lf 115457848393736) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 129751768203276) (lf 13355786375)) (node (lf 30239724216359) (lf 981890282822516800) (lf 129757136912476) (lf 30239724216359)) (node (lf 129207314800843) (lf 981890277923356716) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 129755190755364) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154255887) (lf 3178841) (lf 127553281785876) (lf 3154255887)) (node (lf 33538124898317) (lf 7084306408210998558736) (lf 8707773033276978577468) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 131953878499386) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445818464107210014928) (lf 945859282216828988) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981044251920580612) (lf 10939293740) (lf 990889780730806308) (lf 10182981044251920580612)) (node (lf 1515577) (lf 12885426200) (lf 1515577) (lf 1515577)) (node (lf 1549304248285167640) (lf 981902372551442508) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8255135803) (lf 6124985639985762959368) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 927848736091652124) (lf 11409457194) (lf 88521223348365)) (node (lf 532543) (lf 783718697226567720) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 105012755988492) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 8707691939896383438856) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 990866692597579784) (lf 155659)) (node (lf 188431) (lf 1597484) (lf 114361557975096) (lf 188431)) (node (lf 1153027620231119008) (lf 102265856147496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 1062926485121916940) (lf 15638241477) (lf 15638241477))) (node (node (lf 92368171745412) (lf 3473723) (lf 7453367388276404027404) (lf 92368171745412)) (node (lf 8486322021408760414342) (lf 116561319460940) (lf 7748569357542543196210) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 1080980466318344236) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1044928579018416170) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 18143082815497) (lf 3228003) (lf 8707745989688981749780) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 136349106503696) (lf 8707908145663846449220) (lf 1071961176664227982)) (node (lf 5704933397) (lf 8855392024062220468288) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250681444) (lf 1062958376529264710) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 927831143100301328) (lf 1044946171204288548) (lf 12282159239)) (node (lf 16711688377) (lf 954876376337989656) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 8855401042256591503444) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 891787497707962376) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3277077) (lf 846753699786424332) (lf 1597587)) (node (lf 2214830105) (lf 138551552344108) (lf 111063828348996) (lf 2214830105)) (node (lf 125908377182341) (lf 1080956277062467624) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 936853735786283028) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3342661) (lf 8707809035685718540300) (lf 13624369291)) (node (lf 128104447402121) (lf 963886881576763476) (lf 8560172056890246201400) (lf 128104447402121)) (node (lf 131405666967755) (lf 954858784151928878) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 14093639762) (lf 7584211023) (lf 7584211023))) (node (node (lf 936828446616682632) (lf 3285391) (lf 1044916485195890708) (lf 936828446616682632)) (node (lf 12685090965) (lf 756690501989793816) (lf 1044949470544724048) (lf 12685090965)) (node (lf 64327135043605) (lf 136353267253326) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 990907379560972370) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 102265520603160) (lf 6789167522324991524902) (lf 3959644179)) (node (lf 138001260044443) (lf 7084369465202851627036) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832803997) (lf 74773166325768) (lf 14832803997) (lf 14832803997)) (node (lf 1056879) (lf 6936741458422261956616) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 8707628891700623392780) (lf 10000375941)) (node (lf 417827) (lf 102265520750650) (lf 129755928952906) (lf 417827)) (node (lf 1035941177349128326) (lf 954863182198259756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 107764957872164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81000834017453136398098442) (lf 3490127) (lf 91269397528596) (lf 81000834017453136398098442)) (node (lf 102816082649227) (lf 702640708586242064) (lf 1062950674914705464) (lf 102816082649227)) (node (lf 1513254010252525584) (lf 1116992771199696950) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 62129722695761) (lf 909828286174543928) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 3375485) (lf 13288128548) (lf 14161191059)) (node (lf 101717107957911) (lf 105557411594264) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 138555109113976) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 6124949611188743929864) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 756694358065217564) (lf 8560235097389424853030) (lf 51131384569877)) (node (lf 11658900736126696767532) (lf 136349911810076) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876647) (lf 945860934235734024) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 9127755784) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 8560090967907697573900) (lf 13355901063)) (node (lf 56627600613383) (lf 1335372) (lf 15838642284) (lf 56627600613383)) (node (lf 981897982089117834) (lf 13825065004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 12819152934) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239495) (lf 3293529) (lf 7453286327881157722132) (lf 3154239495)) (node (lf 59927477723173) (lf 864770297587662864) (lf 990895279899902012) (lf 59927477723173)) (node (lf 120410953392339) (lf 9150566947541339553850) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 909834883244310596) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525670547) (lf 138549404860483) (lf 891813885987192868) (lf 117108525670547)) (node (lf 31339772715033) (lf 1135012667535654936) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961242) (lf 1135026961187029068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 6789068426640514777096) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 1080953531236483100) (lf 8707709972986590625834) (lf 121506840682637)) (node (lf 1581247) (lf 92364077367336) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 12818939916) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 7453331357280361742344) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 666609713080860684) (lf 1138821)) (node (lf 1319067) (lf 113262784528428) (lf 129754720993336) (lf 1319067)) (node (lf 614467) (lf 7822284270745919422504) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 747678908379611156) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3375425) (lf 8560172032700990390284) (lf 2885787659)) (node (lf 22542605918217) (lf 131952334995532) (lf 8117513246216660074546) (lf 22542605918217)) (node (lf 59929625468997) (lf 1117024657037197356) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 12819300408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389081661512728588) (lf 3424615) (lf 7748542319452104507412) (lf 10035389081661512728588)) (node (lf 11289920815357227327522) (lf 981863889644388368) (lf 8560235114981610897478) (lf 11289920815357227327522)) (node (lf 64327135158341) (lf 9298276011418640646208) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 945866985240674378) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13745439023113) (lf 963877532305375248) (lf 1062963868517138468) (lf 13745439023113)) (node (lf 33539064487979) (lf 1080980466318344216) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 9150666042126304673878) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067049149) (lf 1044909887320260616) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1044912086343516172) (lf 1409359877)) (node (lf 4362346521) (lf 927848737299611694) (lf 127556503011396) (lf 4362346521)) (node (lf 1026937276495052932) (lf 9150539916047970631720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 990896931314827284) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 15944059559947) (lf 3293511) (lf 1044912087149379596) (lf 15944059559947)) (node (lf 127554691580040) (lf 981902379597906006) (lf 7674755362948341383224) (lf 127554691580040)) (node (lf 113813078204559) (lf 864791189114060854) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 15570108511) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3482023) (lf 909818389160312868) (lf 1204243)) (node (lf 12617924756) (lf 954848888546885656) (lf 1062977063193772136) (lf 12617924756)) (node (lf 121510330671253) (lf 131955623329876) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150697582724241866934) (lf 1062964973599031378) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 1597464) (lf 107763280150566) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 7822257242551085383708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 9127583752) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 8707628889501600137224) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3211559) (lf 103363488743436) (lf 1105927)) (node (lf 24741763391493) (lf 1080966176089964602) (lf 127557308317776) (lf 24741763391493)) (node (lf 50033081294923) (lf 102259682132012) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063144) (lf 111063492804644) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86321394720901) (lf 3293521) (lf 101165002326036) (lf 86321394720901)) (node (lf 837765199679471754) (lf 9663873040) (lf 8117450201319434911804) (lf 837765199679471754)) (node (lf 16174948559) (lf 9150666024534118629430) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323209296) (lf 1044940129259290680) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161240211) (lf 3539325) (lf 14764703780) (lf 14161240211)) (node (lf 100617327796375) (lf 136347495268376) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254360244374) (lf 1080977167783411788) (lf 135254360244374) (lf 135254360244374)) (node (lf 140754200477880) (lf 7231754255613330292744) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127663781805736280084) (lf 878301993364799516) (lf 103365502009386) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 981870486714155036) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 1044909887320481800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 7748434226463977652232) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 7674674273965792755724) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 14228676692) (lf 7305793456577180106802) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 16107044908) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 1062940778773078054) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3473755) (lf 8560090972305744085012) (lf 9731956871)) (node (lf 11068532865973856059404) (lf 7084369458605781860368) (lf 891820486144081988) (lf 11068532865973856059404)) (node (lf 120410819158163) (lf 117660629778496) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255348851) (lf 1044942878508122180) (lf 8255348851) (lf 8255348851))) (node (node (lf 14295474325) (lf 878287698908119056) (lf 1044936275599491108) (lf 14295474325)) (node (lf 66524816023593) (lf 14362001432) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 8043735292514105196622) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 7674512142180183867400) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 101167015591986) (lf 121508719730829)) (node (lf 1581121) (lf 1080956277062205480) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 846753702135431180) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 7453151215494289850380) (lf 1138823)) (node (lf 1269911) (lf 117660831105068) (lf 111063291478076) (lf 1269911)) (node (lf 1663171) (lf 11274911784) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 9932890132) (lf 16040927463) (lf 16040927463))) (node (node (lf 80396297311661228071944203) (lf 3506497) (lf 8560181039900245147660) (lf 80396297311661228071944203)) (node (lf 57727112241161) (lf 138551552344140) (lf 990889782341763122) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 105564793733166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416036) (lf 13289119814) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059469) (lf 3211625) (lf 8117504222524730900500) (lf 114908697059469)) (node (lf 12282388627) (lf 8043708236831480463376) (lf 8707800062571324244042) (lf 12282388627)) (node (lf 7852499029) (lf 14630469708) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 1062960575552520266) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893641) (lf 1116999919636250640) (lf 115456506216484) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 756690502258327580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839352759550854397980) (lf 12818571300) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 139104127525053) (lf 91268592222216) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 91268860657676) (lf 2483134469)) (node (lf 1319069) (lf 1135014320159031342) (lf 120959567364166) (lf 1319069)) (node (lf 12027664488512300269574) (lf 864786790262095916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 1062954525352886292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 15944059559941) (lf 3244363) (lf 891794094777729044) (lf 15944059559941)) (node (lf 1400875) (lf 1080983768276009050) (lf 8707800052675719594040) (lf 1400875)) (node (lf 1071971074416623758) (lf 9298023804341949300790) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943823) (lf 950367) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3195253) (lf 801734195516096548) (lf 5570207763)) (node (lf 31339772796951) (lf 864783491727163416) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112082825364) (lf 131955757547606) (lf 117112082825364) (lf 117112082825364)) (node (lf 66528440295481) (lf 1062970471157170268) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 116561319460888) (lf 127554489745446) (lf 12550627467)) (node (lf 68723839311931) (lf 7822284264148849655836) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832771233) (lf 860290892048072712) (lf 14832771233) (lf 14832771233)) (node (lf 2105595) (lf 107761266884616) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79187223900077411688054791) (lf 3244331) (lf 114358605185036) (lf 79187223900077411688054791)) (node (lf 88255274378863047984037892) (lf 13087801408) (lf 127557442535506) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 12885426220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621449384) (lf 115455096930340) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 85771571798154) (lf 3227987) (lf 111060607123476) (lf 85771571798154)) (node (lf 8633913991695749628042) (lf 85771570872336) (lf 8560181066288524214332) (lf 8633913991695749628042)) (node (lf 1728595) (lf 12482871354) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 882808887433527356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190542357) (lf 3473791) (lf 891810587452260388) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 100060658843672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885273) (lf 981901273039798348) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 13087506460) (lf 114360618450986) (lf 86322065875085)) (node (lf 139101174472861) (lf 9150539909450900865052) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 7231952413996934955016) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 8707691942095406694412) (lf 9740061028098481635332)) (node (lf 96218610196615) (lf 16107462768) (lf 8117459203021131530290) (lf 96218610196615)) (node (lf 51132458688581) (lf 116553870311468) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 828755796300333098) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3244381) (lf 7674674278363839266836) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 105562780467216) (lf 909834884653596740) (lf 11142328850567594852366)) (node (lf 8043744303020015894674) (lf 138551351017536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 909835982755938374) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 878297594512916496) (lf 909834881834975268) (lf 1677910035)) (node (lf 11511308769138242289688) (lf 16912449560) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 990912328639266970) (lf 9150548944137946316878) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727732084845) (lf 666607519426314248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615939724) (lf 927833893154439208) (lf 115460666966066) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 8855220874082240544808) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 909832137485139980) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 8707754990291166740488) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 8560226073697495678984) (lf 155653)) (node (lf 778273) (lf 102265520603180) (lf 107764488110136) (lf 778273)) (node (lf 1153027620231151800) (lf 9150404808059149271080) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 990868890211549196) (lf 7852564517) (lf 7852564517))) (node (node (lf 756683911430455428) (lf 3359035) (lf 7748479264659274694668) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 113260637044812) (lf 8117477217419641045042) (lf 6715398561535624495238)) (node (lf 59928551710733) (lf 954876376337989676) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478765) (lf 936842187357421610) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3514795) (lf 7453367392674450538516) (lf 1187857)) (node (lf 855780147877691534) (lf 117657408552976) (lf 945863681672626244) (lf 855780147877691534)) (node (lf 6241820755) (lf 1135012667535753280) (lf 6241820755) (lf 6241820755)) (node (lf 66528306159701) (lf 1044943972181000255) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659591) (lf 10939924496) (lf 107759924707364) (lf 5838659591)) (node (lf 136902151184567) (lf 131948912148504) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398294605) (lf 9150666037728258162766) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 828737101985251336) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335435) (lf 3424531) (lf 765688905285795852) (lf 1335435)) (node (lf 1564815) (lf 136350381572140) (lf 129754989428796) (lf 1564815)) (node (lf 11953940561512599404548) (lf 131952670539816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 891817739512496148) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3227973) (lf 8117504218126684389388) (lf 11476787339)) (node (lf 10920940896786378440712) (lf 1080977173353726030) (lf 7674728341350577111096) (lf 10920940896786378440712)) (node (lf 100949364644900102929465358) (lf 131953073193006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168868) (lf 13960208464) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 114909770817673) (lf 3260781) (lf 8707809040083765051412) (lf 114909770817673)) (node (lf 12685090995) (lf 8855401004873196158992) (lf 8560235120479169036368) (lf 12685090995)) (node (lf 64327672045637) (lf 117661569302606) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 990906273606893648) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 10939105304) (lf 129750157590564) (lf 1269787)) (node (lf 138001394393259) (lf 85767007600668) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 860268901815189512) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548160517701820) (lf 93467615510536) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 6936741460621285212172) (lf 9463472261)) (node (lf 303139) (lf 1116999922186387510) (lf 115462277578826) (lf 303139)) (node (lf 118211393151111) (lf 864791188308672556) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 778276) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3359055) (lf 1044916484390027284) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1135039058432458864) (lf 8707854095871248138296) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 138550679928886) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 1062947375842844722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3449251) (lf 12348489764) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1116985074618007576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151127) (lf 138553095848026) (lf 5839151127) (lf 5839151127)) (node (lf 8121131065) (lf 129755190820972) (lf 8121131065) (lf 8121131065))) (node (node (lf 18143888187405) (lf 136352529055768) (lf 8707745999584586399782) (lf 18143888187405)) (node (lf 68723839311917) (lf 117658213859356) (lf 68723839311917) (lf 68723839311917)) (node (lf 17181573280) (lf 909832137216704520) (lf 17181573280) (lf 17181573280)) (node (lf 2056431) (lf 120955406614536) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 9396191244) (lf 11208351879)) (node (lf 56628003282983) (lf 1080969474624847936) (lf 14764900444) (lf 56628003282983)) (node (lf 129206509461643) (lf 1116998268757737516) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 129749620613156) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3211609) (lf 129752305074196) (lf 5301739535)) (node (lf 59927477723179) (lf 92368640737296) (lf 8560226102284798001212) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 136351925076026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 1044938474623066172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981046450943836164) (lf 102265520676922) (lf 1044932977064558628) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 105558217064472) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1117010363385823308) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 6272559592575707807752) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638229) (lf 954870333855924252) (lf 6789203553321033809962) (lf 103914654638229)) (node (lf 516155) (lf 837761893560320040) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 76972189581324) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 828737106011947016) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 8707908112678497615880) (lf 286739)) (node (lf 778263) (lf 10939367468) (lf 115461069619256) (lf 778263)) (node (lf 1597507) (lf 9297996775047603634216) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 105012756643852) (lf 15906676933) (lf 15906676933))) (node (node (lf 92368641532038) (lf 3506491) (lf 7674728317161321299980) (lf 92368641532038)) (node (lf 8486322024707295297670) (lf 117653516156963) (lf 8117504239017405317170) (lf 8486322024707295297670)) (node (lf 59929625501773) (lf 1117009263874179116) (lf 59929625501773) (lf 59929625501773)) (node (lf 68726792233005) (lf 1062942977796333610) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 3260771) (lf 8560181044298291658772) (lf 44531361882121)) (node (lf 1466419) (lf 138548129792016) (lf 1044942873474957380) (lf 1466419)) (node (lf 51132995625029) (lf 9150539929242110165056) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681428) (lf 1062958370959122502) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642887) (lf 954852740864573456) (lf 1062960569982205988) (lf 14429642887)) (node (lf 16711622825) (lf 981897974504865816) (lf 16711622825) (lf 16711622825)) (node (lf 51133398229021) (lf 9150548947436481200212) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 909801896485879816) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 882782497342259212) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 11678277678) (lf 114362363281476) (lf 2214830097)) (node (lf 125358554259650) (lf 1116985074618302504) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266164902) (lf 936830092729516052) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3162439) (lf 945832895347048460) (lf 13624500363)) (node (lf 128105521160329) (lf 981901280086278228) (lf 8707746009480191049784) (lf 128105521160329)) (node (lf 114912858300559) (lf 7084387493895012302902) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 14765514844) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233932) (lf 3375473) (lf 1062930883705405460) (lf 936836693155233932)) (node (lf 103366442500244) (lf 819740897712504856) (lf 990907374527807570) (lf 103366442500244)) (node (lf 121510330785989) (lf 138552290541646) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 107214866432024) (lf 97867675353126) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 9150404801462079504412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353181) (lf 747672311309844488) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 7305676339897124077576) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 765688910251900940) (lf 13221601413)) (node (lf 1368227) (lf 927843788759089210) (lf 13556940874) (lf 1368227)) (node (lf 1035945575395639430) (lf 1116992771199516716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 107758515421220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017453136196747268) (lf 3539279) (lf 93468420816916) (lf 81000834017453136196747268)) (node (lf 129205167055019) (lf 756683904919994384) (lf 7305793462074738245692) (lf 129205167055019)) (node (lf 12396716465226540220432) (lf 7822347328837284118582) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 111225898279995991999184976) (lf 945860937456959544) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 3391869) (lf 13556596772) (lf 12013723795)) (node (lf 135802102669491) (lf 360472) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360342726) (lf 954876376337989708) (lf 135254360342726) (lf 135254360342726)) (node (lf 141303956185273) (lf 6272523563778688778248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 878294296783290396) (lf 8707908129171172032550) (lf 51131384569869)) (node (lf 12953559227) (lf 138548935098396) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 945830694914506760) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 6936777487219280986120) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 6936804511016068513804) (lf 13356032135)) (node (lf 56628003266567) (lf 1597516) (lf 7231952437086679138354) (lf 56628003266567)) (node (lf 1053955576127045770) (lf 14227767340) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 882796792805621798) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 3342681) (lf 7674647256766074994708) (lf 5301723143)) (node (lf 59926403915789) (lf 9664036880) (lf 8707908141265799938108) (lf 59926403915789)) (node (lf 133605092925651) (lf 12885524544) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011597586640) (lf 936856481008582724) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14295408787) (lf 89619861536784) (lf 909828284765110308) (lf 14295408787)) (node (lf 66524279136297) (lf 622616) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 1117024657037197388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 6936642379230459625480) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 1080971123422527516) (lf 8560181056392919564330) (lf 103914386137229)) (node (lf 1564859) (lf 927833887449907240) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 9396019212) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 8560136001704948105224) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 81373255860236) (lf 1204357)) (node (lf 1319063) (lf 116559171977260) (lf 12348981304) (lf 1319063)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3408193) (lf 8707745985290935238668) (lf 5033271307)) (node (lf 57727112241189) (lf 131954482479180) (lf 8560235103986494619698) (lf 57727112241189)) (node (lf 51132458639373) (lf 1135043453861691436) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824868412175078228012) (lf 12819333180) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389081661512728584) (lf 3506535) (lf 8560199058696801173524) (lf 10035389081661512728584)) (node (lf 11289920813158002606098) (lf 1080943082922934288) (lf 8560280150977884684358) (lf 11289920813158002606098)) (node (lf 46734814781461) (lf 13825065036) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 981874338628845584) (lf 114356994572324) (lf 1677910025)) (node (lf 32439015923739) (lf 1117009263874179096) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 9298239994716249522262) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 1062924286098178056) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 1062926485121433612) (lf 2483101701)) (node (lf 4362346513) (lf 963877534318641198) (lf 129755526299716) (lf 4362346513)) (node (lf 56630687948871) (lf 9150666016837537234984) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 990873288258060308) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 24740152582155) (lf 3342663) (lf 1062926485658894348) (lf 24740152582155)) (node (lf 1044936279962468488) (lf 1080981571400237142) (lf 7748542339243313807416) (lf 1044936279962468488)) (node (lf 1071971074416656582) (lf 7822284278442500816950) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194343) (lf 15839256684) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 3506545) (lf 1044926379994693668) (lf 1543675923)) (node (lf 12617973908) (lf 1116978477548142616) (lf 12617973908) (lf 12617973908)) (node (lf 120960574963908) (lf 136353669906516) (lf 120960574963908) (lf 120960574963908)) (node (lf 2039929) (lf 1062964968028889170) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 10939367448) (lf 108862791794726) (lf 14698127515)) (node (lf 1548349) (lf 9150422815860589019164) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 860285394489851912) (lf 778327) (lf 778327)) (node (lf 974943) (lf 97865662087176) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 107761535320076) (lf 2617319431)) (node (lf 55528357437477) (lf 1116994973108994106) (lf 129756331606096) (lf 55528357437477)) (node (lf 58829174317131) (lf 954865381221548076) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080992019110461608) (lf 111057050353700) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 702640716170477700) (lf 3342673) (lf 103364025614356) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 79169937670160) (lf 8707746011679214305340) (lf 1053944579064422562)) (node (lf 14027448465) (lf 105565599039546) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 1062954527768805432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3359103) (lf 15570108452) (lf 14161436819)) (node (lf 135801968418983) (lf 11677319192) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 1117005965339246668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708339384) (lf 7305541231908302716936) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85837127663781805736280076) (lf 837759151358033948) (lf 107763548586026) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 1116978477548535836) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 1044940126038065160) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 8117369107938839773192) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79790579942186610048679940) (lf 3309875) (lf 7748461250260765179916) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 14362894422) (lf 7748515314347014651954) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 16643981356) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 12819185706) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3490139) (lf 801722105317441556) (lf 11745239183)) (node (lf 1433647) (lf 9150404794865009737744) (lf 7674755369545411149892) (lf 1433647)) (node (lf 133605361377491) (lf 119859653066816) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 1044942872669577284) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295408773) (lf 756694357259911184) (lf 1062950674377408548) (lf 14295408773)) (node (lf 66524816023577) (lf 14630469656) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 9298113889528636407886) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 8117233999950018412552) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 92369915838504) (lf 103366038880306) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 1116985074618040360) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 882782499154460684) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 8707745983091911983112) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8559955859918876213260) (lf 1204359)) (node (lf 1269903) (lf 119857706909740) (lf 114361826410556) (lf 1269903)) (node (lf 1728707) (lf 113260972589096) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 801722101760671764) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3522881) (lf 7674755338759085572108) (lf 9597722763)) (node (lf 31338833158153) (lf 954876383787122766) (lf 1044932977870307378) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 11677564974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416036) (lf 13288333382) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059465) (lf 3260777) (lf 8560226080294565445652) (lf 114908697059465)) (node (lf 16308953267) (lf 9150512881256066826256) (lf 8707809069770579001418) (lf 16308953267)) (node (lf 6241820693) (lf 16107044940) (lf 6241820693) (lf 6241820693)) (node (lf 7986896983) (lf 1062960569982378058) (lf 7986896983) (lf 7986896983))) (node (node (lf 3825410069) (lf 1134996725959720976) (lf 1044956066809085988) (lf 3825410069)) (node (lf 103916399648939) (lf 7084306414808068325404) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 108864469721158) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606910172) (lf 6567788562548890320904) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 6936723446222775697420) (lf 4630618117)) (node (lf 12953329809) (lf 837769597188259894) (lf 127556637229126) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 11677319212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 1062930883168428052) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 24740957921293) (lf 3260747) (lf 909808493555646484) (lf 24740957921293)) (node (lf 32438747504683) (lf 1080983770423492698) (lf 8117513249515194957880) (lf 32438747504683)) (node (lf 1071970524325265550) (lf 12214435894) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943791) (lf 882803389875388466) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422740499) (lf 3277173) (lf 846770192460890148) (lf 3422740499)) (node (lf 31339772698647) (lf 11274616856) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 136353804124246) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926621122665) (lf 1062970465587028060) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111115) (lf 117658683621400) (lf 129753513033766) (lf 14698111115)) (node (lf 33539064438813) (lf 9150449837458353291292) (lf 33539064438813) (lf 33539064438813)) (node (lf 17181671632) (lf 882810539452432392) (lf 17181671632) (lf 17181671632)) (node (lf 2105591) (lf 108860778528776) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 115458116829196) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 105564055633984) (lf 129756465823826) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 105558217064492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 120952655151140) (lf 1925227) (lf 1925227))) (node (node (lf 85771370446980) (lf 3277139) (lf 114359142055956) (lf 85771370446980)) (node (lf 33538124898341) (lf 7822122127965194256400) (lf 8707755018878469062716) (lf 33538124898341)) (node (lf 50033618231379) (lf 113262180548666) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057856721) (lf 891817742196850748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 909824986230177828) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 1080963973643681816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 1080980466318344268) (lf 8120868889) (lf 8120868889)) (node (lf 8389615731) (lf 8707493781512778776584) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230805) (lf 89620667269148) (lf 120957688315946) (lf 121506572230805)) (node (lf 16980091037) (lf 9298113862040845713436) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 105012488208392) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 7674674271766769500168) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740061028098951421958) (lf 3506487) (lf 828739305035202572) (lf 9740061028098951421958)) (node (lf 127005338443943) (lf 16107724912) (lf 8560181060790966075442) (lf 127005338443943)) (node (lf 59928551710789) (lf 119852807847980) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 846770194809847850) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 3277149) (lf 7748461254658811691028) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 9150449830861283524624) (lf 8117504248913009967172) (lf 11142328850567594819598)) (node (lf 8929188018558074372242) (lf 954868679756578880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 945864786217418822) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 819744752043212816) (lf 945863679390810148) (lf 1677910023)) (node (lf 12953526455) (lf 113254932774936) (lf 12953526455) (lf 12953526455)) (node (lf 1126020867820241050) (lf 9298122896727891165262) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329366109) (lf 747672307484622856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414155484147122316) (lf 1080956280485314600) (lf 127555295051826) (lf 8117414155484147122316)) (node (lf 11806492703664705568800) (lf 7084369471799921393704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 909804096918732812) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 7748542312855034740744) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 8560235080896750436360) (lf 90119)) (node (lf 221199) (lf 105564055535660) (lf 108863999754296) (lf 221199)) (node (lf 9445602264933595545760) (lf 9297978760649094119464) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 1044940126306500620) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174032212100) (lf 3391803) (lf 8707709956493916209164) (lf 79174032212100)) (node (lf 8486322024707362447522) (lf 113262784528460) (lf 8560199075189475590194) (lf 8486322024707362447522)) (node (lf 51132727140421) (lf 963883575726948396) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930637) (lf 945849386612178986) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3162467) (lf 7748515297854340235284) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 119856431841296) (lf 8707854102468317904964) (lf 1071961176664260774)) (node (lf 5704933445) (lf 8043708263219759530048) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867093) (lf 1044943978019749958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 13087408144) (lf 1044943972181000228) (lf 12282159251)) (node (lf 136901614297257) (lf 136347495530520) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 9298239990318203011150) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 846751500763168776) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3490067) (lf 9395535884) (lf 1597579)) (node (lf 855771900466610318) (lf 136352529055788) (lf 12617416764) (lf 855771900466610318)) (node (lf 11953940565910645915652) (lf 136350717116456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 891794096455729172) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3260741) (lf 8707800028486463782924) (lf 13624270987)) (node (lf 101716168335497) (lf 1135020366734786638) (lf 7748515317645549535288) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 136351119769646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 13959422032) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 3309933) (lf 990873289667346452) (lf 720655664502898824)) (node (lf 12416606357) (lf 9150548910053085855760) (lf 8560280156475442823248) (lf 12416606357)) (node (lf 51132995510293) (lf 119860592590926) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 1044949469739343952) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 13086588952) (lf 93469628776486) (lf 3959660571)) (node (lf 102816351084699) (lf 954848888547016732) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 666607518017028104) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060608667254972) (lf 6567806576947399835656) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 7453250294686092181516) (lf 10000343173)) (node (lf 319523) (lf 1135007172595253302) (lf 120959835799626) (lf 319523)) (node (lf 1035945575865442498) (lf 12214255660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 105015306240036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 3408207) (lf 1062930883167944724) (lf 81000833945388945089052676)) (node (lf 90068884532266470469812234) (lf 1135043456478969976) (lf 990893080876646456) (lf 90068884532266470469812234)) (node (lf 62127843418129) (lf 954863182198439990) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 105015306780722) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3187075) (lf 12616957988) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1134999473395925016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 136355548954736) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034793) (lf 5460866824533992112136) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537050976269) (lf 138549404860440) (lf 7748542329347709157414) (lf 33537050976269)) (node (lf 68723839311901) (lf 119857237147676) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 909801897895477256) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 127552476479496) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 6789203536828359393292) (lf 13355835527)) (node (lf 30239321546759) (lf 1116999922857476160) (lf 129757942218856) (lf 30239321546759)) (node (lf 129207314768011) (lf 1135012667535654956) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 12818743332) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239499) (lf 3227993) (lf 9933062164) (lf 3154239499)) (node (lf 59926403964941) (lf 7822176171160722800656) (lf 945859283626115132) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 138550948364346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1085498367919587536) (lf 1062952873400983612) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981046451145187332) (lf 105564055560256) (lf 97864319909924) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 1080969471201902616) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 1135024762163740748) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 81372987424776) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682645) (lf 963877533110681628) (lf 8117369126630537445418) (lf 121506840682645)) (node (lf 516151) (lf 864783491727196200) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 860280996711710732) (lf 1990891) (lf 1990891)) (node (lf 2105593) (lf 7231970428395444469768) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440907) (lf 1044909888126124040) (lf 77978150488493595035746308)) (node (lf 778255) (lf 13086851116) (lf 120958627840056) (lf 778255)) (node (lf 565315) (lf 105564391079976) (lf 565315) (lf 565315)) (node (lf 129757943210180) (lf 105013292859412) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 92368641532036) (lf 3277117) (lf 7748515293456293724172) (lf 92368641532036)) (node (lf 1384489) (lf 117660831105100) (lf 8560226096787239862322) (lf 1384489)) (node (lf 51132727140365) (lf 1135023662652096556) (lf 51132727140365) (lf 51132727140365)) (node (lf 110016824881924623630630988) (lf 105014769909802) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 8707754996888236507156) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 954842291477512208) (lf 1062957271984472132) (lf 32439284424723)) (node (lf 64327672045651) (lf 9298113881832055013440) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 108864469893190) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 954870333050617872) (lf 111058459639844) (lf 14429905047)) (node (lf 1116998273120780456) (lf 1117005965339246616) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605853) (lf 9298276022413756923988) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 936823494652755976) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3326229) (lf 909804095509135372) (lf 1089541)) (node (lf 4362346525) (lf 13087653934) (lf 115461874925636) (lf 4362346525)) (node (lf 116561454579844) (lf 1134999473396219944) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 945860935041040404) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 8707854071681992327180) (lf 7453250302387237781643)) (node (lf 101166412513416) (lf 1080980471888609364) (lf 882806689819557944) (lf 101166412513416)) (node (lf 131405666967751) (lf 7822257256844736544822) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 14764728412) (lf 7449927727) (lf 7449927727))) (node (node (lf 936836693155233928) (lf 3408241) (lf 11140382756) (lf 936836693155233928)) (node (lf 12617973938) (lf 864776894657298456) (lf 1044950570056351826) (lf 12617973938)) (node (lf 121510330785941) (lf 117661971955796) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 1044950575089516626) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 107215269134360) (lf 101166210285606) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 102265050841116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 860280996443275272) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 7453250292487068925960) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 97865930522636) (lf 13221666949)) (node (lf 1400995) (lf 963872585778118714) (lf 115462680232016) (lf 1400995)) (node (lf 8486466157489704943750) (lf 864793387331960876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 108864469516324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017453136398098436) (lf 3211601) (lf 6567806583544469602324) (lf 81000834017453136398098436)) (node (lf 129204361715851) (lf 819734300642705424) (lf 7453367414664683094076) (lf 129204361715851)) (node (lf 1513271052884099088) (lf 9150512902146787754038) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242088) (lf 945857083193573432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3416479) (lf 13959299108) (lf 14161207443)) (node (lf 101717107859607) (lf 5100634136) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211594469526) (lf 963883575726948428) (lf 118211594469526) (lf 118211594469526)) (node (lf 140754200477928) (lf 76974940848136) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 85835946946058649289785356) (lf 89620667007004) (lf 97867943788586) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 954848888547278876) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 990896930509520904) (lf 942187) (lf 942187)) (node (lf 1153058960071049406) (lf 7305712368694143107080) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1122313) (lf 3522863) (lf 7231952416195958210572) (lf 1122313)) (node (lf 56628540137479) (lf 13826023502) (lf 7305739413381651562546) (lf 56628540137479)) (node (lf 1053962173196812426) (lf 14362001452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 945847187588923430) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3359067) (lf 7748434233061047418900) (lf 5301985295)) (node (lf 59927477723149) (lf 954842291477250064) (lf 1062952873937961020) (lf 59927477723149)) (node (lf 118211795902611) (lf 113262583201856) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 107212047581200) (lf 945857082320945188) (lf 10537312389)) (node (lf 66524279136281) (lf 13825064984) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 1135039055815114828) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7305577260705321746440) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 8560226092389193351210) (lf 121506572181645)) (node (lf 1564855) (lf 954855485616783400) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 860285394758287372) (lf 1990819) (lf 1990819)) (node (lf 2105537) (lf 8707709954294892953608) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 6789068428839538032652) (lf 1335429)) (node (lf 1319055) (lf 116561319460908) (lf 107764756545596) (lf 1319055)) (node (lf 1614019) (lf 9150449844055423057960) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 765693306889125908) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885902347) (lf 3440961) (lf 882782500563746828) (lf 2885902347)) (node (lf 31338833174537) (lf 136352529055820) (lf 945853786067976242) (lf 31338833174537)) (node (lf 59928551661581) (lf 7822239238048180518958) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 13154902084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389081661512712200) (lf 3539303) (lf 8707773011286746021908) (lf 10035389081661512712200)) (node (lf 11289920815357025861650) (lf 1116971880478769168) (lf 8707908146763358076998) (lf 11289920815357025861650)) (node (lf 64327135158293) (lf 14227767372) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 990902975072010314) (lf 8121147495) (lf 8121147495))) (node (node (lf 31338296188949) (lf 1080953530431176720) (lf 990907372917112868) (lf 31338296188949)) (node (lf 94902964506261946789871642) (lf 1117024657037197336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718491165) (lf 9298276023513268551766) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 74774575611912) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 76973598867468) (lf 4630585349)) (node (lf 10805813393) (lf 981891932828155950) (lf 13154287684) (lf 10805813393)) (node (lf 56630687883271) (lf 9298239969427482083368) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 1044940126843371540) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957888523) (lf 3162443) (lf 9932406804) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 1117010368419266646) (lf 8707773031077955321912) (lf 1044936279962468488)) (node (lf 936862535504150670) (lf 8855301946572114755638) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 15838576735) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3539313) (lf 1062940778772611108) (lf 1812111379)) (node (lf 1499191) (lf 92361929850904) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 138552693194836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440393833) (lf 115461539659858) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 13086851096) (lf 111061815083046) (lf 12550627475)) (node (lf 35738222026797) (lf 105563585773596) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 860288693024784392) (lf 778319) (lf 778319)) (node (lf 909407) (lf 101164197019656) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 108861046964236) (lf 4764803079)) (node (lf 10773096719422698307588) (lf 1116999922454822970) (lf 13959594064) (lf 10773096719422698307588)) (node (lf 50032947060747) (lf 1080966172666970156) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117020816129425576) (lf 114355585286180) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 702640716170477700) (lf 3162451) (lf 107762072190996) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 1116971880478343184) (lf 882808888842813500) (lf 1053937981793255562)) (node (lf 16174948497) (lf 864793388137316410) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 1062950674377728056) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 15838576676) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 864791188308672536) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120885333) (lf 1135020364117164108) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315186360) (lf 7453115184498247565320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663780156267462668) (lf 864780749122306076) (lf 108863060230186) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 8043708243428550230044) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1044909887320743944) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 8707664918298619166728) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9739988966106397196292) (lf 3326259) (lf 8117396131735627300876) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 14631067738) (lf 882803391284674610) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 16912449580) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 11409285162) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3539291) (lf 6936804515414115024916) (lf 13892722831)) (node (lf 25841409253391) (lf 102264245534736) (lf 7748542345840383574084) (lf 25841409253391)) (node (lf 120410953375891) (lf 131954281152576) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 1062957271447494724) (lf 7852679219) (lf 7852679219))) (node (node (lf 954848892909928580) (lf 89619861700624) (lf 882808885621522468) (lf 954848892909928580)) (node (lf 66524279021593) (lf 16107044888) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 8043744299713359953998) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 8559955857719852957704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 837761900606865448) (lf 107764085456946) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 1134999473395957800) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 891817738975625228) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 8707529812508821061644) (lf 1335431)) (node (lf 1564827) (lf 119859854393388) (lf 115461338054716) (lf 1564827)) (node (lf 1613893) (lf 116559507521576) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 801722103908155412) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3547567) (lf 7748542315054057996300) (lf 10403029131)) (node (lf 57728185999397) (lf 963883583041880142) (lf 1062947376379822130) (lf 57728185999397)) (node (lf 1695823) (lf 113261375242286) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 13557555274) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 88520417976457) (lf 3309929) (lf 8707800032884510294036) (lf 88520417976457)) (node (lf 12550824083) (lf 9298086833846011674640) (lf 945866980207509578) (lf 12550824083)) (node (lf 7852433477) (lf 16643981388) (lf 7852433477) (lf 7852433477)) (node (lf 7986798679) (lf 111063493148746) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797321) (lf 1135014318145765392) (lf 120954064437284) (lf 2214797321)) (node (lf 103916399648923) (lf 92369446043676) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 860264503768612872) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609606910140) (lf 6789149491433807593480) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 8560036924712169029644) (lf 2483200005)) (node (lf 1319057) (lf 864791194952532022) (lf 129755660517446) (lf 1319057)) (node (lf 12027736550504384708614) (lf 95662612267052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 105014769303588) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 42333143965709) (lf 3293515) (lf 936830091722522644) (lf 42333143965709)) (node (lf 58827026571307) (lf 1135026963804553306) (lf 8560235107285029503032) (lf 58827026571307)) (node (lf 1712209) (lf 116560447045686) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 891817741525762098) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3309941) (lf 936842186350477348) (lf 5570256915)) (node (lf 30239992635415) (lf 92364077334552) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574849172) (lf 138552827412566) (lf 120960574849172) (lf 120960574849172)) (node (lf 8658034805) (lf 1062977068226936936) (lf 8658034805) (lf 8658034805))) (node (node (lf 14698373275) (lf 117660831105048) (lf 801732000922091558) (lf 14698373275)) (node (lf 68723570860077) (lf 10469605404) (lf 68723570860077) (lf 68723570860077)) (node (lf 14765654176) (lf 882780300131205128) (lf 14765654176) (lf 14765654176)) (node (lf 2105583) (lf 111059801817096) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 120955675049996) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 107215269232704) (lf 14093811794) (lf 10773348923200854310916)) (node (lf 99740291233316286277107722) (lf 927847081589604396) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 127556167467044) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771571798148) (lf 3293523) (lf 115458653700116) (lf 85771571798148)) (node (lf 24741897609229) (lf 7895909104260166680592) (lf 7748542341442337062972) (lf 24741897609229)) (node (lf 63227757764691) (lf 116560715481146) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419347153) (lf 909830485197799484) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980732527781374738436) (lf 89619861889040) (lf 936846584397053988) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 1116992771199516696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189124053745748) (lf 1117009263874179148) (lf 189124053745748) (lf 189124053745748)) (node (lf 8389615707) (lf 630578722407284744) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 107212853313564) (lf 127554758180906) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 9150566931048665137180) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 860268902083624972) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 8117396129536604045320) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9740061028098951421956) (lf 3522871) (lf 7231970430594467725324) (lf 9740061028098951421956)) (node (lf 100616656707719) (lf 16643981347) (lf 891810590539431986) (lf 100616656707719)) (node (lf 42336231399437) (lf 131948912148524) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 882798991828877354) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706439) (lf 3293533) (lf 8117396136133673811988) (lf 13892706439)) (node (lf 96218744414351) (lf 9664299024) (lf 8707800059272789360708) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 963875879145537600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 990899676335603748) (lf 3691192343)) (node (lf 12416639145) (lf 116553870311448) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867820175514) (lf 8855419053356566134862) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727329366077) (lf 765686706262540296) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615890572) (lf 1080956277062393896) (lf 129754318340146) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 100066832859176) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 936825694683004940) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 8560199052099731406856) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p37574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce635a86b30be10db61b68b5716760da459c4b5786ea0dbc5fe436d86ee0db41b98b56a9031884329547f88fa125c8515127a24e4c2428a932ca8fb1ef43e1879c96d3103c0208163286e109a27ec70309f92d7e5b48b5ea8f7107420b853a997348dc873851524bd13f60aa84fc982f2de40398b0a980b106c33b85f0875f0fb41d7485f9122217a5b4cb6906e20d9c6024b69982e0dac65c4b5f96be2d141b28b68a8f3052c27f5477a8de51c2a3ac04702ee00740425473864600b416581bb076151c6030828aa8df18a431287ce862b092c18a546d85de409aa35c41d029613f2a34c76b075d519e3f18406a8cb107427e546396b20d945b15461923e202e481880aa8bf0d7c0c5808aa6eb0934310828690cf4dd4433545d81c60bf21d8c3ed0761516e1f6876b0761516633b80ad05b10c2e1f8830a88070fac11c840285cb410482982e520c5515e2fc863ca8ab0c1ca29c6c10d7a17c2211c40f084551461248093058d513e57f8bbf017a31a2a26d44d289e346458280c118dd513e2ad8bcb18ea031468f544d96da2b4c0608b4ca8972cd456b80bd16a551260d0819b202d102e3f7840aa88f17e421354459f6e04348285443a1a6066c7db54418f861eec3ab48bf8826199445f943ca87f00f4a1d543d84920264163543b8bfe10a2454c903115150e609d803f0a2e4e5446ed38f02c520b6481882c84bb181412288dd11ae24ac4a3884b127209741bb870ea86f22ac417c891105d50d62ef85e10eed4bd631592f4a8671354a18c0f7097150be1f587ef0482101aa16c7ef04821022a15c6ad07d2038c17d492f929a253c497542981ea04b2a13c7e30811509635686890da1508e3ea83f8a84308f4204541f881e12242ff8424a79f17f401a93cea83b17f43bf8694a8371804330824901264e94162941990b22112a0bc131105150569fb87dd0f9d504e11f9356a81b1fbca0654118e961d343e7540f8336148c0b1487181320b12098c94710e104ae09882170255503612085c4825303dc094540ba8161814300930ea817460c2fe9184a8130554280434387ce0d0a403c8071145501e01b8424a80b0d2497a5403814611aaa00c6a5005a06bc11353ff91264ff64ab8866a7f742dc14990ca906b253c41a53f98da64dd446253f78ece1d942f8535781ea04ba98dd14f23720a4c7e040df8cde1b1206dc0db0026037a144c24d05114bfe051846ca5eb09349ab509da4aa11f4921508da13a4bfc84692f4a13b427423f847d214d427698d849721394fd6339846d08d200943b685f0a7e70fac20553f1840e044a9f7c1a90ad94236242847d21194df6080937ca653028c23744f18eda13c42be52fda5fa4bfc24a90a6a5fb124c24c908ca14b4294994849725f94fb6304866b0d3d4fae025938300594fa63b181ad07314f9e1f687730d661f3a9f2c5ab0b8110c60278430a7c7090420541ff81ea08f409341fd83fa084c0ff53e18a5604e40b253df86e20dac65953dd8bf609729edc61700b210fa9ecd34327af01e49eac847100f252440353d3824202229e8c6b90dd14f3e12293cd85d6097a9e5c12101ad4f260e185b0a78f15943bc85b0a78b0914422825c8eb31dac3e747558eb21ef43aa53c383e603729e0c24504b94ef624893bca77f248c42453bd821a1b2c26653bb85424d0a9dcc77d09321a529dbc0310922043406453b58fe622829d9c79b0d414ec63be85290e214e96122803b27494ebe12282dd04bd4eb606a81db03c6089a9d5c8a51247250c49153a9823e03529d3c77f0e211fe63fc893d0e214e96176825ea7471cc40c7835c916f22dc4a388a0a7431b1c26c539f916e251c422539d804e004c218425b807a092416f860704b54e6e30180410a5610a29ccc6db0daa1f3a9cbc517027605929cac60504bd4e4e398818f0aa14e460b2938f909620ae495882aa71b0134218538b8d6e1ba29c4c6b90615023e05080d4811b023c008808c8ffb106c3fe46ed8c420aa41a7806905151b9e37387bf0dd94e1e32f84810d291ff633b80ad08d91fd62fb880710161fd43fe893b123e1c3c2e6863ca70b1dcc1d65383828e0514113538190e2251c49c537f882e1834218537d8d8612e29bdc417095210c42eb846ca6f30fc418447a78d8612f23d2c7a50f761e9a459c90311654dde3dc86d312aa4dd64ab892c915b251c45b47f38fe622b242cc94710b14dce45788b8a6e31204918536f923224e49b3536d8ff223729b5c61308794da631e891b8fea246a9b3c63d0b9a1c22439c7f910e522be3fa88aea6cb1d0483253638e8218f245fc45d117e2172429c94910a54d8620b860b08610c161f88304a6bf105c21848bf8ffa22fa428c94710a1216e4a1885aa6bb185431e481d92662072352c189031a00b2350c6a50bae1a829adc18b030e00b2204c3eb08114d6637486090dd54d5e036828a87f70f8c1fd53558102020c0165353817a043a9a8d04105da47829a7d02722ae0b9c89c534d85da41929a5c1b1036a11ba9a4d349256e125c9515349890a11fc9565347892e4b3a9a2c5250a1a4b0a9a1c24504b54d063e087bb03660eba99fc06500d2089a99ec04d08654cee283851922454ce620785210845404e99c933b006200d4809533ba6723d8401d8f46a67300cc01c803f1e914cde17782e520814cd617282eb2271) (ReplayFast.packedGroup 6 0x56c0e954e18f92154aa6fc22f29bb1f6c1fd54db903e226aa6cc0f526f1535e2d694c0a9ab039425254d3922a1b4aa68d2310916417aa67c045299b028c06e54cb89124152a64c7a907f524de44e8936a98f08fc2e054c586e20fd2a61c23f0b89530611d85c0a97f081c1cd54bd918a205aa5dc6b926f152e63619378a96f1ac417e54878c3e195a65cd4871971520e7dd851f1f9551de305842c9043045441086d2a8e74db4453546d92221fdaa2fc75f0ad524be4978788a8bb0a6c8aa545587d6102a413c8a9104d217e42f883aa88f08e49f9543f80ba017c113543b8ff6209aa1cc1130da220864108936a84b180ca5154238d6e1b8aa0dc75f1289503e0728114a80f45243019158a7eb418493382e723bd4fbe07c8304a7c71ae418353e192261e329eec25128e54f1630193c486070fc418153ad80964eb29b3c5f726cd0c261268308a7a70fbca2f53b987e251529d8c24d28ed4dbe2fb936ea75f00cca0753958fa650929b5c5fd27614d4e30293a6a5fb17f49dc50a5a5fa429299cc22d26a52d7e2d9948292bb125ca1f495b806e511a45fc099117d2566175946c92af0fa4a2e436d86da2d7a4aac3e32845253e1229438929b103ca1d494985da506a4a3c40f280d21c63328870928b16cc9f749438fd64f8a49ec41126d524ce01f9394926318149d7492b848a4f7248bc41b27e9241602093e0920701149e948f58fba1e8212bc24504ad0ff61f183fc85f70fa417d42c784920b1a164c24905910b1612482c488c3104c2304439882210e221fc411087d0d161f3834484eb091c13a4273848e09ca138c24704e109de123827685fb0fa417e445d882611721a3c3e7068d0d061f3834085f30fa417c4259848a096212fc24504bd0c5e12583168627092c18943f987c60fe21fbc3e307ed0fd61f183f4884b103c212489f80824ce2210c40f084110a6207842889cb1054272443b882210ea21ec41108791106208844089c3105427044e9882a13a2271c41509c515a62d985688adb16cc2b644a58b6e1292411c89f1045227644f889c90ff227c43f486f913e21ba410c89f104108464828210828724140a14837920a20da465c9051195224648288f4903f241440f400f9122003a427c891109d20564488814901b22444064877912221da3fdc9030ff523fe48188fe91d7240c47548d39206234a409c9031025237e48188de8fff24cc3ff4915926624c2464c933119121ae499886a90cb24cc4324909928a2422401c945100520064a788009227253c4a648f1929e23c2461c94f1185221e4a7888690c7253c431490b92ae242a407c957101d23be4ab88ee918b255c462488592ae221243cc95710f12446495893c91fb24ac47e48e9925623a2447c92b111d220e495888291f7250c47d48d19286234245dc943117520464a1881091cb252447248cf9292233a440c949110120fe4a3883e8fe3251c3f848d7928e235a3dcc95b0f71243e4ae87b8921b25643dc490b92aa1ee230cc9170c3124264898618920f245430c45d3921a174a421c90b0ba5210648485d2907f241c2e9483b9222174a413c90f0ba508464208210904b20fc108482390860842407c83b0421050e4138142900720940a148019046050a04dc80f0135016e400805a8fff200c02d400f8ffe003a3fdc7fb001d1fde3fb800e8fe31fc400753cd848a17f49e654b5809e14cc219439787ca0e5a1ccc3e507310e6e1f2839a8ad716cc2b544a78b6e129a22dc41308b5117e209845e88b3104c22c44e7882a139a99dc5212675525620b949497fb0fb45fe546787d6519a205c241081551c61269470a67b105c99e4c05849e3012a34c3ed28d151e620e9478a80b18aca02543d8cca50f2a01c41b280550263819408a653106c994539b881e4e6a9d2c60127494f9611d93e4a7d30f949f452ff88364bfa9edc41127b510c620b8430a71b105c9c6538987e24e229c2c3ed27090c1e1f8830685a7093c16942d7849e0b5a16ac24f05a910be20b842e8867105c219442d882e10b2238c41b08e111ae20d846a88d3106c234435b87de0d6a1afc3ef06bd0d861f7836089f3107427c43b387da0eca1d6c3ed07590a2e126828a850f0934143428d849a0a3216cc24f05b1140620e850089f7107427d4285849a0a12226c41908990d661f7835886bb0fbc1ae432384a20c8a16dc24f05b5113e20c844e8897106422544478832111a224c419089111b620d846c88df106c23744ff883a13fa202c3eb0809101e1f58406a697106c9a5549188325242a2cc24f28b14e8e1f793a2a96701349b046ed849a1bb2a58c6b90dd552be0978065051120c64a28830a95b0af489c4309850a0a2c3128308907b20f410854ab8082109aa54d437084d215e4a2885690f7251443d54a780ca089a9c0d3810629527ea4f870ea94b1ae437254a38e1e5286213949f915224faa4ec13916d1526e11c8408a93320b449f54978c5218843a854958c1a10caa49c6970d3217c2181c7cf0606089aa48c06d0c56113aa47c2510ed61d94191548d81fa03e40164427881e109aa45c5a90b8152268709221038e417aa43c5090a46147c8835463a90e518c59e836717fd518e1b89462a90f2d8c658836b181d13f620e84fca90b145c9804839913e20e2a41c1ad0ec613742b54bfd8ed60eb25abc6210cad)) (q (ReplayFast.packedGroup 6 0xf7ab40c19d02c559fe3a085230e1d59f63a0870eacf71de41ef56798782313ab3bc70f2ceb156c272567387da0fbcb38c1550e060c8ab37c66b0d3559b63059644a67b182c99e566b84ae204640880c8996f34441b78cb690df21bc48756698efe3252b33c3ed07e25972626cc6506ce3132b32c3ed07e254cab31c1632cc35264387492992520332408c8111091597e33b82daacbb0284169565b82c64e3c49556598c26015c21f5657807e058c9c793c0acab1f043e58756aca7184ca2b56518c3e1132b27c6f902821392b26c7c10f961d4ab25c25f2c931c3cb23c91110955916024935eac871bdc387564187de0fc4b1fc061050955be269956eac7b0f943b0890aac7721e444956398fb6544611a9510ac6f010c2109635aa3e4d0ab19c24f049a0c1ab18c7e50c9e1b92aa9c7012aa558be3b08788ac5b02fc11681d4ac571fac11f84d70b8558a62e096278f7a154ab12c7bf0b89588e11f84d72add588610b84b8ac3f19b434d555781de555ab0ec035053a1814b0dc07b2c334f549e05617900e108ab0ac7dd0ea5584e3f38752ac2303c4079802cac1f16acb01c7e72981536ea6d83fcabff069c3b08398ab370904acd55e38e5e0d82205c4d90b8907fe11e83eb01ea07fc2059379060a1efc20493f307ae0e24af1440b847a03d40ff80a12c0657e41f5840a92a7165c4a9440ba85a102c1eb83cd06fa57fab06c29d22a9582e3038426ac130e2c3f493f292a70f044a95607a2ae0a7c93356059f6e48441509144ac070c2c3df8409079a5482b00c6a50aa557fe16c85df0516004406e53eb8142093c9f555fd81420372afdc5d70ca157e61c4945483ff0fac0ff8389081557de1b7817f0e360d120ffc7ef03fd57d683082ed22a957ce82882ed228957c6af892c90e8a4ccaaf8c7410e924b2aaf7c0c520c557b60c78554a69b45649a6926aabd706bc0fa414f82a6053c11355e98d161a1c64a55e58092022a5ccc4eb0a992e165c28b990d162e225c2c68d0d122e120ffc23d01ea07fcaf2840927e60f341be95e906160184a3885df05b2004c04555e981ea0c04a9095e78026006c04555e5a6f20c143df86c127e60e241be9470a84f0f64a1355e386fa0c24af0c01100360372aefc2a90cad57760d995db87a207d2aecc23b0b5616fa1c1c3ef0706250aaebc7d50ebe162ca9755d587da06cc11355d383660ec2ae8c6c3020212eaae7c2df1c8557368a3905305be474aae5c3b72b930af4a8355c783ca4e0aae2c39b2b820feaae1c39b2b83221c44a55bf814256f633682d690cb1ab41db82bd05e6218443293fd11320bec10194dcab774ffc17d55b9857a0edc179886110ca4ff444c82fb0f560feaadbc0bd204d559e3b19592aa7f08b43e980bf2a7d196e48595668cb319642ea865aa7e308b440f883727e156d622684bcaad755ac08955b389d61542acfc6c32b3d56c61108360ab5f1fbc2e055ad8cea0b62ad5c75f0f1156a63509062ab2b56540e955a7808e021aad2c1810421568e0c78552ab435234185457b883a106c2bd559f82020c2aac9c2bd2856564c1cd559d8fa608b434480bd2871233641188ccab371fbc2e155998f761efc2bf821d0971565e41c81d4ab2b20dc4465593910e21a24a9c1a70ec2254c0ea408f8096023aac8c91b1081563e13c8307060a1f24110835ea9730404a5c558d902a22aaac5c91b114554d611d9534ab130134a4a555587da5552ac3c047287e00b2ac2c21d025d560e024842e8ad722440d4875f042215142b55581836a168c0fd509da13a48b2abfc23f0fc21712a9dd53b094955f60ad81d0aaf722442b6557987f60754abbc837113555d60728112aae7547c2135571a4aa0bac8a7553f8d0e54faa7dc7e129f555be3f585c4a9af1fb4a1054018fc2535a439c1af03624d520bec0d3280105ee0be817b062a21cc3fb556d835e06c40165427847a509aab5c81d104955a647888c6aacf24b436855658d2a24a640a8928aac71f541e29528aac3417c82a847b20b1557e46284a4aabb11fc91a555b8e521f3aaacc4532aaf1ac425255558ede0ebcaa9c6fd0f9d08e611c95518fda1022aa7c6b105f5553631e954b9236211aaa4d34b0979551e01e80ccaa8b018c0435543aa861254241922aaa8748c423f9246aa831dcc1d847a38ed216843d1553f81c61ab4a1c553d878e1f541fd553ba97a044aa9cc0e3022554de3e283b0aa6b1fac2e155338cda0b52a98c7d52a5f0feca96c7892a57244c44a5529846a0304a885527857a0e6aa92c0bd2a39548e026842eaa1b1f6ca865521860a0c2c35e82d8aa3f213c455551d81c60af4089942b27fa205aa8dc5a10b8154663b184530ad9129e07784a6aa2f1dd42c054d58d565352a8ac0e32a21544e02580d6aa230feca6d8112836f1dbc0db432181e604ba0dbc1b706420ecaa87c6ad2a1b537ca85c9370da153be34387d30b2e06a43af84530f1253bc2b649538f1220e641c8952aa130bb48245507835a1d8c1cd55058526043aa81c0610511540617091a6a7e34fc40ea54ff8c420a22a7ec60d085953ee11d85ad0b8553e611d85c4a9ef06d42bf54f58d561292a79c62b089953c60d4858f0ebe15b2a77c89112a153b630094eb85da4e94a74d3bf0d29539e3b093950d5a0af4a5fc92d27fa2214a5f82faa9cb06fc3ba857ea9c7) (q (ReplayFast.packedGroup 6 0xfc41428287003a332233fc043048a184c20793c1278a213442388a91236109c21296530c761c1433f883e89bf5acc1f683ef07e21f1c7a18e9109be007403083230bc20a1c77c8f0f1bba399c7a2828f006e3a249e044df9d223a5c1f683ef07e20a342f0832302920a1414796732d6638ec26f8e4f1dfa391c7124e3b9cc63ccc71d8e47808624ac28a957289bf0fb41f783f1051a178419180230c22177c142828f1c86103c12280431256211442688471d121fcc454891b1e3e54ec21384250c763a7c33f846d1d1e20fc24f84df08711f1e3e38eb09b9f028416d4a7f812603223e3ca7f1c863a5cb5980430f8e37647859641054e0a3c76a892b108e246c3a496528f8f1f1c74f8e471b9e198473a4dcf8f8e3a7cb6086ef0df2010c1f783f11d1e0a3c14282872c82371400d85df1b961fcc23788a10ade10942498dce9d1f391c02183ef07e25b146d78dcb05c24d0c42688a9084a109c24984970a06373c7478d9ead8b010c1f783f100c20a342ef8f1f268621344548ea9084a124c24b8ead2d1237aab60c7c70086103cac8824b108220ec457884f1b8a0a3c4954dc5ad660fbc1f88285050e5904029801b0bbe37046e2965f88da127c49e47c788a21f1ca9d5591ad660fbc1f886110c260a340308dc08f8f1f1c1f687cd07de0fc478f85df0cf20a3400d82d2aa7711f4021825f1e7f213445484249e3f0fb41f882e105aa39d253fca7f0542399a53fd6b314fd3c1eb598e9a9d8f10fc2ad807a9d1f15bc05184ff08de00742ef828c9d1300dc42688a9128e507c24b847d1d1138de01a8e369d13184c02b8845109a211c3f9880b123624f403d80790c7608c407286c92a75394e01a88451255391e1f683f11c1b19dc05682da94ff0fb41f88ef91e1e399c7a2804314fe3a3c71b8947092e11f47068f1f0146597a71bd6c5115529fe309805705c24d0c422884d108e1fcc405891b087e01ec2ad863c9013184c2088a7e833f39ac0cf85f30c1618341f883ef0baa0a1c146806107da175c00d85d9003a0c8c0298011101210ba53fc7f3107e24f43328661093e11b478d480987da0fc416d828f2d6620246ee8dd91b8237546d48daf1b6a198420886130e82091437b95910c792026b5996c10f96088c2a9850307da0fc416d828f0f9a1f0478388090dca29fc3a08eb89c67552c31d4a7f9cbe3d0c79f8e891d8200d417086f726862134425880b122201ec388855b0d0e34ea404c7c10f961d3c28183ed07de34f453f8ce51986150c7198e5f1e5e3b0401a85311c6e066c4044e3388220fb41f882db0c2618f448c87f3127a127c2368e331d8e3d1474783110cc220fa719c6130c7a247448896c91cb2394c7318e470a6214b42408dfb1c655b2630996c78c7a248442796b89e0f3c1c7278ebf1e1e00d437b96c38e821c3cb23892aad831f043e5874f0446154cb6396c11e0e5b0c78756c18f82086468c96c10a661702b63c7c10f961d3c6ee8dd52d871d0468f419f833e4d7c0248db084af199422e419f84ae39acb61819e970f2e1c681cd0319955b16427892aad875acc1f683ef07e210c49af842d002200540178503050a0a3414785e10c420c8cb608f071c4a393c75f8ddf8336377ab60c2190f82150c5b6819b1c5e14b42e056b78bbe11b2681c36706de340a0cfce6b07de0fc40cf8621051a3856008935e99931784191419f87de095c3e58e6b2d66088c2a983f11702067c0d096b7199210cc6ac80110aba5b041424cc98f9639acb5982230aa65adc5c08e1519925b061c68d6499930fbc3e58e6b2d66088c2a98cc907d633fc3e082190fb257dc43c889329164f941fc8d67078e2f42b5bc7c10f961d5c7698d6484af39acb5b842d04ae4d7a6fdc5f71bf55afe21f85cd09c95af69b688b0ad7717ecaa6892aad7300d4495565b8c0a4f029d0d3d5268538563e083ef0f960fac70a4e2b8b6e03bc1084809827201ec404882b02c52b3e567836915a138563a7838e9bbf04e4b2d42578a065acc1f683ef07e200440098015005e013c024804d050a0a3414785df0bc2184431082db0646377c12b8f071d0237047128e4f1d7e17ec16f81392686381e426882d0336058a12bc3ed07e20b6c12b8e371c5636947078e150bf6015c16f9343108a213442387f31016246c21e80790c7637de24f81052741095e1f683ef06460fc416d8df71b5236bc6ea8db505be17ec12b884b122237746fdc6f72cfd37de20883ed07de0c8c02b85030f821f2c3a78e071bee397c6fd8e669c0f1f043e5874f1d823b1c6fdc19b0e822de26fbc2450272378c49593c10c0a3d0a6f1c845109a1fc441680b902c9377e1f683f105b6381c6fb8d9f1bc6377c02b846d1256127c4228def8fe624f26f3c8df1099377e7038ddf1bee37bc6fd8d9f1bc6379c208824b0272015c04c892b0ff62132b5bc4bf0f825ad610c85c4ad670fbc1f896b18c5601b41464ed39da61d243a28f429da73b4c3a08ed8ad5f00fc0cc965aad5b0fbc1f896ab88d211acb54c5df2d4f006c14656a58cd64ca2b51c60b08615a863068430ad3f021cb4ec01b01ad5a6eabb81d2ad33068403d56978086181cb4756958c1652d2b49c095109a204c0665691809e14cc217568faae6097ab46c61308715a2e027842ead1315bc994568780c61132b42c84d105a5a02b41c79b03e6) (ReplayFast.packedGroup 6 0x1f641fe4c59878e31626e5c493129936ee25480a30ade11aa664d4a10e21065e0cb8e42904f59d40b14197832e181c3028ef8832f3a5c7178cc9032e37ac70c8eb1104e1cd475c96730a56010c06d8ea903861bd4b3093969b6b19843494827904e14542958db4995b008c00a80d8904f010cb398827195a36ec9e0884d105a036c0e1939702ce3b340cc8dcb1d0301140438e01803603626ddccad008604f413083ed07de36ec9e0884d105a05940e18cb5064617842ec8e811b6f0114b4f4cb5802a008c06b4cad9d3604f2413c3ef07d60e3c021828f104d065e7178e19027a3b4c14881051d2e010c71793c1109a212c416880b115224447608e01032e14846dd813d00860a44b4293c0832f59cc1f683ef07d614ac9cd8db71b9604ec37a939702c61c3c388819706de0dd465a83c1195936de29581211b6e1bbc38787351de536de295836307da0fbc1918db702663b7476a81629de70484022852b06c659cc12883ed07de0fac1b68081066a3b7476a8163026604ec1918f210bda11cc01680a31e253b5629581971da93b76295967307da0fbc9cb81651e4204cc244848706463ccc7958ed98bce17643cd86a29dab0ed41f683eb038632d4b3d8712996b59cc18683ed07de0fac1b78375195a32d40d3853d0b0607544198885073257fc37987109c0304f402182912782213441696731c0204ec28a96809da73a5c7178ed28e0b18243824ed39c3237ac75c80432ce63b5412f8ed31d513b56b338e751d260b741928e949da71bd428b813b1d8f2114426884b11ae20b448884e502c6156c3874ec180aa066403a4ebf8a2e1bd49d34e2f9d2e0c9c09e80431c5e250442793c11d370a447494e2f864e38bc75c87451d2538beb398e4f008604f47178291104d393e75c85131d5138be1938e4f0dde3b64717870e9d1f1a1ca1c4e81855e195a717c3272ce63b642898ecc999304f414a8e97008638bc193892b108e246c09e86150c5e3322717ce972ce63a047178507008604f414a8e89aae624aa740ce97008604f414a892b109a22a429084269b9f0fb41f8866d1b9d39ae17693429ccf198497e4e63a77e1a4a6e2c0571b89392e365863a9c4b0b8473a4ddd80f2518431d4dc5894210f26e0c6130c751cf69b9845c833f3cfc9e0413d9cd60fbc1f8819f027a4dd4155873d1d2e370402180371b513706721860707de0fc4310828d00a64dd414782ab2782213440596991b6136f60f680dc996332c41b78cf89b7704ec6dad6731e6d36be08280d69b3b201c2134c4583de035a4adc66b1243182436e869e90bf00dc213880700f11f1e02188268e7b0fbc1f8937505523a4a382c6dd0ca11aa6332885f2879198e05c87f089bf0dbc1ba8c4488ab177c35142db87da0fbc1f882d52d520b4a09ec19f027a0b6c2fd85f91c950b6e77986071cbd04f67588e6b033e390c22a87c10f9604f416d875087c3177c34d42db9cd6067c16d873507de0fc426f838d050e184473183e1054237721f0c04307c10b6e39a87c107de1f2c1f8875109be0e34143861105b636f415096c685b7010c16d83e1a782211c48d9456827b39ac0cf8e43048a11544908e67081e010c16d93c1108a213442387f30262202c454891b0f8e256c281852b0a4a144c6d78db528ae18ec39b873d0e0a20fc354813d00ae3b1a09ec3631cd65acc1f08d9d2cca389474083270656198c75f8edd121e0e4c43f8317062604f41a24db5ad66184c74d4dafad660fbc1f88cc90c22184c1468e251e023bf4008801d2ce60cbc6cfc1f102ed332676994568f8f1154721804305b64f04423891b07de0fc4ac887c700c20a342ea85df0c761b1c34f47c7ad6637043a08cc885b7010c207824507da0fbc1f8828f05420a1414396410f8e5644008801b0baa177c6da82db0dee36bc6cf88450fe620fc3328dc49b3f0fb41f882db1b5e24c412f8dbb05be1a8c6cf83dd01b9399e0cf8e969c7f184c9b14db7866a393c19749219cd6067c7218db71c7e248442793c100863be26dbc3ef07d60a3c14f82a12c820e3c6db4e3f9c7e398e0cf8ef89c7f39acb598f0f0c2618ec735819f08aa390c3098043278221344548427101621143f98e3f0d8e0fbc1f88ddd00c20a3472cc5d51ca7177c34f4e4f87da0fbc723c149064538fe02b88090ab210fa71dc66b25fd38de45386f712221c3a707c56f09f13766295949c9993010c66493c09013015c03d467f807e066414e961a89bf0a9cb2044559d2e137c4048f071d6219fc731804308aa3764b2082a7051e3b549e087431993211c48d965288ab010c30986f70496103c02b82a11ca638dc3f9883f084e109421e85250a26127c22a8f3b1e663c6c2b796ac8cff3ac472186f707da0fbc1f8867f051e0a8414282872c825b0400d85df0cc20b6c6d7480989be202472f8ec1008659cc3e38f2f051e3322404c40f2d6620247278ebf1e16091402196730f8e3bf414786f50a264f04422884d109622a4488895b129a1c44ac886838d0620fa404ce912ce61f1c14788091cc63ccc0218cc98a26209eab993c090131f1c14796730c26103c1f683ef07e219fc72c86f50a26202414685df0bc20c8c011814905b6383c71f80410492198441384269013103c1f683ef07e2014c00d801d00c20c8c6d485e712b60b6c4508e3f049220223e3c3ed07de)))) (q (q (ReplayFast.packedGroup 6 0x105412286050e3e42ec09d813f108a212c6d38da31ef23d9442c883f12220bb49a9894928a21c4438786af0ec21f4438b890d110e0e623dcc049009e216c38f814102763da238fc5030c0a004401780490dea19ac33b90bb1096244438787110fa2091432e8415108a20fc46b85df09ce13942d985410ebe11347d9871f0a863eb238fc71f048a024c4a487f107d21abc0c280eb04da10dc3ff87b89f673ecc7fd8093086e1fc285dd3a504be217616f8fb290b70044017804f0092140c33b866b0bbe197437a84151ec23e547bf8f83027617f4173824901261fec16282f510861394470936d10ee003c2e9831504da0cdc1468f7c908715042a190ba8ff7177c32e841510ba216c46f87fb108613942a08437217711347c5509b80923f2a2b3c09502760724241856702ca20a445688d708be173c27350378dba1a6c2ef86690cce504438250218c3e112a7a2c2e91e89400e8018164a0230e74a2c500ba7224e92801c4e711ae20a27f8c49f0942112c7c54fe5889a3dba7ecc2e904bd3e5e1ce82d89ef71e6c7ac4f7589d210b27b6c7410abd3d7e0e393969e3f253c78f89329eb319b43514f558cda1a7a7a2c1c72722097a79dc66b08d93cde9d288dd1e3f211442588d7122259da785c7091e0f1a1c31c4efd85ae37de2ef828894e319dc2374693aa964d0a342c84f274913a60268049009e00bc00980110c1a10ac30586330a1613a22c3c65f090a377c2c38df70d25161e04a8485019113a677e84e90a123dea274c5d70be61754342858709d21424864911905420bb42369343093e211442687f311a63cfc88884a9277a4482274d12d218e445c37a82a10d2a11bc2368845109a159424f87f311ae202c79f910f089a12a42a0911f09d2043400480788b0f161c284912c8d2b0a84b5c45878b0e14248644587890a197c04a82a105da4d0c422884d109222b440989231bbe117c9db80c9019a1a4c34a849f0aca161c08281c30d8e1de426c85b122351a1628490208c6700bc0098a710c661a1480a85f31e0e44b486382a10dea5b0a783c5d70be63c2c78390c9217e3cdc85d8ec11e3e42f279bc6f51a2e121485e846f08da159424f8f3f11624db42a184e09e0f3c2c15082ed268621143f98f0722423c7c88c846d0952127c79f91109e0f1bd415082ed2686212c488967c9bbf025432f8f068d0b175c2f98f791ec23dec7a382ed0dea4e94422884d1096235c40989110e221c3c9a987790efa1d0c7b68f751ed60c947b48ed30aca11bc2d88f710386025424280cc8c67175c2f985d5005e004c008813b1bbe1bd479b86331f2a3d2434288d712723cea342c4e70aca11bc78f8f8c8c671bd409d8415048a3d147ae863309ca139c2a08565089a11bc7aa8f570c26197c2b385d31eb224444158711272e1de49e44633848a23849b688d7109e24e449589330e221c3c31986850ba53d161228f4511c220bc42793971266031468b4f459e8a1bd409d84e50a8211342a18ffa9e8b1bd49d2884b122259fa79bc5f31e6d3cfe309805708793cde37a8f37127e59fa79bc13b1e6d37163098dc49d7f3afc0e3893f105a4e5a79dc6f52cfd3cde41693ae9e670d241454f2b905e4eba703c76b0f3d377e2f9802f1bbe381c7af4f218c2618f2703c13b206e0a8470393c09e3713542254ddf82763c6c8d2901105425abc9658ddf253e4694636832505d24bba6efc2a1005e377a78dc13b0bae17cc01780131e363e5c17693a5108a213442488d7105a248c0b281c30392402c7908fd91da6159423785b120061de432f84850d293c8609d8f97274a21344168165038e3fc41928fe5053e3e5c17682b917dd3c3e30985431e1e10e278dc13b0be600bc0098f1b05da0a849a1884d105a202c0cd8d1700fe02fc0af4f1f890a345a78dcf0b0276175c68b9195090a463c237846d1d82159424f91890a86015c789c93d1e1f5af42714f0b8922345a783c48508b9379e3438d3294e3175c2f985d5005e004c0088a71225244ac862901d1bce150422685432219379e37a93a5108a212c46b891109ca1c3c9a981410e8a440c8798325220129c6538844d0a823c2c6f3900d1e0e4cca785d0b31eb63c1e0cd8f069bcf04ec785819b201e379c7c94f0b82763c1c8d188dd91ba4e92783c13b0dea1394780c8e1105e058a538ca712136461c98b93191ff23be6176819b129d379e37a824505da13946f3893294e3150c26d8a711a2e34bc5b8819b201a403c7c98f5b090a0bb477c884d12653be62a1854d0a9e1f241108ef908da2dc488a819b1ffd3bf6285850922553be646f88b3093e12f421d843908de00242e6856509d13bce05580ad07613b3639895ec9d83175c2ea84a90896006c2364e25807600d47a94caf80460372429c853108d32662b7947884cf010cb054197832e0ccc6f58e431d2e099c64c853f07da0facb414c998a063ad4b338607008655cc712825e84cf3a5c721819704ce37aa64bd53d0587203c44942679d9a099a160c22f2af109a611787db2af1099e7608e911c323ae409c86070086103c09e824707da0fc437b957312664f0464b826704d2098c64c82c1058650ea64bc3ed07de0fc46578c97057a312a76ec4291156213c12f4ed382823b4a76ac6070086097a769c6f909cd3b362908e189d83599c73a4e9b8c0e010c16e968e9c5f) (q (ReplayFast.packedGroup 6 0x3dc11349bd937a26fc2f84acb845e08d41198acaa22b4454249847d25c144569698481259d444635d85f0a21f0904ad74edd80863b72881c0a105b144063df87c50f3943ce3ee874ea18f162c3af95ab2bae2544100957a9aa711dc2508d52a17f235c27250bd8a86593a047c1ed011d42eeac59456a13701840435037807e4e449e050098002109a7fdc1390dee4e046fd4871848a24cca0c88709fef17ec2908e889fe307b4a894feb808a02849e54fe98a2e1c3a7f2c65d05b13f7e9bc828c9faf1d042e385cd1fad3a260218e889faf010ca514fcf854e51c27e6c5e70bb21a8a7d9c0a105ad3ebe02a961a9b1b14246c64fad8e821c227d5c9190fe64f6a7d4c17301b53e9e28f84268cfb19f431c4f978dea1c3a7c8c2e91ec93e3eaa693429e6712847994f8b8e823d867b088a29f0f22b46ef4f798bf64eea7b8c66d05b1233646684a49edf011c1538f6b80c2022a7b4c04f29293d962fd803b04bd3d8e14f892a9ec3246c31c4f378fe6235c27284e30b9a114c21c4f3380b2185c21e47f98ff2229a22ac5d508a93c7e306938c9d8f058c41588a708453afe30694b49ccf11fc2144de385ce399a6d4c3dd0f3d369624a84289b4703bcaa74a8d8ac2253e47288a2929303bc35895ba91bf1f6c3558235098a216e1fe94d31131210ea958786904f4e8403f47ff802217549af47fb922224723dcc41d28111d6633584688e3f018c22447178eea06fc1d846af8faa1d7ca974567aa86558221ac24d05610c5603694f2858b0f4ca34426f8fbe1d62136c1390dee058ca0b8316838b562c31d413f8e920a6431e405b80b601247c040b78bee59fa02dd09b1eea02dc09f805b0c0a1bd4281802f1e6d016e01780b7213618147ba8503027e091437a805b1d8e24ca02dc1c5005e02dc84d86051eea140c09f8f4500b61bd42748049009e004c008826f09b609b429c426f8c0a213449f87110ef21a8c85d8f971fdd09b637a8503105a237c135939709ca070c06285410a86513c68f823f0b521f9c2e284d50d4611247fd41c5805e02dc84d86051eea140c09f8f4500b61bd42748049009e004c00884db038a0bb416f826f0a721c3c1368939127e04c446b882d062e139c2729397072215942a085430386031416c846f1f5a513c226862328661122137c6050a063d1437a84db0a7209ac4268875127e1c443bc826d0d460c5c85d839105b109b67e68fd71ef63e9a135c82d11be209a0e2c6050a06091437a8f1e827f01240278f668173188479940b7809e012409d8f6680b7426c37a8f750a0613a4024804f005e004420a865d0bbe04fc02d800d001604ec7b08da51ee2181405b8845109622b441f89110e221c3c3bc87350e821d147bb8f6b0cae0aa47b186171ede112c24f8ddf08ba3de423c90371ee502de30280b680b73dd484d813f0dea140c024804f005e004402d8f611ee2091430280950172211405b40b98bbe197420a88d7107e1fc42728541086e3f9205bd3a504be3de416f866d1ec9016e7ba909b027e177c32e86f50a0613a4024802f0022105402d824b016e36a47c6809504da159c47088db26da235c7c8882f10ee003c45d89391ebe058c18a8f87033a37ec7c28f93017217f47ca879b206e3e3c23c8ff108b902e62ef865d0ba61c3c13787352bbe3df205bd09b1eea1bd4281802f0c0a3cdc84d86051eea016c12586f50a063c7c02482df1f9201243368fa480b7140c024802f00b602e40e286051e8a09ac42780b712663fbc16f866d1f5509ae0e286050092016c05c813f0bbe197437a850309d200bc008841511c2250441d84e50e1e150439a844d04d6184c21b8435058a24cc9e082df051e195c806866d1f610b162ef88451bc61fc468a80950d7612d480087051ffd09ae00885df0a8211340248ffb0cda3eb416f855b129d02de01781c50c0a140c024805b0172197437a8415105e213c9cb816312664f040e482df016e003c13585d312224db4b3b426b851e177c2748049002209ac0ce82c50e2e19b435790088e2f3e9c7998f988d5f3dec7e442c59fbe3ea47bd8fe2838b01242ef86f50a0600bc7c1826d11c220bc7af81c484db140c02480111086139205cc24504923e543368f7e80b704fc2f385df009200bc00a801109b617f475f805b017209147c68f7f1f063e1c242839d06464e4c4218a8c817317f432e86f5082a09b405c883e84db00bc2fe8ebf0a0601244148845030a3e0c0e2cf87064a058c0ce8f84830b0bb449940b980b600bc2fe8ebf027e177c37a85030092004420a88d709ce13942a0844d030a02e43f884371fd23eb47fb8fcf073a121466d40b9812a3e347e88feb1f5e402c1ce80b919b506162d988ad07ca4fa43b181ad111a22440c287f1012a3e342b681c9201506160c284371f163fdc8058ddf038a03b4108405b805e17f475f865d0dea140c20a824905ce09b402d883e84db0b9c124802f0bfa3afc024884512663e0c7c3832504da3e1202dc09304922164a28805b058904fe32e86f50a060124027802f0022105433586770f720c3409f8f611f2a3dfc09d85fd05ce09240498ebf0ff63e1ca2882c5064a3e14136805b107d09b6024804f1ec2140c01788292d01016e20a88d70fe2139c272818501d609b421b93e9110e016a09fc7b9061a00bc02780490a0619dc335865d0dea) (ReplayFast.packedGroup 6 0x550abc6c7cd0f8a1efcbbf578b8cde11b2a95c22f2a555e263e69787813e0274113578580ce112ab91c09f2e455e0e33882d6af0302a4113577fa8de0a32bbec1db01b95dee2f784feab0b084cac257798cde4bfabbbc04b01ba5dd60118176a91708fca455773879a50b2bb8c5ad2c555dbe2d4962aaea30854ba8576d8036112abb5c01b01fa5482bb4c5a1221d5d9e1ec942c94830df4a2a49af935e0dbc520497f92fe0dbc4b74a0b941628242f8576587165152bb1d3e91196226abb0c61b0ca95d7e00f844aaebb0934157575b834a0ecaba2c5e10bce1b12644c5b727961d8cba24c85990a31ec2298c88aeb308542a857578b4a13c2baac1bb05ad5d4e110812eaea30884096574f89da1542ba6c38d0ea55d2e11f973d0096020cb6a57498cce1a72ba3c1b307a20c641d74da98f8a1efc6d4574591e22432acad3bd0782069caca57438c361942ba0c6670d3d444635f9110aa2b4b8ca8a92d4a24b4494283910aae7f006401380dcae7b1f34b9dd38302ed5ce61c69612ae6f31bc63a855718d954ae2c987d70e0e1a1c1e3878d2a560fe2b9acc75169a1574636573386561e7ab98c04b02ed5cbe276972d8aa215340c6844aae57316c1b38c46989b107420c854c89bf137c626572984a2107438185f0ae4f0e241ec8404934f26944d385f0944f289451385f0ae4b004400d972383c20372b90c31d06b95c7e022808aae3b093c126953e8207040c11356fd8aa65bf42a6571b814a0b5ab29d3cb2ad355a49f453e18ebe06a43c388399072074a4aac7d1078a08cc9f083c506ea2552a81d653292a0acaa57d503295d5bb63e887072dd95c660ad81d6abdb0e34af645a78b4e53dab8bc38912855c5640f888cae2702fc5d1571180460074081570f86324e8a0c7c18f06c15c361eb8238ae1756bca905709842615f2b83cd472e0b15746994cd386ea0d9c669570386fe0cd2b80c5a90a7d5bfea0086a0adfb062427f56fb847e50a4a7d95af01b95be613c837f05611c6e0bf871aac1708ccb0556f78b4215faad5c9552a5656aab0cc38927e501d6b0c8074adeb184cb5d56f3808610a2ac8c0572b223702b78c3a7044d5bbe26a94c2addb16443c64827806a209ab75c151044d4f869f08894a69331a43fe9071a69241ec837847d20e11dee3bd890aadd3185c22056e788fa2532b72c0351ef2015c9eb56e3831e0d7ab70c84f26855b7e02193c0adbb007404356cf80865b3ab6dc2150b895b6699090b108fe4c2ab6bc22f078e2552b6ac23f024d5b4e4788894ada3053c27f56cfac6a4e5aacbc1a92b2e56aab12c23f0f7e17029cfc23f2c4907669cf845e83af075c10081d8ad9b1f143df879ea9370f5ca4d56cb889603f4182485596da33b41ba8d1e84e7185c02c885504e55b261ce8330ad8f0ddc5b356c580d20a2a601cb43182a0d9c60156c387a20372b60c59f221d5ae605180d8ad670124043518da30640d423f918cad5f58eca1f56ad8d121a2c69056a9837e0ecab4fc04d2c755a766a4868d1a395a660368288ad1f201c03f566180d25982b42c04d01b930be344868b185d5a0eabd94c101b556be07c95aeabef1f6411995f6ad031f143df9580acff13ac29a567d8f7e1f243ab567b80225a72b3bc4d5281959d6008963aacc30d3c1455653895e01b4225563b813e077c06e54f3802653cab0dc05710bd583663a837518b557deafb960bac760fe2affcc8d06ea31825a4c369169157b63df87c90c9a1d42aefc7f3087d215642a88b327b556ee1d182d8ab5f028418253ef89561ff49f740cf819e568e1108126ab23518403c55818b521e729f9c23d27e555ee0f980daaaf3053c28055738f7e1f243a740cf8bae17543e69323024e26fc07a86c481971dfc63b4003819e000c0655561864e07d2aa1c0372a8555660319020aa9b31cc63b868718d1550e03c8807128d54fe07a8304aa7b0c04362553b97ce2fdc1dd8be4aa6b420c23e907eaa5f03d411b812eaa3354648bd84852059546624b847d205d545623f9086aa1f028406c54f38036021a991c213043a049a85ad30f264611fc85a53ef8d8a4fbc23654e78242534e02280d8a98b08dc0fa4c3797e630ac3468c36981330641df8c08a9470104295949d8dee5092a4ac063089507160e28424819b002c0665457846e049a863c7d5218d402e01d900a91bb00ec46e46a988261aa288fc235223d3a262fc8e889c9717d47254f4580763d12a28d5f524cd50f6263953ea8731f6ca875419877e539aa0bc2352a294ec6b2093b0a813147c9c051898c36462276ec6071db939ae01d8e6aa7ff00fc9e04e67807a399a137c3ed04dd061612281849ebf00e47af4da5807a3692715c3e91c554fa60779558a79706b4a8c53c9846a54e29e2c23129894e5e3039396a253062c89453bf8786537a7bcc0351ef138960218e24a77b0f04aff53bb845e54f29dbc23b2b014e9e3f0948a92bb103c4ae494387d6250a499c24512654e5e0218424a723084c10e812ca703180c21353638ade11ba98bd52105a54bf639895a2a5df186c30e87ce8e371c6c1a152e18b4654d2965c0a1013a4de294fc23b0b7d46560358448a31f086c10a81f6a313199c30485f0a25b188c225512b80ce089a894c27f06bd4486151960ca23f0fd49ff8956a23708dc0798226a23304f41498db0937f))) (q (ReplayFast.packedGroup 6 0x36a4642939f2e5a0694af095ed0d7a1b04b6683d3220654fc14596810f9243cc97e8d3cac1b5fa4bfb55eda73e1354ba28c852d02048cb96811b097e509c3e287bf0f921e7c3ce83b50b4243ccaf697772c1a32e4678572d895e44b46d495e0ab7f5a04a914c85ae5a32143cd962a990b5cb436b87c52b0a1ae4adf8ce1034a509c36a86d70d324e34ba995850d7256fc33386b725fe1ad408287cd0f8a08fcbb8976f2dee5fbca57978901ba012c64297d916a6489c7dc9147236217dca74829327ad5cb60d297f52e5a5fe63cd9624afef303c612950d173d5fd630d86090ca95fce91e84a124915fc615093d6afdf5d4cac2812f137e5e12b96c7c921e65cb2bf6cc1b184a130460e572d8f8a1efc3d085a12f7a08fc333939f0236135434f87c90baa1764af6972d1a795fae68f837319d95fa660d8c250d162fa2bf3cced06e22db2bf2c38f064a063a66eccdd18d60af464f57e38b52170a7a6cf4d05c23d2242ecf5d10ba3e52bf0c05527ad5f763df97d78f921d4ab47c60127af00d49eb93c0a663251c01b968ea61f4cc4987850926054cc6283851f26615f2e8e8933520a15d36020852b284953a602b805523691c0e17694e882ab1c0c0aa566b81260b7cb3555658c024f0299ac66105ce024cab280c88e7317fca0541a5ac461efc3e4974d034909ce8a782ed20b506960d29681034a1ce499a939f02420494be48d3d01061b0c360949501ea5c7417a828f0f9215042a99601043602bc180973504e65c14345974b9a2e2db42ae8d1eae0b5c146a34273a47e09cc8de5619af2a47863658d1c8e731efc3e4974d0e712ed68f097d68e734cd40d2968101ea5b54a0991010b4236a405886bd097e5d2c11f87bf2c321f143cf83d3220654fc13c87392e860aa42ec97cb06611ce636187388e8f499c9089233249211f442a47398f8a1efc3cf83d3076a44042c186a705720d8cb9a97df176a33e46778ced19aa33d43a3873907ca32225dad73513520fd444d8bb50e825f748f182e122b15f7e8aa91df05c2499a99ac7bf0f925d3499a579588ee122491554a7a3aa0b848a451d7a2960b848eb4b5396a62edc62d83bd19a94cd699a81a52d0202043e287bf0f921e742d094c309aa5d148969794a66b1efc3e4974d034a36a4a5351e1a66a478416e9156af3b0b8c99b91e0a94f4e7c0d2968109aa1efca6385a12f225d1411f87c9294e0adcbce9795adfa34f2a53c37f2f2a0accbc694a72bc24c8abebd1d3244a0b848a344df89be2d2a628cc6b098231a25d7d3fd1b452d4e5a983c3077231425a9cba3076e2eba5a4c4df16922d4a8f5c4c127d133861e983b0975b06a40d38ce094cf299c5d65087a10e47ac16f9178af630ee41e18c5299af0ef466b57a58f9a5e8e0a784fa94cf0dd453356fb802e009406e56cf857a368a69ed7a32f4a34d42ac8d3cac1b1f24ba296fd2f465cd4b8397a51a3e329c5e5868b287157b63e696d0948b58345a649a9846608bc59845ad935229120d2c1a507ba1f143df85ad0f41540e3ed83fc935f181cb6741a5afae1ae40d280f52daa020c04086670d3e1824b7c85db0bb21efc11f97b3135d522e1b4837516b54f76830874320c926be3e297bd2e7a0cccbd893dc935326a41ba89ae834b5f5c35c86670d3e5bec09097d70d721b0c07a86c10f7e58642ec95ed0c12540cb7c82b30602522c09180b10f7e5ddcbd981a4afbb0fd444c89150fb21b44b82d70516ed5f363ed86d0834b1f143df87c90f420ccc2c185a102aa5f2c2a6945b034a5e5cbd197072f4a1f6c5e597cd05815beebee811f2fae03d43df85c30b525d2c3cd8083066a0a9cb7d57dda8265f5abedc3c307e95f5eb1197d6afb3488c8ef91552466492416e847318d132168ed921d24ae453c921922d21ba0b742958c84afaf4e7c333869f09aa1b120a4c14902ed5f5615e82f8afa71f6c36757d18fb61b3cbe7c93729b9315e1e183b918ad5d565fe975528d13a2628f8e88af9b31d41e18bca907320e43c44bad975a0d9c59a57cbaf620c8a5efc32306652ed644888372f962f645da8bd527962f7abe5cceb03a9291652289c4af931efc2e285c12f8f1684255c66f095611a2ab0c5a50f394ae6ab092b8af8b168ca6057c386920ae2a71c59529c55f0610a85c0a9ef168ca7b57bf85720d3c15957bd8f8a1efcbd4c5a90f412b66119822b15b1529e3e697a9294e0a32b74d495055d05560aa84fe95eb0164b744af3808a021a567caf5159e0dd41b78af295eb2bf456b836715e95eee10985c2af271b54bc953a1a74201eabdcc5010a755ede0a58534af6b005c01280d6965b0f1cacb4a67965e0da459649a9935e0da44d44a4594ce0d9c52257b38f36531aab0c1b32ac20eba18ec31d065d5ec63e696eb829a5baa955d2c920f2125c95557af847e03dc26a812caf5b1f641fc57ab829605da9ecc3bb175d442e23f910a99a703dc25b4b67806a4f625aecb5d06d22d9a65bccd3196d5ea6034978caf4f33dc6a3837516ed5e962ae855b1a5d5e8e5b88b730aae2de2bd0c60b2e855e7e3118446ab470854ad146c58baa1b12bcec06d22595e6e1ba8d2aac033134b005753842a5d4abccc7d90fb6351abcbccf319f2155c67857958c36189415957938c125d0abc8c7cd0f8a1efc97797430d8b175c3624ceb8352069c675578f8bfe) (q (ReplayFast.packedGroup 6 0xe6c10094dcae43368caab96f7919621b2b71c7e70b89542e3ed950b07ed059e30385150276595a0b0c167000a0582b4cc61f0ca91b3630485df0cd25044329456d88a61aac3e986870b161d7c36689351122232c2b68207094943560e481cd21a958162959696aa13418416f91dea8cf48cc830847f24910c0e3388302a8131b5cc0253d383de58128e6c7e12fc51ce633d873899c31dac6704ad984622b62896c7292e9d42363b496f69fcb1f8cb934e6b8e565c8238dc36f0e35129e35884a69b5300dca0448cd8c0239aa2d3c7690b4d1d1e39896e28d4f18acb4c456b8b6615aa135c5b71199069609d826a82f705fc0bd40cf8f920694067908d0d4e5f7432c86d90d725fa489693d30c36195cb6683d30c16519c3bc81052bce54241b68fe48d4f4f4c06786a72d02560a353d08d2fba4f4ca3380cf034a1efc3539623047e5a046d494c32f9212fc08e973d239a1d1cb828637266e34d2a75c04502425ee27f2d4072426451490290510086125ca758fe52f955f968dd829122a94f4e84680cf0f7e08fca6194c7280204742d4973d2fc944b69e9835f008a5d42257c4af22595fae36a97f4afcb1e6c19a57bd852a46babdcd4fb01b92e561b8837317295ec69099205092e414283dd213240a41448a285ff2f6241cea8f93a4985b5fac616506fa0f641cc244849120dd41ce8398497254941ee95d92ad091641eabd8c425272e00f481452a388ee4a8abc4c23f0b854d463a2874924d14d3e00a801d01154236b11908ca10f3e8c84351a181de0314adc4475890e11d4915508d8f7e5bbc8d05045a11a5e5482251f1a69e44f49a882df20c546868f881a52932033c02487c50f7e5ef43cf83d90f92022c030805f21e64682a4cc61b0c1619528f8c1a52f121b14bb087c50f7e5ef43cf83d92e8a033cbf4949922021f2487997e523420e3c0c397b91a79464ea8091bca14f30448f890a705be464abc4c1a5019e1f143df97bd0f3e0f4c07a97890d7a0c94a4c95e705b254849d88337070219647fd913d2d025cd2bc4c0451ed65c2a99bd7890a3e14848734ffba1ca499c8ff8ffb24d53e8e99b8fa2a5f33174bd88ba4a08b411423c848b25f1411684a847321413e8e7d1902b05c241127d1c2ed1f45606600b801f0115605e031912caf7b509c3df96ef2f795fe62b38d16af7b5d04bfc80cf0baa52543e481a52fea43cc1c792fd2f7a34f2c0ad14f2d2e48b2c09c6090d3d601e1e18cf0ae7b011cb9e58018c1a5912bf4c06130015f4e10d857caf9b1664b99c8fb1149067e3038043033d528630180410a5652843895725a0c20a5481d553daa7a488ab57c48f092a48b2b06d60d21ce149486b560d8a52149c91b553da28e0a548d85509819e047c3e681a5008a022ca1f87c50f7e5424b9287a0aa13033c0d280450116047c3e696ae819f588c06754998f8a1efcb9951a1a3420e3a8f8cc1123e146863e287bf0f920d84192879ea27f2f045e484c1177d04a611f84d5025144de07a81268c4b18941434937926e540a818cc0f184e0dd459e44d7af9a540a181c6252a79033ebe98da9047e0c0ca3384d7034a1f14353812b2646033c09384bf01e203cc07a978330023384bb08f7d23410c0e181823f09ae06943e49136982330441709508982340c4173913e860730440d2865909ae1f143df87c92646568ca2e823f024e0c0c079980098230694bf487c50f7e5f4c608879f06560c9439a87791f9249ac8ff90e50dee04e4a4c5137819e5d848794c11b00e5f4c26b81a50cb244dc608504b85d2412a8e6d8112c1946865a9960c982304148ab8fc924ce300491f8623095e5e14b6a4c018bf6015c9eb4b3f967e30441b38c00a27b4d3c1709350a26f5f4c806cf7f24cd3e8e17382ef22793dfe7e482a122ad3d367a682e705da3dfa7cacf95239a4684149900c9f2b44dc7ca82951f4544de1509136afa7135cc094937926e5f4ac09c23f019e5d02c08cc0f17d20f0c5cf580faf9a5372c06c6c52e815f3649b97cc84af026412b54998a464ebca4c870cb017142c28e932ca247148c28d8509224560266308ba707723152c03c4d7025540fe8198293207d519e11e83d928cd60163069740a8770164a1d4f4b9e960a547ad5023a0660a6c8114fa19f420e3a8c5c603234530b659f8c2d06ea3042899d18b053644ca89bd13705364682c01c29d1f354f5609d851516d1470676a951f272d44d619a8149065d44c619a8fa186920cca7cfc03500ee4f5412f4f858c0a49aa7bed1311f3e3e4c7be82991f093e7e7cf829f05223e827cfcf9f1fc144c689882a3052e0a7489a5131a38244c414d9172a3830a8414991c0b003189414457ffa4d614ac872549d808652727cfc2951f3d501ea0386050c0e48dabfec6f528495fee14997e0afef1bdc388578f89125e3abdcc5a52f715e2691b852321ad5816025852f2f555176a2e8fc72f123e02a2ed60528ba44bab02c2a1052646ea890d60522423f1c14f8f80afb3452cb0d9148995f0054657578985420a547cd572d8dea1c42adfcfc91f020b847d244d7ac46135a642cf9b1f020a447db44d7990a135c30d81a50caa175cb6683d3220619646d495e12b7e135c30d81a50caa1b14af6c4d501ee08fc09755bfaa7e0a2c1c097dc8d83495417091da89af321436084d70dcd1b0664295bf190a) (ReplayFast.packedGroup 6 0x175c05a8eb30c12251c45088ab114a22b442780711bb636ac2448459008662346e38dcd0ade5a2464c8da1030a369a038c8a3119e228445685d70be616dc01b94731d6e122422c84cb099204340388de51cb65a2472a4071813601c40cf41319c525a24718409b914e23a42da809b0a56067c0398560813716d445087f30b6e10ec08288ad08b217cc01b9473115620342ec88031212587403d828f0526026c37b8e8d1dca404476280a301423a0a04dc8890b6a1fcc2db843b109e4f341228131081e17cc3db87b50f660824106809b1daa0b84340839b107e0c4c30c887f0689026e2da87f30b6e10ec42788ad08b217cca39840f1daa09143db87b50412083410782e10d02026c41f87f10286241a401c10510062426039819e900716d43f985b70876091445684590be600dca39884f101a103c2ec87b70f6a0824106961d00f60a3c14989091daa1a0441f86f71006003c0488ee51d8a4046701845b1bf93b967138e211c3e50147094ec583de544a746c8ab109e3a32761c52b02c10c4e37b8312928f17cc7618037128e51cca0f98969d87376c6d58043283d229628f88a711fa3adc24482771d5d059645388e9310d02d675d80b5091217642f985b70b6a229402980630a3e108445088a70fe622b446b88fd08761164c4c82771dfe3bec781845b02c932662979478914b02d424485f3114a228428f8420914b2294ad3816488b714bc64c416582ca391213bc5b3311d059605a8489058e06ac02193971156213c9e688a711fa2444417885100de17cc3db85b304120814107845b021e206c40b881910ae21ec9fe88351d1a0bec7618689033e386c29594a10b321c440ea85cd0dee05940b0871b00120ddc13b82a49d874e5c455884f1266386a746c2e11da9116e0c28e1a816b229403785f30f6e16dc2d98205041e1eb49d4804328e6625c16393970356228445588ad105e213c3f98ec30c123cd4772989d1c7a24cc3678935103e043c99c80b505be0ba4482845b1d1a3b9c76290111e3962762ee85db0b6e16cc023814b005a024422d8f1d014602b47058e8d04b60a3c0424ee58b6e16d4029806308763c32761d3a9272e22843f988ab109e20bc456806f0b6e16d47618e391dca014c031843b1e113b960238085051e067a761c7b70b6e16cc102820f0f5a24cc3678935103e043c99c82df016a0ba44828e8b08b63b94761839d28b23c62c4bc487312d51ce2899472914b147c4525897891611ccc4e48a5820a17cc452848b090e12242399897313a51ce2139473313162762eb989b0c12382479c8f192d123cc2c4dcf3d1c163c74b448f34b13316cc2da86f509c1625e02193a99d66182473248a58b6e132c45284208967011499484b3014615dc9d482269cdb3af4a028e6cb12b028c0165893af0e047c5795891814200b2c46c5b30b6a144c37a988d1299623e3be8598b11b51cc270588b91ae238ac44c8e9116111662db85b30cbe1162c43c19b0ac15a362db85b52d1962164748560b1070a7c9ff5881812a116ac3fc503085d61f60e4859ab0f722b447c58798fe65962c3bc7eb0b7961d668e8d1530e71faca11584980ae10ea163c5b7272e229426541ab8b6e612204bc859012e0b1c0d587f0b0e31f8c202445f8cbe117ac36c84530d961be45a87f3109e61b648c8f790d163702348c77f0bfa1a42b7bc0ef2ded61ae1f787270f9d29c60568a70b0b301b4c2c5621ac4216fac34c6490c8617c2c33c7eb0d6e170c10b84bab0cb005c01280d8b0c74cfc146571381825c4ac2cc62b08950e163f686b9070a5294a16945506fa0e241ec83cd08aa615c7b89858b0c31cb42a94385a85a0f341c255ad874a56b2c2dc6b92712612ec258306870b515435c838b0712617cc2d85d50c420e14c259388b0bf177c2eb8656ac971814b25585d973e01cc598585ba85a515435c837d079a615c16c9859860e4de407e828ab0af006c07c828b2711613e3fe984f08d961569319247090a417ac29c6ff0df61f3a2aac7290f9e1bfc2aa517d8a1e45f28cbc513232d430e292852b2185614679d87fd309f03e49bc584d8a5a53f2c25c0f905b161269cb88a509910e16183937900ca0aa43109843070a0a2ac23cb6d15fe01cc60d584589a2229646888a4a86b5b04a1a584385522d5ac20c23502e30f141fd416b82d605c4a46583f82d205bca46583d846a0edc1fd54b781de52dac1dc6090ca1074e0e98835112a0fd2c1cc7230e4217c2c17c235305d60de2d485bcb06b1c943a75833844212eac18c23500e660bea6d8114b05b134c35b87eb0dd560ae3ee879cb0530094237407f8e4a154a03ec07f000201f2bf2c60b08655ef69328519246d0a66bde97e5053e0a6489758278d56542ac12c6270f9d608e9778650afc75f8c32c58218c420ababcfc31506161b0cbcf581f8fce1702c0ed633005a5234030830ab037005c00f8088b00b08d4c0757f5846a0fea433c6ad0da2219c17e56f78d62555cb7b82fc90df16dc1f486b110de0bf2bf4d4db02255f8e15786210ca15d7e2f2975eaf971784bc2560dac1a48c4932852b21c15f263b0820087c317541f057bda4225ef48a257b98ce611a2ba7c7c50f761b92b9ec7bb0f861d3ab93c7c50f761ba2ae2c6490c864fda100c3b7057a1f6c356820105f6080c10395c4840321a49fe88871126))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc4014b1ba02212fca0687bd0f921c942de94c329f217142c18217211a12e458d508d89da12fc3de85c5042a153c20c94c30e5a1ca43e480710b66423433586e91f212c6e2db85b3041208143d68d0717ae2c6c6a88b8d1b02360c1ba83c7269758b4abb83f8a11b60a42f85011897e13b47c587e10b8a08547d385510e4a4d2a7d3c5b30b6a34e27c5c7e1306d29de2db85b314ee085410b855300fe1f2425d8d731b0215745c64a77adc617143de87bf0fc2154cc198fa689db40447c5841d028601c42db85b30b6a12fc84687bf0fce1fac3f08f911a72349c53b8d411a8a346c276943309761a1c22186510be219ac7a0508da02212fca0685bd298653e4c1b85830b6608243d68cf51a8a346c5e38b07078e02fc16050119d7616cc25f901129f242349cbc5b10b7942362d984bf1d763e2c8468f912022171410c841d0b6e16d469c8d2714ee4d2c39284cf0d6e57143e7534b8b6634c46a1855d16e93e466a08f911a354236a61823f0f7e1f043f387e10b7e053c7d385b109f613fca1984bb0bce15249a58226a0231f9c3f088029f1712fc10b85c50fd63e2a7d3c5b70b66103c6b94f8b8b6e16cc7c58d271a3603dc7c8c4c7160d3e2e2d98d409ed3147c77a43458a060d12772c1bf2a2d24262db85b512113b8e3f08ee29b173c642398ef496432c842638d8a9ab335946b387071ab1103e2db85b3081d3b8e2d097bb21193b6e23b8ef69dab121c289848b08e614ac78b8dfd1c5239b69e98f148ee334ac3838d2c8edb1db43b885f09aaf1adc25c4d558c0a143c3c0972c927703dc25d491d809e10ca484cd711af61c1c6be48e7ad7a10ea472c60328e522265948707164d200e6988d450e0e350a340c017005205da31cc0132ee9132630e87290be112ce6ab87071aa9103e6c087071b050d16798842d0a263bd20a1cebb02860d1436585b70b6a1a042078639096612343a0851b0992200c2af440f8b6a3bbc3a08509081e157a31cc68100e23aec31c87f58a461424a5a8e308c733aec3a081430d9617dc3da88e911ca247449d86390b9a1c3a259cf2d0a1212ca340c1430d961fd433d862f097e1a023fac1430d96242475d8345091a12443fa8eeb1de237d42b796890bce32647118e6d1c991fd60a18491091a01c43fa8e050a5a10b23fac07127190d162fb83448b37146c77841ab8136072445e88fd0b35050e75d85f700e2050c75b81ab111210ccac48f69005e01246f28de11b420a843a0852303361fd403d80092cad222644488e69d5f10c429c48e79d76140c3da88ed109e01c49c68da10d2a3792468c7e70b7906ae0a181ab111301c4b2241ab828601c421881aa9007234447344b39d5e3cb2207d88b313106ae0a18eb71d7606ac2598503081e1ed428188e311da235c4279899100614b434a8e5c90071a5472d440f8a0637443da852d11c6103c6e644b3828653f475b43138a46369a163c5231c6906ae2c1848f29fa14e42d985b51005050e75d85f71d320c4c74c81ab1d76382c0a18513313223644728888828717dc0a182c71e39050e2fb84b308a23cd42fb8f3d313615bc2f38c991c7a01040a14eafb132236447287b483573aec03881ab0916121c2398ded1d5e17dc0a180431ca93abe2fb866b2d4a1a7c3518ed5005e51cc76d96891d5d3b6e2d08f2c9dab5334051977101b106ae75d85f703553af62db85b3013219942304e9b87a21c5a736c5f70a4600fc3da88e311da23943f9884f12765a34c4193c11bf63ba4764828f052a39b2746cebd064e3b226cdc45930f609da4a3c84f0d2924262db847708b2132446ac8cf1171133e3f2983482631f9cc1a4071899e01c446a86cb0c1a182c25f86811d76175c03884cf0262235424684771d423abc994859f2a45241e031808a91ab183475b48a5803a05da444c7b50a3614242918f3d10ff3cd49e98e3c8f6b16d47b641318c1a182c25f81311cca379436584910d0316dcc3a41318c1a17cc3408e0b0d961ed421780491b420a8409886948f6b183470585b30b6a140c3da88d73132380c2968e05091a200e68c84eb1a351ed628185b511c63db2340c60d1d6e16dc365849109921a1446a46198b464a7a267c0710c163aca106d3cf1db504c6423891b0e821902038ce991d7601c4098820c8967121c0d5440f91ae62621a2c489035508362f9820d090e397402181438b6a147c3a08143084d04c60388ebb0be604c4189c48b035504c609880711d7617cc6f283130a2651ccc4c802f006e010446c936d115e229cb46842108e617742ed85d71b3636ac7088e511caa018c0f780a325fe00b40a284b286273aec03881311bca175c2f98e5b2d123954163c473035508362f981ab8b6a147c3a084210287253c2af413180e218bc75d860f028606ac23985f3008651cc2eb820d0d421b1c163834501b607bc09880430a560c4a1a2c5f3008651cc2ec85d71c0637f49b1856f004613fc2818313884e3f5c7c542c78d8e17cc02185b7020a133c46788a31f4d08360d584730f3617cc02194730bb23a841068e031be615bc64c8a711bc237a42958e9a841b17cc02194730bae5a2475541ab897e0b1c0d581050d8e1a84a7d80db1bd9050e2f9804328e6122c21281ab114222ac36388ad109e3e4404d8ea1276616cc77180b58ade346a04dc5b70b666202038cebb0bb2) (q (ReplayFast.packedGroup 6 0xb4c6ccc0a52f01365e14882931f6d3656c0191ae9b271c9c3ab4a5f845a549252ec57109f126de52f8a5d005926d64db89b50059362e247848d212936262fd82589b0f19ac2374d078c8e19342f84ce98bd6177435140c7ab1a031a58ec5e50bba19424dfc48916390b1e94f89bf03de08ec30c85c50f7a1f041638d871a0d2c7e58f8c830776314a58fc3c5076e33a24dfc619253e16ac11d85c50f7a0b1c6838c4d0f82588ca7d89bf2ea207cc6c582510665137e58f84de937f1a84ac18c4d0aa2154c0318d89044e26fc078811901ea11ac0fa90451b264cdc63d4d938d4247c41e882d29b1b093c8f88a0c9b17046406881e1287e05f26c4c1532ef655b26c3c1dd2ea215446c385ef1931361e6268551044e052cb084d858bf2462a6c1c5070a3e42b26c0c3732d8d34465cb83711a2135fe22990c69af757a4649868d1b3135e62ef85d70ca535c62f485db0d3535962ea844c9ab331746408375169d34be2ef95fa9a13346468f85571a2d0b1e06997af0476186494f85ab0b8a1ef40698d071a120054a4a85e109fe0b1a684d7510aa5341e11d96e3253e16ac69e4cffa5fa1a9c3a34ccf87e21fac5ecc6b90f9d2f5e393835c86370c6c1ac4bd18c16521a5c8d56d03e92e3e59c86e4971b12a4aac4b498c02398c4664b29989231741b48c80964f185431d4b25895211b258fc3f316912c7620f90a50916121c8574b19a24a1484285930295bf435480a81cb20a52a2612480930fe1263e36e86a0931b091ca1d49518942150c69249098bae4e72444c5432cb1200e05094e68feb02843d6c04b1b791e2685c916722c21dc609d851709cf1bd427346bb870a13620dcc1b902ad15fe2fd82a11ef2552c79044f5836a08ec2d181f889671c942a6446396721baa221c61f088d103e3f085a10b7906f60de880287f30114c4a4345847e16fa163d7510aa108263b685f108c615fa102c37d285d050e0df8775075d01c625f8ebb00e20d1444481430b7a17142d0859f042a085c1028209058e10b425c84b70f921afc35d86b72e9210642a8840f09ea29ac2f84209840a12fc0a185c50432085c10a83450b7a167ca61888900e2110c1048a8b15120fe2221c98f131a0fe61fc84430f92444427a855088871db43e784b90e52118c2f84209840a12fc0a183450b7a167c2d0858329f250342638bc319e234dc3d982090f5a0f1cb16883712a21e2433d938b1a6508161a284bf028616f42cf85b71a4612fc0a185c5042a0d142de85a10b0653e4a618889281a3aec2db877125fa01fc22184b3040a36242ae8b90840b16dc10482050f5a1c1c6848bd9171e333c1e3836726951dc63fa8ebb00e20d1425f81430b7a168444485b7083224243b884bf0286171410c83450b7a167c44480710e4a11942678571085a4e6420749098b8a08642de85a10b6e12cc542872508ca15c427a8b390f9d1fd625f81430b8a08641a285bd0b3e1684a61888900e23aec2db87f50e4a11942b887cf2e9210b468a840f9d7601c41a284bf028616f42078b188feb110c25984c71211103e2b787f5081d24266c387071b09110e58f87071639050e25f834511121ef422181430fc21f9c75d85b70ee2348a221c59f2b6608542df414391120d140388143086210b42cf84eb0a71050e44483450286167cb3f4143897e01c41a288890f7a31341fc87eb0fce19440a143f98bc2179422183f8828701c43f583450fc22b7cb3784bf1d76050c44487bf0fce24247a08b219a6e379c68b4adf897e3aec0388143068a22243df87e70fd62424b1084b50b3e110c21686511b16345a484c503058e12d4221842d0ca23da2444c34500e23aec2db85b5097e222448487bf0fce1fac3f08d7b1b2e364c6b284c70d0e2c9c11f94330b7e15bcb37859f1b1a3cd2484c5b70b6a34941a284bf0b7a167c2da8d2f097e171410b83450b7a167c2d094f9281a01c475d8909085a103c25c86bb0d6e1a6c56f8b199daa3b6c7754adf841208142da8cff17a22e041e393bb2aee538a484c4bf068a16f42d085b51a7d22261a280711d7616dc2da84bf12122b7c38388890b7a17142d082171afa0b1c25c48899d762b7c3838909068a01c42db85b50fd61f846be8d67111250cc163c2c7081d2b7e25f83450b6e16d456f8d710b3e16f42df87eb047e35e458c84c71a9d2b7e1a280710b6a12fc590859f1f1616f494f85bf2b321fac11f966f1a3216d456f84c71a752b7e2da8b29164a2b7c34385971e792c862da8d2e92131cd41a28ebb0b6a12fc3df85bd298616842cf8d5912121adc59088898e6a1c1c44484c71b292c6e2918e3894ef140c48e42c78a0610cc027851b058e15bc29185091c61200e0dc802c89db146c163440f8a3e146c2848ef10ade3bba1fcd111096a12ec231822130c217c21a2cfa7202213b40a180711d7612fc1fc850314ee11942078443068a1944ab787eb04764e5a232d6e30e4a5d621fcd011097e50342768ebb0f6616dc2d982050f5a2c6c2a882150b7e5b8c2e285830fd6200c2d584651a0e2f5c5c68d811b0635fc6a88375078e1a1ca9683f888cb2c6c25f84ed0aa208542e287eb0f7e5b8c1108c4d0a9a40440a180711d7616cc22184b91f221944798989926da229cb378f41211a17ac23286a5005e4ea49c6964502514ea60a1941f1de9423699497ae9007) (ReplayFast.packedGroup 6 0x210692b851f245920f607a830a904f3dd4217456d898215b2406c66d22052006ab784d3042e12e4335938a8f131f7ca524709a9520582172c3b52f3a0b92341c95922ae0ba4831467d97d22bb40398b4c831f1cc40c7413f8c2a04fa04bc497012e47da331d71315d9174623785d11bed15d6339857508dd18ce32498388ba329c4a5c846a89d3621445844ad814e12b423544378bc2176432844158a8649ca173c5752f71060e284927682170a2c9ba806526f1025e24c80970306042cb45418385ce4342085c4310a66182c94c40978ba20b9c2428499012e13a408585f521e214b487a800d21dd025e2fa8499090a0b9c21b85d1021642e404b82a1082a43ba085c5f52d1614cc298929b001a4a4a04bc5d100ae00c42fa82e7093243c470f8e1d0822136c2b78a712172433c12282ed0542024c33090d530da61bc3f8810b020e025cb2c8183100220f22e9c49f0aca11a220ad86f111100362a1861308221d0428486f5082a0034004843f11621fcc45789111232210433e87088ba30b9c2488485093210dc2e8842b251a5a4487645d1a1d25a4493d4437a50a5a44875442b9d8212a49af801100265adc22542e789221214215801305ce10dc9af860b24fa4a3c7609286886f126424284910c6610ac00982e7086e140c01c80b126be174c05686631d824a448af8c110ba1198e281927f273a456a2e9c03928e645722e8c7410dea592a21bd35f086e14b493c928b1d824a0a21bd40525190b9e21b82e6882b1bd430985fd0a861d0427288d911ae246c49c8f0a85cf48042fe863305ce14b4208842b0a0612148b0915d02761bd42a18415015a13947c1913b26da59b412486610ba6184c8b24437a40218cc173852d082210ac0098503048a0614422884b108e235c488891b0d061e2409d86f50cc6174421b84e48f134d8494a46838bfa50ea2e8c5fd0dea1a0cb9642e789324a6c24c86330a0617f417387890c16458c94c81850c26212c423891112361d0478342e7893210ac2429285015a479c17386330a06015c8b1819b104d10ae31985030922121424c842b0bbe2c942e8852d250a4a3494d86770336479c173880d24f6015c8b188278bfa24f2406cf0f26f5174647391fb164a10ac2eb85df0c66140c2428ef926be004420a927f089612a49444415833604ec20a803900ae150c41385d10b9a10fc45a882f101a003c0af80b300ed3be6592819b027610ac31985030072121437a88dd1e263be2413c19b027600e402b854309ca209c4704ef9a2ba456c33b913b0492024c77c4f138bae177c9af915d1e1f0044780c4a90895239e59286330a061244945813b11cd3be620a80570a86003c47084e4964b18cc24c842b0bae1e2429696451fa6016c9af4789ac8a3f52215c633093210ac3c49645164a3f542968fd2964b1e243198b250a5a47ea592c499090a12443c492810c66140c942929308da4f3c25485fd24f6066c02b916305da24f60c28f9f109a02fc416816089c7015c2a184e289cf3c0427347898c6604ec215850309224d7c02d878911cf457c0cd88dc8f1318cc281842b26be016c3c4848511ce3be49448b2524fd239e8ae8b2522b51e2609d848500ae239c331878922b9239e02b92890f1311bc23685430aca127c271c8e709c510ae3198503082e124424284990bba182c2158f0f005a014c3c4928925224a749e7846f08da3b0494b8565093e49fc09d85431e251e2620b863308561774787802d00a6182c248848509321e2494093a9030a21143f9893d0a5a4a1494c965f280924f63059283252a11b4760849f127a49e2a02d2851d8249ea9d4d3a922c11e2620b863308561774787802d00a6182c28181590922121426d866322ba457c237846d1d82159424f87888cc704ec20a8039048a0614805866310893c3e319860b0be617542818039090a1264a028f0f250645749439473a5124e7637a82ed0e82592a787c01d02660564237846d0aca06e424f8189089a1e24a399297253a3c3c93f4789a2ca456c8b087890c26150c9ce88d8a8e70614422884b108e235c488891b09ce4a5493c943b8e82184c78354058a5a13cc2379284a79f4a249b1929aa753458c9b1915c8c6718cc9cbc015085d18cea0293970c65209e417880d02be02fc03b4633a75201bc0ac867b016251dc216842f0c66458494a819b104d4e5e9cb9405279e4ea42428fd103364574a3b8827250d4e5e9d4849922c64a6c0c2884b12224e5ca3b9298a80b4f3c24284990a46142c94b929b1fa24a229e7c5d908594a06946928126c64a2a413c5f500720bb47bc82a1109a209c416880b017e01ec004815ea753121424c84e8a73b22bc21c4f079e0e1c4a7e8c56f09fd13a62169583085e175c7ea8fd1002613a49b18fd2a72f0a8401f8741016e1734b5d537184f20c2a9a5c3b929bd4c0e1b384d6a317163cacb51258d6e111425d50d585425b926d2c5251b49431eaa983229d1f1f4c74750ad8bb21a6a160c0c505810e5e0d38396a11b08842a750118dea04ecb31439f873e0c8a7ecc6051fb1400e051939f28652e5e65b8b96822f04ec7a285c9200504460888203022d147628e851b21cd3e9e10d83ae9f231f540d4858f05813da623e93709db70ee4a6f81a72b851fa643188688f5f1ebc1cc44058fd20e2c2024ed58202379ec2996d09b7b))) (q (ReplayFast.packedGroup 6 0x2ad2463c3c714611c1e46387071461231e20b841d13be4b4428492d690f3060c43c88c711e2296c1e18a17143628cc5368417083a28dc28f922e946f105c20d841d263e11fc9824a33882e106428385090a864bca50dc417083a27be6c1908f0a12425a478d42f07162ac42ac89c4918f21e40c185a9118e100c52d942f0fde0904478838b152e28e4aa89421158650f44cd48f187162b22463c3c7150521e60c18879118e23c423f89ef152e167c2d48a1b1463101452d4a1b83862a6a4f7c8f113be463443c49df883a141c28f92e693b74bdc2a192f091e3105c20c841d25a2150c96648c7883210748408543210921f6b4d97f48ad70f8c2b5889b277521e620c841b083a4b642a192de8a8b114c1f493e90d6203bc463826b11e215142b447078786286a010c02124f22a02010c183189a1c5420c841d1d9a49e43de854f042a295c0bc8a43068621f4448822108361f2425e821b0f8616042c189ef10f200844da85b113b626ec4e089c913724f2c3838453257226b24edc55d14e526d62d589da8043008451885ab13bd00860158021004e00644da4a318aba2a2a43ccc4d0f7a106420e854f042a1c54766927914ae05e4521834310f2224c43e821b08361f0c2c082210f9228cc20c841b097a00ac0108027003226d45488a87045606a45158e2b146127be2d489ee946731343de8419083a153c10a85c5097e1c54766927914ae05e4521834310f2224c43e88cb1122088420d87c9097a086c3e185810b0628cc4e089c9153a26e2519c419083612f420e8581045628ac5198a372dae50b452d4a3795524fa45604a2b88065b5cbd683c3145528ce51d8a33146e2a76229941a9487106420e8ecd1485295e1b18a9c93df29cc4e9c9b3107349e42ae8a808f0f0a4c7da45ad8ebe1f543c34415817e55aa0c1cc450652480462281f10306105419585ad076a056453985e90bc6176c2f689bd13ce20e4194841723ee180c55e86f50e1e509449c8005217d20e61158583082e106c2cf85a9151e2acc55c81a90ebe1f4441c93e10cf61d1483845ad988a060c0f8858306560ca40ac84170832106c20e8ecd24f216b44f789a313a60dbc936906724e211fc4ef45ada4f2106420e8ecd1f4e47cc01085e30b5a0fcc1e683d908060a3452b874522ce46fc14887c69f4f49e420c841d1d9a105c93692770b5a1d141e683d914af27145648a570456565220ac3290656105420c8abd0a86456c937927f00861d14bfe4415882e106420e841524e93c1e14e87c69d1f57049de4c45a8f6060c5394abd883a47ea0c1c1830a3e141c20b841d19720ca494b4183882e107465c8329082e10740c192749537160c20b841d0b62277c5488a9b0a7608bc0d493bb02b25a6a557c6072dbd2ab6393835a954b1fe42104a9d880e16b254ac6072c6d288e01380191889284e06794d893e70c641ad83590f863e9a4f6c6072685278e3e187bb0ea527363e1879e92f302c44b9c67b227912d620c841b0d6e134c25a4403880607fc52d440394b625e4201482181aa47c2201c4032e1a276a201d76712e649f451182311426278c4f989ed0fa657e44e68073080620841c589ee9447268c509c3d72859100e20189da9043039426286ab0c6e2082507c351051525e652d897912e62a5450980bf141d284e93e8a1301ca28ac1168385144613143558e8f141d2a561c281c3004e006406a85db0bd21a7401391f12ee60b624bcca5b12f24a2250fc0731e9d267e81182a1207d25e60e1897324fa009c00c838501ae16a42d085db0bd2105c20d841d0d3e25e45098a1f142e4a0450749798b52168420b841b083a02f44bc8abd154a2a545578453211525e605e85a90b4208b42c1802b0042009c00c89790d162a2c5488a87035203942628113103220d4abe89b492f3105c20e909512f23c1c5454979882e425420d90a1083a3c1c5568453153925ce3f7838512f2526c4b94979a85a25e41ec899e92f3009c00c81c301aa25e4a1685db0bd21de434e83cd004e17a416c91f0a513443c52d528787b261c229bc417083a05cc29b5285882e107429a528386320cba2bdc5a30af54a0622980bf2117427c283908aa4fb1b0c20c841b020212f293dc21b042a07e293cc725189949ce35b84b48af706d42bd51e78ed61e823d3c1010f4d463623f8a8a971f17542f08643171d45ee37f84f8a2cb548cb4581f6a2c75b2419a5161aa3246328afc7950f1e1f3a8aec4a91e7544eec2984fea1eb1faca6050f18f221152877c3bb2c5d40be877902f007a45ea877c03b0086422a876c6270e4a5a1a22ec49f08b943ae35b9816a1d308fcb7150d58cce19a43e74103af0e040a7bac6071ee9256635c8958a1a3514c2f8866d26f1433e3939614a1731f743ab50ab818a462a7eac1ef253d3e7eacf978b1f3d0b3e16786bd29b13f4e23e92b29f3f1ff41834f838fce53e27bac0432c6a109a789c23f02593c3eacf87fc831306242a84e078fc6381a785d2a70a124aba783c50721553be616b82d30cea0eba70fc6270e4a113a212c48b007a109270ec24f00c6106402298909bef15bc29d40a58cda02926ecc6031bb1100e1eb8402982303dc078846c964b17e430a81c492b31f7c375493da5960372473c7bd0f921baa0d2c50b034902967b882d5014a0c2a3e3c6070f8d23663f387250ead) (q (ReplayFast.packedGroup 6 0x1eac3ec836305f62ab452a82bd14492a6e3f087a2952f0414128824f14162ff45248025002e03545408a06952350b454883b9077a281a548c251049e282c5fe942d144629221c9c26300e62a441c98f9c9523274c126824f04c601cc7cc4a8f9492069c4eb4a8badf62712543c0bf14192a0e127904b22812a061de89c49417282c1278ce9176929f644d83f485870b0c1fa4a3d947a0e1c52a4a798faa5fd49dd8970941717bc2ee85eb0bca282a53ac7eb27c90e1e128824d070e2ab2539c0711dc129be2298a1094db130c54c4a5b8b1a2a6252bc22f2a61290e4ea80bd130117a6c328ce90bd126c64c28073136128ee1498fb8947303544e24821804a093c00b8820946f1a748f84a3586fe0d62519c7d5308128c6072982e945f260c4c083b912e128b635584d6945708cc1b88838942f005c01280d50bde17742f585e5130a27644fc8a0b017a285a511ca23139e0ee45024a23876e0f0c4ea45e9849e17a250dc0e51371285e126899f933e3d2c7a449e78fc216843b4879c93cb0eecbfa49df8982131c4c549db86e260c24e9ca2d08175c74b19824d2b3e093c9f18305042e1efc20544158b6606a41168414939317ac2ee869f049e61948f849c5849e57324e1c7690f4116b62c785ac8f5f1f4c3448784834708c403981a286871ebc1a1488199d247c20dfc1bf11012706128824f07a62ff24dec23f274d26ee4dd85070a1643e24ddd0fd0a424a9a4dcc7d9305d1e3611d85ab03ed1e2e3c687a90f1526d615e86ad297e1b3a4d9cf0f2a7d26b631082ab28e1268e3558838933707bc4c9c0a32a25263630a85fb052a18f24c3c6071b0925fe28e90e092f71c8c316496f80920222421c7d510860fda23ac96f08ea491c239923092df490c928847b245923de007876f0ee661a2479c617131923c628f85092601232628d85190a0a4c12463cadf29112206128824f0eea0eca43cc22f045a260a08bc1c7022d217682c922b092e492a42dcacb07e920e63ed885a8d37182434d482391320fd2383c0bd0da70af482045ed9b2e36522f4cf4d10b9178e44088468bb70f8c0d48c968b031c9c1af457b8916144c8514537a4c63da492344dd8f861e82160c1a90b1a0f0c16044b5a16a51fc97d8485212d107688a92e325aa11ec974441b8d5a4dda20cc0cf1079105e8e8914505c2484a206d1d1228a0b7c828418381ea4dc2015c7ed288d006613094b6801f106420e800f00323134013c54f0f7a5f0200cc00f0bda176c2f485e3004e26f400c96030a6e2adc2ae8aaa8033003c20b841d0a6a009c4f385e90bc6176c2f689bd001e00ac20b8019083a2aac0bb815b01d34cec8848505220d009e0079285118d008632782b4801f003c0749623096a103453a80270032288c06b81c30af629e45368183004229ba074ca6d081a29d4074841b0b5235c42818027001e006436980d70b0202c42c18a7d1506060c343870709ba114c52d967714dd1b4e0078417083a07bc2d58cb914e51606074840d14ea29e42cf841b93262a02074ca6d081a29d4007802700321f9c20d85a90b3e16ac06b96ef14de29e46b880e914f9137611787db165903a622980e90e0d106e20688c714e9008620d841d09ba114c01085212225103620681c3136515a68a289af24091036b9f800e88073c2c28f850725850f9ec4584e484d718dc9bb414185ae47c2076c7db0da503a63438a828043105c20c841b083a276a007c00f01d2231c536859f0a06588c25a8a79030629bc4c38453017e0082074c87915021f9c46385030b52167c6b88a6d14f22a0c53e81830d0e1c1c2298a6f24fa5bbc517943d130d008620c841b083a42642a1909e801f29b40748a75082e107400780211ae203b44d189c3139216ac343930f137503b693c81831ae2105c20e855d159223c45614021a80216a44d1883913c9003e53a80e900420c342b4883904d629d4010830d01d215a441c8c4d0f7a106420e854f042a17140bc8a4324f2160c0768141045612fc1f3840d082e106c229902f001e23cc47b88c9113a555c201836f145628ba201cac914722b0ca7783c7080515a60e18419189a1f2420d841d0a9e088425e821b0f86160452183e70e2a49e42c1802b082e00644e289c11372270c3eb86ab191226b41d783b529de27242d489bb02ee32e2074c41914ea31343e4841b083a153c11084bd04361f0c2c08a4307ce08540bc87bd24f23b34010858313661714b1184bf13a615a44dd89c1137225bc2d4822d01d115a653a8419083a153c10a89d3189a1ef42e284bf2c4600844d98a4307ce05e493c8ecd0b0608ac076814101d209ae2d48a728283106420e854f0436106c62687c30b0229e2074c4170836114c81780e881db106462687c9083610742a78221097a29ba074c1a90b66103400788f311ee232444e88232aae03944bd899b12fe28aa007c1a9049625142b487b10282593c13588e101d203b400749b393a6060e4da8a72804300840c18a7491e31a1c9874183830623c24c9c55714e523c64da88c7918e26ca383c4190836107438348c78ab229ca383d31d0a864c420c1c1830e0e21e62ad89b28a8b06a42a24707804229d20c1c0210306106c43c8ab70fce1c1c55585a90b3e2a3c55c8ab3118e23c454f845329de420c55a80bf2c46264a478d27d2dde12d451a8993287a) (ReplayFast.packedGroup 6 0xed44e98025049e005c4ce83cf01aa25dc4c18973287124be0df8241125e274c12089eb8d5a038ca1e959d141924be3e982c3076a274c4ca89770ebe163c344892f2729265e50281bf1439169e4e9824f13c21c1c508441581822a621eac2c3076a274c5308a6907aa292450382bd2e42368c22888690b4e221cae48a62848340fc1208415158a265c4f5822d13a60b0c1da89fb157606fc5298761034e288405e95272e2a54e24fdc99713d6274c07182c3076a06a43af858f13f629943ea9003144127ee16183b513a60f345108a53017a549c9f8888c882b09044cb903f13d608b455182c313a6288405e9539102e4ff46d182bd07a6294a120d03f0482093c4fd8025002e035420a90a7139e25dc50680bf20b510564fd8025002e03543f582c313a60944014801f0bd6093c33d87910f3611b42e1959b1dc608a410983b3082a2824542898913ba26dc52580ef017a56e2504c9d3141225c44c589812342260a504c2c3076a274c12780c120920af45268a491f46294220ac9d307d225dc4e78a0d143a038c20a49fb93f6282400b85dd26be009406a8a16882b289420a4a178bd60094236824f23e2363442e8a1113ce114c50e4a09803e093400b86dd010e0aca4fdc9d3142e038cc0d82c3004a005c06a8a09139627ec4fa822d017a044c40b93fd1b460af41e989f694130934127945d26361b748f88a08942f606c126824f12ea517498d86dd2f6a47c44bb4241a07e0904238c2c30bba00942f5824f002e03541ef81bf08e24d7c6748d8d23e221745378a1c84830904b04971730363c9c50b5041aae61baa54ed569153940fe1279865207e5004440503fa07e25dc5068a11140e2ff4a008a2897fb274c16183b50faa505cbfa889b112a232c48993e92aae28742428483037e2ff4502503f87ae0b0a81ec9d32a72547440f8a59126a4e52817c06b2255408e05f93f0a00702f4a884fd99e1607da7d3c0ad0cee0b5a7d1c0e5046a0304a94845302261eacaaf88169f3b1aac345980e9f33034ca624f91abc2049a7a6c7d50d1a0f14ad54f299e5258527a5c1a928be5b4cb6b4f29a1e6504473e91008003000400481629e4f17942ee86569e4b012c04f977c8c8314bca35463f8b3e170410a95b28b8f19042e3863e8c47188cc12400f801e43425c7c00f171d3c8e00795a08c67003c3194d07801e341a1fcc00f07f1082600782088edb003c3b644c9801e13220dec00f03792e460078b9088c7003c2314f11801e60720b5c00f02d505f6007817c9e17003cab64eed801e5712770c00f30713a9e007983e90e7003c4394e85801e444273ec00f2311395e00796109c5b003c9f54e2b801e514a6ffc00f2b0d372600794929673003c59c4da5801e4ee26cbc00f2829365600793f69b0b003c9ad46a5801e1a926b8c00f26a900b6007802c8be3003c2f84343912e224c43d88850685325e8ef8295234d322601f8aad8dee592a4d3c3d9145125a62f785dd0bd617944d3496784a209341c08aac92c325844b38b2d12d1108e01e8422989b1f143754c45843e1f3a600c23507f927963ea89e48b5b0f1c2d648f18a3623c254ec58b15392ff63ea90ee81db1ab40764b2d878e3e4256fc4d5200526fe25f89be95931da4ab046a98e521aa24f6c04313d9297637f8a5c95874464721439f81fe44920a8c151073d2b0601d8fd88637180c6d24187830e0c6a55ec4d330cd2ae605095ac956f01c47164ab580e23a9a559c0711dd92ac60388dc8955701c47934aa980e23c9254fc0711d092a5e0388e56952301c46ff4a8b80e23ca2541c0711e212a060388f228497003c17a89d3291905ee125817a94cf00ecb354a5587e6299a354c5e12e5d092612486a894730a846004a2f8a46602a511c7212e7117b61b395f6852f17b48979145052e3e0250ac24f0d831b048a74a0b87ae281a347c5ff0d1d1c26290870893a306b4ab349c5849e44e24d0d04105ba409a1c9c073021d0b0e161940114150b0e1c982c31516273a1c9c251049e282c5fe82c313aa274c2ee85eb072626844eb94d7139e5bec34f8fa3057a2a0a4d0c251049e282c5fe8a22872709441278a0b17fa0b0c1c98a2313ad0e4e161897104a2093c5058bfd13aa274c126942f040a0e24c0d89d113420e4c4e5457b8bba179432a42c3858609441278a0b17fa009400b942d0af625dc5178a388af750b4128824f14162ff44e985ef0052177401285eb002e5bec4e28a05140e283451197af142211b452a976f2c56285421985830b42287427f84532ca64b3c2bd92de94ab2834128824f14162ff450289d30bba17ac34f8a211536130450e8a4f8b1a594a4e2ca0b2df650b4128824f17fa2a045248a2313890b0ea1682c2944b09441268a4f1406063c55542c3952e2a440828025002e289406a8a5515520b0c5018a4f82fe2692161ca97149e069c51289d3152208b4071810507d20944012824d002e03545018a0d017e41a481e8df306720b0a527c105004a005c06a8aa8944b2a5c548822d020a09441278a0b17fa274c012824d002e063c06a8a9f156228942da8e7d149e0af450c4ab194aa2aa4555ca1903022692554c22d13a6038c12780bd1f4656e252aca0b04a2093c5fe8a54953f282c128824f17fa069c52ac9c5140928964e980e307d20944126880f0422224c43697f507ea)))) (q (q (ReplayFast.packedGroup 6 0xb0c4bb83dd12e209441da895f07b2260c11789d3138226040d3819301d6039c18881cf01861fc442283392cb600841cd899d12ee274c4e08981057a093c8f1433980420e6c4ce897713a627044c082bd1389073e0e7815906610c464e9819301ce03ac105802105860e6c4ce83d912ee0f744b889c11302069c15e8983045e009400b80d512be25d41da8243049e0d8c1bf83f512fa22541a18863061e0c4419c902503aa073c82682f3007e51b49b5433980420e6c4ce82c312ee0f744b880c51311064e01082c3073626741ec897707ba25c44e08981034e274c15e8983045e25d41da83e9134e064c1b1837f07ea25b44be889302fe4ff410887b705f5064e01082c3073626741ee8971138226040d383d912ee269c4e982bd130608bc1f48251049a093c0c9897d067246a473c91e5067a084219cc9d307d20934127833904220cfc19d91aa867309341278e69067239ea0c9c02105860e6c4ce83dd12e227044c081a707b225dc4d38983045e274c1f48251049a063c1ac899102f216d41084021858600841ee819313b10bf63278754832725d41cd82c300420f644e083dd004a005c06a8415035a274c07183b50bde17742f585e50d3a28140d3819310da223444d97f507ea1ea43d587d907320bf45138339070e280a0c9c9c1140a069c16183d907ba06b4012801701aa09040c9892f1441064e2698a87103e20dc4e980e305860ed41f481cf021e2a44108819313491a764ba839b058600841ec89c107ba009400b80d5082a06b44e980bd0d3a1ecc44d881f0da64f240d484bf081e29423d9c2c3076a5fd41fa87d9147a0d9c4d546d3817a274c07182c3076a0fa441b881f039e4ce49e480710422064c4d5469d817a0b0c01083dd004a005c06a89d3049e1b4a20ac1ad13a6038c1f48251049a093c4408a8f13ae292405e82bd134e37a4821903904220cfc0bc8a35147d06b611a822d13ad00861cd82c3004208d41168a6907ae27c2010c39b145225d416185dd0bd606b452c81bf07a20f3434e8abf13e206a451480bd14d2274c07182c3076a1ecc99c806f0042226c41b841480430b0c1da824d2fea0fd43ec836300422b1a3d9cabf13e206a451480bd05860ed440c8835082b296c0ea41ad873628a44e980e312ea090416182bd0f66069c0d689f1157e0f5c5348985082a205c40e93fd11320bec3d5983c930b27245144415a5c2274c25f84152a711ece4e982bd01c60b0c1da824f134e26143d98a9f2b26134c562498593a60fa4128824d042205e44c28a35148d269e4e982bd05860ed4436888d13170bec3d89526930b05fc4e348818586269c50345a794160b0a1cdc98511021de4c3289b1131626dc2d384c7073526de67482c30bba00942f5801726be411423781bf25c20f7a4c5c77919d209044c587ed2715262e16189d30b4e50f426383d7131526c63bc8ce930ca3632440c4bf0482220426985a7058626c44c583d70737274c35682c3076a2724503839b1419262e161892f079a262a4d8c9eb13a5262e4e989cf28322752497c9c9140e283449789ce91031de4127897730ca22024bac01f002e27d44ba8085131617a24bac9f512ea274c1618025049e005c4e083dd13ee035438389ca931726c44fc4979893248d2497c7db05860ed44e984c7017e505a410c7250ea51a7634e882090d3269403989f48b4f272451044718d0e135a1edc58f1e95090623883db0482261455184c3152511c62d389d3130a038c12082c3004a005c23889c107ba035443489e114c22934508822d017a0af4adc80250bd6093c2368a8508ee411a434c025002e26141208029003e130c5068a4b136e261412084bf046a0b0c1da89d3125e0af43d48da310d2221ca9395cb034e103c4f444718b4e261412082c308e20f444bc89d3130a090425f898b14c2293450889e511262214ae592e11541262e4c282410052007c0128017098626dc5258a0d046a1f54497497994da2a9a238c4710b4f26141618025002e0f5c1e680d50b4e0b0c1ec802507ae005c06a89850482130c4a4cce91b19169e2d38a4c925f0b0c1da89d3057a25241fd43db8482277c4c484c515090f56275854e87371a1cc024241873609041ea892f07b628445148a0717fa28321edc6c713910e6e1ea824107360b0c1eb86c70bba00942f5824f002e035451b89ce87ab274c497824107360b0c1da83d507b60f3c4e789d513a25da44f443d593a624bc07182410d5a0b0c1da824f07aa2984c02963912f228421eac9d3125e038c120839b0d5a0b0c1da83d513ae1f6cc0296392fea226c46594d5090a27721eac77913a6038c12086ad05860ed412783d50fb66014b1c97f50cf602c444d91f1119653542428a0c925f090436389c912ed0e6e120892f13f6262c4c08977034e274c16183b528320af44ce8da310d24ff4443889307364d2c3b189832ed226524fdc92f048208b44fd8a09017a40f2504c9fb0482274c514943d141927ee120892f13f608b44e980e31412044c40b93fd2856285c50382bd1491285e1ec82c2941302f454349fb93a6038c16183b50fb658e48018a86925f274c120892f13f6038c0e186ad05860ed4012801701aa282451483cf140e6014b1c867b017e3632504c241125e27ec11689d3037e02f4a9c8817118a27045538abf27d22a624fdc1c30586) (q (ReplayFast.packedGroup 6 0x201e05089df2a2501f60cd889f100e01f24f4cbc9078633da4f2d553066527860238334826704cc81b49df81424eb40f180691c5927760c8822693b3183435141c58c2607124b2cda90e82259445149d79dc2365a010c7410a3e00846d440d9809a03624eac04d2a1d27461469863036657824e7c2b31855272e1e48cfa838b17e40e249c98566115414649c78472036a4e2ca3925b927061bf96b0936f015430a8ddc9363326c5aa8375194d26ae239819e934f18244d2ce530ca12676bc380d88f071df43c192268afb15f481a85f5206515f62fd8601216109ce1399254837b06f42be49998f224bba4cbd14f20b60ba490e49958432089409649918f7a1f24374414d829a06424c4c13b2015261665b8b5d172d260e8eb923e9303454c8ee82e124c525f630293fe92ef57cc909492791fe249a4bac6a50a9d25cec44855e800b22d4458884f26da00124b8c8e90abd0e1e1768386800b139400293c08283050426f41d98cbe07624b6d05b229e0b7c8ed496b80762ab21d5c3ab05b125a6a72850091ef0fb447b87ce92cf02541c349659236171a4b1c6092cdd25862df85bd042a589a4afc36706ea332a4a4d11b2bc124be82a922d08f248aa482d09d117f5e5492584732469223635697d491031c5c0aa4879859606eca9b937890ef183400748758dba1824b4c486d8fc2546a2b9c5470ae215cc3e7902f095d21a630396f290c712a4a48483b85421f1a411c5f726b9204629587c68ff7180ca5547f18a562414a1b93808f67193c3d5c38d0ea91ea6aa68787ad5a5a72383d1590da749a41508fca8d3b048c716463d8f92189ca18844a84b3180412c45efb0a655e22f5cee10ea517a6817844a8bb717dc38787fb0c7916b61ce83191fbd169e7d394e4882b56349cd439b807a50921ccc2632ded0e564088f64870f4e9401d8810868717842ec865481771bd405d433f806a5aea19ec03505263eba19dc2ed092e26ba05cc2a901710ce601182d8862f010476343118c421952187c54327b50afe01d964a84db1814bfb426b85d6096442588491222248c38885cf283905760ae8bcc84cb2abc303951f2de50956301949f2de5094e38c87d704d502260228e010111090e2f385d90d3d0906306869e839f004470040d580ae03520dfc3ed0fc21dac31141ad81ca553a0c9c6c307e23b520bdc5a12f1105769ec8bb681d71304c1340e78d4e4bf206ac543033604ec2b088e30fe6235cb5f40c38562023205dc6070086144c66440b38c061494249877d0ff22532042c323064a1c5a012c7410842008645388a31222246c9b3401f81d60b0c05d80e7003e0f344d5401f8166073c061801f016203044a4401f8166007c4e982bf017603ac061817b03260574012401f80420a3c128801f049a005c8d69143010a1e1a012c0bb016603ac01082c3004a09341278017035a03541e889aa835b409c81d901505220cac2064193817603ac1618025002e26ac1e880d520c9057609c802113a60b0c0128243049a005c37b831710ea21dc416819301aa07cc0e1815d02c2094c29491528327409c81d825504ca20ea0bdc2c312ca25ac0df83d112c102ee0598021039e030c147801f002e01cc04285e8816703ac4e981cf01c6030c120849f05860ed4128824f12c628a4502899707a20f342d989cf035a281c596858f03521f5453c85db017e02cc05d887d11362254448891329e2517c2d688bf0a2e1bd48e7817b04d903ae01089d3039e0a3c012824f002e03ac0e180d50e0e21a44e98021002e0a3c00f824d0326098c1874193849e274c01081cf01d6009400b81c301aa1c1c16180c307220f7c147801f049a280c1be8085190903ae01089d3039e0a3c00f824f002e0c440c98339057a03aa19cc5a7139d064e01081cf03260c464e9824f00e60c4414994ad12d10c464e9824d049e469c15e896883270084147801f049a005c0c9830f810a3e6a0c9c021051e007c00b8193010a3e020c9c02113a6073c11a828f05860ed4128801f049e005c14883f5113602147d28fb5057a0e540c941cf81ce030c4ce82c3076a274c012824f002e25dc15e8981037e0f441e6899512e203544c1875f0b1e25cc52b40e780420a3c00f824d049e005c0e740c38186008414782c313a6007c126824f002e27041ee89cf061e2752061c02105860ed4012824d002e070c1ec89c101aa21e406181a7151e26045028a4301ce56dc81d881d0522208a061c021051e274c00f824d049e005c4e080c312ee2604187c2bd039f469c89c829301d702147d240c38ef20b0c1ec89c10186207c01281c3002e035401089d3049a093c07180e70e0e2a1c075419393a6038c40f83e904a20934131829312d2280c08a818f00e2569450c40eba04e541481d40e793a6038c01281c3002e0354010824d140a290cadb9339052640ea061c0250386005c06a802105860ed44e9824d1136030c07180e72b6e02f44d3903b14920a441fa40e785860ed444093c512d1030e44d888d05860ed44e989771306039c4c0402185860ed44e9839b004226741ec89c107ba260c4c0897112ee08bc0d380c3111a226c073d4c92a4d030e010839b133a27044c08251049a20dc07380c3061e25f40c78967132225b42ad899881cf00841cd899d12ee274c4e08981057a094412791ce8187090c010839b133a) (ReplayFast.packedGroup 6 0x3f8a1b5c36b16d52a9e5538b46a267436c2429014a25755dc0eb512787520cca892c6a50aa140061dc8ce68cf32ce433c4967890a259a776ceed20493d5e8008f5708fa3d72800c49708fe4002550d12715425214074511b8fca55cc3724dc98d321f7c6e48d952ab50c868109559064140d681a8746a233049408e8226a06f1f7c130813d049a40da547ca8f0f9d445e7769410971f1f945c74a3ba28e28ec8d851158d721892889c33107a60c8a055c0ab08d5444699f8288a2170344069802ca213451c76e9216996706d46595107abce4ec43b58f70a2034d3c6ff4c9597520f1c64a4c598772316287ec76b204943e60b4816f005932ce10f8c45036632ca878cc77078e2e8a877cc5b06e22d3284fc7d907ed423e023934f02ed422609e946ea10b465484243b386923bf41d950858d4e578c223507f98ee316c5d18b2d18e1039e073818e99b30a8414991c88dc71eec3e286e29777423c5b1837316f10ef666c83bd177540ae8e99217243a46c490c8665243532ee16181fb03fa011c7854423843602bc6c240c7807a031c2114bb1876e0f0c5d84c19a0fe422484280bb205521be077886e948f0cccaee832286d730641b58cba82a3054452349dda87e277255dc3df1576427a131cc1b04c632722aac55530c217c22edc6f70bb5241e02489068c5b1cb431650d187da0c8a552c987154942fe832915905be478a85cd14f23720a4490550b5a7ae4522858d05522920b7c8ea4075806a01d2853c5fb2ff5428e9c1814f0a7542861ef909f86320eca1d6c3ad03814276a80912e884b1094245984491ab17ec46a5099a3de0b848c848d5806a235284bcd85071d26de14d89b69f1b44cc7c6435f9ed60d7a46ac2a12b21095e23b8256899b147c3e342578942133446a8256a12b0ddc1b88bbca11f0ddc1b88cf88ccb11cc04cc66501311cf61ef8325196d026604c84a10e7a3cca1afd5e71b0a0d7a131c2631979422ebf38c1a91e710444795087a0ee0bb48b85083a40645141759212a1034084b3a85e8a09b4134a9a507d80360a1283cd46312ed2d765ae82d6a0d337ac75a82ed1c85419e04595e7287e0e8c169504d890a4d1a825c18f206b616497e47ff850e1ffc142490985aa24241694c4d989a40d41f68623206a0e8c2f442e585ca421a824d4a72469411e8a3922305423ee2821d157237a5fec7e4503f8c3a1cca81ed43f011540e6c2b82d4a06f0a0480d503585aa0b4c2ef976c996332c467d83bf19a940963ef879e99630f141db8ce696b332c45bc8b5906d22d8a16ece7505ba390a4d0d5cd05c7268417482e322711c06380832ea0075994801501fa40641441749144a0371a5c34c8d950e5540664af840c8d071a0c8a3905305da4892805c7910cd21a8a661c725032132c66618cb0a00739d4ae78dea9fe3098409e828d21e25dfa7efc92f091611cc82c4cc386ce0dd46614faf9cae515a7d1c041216d3e16bcd8b6e9ecb413c17691fe9a0718047c24b8796f62d8c5988b2d16e9257e5c3895f29162d924afc95f1a0539e608f8e789e9706740d08f669e8f14fc68b4a79af0e3fc2532ca7914c93c9e11086ed06153b8e05495ba9dab56c49c44ec78a8e1f3a33cc6790be12a6654c83de9d4f02a416c4e7b96ae578a4ccc60930be195c4cc86a29cf304649c18d708e73180c3038739234939a605184bc9ca71884c314e018cda587c77087970ea53776304983b07c21e5c3c8982282cf06640b34d8d86320f7a3b9c0a12d865972180c301055d055e192832b02ad1dbe3b787731a0d343e30f986095270fb43e793e71525342e0b6802c99d33b843a747298fbe1ca43e74cd18cd612f2665d3b3298d1d46a4b87510e4e0a320bec0d102f933261e682d2989b19d46264cb78eea5aa2659d0d50eed3216bc380dc94a3006c52847298c4611343948dc8989b0e9416a4c07b0a651925fec72f21e2112a5eec7bb18992e5e563978703812d762eb935e8f331e4c3cc4abf85b6085c55f4ac78246046c1134ac586fe0ae255fd71b0bbe618a395c72b0f9d2aee3e183a106b90a2e032828a803b006c00e470980821c221afc35f064a0d82553c367180d149e293852b233d2a8e29380e8954303a4295912695330c941d94a938ede17c200ec01100392a3eaad872d0be12a1e3068f58950b2d8c678855d19f106de0db83b30eea13e253cd449033a3d1a537c14f28c91e663cc87ce94cb51247a8495f92be2992536d10b222d29a680c901f08fa406a532c36f1965298e6858b9306ce3342530c14f03e614e2397c62308951cae397872b0be1296e16c85e70645296633987ce8b871f9c2e14a57814a0c1a529c66d0be116b62d6833094a3008c0c84a4da0f21d0483e4a4b8f221e5c3e74a499ee20f4c3504a47829a089a521c2c31b2a27ea51fc12f044a5fba51ec6a5232928de35187650be128d658f8cec945303140608ada944f02f45db4a2582d2395a510d67d2c61287686a915f0d452866399915e942f4c8ca624a118ffa4112507c9fb0f8642e2505c76b13f52826161821d042e3a9c0fa4a078c52283a502c261027a554c1aa90d50be1280e130813d044e3614c3149fb8fba1e7a4fcc55b19f1007600e8f1093e3087410b81f8939727ac4e58bb693d70f141e18bcc93bf07ac0f08226913f227c1e283c317b9227e68783c91775))) (q (ReplayFast.packedGroup 6 0x23435080cf069650042d4908e81173224af3800301162a9c42e8c4589525adca4a408b80c6022c0238c89095e4d3caf380031fbe45742b38c45070243b412186a12766457c8688332988b018c0458047191212bc04680031fbe159c1a5c6a12766509c3ca878f06660e3c1a5834d07de311488c4c89811a579c001892f18665ebc79d4c35842e12f2395c3ef0e5530563ee85ea97eb5a5c8ab4aa7954e55748314aa788fa2a9a5d2c46d08d6179c0424b43819e457a553c48520a90dae553836a967f52e4a2c87a68533010c8eb426384c62d0c61a8c1484c73604688400384c60124b3680031ed60a62131c00328aa098a4d6c5df0bae19524b5c58128c5098e0018263211641ea4aecd1f0ab62db21cdc3cd28b10e56ae887fc870f0cd46c6833086bf19d4ad6912705b1000e1318a7f011a60649a780030092395c7b5808b2bce098c63491f120d24c5c1d1823f287d000e0468105269e579cc0c835f07021cd41318395135a501c4ae86830006011c193808b1cae25ac02f850312fe05dc11b95d503ba4c5c6ff8deb1d7239d475a8e431d2a00ec3bf9334800725743419407266e4424001923520aa452486b839b070d2576a03832506564cdc59f8c891dba409c8ab9159228638dc4ae4b3fa80e46249a6918d2736229c48896431eca450a4b5d109000641548a491f712d648da1cac39504c629fe3418c688737002c7a2439586be1cd4131832506564cdc5fa839519123b748d4839a872b4cdc8c4934d231a5d342e6839494cf4624291934c872b46248c6804123124d348c68f4d284a528437b868923fd0d7e9a7808d06be0b0c1b182631fbe0e540248e570d0650b45338f12872b0d7ca16835f04c61a0c1ca808d1fbe0d8c533c4bf09aa3e745a78c7f18ba31e44d1c23313450e561af8263011a0b0c4ca910127224d3caf38fdf0cb21a0c11f8dff1f3a2d3c5d291c902b6438a1afc3950092022c02f808d30324d3c72b95e706be0cac19282631e26049453383eb07ae0f348339119038247c4b60973494cf02347ef8659009260649a78e571e2604941c7833701ce3fec53f8d3c872b023408295e71fbe19641af832b064a098c99b839514ce0cdc0738ffb1a7a08fc53fd3a70f51299e664838e872b47c41ca48f38dee04e4049866111e520567d391f086bf0cac192808d03fe0e3c1af804910290d7e9a795e708163c443e4835e902b098c19b808d1fbe19647fd97af2096342429f85a90f51105690a90d30a5648121cad1c9082a41548ea80930729000e76e902722b200f421488ab114e205448880032c86071c8a18327216d105676e902722b244e485b803d082a29fa524c3c719a90d961b28b3e92ff5ef428f851b24610e6e4bf902722b20e6c8a4497fa382415415f92368a3b14744bf852324c9098e7ef91f314921d545249801011a473c1c087dd0612579c067883d2b7a098a403ccab1aba33f46638b9116fd098e0828a67019e20f41c0880704c644ba184c08d220e0c228f9c609235f19542ef98128d9b1b34c094f719ee25362533d0552292475453391af24652fd68aa923324d247f437b825497df2fbc59b855d17e92926524808d284e473a8f7d35124221d0490a51e79d0a12ea8f2ce2b0615478e82a803921ad4776830915505d2488a8ebc03d204d474e60d8d1f0c6e347261ac375186940c61a9833097772eec81851d1a28e470490b51cf9fbe1a821cad05521ae452401c8394813345c48e09229245646cc916809923a946be8d98295229119969059205235e481c8e8866524112926c008a4886135904030963f01ea0c2214cc299183529268e78c2d1fbe4814af391452382407c524840ca39f0e3c7ef808d0d4208fc1f787e1274e033ca638d090e62457a856c5e7215947269198edd22a946fe29f853b0b3e14028d6c0cf149546a68ac86f722853e7663f8beb0c6e320279bc7d5146120a679b88289ec348dc926847f20c93d362fc8f61084d325e904905108fe4812403cc9723810b6e16d880690ef102c43b48f78fca23da34ec11b0d390cfe150833e9e4713047ce4da58b163d32007c40b001d2e4611991a8957f0b0c5c842ff85fe2afa51ed75f14791fc602087f0900358cc79146b38d66200243cc40b1b4903e607c887882f71f840bd51ab8ade14b42eb846f0046176427f50898d321a5cb11801f0be121f6130908883a70dc40e9458f845a21f22b5c58f0ad5404628b9010a3531ab4981400d8bee00328d3c01b312546861e991e6822f00fc08b48018fd620025a4c2ed16911b3633386cca19b42dc86682df2029325e858819f2e4a0b7c64b49558e8225527efd623011924be7ef892f248611fc82d4afd86ee2bf28cacc9518c946368a4923505da41528c4d0b721ca0bb480a4fd3a31212247e95189a56e11cc95d5171a2964534897914f013244e28a0d1bd247e0c3c92e4679ac46007c33c4c89a46e47dc8a48c8921ad0d969ef83649cf7124c9284aa39cf6195a288c51115464c12619cc3320c6532c82d4c33986648b424b9254986712442459234982745049054b9d86ea2e725a0cc3318260dd45a05101846e4e4409594c52bce44028b3cd4b16f60dd467d515ba9660ae28a0d213091248127edd8530aa12d6e3f28fda86cb2d941b28b5aa27b3ad424b8dea9fb718cc3a94b6b8586395a5a3cfdb092e) (q (ReplayFast.packedGroup 6 0xe6ea2a81510cfa3edc1bdd0ef17d10dae7ee819b21f5098e7a7805b1f850546131875502a20dec36e836a86f718242bd839a86d7098c0a8836b28aa43a4b718f8311a2007c109821506f62d6c60a437b934210343cd8abb28c50dae304836b0dba46ba1b5d0e90849054613181511b265154a3187e72cfa1b94890836b12ee105c3fa920286cb0dec2f193c082a3098ca2a8151296626644bb4151a8aa098cb09872720f20d9413196130e4e1c94b268acd06862a1c3f38907047e046ca6381f32bc23f440a8804b06610d96a2a82632c46192400f8acd24de584c3938ee112ee47c433b8364959b098ca2a899921052a1ea2a826321d226647db8c13308d2666a3187272c250dae8909083180643041b586891f9248940d083c51675241e06d957b2c05118e23180c501822b72231cbcf017a2c3a212cf8301b5098e4cc91fb04c64dfc890804f24063d2c8f78b4484c7098c4cc901f23f6241ca2a8bbb24223edc8289205084a4ecc7884425a40a4144b1184d3308e325c06280c1092a1d6456d85a3241d098e4cc901f23f6241ca2a8425150e4484131840c884b04ac5dd92111f6e4144902920b021a17e45728b0b0c6e1092131c12b12da007c2318263185a1a842638f8b1599118e30687eb30ee3b642314999a3f6407c32c87eb0dba171410c8998920f241c89091ef184d480ea218b3c920f241c36e9202a3f747eca2a8bbb12ed47ee80f927123f60284a2a927117761eb4a219121167949c632c926f8fd6588cb4151fba2425f7cadf91fb082d49b623d924a950f2a1c3f0879b0b792ba657280bd173d2b9e60f926d16792b365748ae70aba2b32936c55d184d48be61494ef184548662a58a6ea407588cabd9876a40307bc06d501fa85e407c9009219285e480c8908f1f17762cf46139145240a15743e35219ac461962900d42f203e4804a0092030d421faca6081ef0669480ea178bbb21054806a1780db203f2eec80f51fb8e9206845a251f781ca558a60ac6090cda3054b0f51e38c3e12f25adc66d16b52a265448844a3af3e04b4b8fbaa39f453c7e0829d241546d6a22920aa353278cc35518bac46036a571cacd15d20dd45715127aa8217c288cc7c71f01042e310810aa21355ec29f5107879a07fcb2e431780120c5a882cfc91f020bb47a75101806e01da1cdc659135a0e6a868cb770c6e2de2700c24f1c0143064fd87c32c2925c6453874112e11c4eb6285528e1b4e0cb9845c98e26172438650a58466540a685c1751a15427699f94fea1230c549c992f50a9a153c31496c499ff33fc14286a7050e0634c30508f8c165a6261bc0f52e3530be6178c36a0f7156c68c50679a4233b41e38bbe9b1733e431b8cf6937f42944df8d8b260e12448484c618a12148c8604ba78c0a4cca44fc89f191e31841e38ba6a07b1f448c54003a07a0fbc1f5800328c63a4a001d03d0006023409083ef07d643a41c74aa19542484281ec08d00065c7c08f943f02420114b9183448133241404c4681858607b43404fdfa13a46f27e8c0dd14a232127cec1e903be089a7c7d4271ecb588c3504aa18d96484a288d62316861a82074caa101d214a42884d938fce364a7b0c7270e9d29b65f48c750c6e31ca534ca6914da121424b91049e8b17ec7c74f11a41e12548e94ee3a6c6179c7e84e379ec21d04a334df78c2a46d26c6ca5908dd25e66c6905512f248c26c6cd8d092612548314d8da4c6125c82f4aa78ffa217233bc67710bb2a9c42e4d79a28e3dd490b46738cde19cca088d789b0337dc29f4a598cde29626aec56f09f534468f18041007a4052349c98d0bf61a4a38fc71f2d0e1afca184bf5a45a453c92b960521b92e966cb8a4b0585265641881a2920f35e4c09455587de1c9c86a408ba9c21552001c08d0116000cb2295e70bae3442001c907011a2e94045966d00063f7c23c84bf2bca0494b2295832bce58242eb87552ae60e0400e82d723e24e9c3d48b4d187a31cc62d8b91188d241e0468ba50116241c4ca8bf52bc93446bd7846c97eb59142eb805f2b062fd464491f10d0641a47719118991331bc5a6855b18e92fd62a785530a5a1ef4a634995811a4e444ca808b009208fc81e4395872a3e9a23ccbf5191211e48314c89892211dc82c4bf5a0b6490c242925488f311e49254ba5b002022a1a5c9ad0d350c266108c270ab62cf2045c0030696579c6448aa710ba022c04683091fbe1d544d684d508d90d2e7ef808b06960c221cdcc150d350d2e8f987548613022c0468c89024a000c7ef83092f622a9c42e8d1123e21a0c1cd8bba86133f7c045808d1912579c00186a1250e0d2c5dd8c968117022c1c583810612000c553885d011a3224092934f2bce3f7cbd787e708d611b43fe8ba5298e21b465b86730aee168c54c8bf49a231964b9a8c7517d231cc9d386370f52499a5fac7a916a64892045cfdf0cb20c240018aa710ba022c0468c89024a579c5fa832b1ede1a0cb9a8be9285a4e9c0b9953d19fb43c462d4bf5a66e33f41c781ff284e3e9c3d491f117ea48d267ed2fd2f5e34f4235859f0a7d33266998cab96e2328465f8b9119e10c260468c892bce0c241a5c4d51e750c261a583810006159c0468c89024a4d3caf38fdf04861a849d980cf0f2a0c2441e886d280216a4ade84ff211e268465c8c6c8697000c2b38c891fbe) (ReplayFast.packedGroup 6 0x52ec145830697e33eec086905497db08542644be597d62f8c5f28bed2ca62fc2565cacb165d479e42098149cd7088473551e5a4a6453c14f920aa337085c9d350f190fa0a32087c23529b6043a1e0c567078142062bf9210814f029c8f34e33815e153a2c0c92b0bf638ca03dc80b001201ea211c4230b01280e1f78a02929325240e7426b8efe09aa06ac50b01a941a6b3d928e961f1ff4587501bac461a7a801c7e12f51102e20591e482a713f40a9496785da259a0b8c7d502e1381e1e78e06971f400c83442ff843a0bfa2f2c5e5171d405e1bf8002937f160c4df4a53849e294a53dc01f2c4629ea4fec01f2c4627f25cbc61f21010ece1d98284940b048c5cb49d187da2742129c5b504a5074e11781d294071f7c80d49eb849a280a128c251140909ae2fe826a8ad708bc2b541b793d643c20a9c153036d2ece48885c8954b466c8a440af8436088405742e9954a4a8417491dc839b0edc5d941cba1ee07340e59016a55f0c2c52b821d28d12206440866d2e510ba61508f4f05d23ee2950caa5033e466e90b82e920a92a968a3914922b2454c8a187810a4a1bdc55241f99e1607ea0d7c1f9035e06d428050f7a1ee4a840e4906ca1934d149574bb197624be2577c0bf15dd00962fb851f00493f6e33697552a65291eaf58a4686730ce43e74f8d8fb20b027b9c19d03423dca787d159244e0ba483249c38fc216844e14cd99e1e3e9a547c7bd151d318628f906491e314bc4784bdf80923e347ed8cd900b52cd6218842d0b5607f24cacad9045a2cd235fc015009e2f7a105c7db07fa276c44b820b132912e6630919b0a16432225bc4b9096e1afc226496f80c225ba312d2f50f4e1892959d2570f0249424b0d2ad0a5a2582956c54d0a9e1ef4b6d52a58fc23654bd452a3a6ca418294ed29d24c14886c2c937d24414a767e291530afe48ea8c2ca4b07c1460600a96dca03f407c4c391850bee460294dc59f08dd4a662a98d3ca52f00ecb705295871a000a949ca3117814a4669986371a694a3e00f8cb507f1361e497919f0b42361a946c7e12f114a2e3f094c6a4ff03d4b6a51c785520c42842c18f2109112629a927f0a010406a5c91c681fb5e7c07e81010891471e8e398590baa5b2a944c82f02c14a165db858d19e901fe687807f30754a061c48658a4ff5edc29f50c3a18643225e3d32330c516162c28bbf1a2e162468d45858b0a34c42c68bc28b0b16142c98bc691e3614c4784143864e050a90dd053242e11fc90d527d83362cc293cc7e719d149deacf883d09b149d6a5c8a710f4d2d0e5a18795151d1c2e3a0870aa4e30ccc4408cb8938327043535221862a4e4cb5851fb821a3e028e3d4b930b221e4be583049eeb409c7ba9054943f02fc50f51af84f20aca1e0c3910781467e8cf94d124a1467eb579055090e416a8cbcf671f763ed43f88fcaa003098409e4a49a29e494c1508fc08497092c9bc43c1a2a626bc9184391a2a649841508fc482bb05748008a4907220f040ae517f99ee35241e38bc8a2fb066c9ea517b8e82309a312c6a7050a189403284bca24f591c2e440fb897603ec6c34e859d0a1362889d6eb218d43ee68e8ced177e50e464e44dd8f7a1372877d4c709b1420e356950a9ffb2a3c2a841e783ce07741134ec78c3a457a478cc990ae23b1c47840af815e1a927edcffd0526471a421c3bb10853f4e7ed8fd286c336141b050798ed245ea80fc9870c0a17ec986450da03e143483c4bff97fe2cf46128c0f17222fe2478d85328d5232646488f0a0f345f48c25001a00233ea80fd19f232e45fa7eecb71183e01cc5814fdb8a32146c96b48f191e24c24283932c9fa74bac28f92d29fa308cc35684d6914b0044452450d8a4a14348cd4cd7817e04421eac4f92e8a26621d6c55307aa1f0c1d64a8f8f861f243e58a8e91032204b38437386e62cd24cec0db02de078c4ce410383d6078408143ab81520eaa19cc67507520ce48634bb998da33c468b8b031a6e47dc6914bb19762335c5dc4f51a42648148a2833b20a13d2eb3d96509e231a343884ed99f662ed2734cd950f3d398e81782270bd203ec0164e4795c62d4c8294e1fa0a648740868fb89b270f7c1948cb6980f0fb46038ee499fb55548934c158cbe53b2571c443289d28a670f8756939748148288495241d198e4e58cfc888728a433140ff8886113400d80ff1b0e12e2483c90715c5300e3a38c88944f289c57d4bcfae562d325d5d227244a1df491047018e021fd24a6c09d1cd11a3e347894c972b3f048a79253107648b25adc19f204d2d1e5a38f50968b2c2c1ba8ad294ab02f41b7ca5517562cbc1b78bbc88470884211416b842e05ac0fb4b418d1a3d7259dd0250f465ee2587d5d30e2e5ee257ec14d2de12b76aff8b508d1f4eac3474ad7a2260cd20c4c3232ce20622566c5a90f492aee5b68cbd19da17b468f4a8798462e7c6078b2d1851132668785f109923f6a4d1c6011cc6097a1bbcb41172a2dc41bb8d0c9333614c27c4907920e0dc457e490795a20dcc56b47f5865e391c19a4713a5fa1c4a33bc60b12390dee7e992ad25464a920a8c37b02a1178e9d39734884b5a442e0415182a244845f4439ba7ca036a1bdd45502a20dec212839b0bc6135425f94550c5e05445a68c5b18e6268c63545e38cb251540a890e90cfa26647db4425ac46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a60368f25158e0e2404c82c300960a3c05482a902ae4b8406881730d4a34f20abd5ed2c4634bc97f94b30e7210dc7928ac70586012c082833902ae03440f781730d4a10742868d1682af046c0919383097e012cb1181772bc2037434e95af274e2ed497140a99e4a57b408d812327060b0c02582b3267e6164016910b0c724e9c4e24099865601b61c6806d2c46269c03681570132568c9919623047e089c6978c112b460aa460686830aed026603694b32c4634bcc0995ed25fe08fc0ab82a901524d5c1908fb3176a0262054c06d02ae0ccc1bf94b32c4634bc63298130e7257b411f843705520a3c082811b0b725bac191860f01520ea497785e9266e13ba307c06d2c4634bc632981302ae0dfc199823f02365bac30785b9086e0aa45da808519264f94b9a4c93a966588c69798130e7257b414781052bc216c4810850309dd319603696231a5e055cc0994b3055231947d99625107931965da853f2e69298653095be82af01b4154838d02ae033c1e9883d18ca324cb118d2f1bba0b548f897012e69324ead196231bba3032632c1572afe0d8c036838902ae52cc09183b52c464e9caf68c64947312b453444efa23253a495b90b482af0e3403682a92c462c74697869b14724c8cad18c0d00a25b5407a971b1cae47c40ab973509de3222606d6231a5e5e843059361107a19440098d0f05ae47c46444a39871a01b4154828f2c4634bc34d94b30e7204143d48a392ffe3032640c19f2469319699b92d2938335949af4339938245da036c33900da55fa620ccf117c30f0c5e149c1a3865fec7f3433980da504ca6187bd06725764159838d13825d4c94c433980da0ce4192941318812ef65f08d1307922ef2620c38905662704b1186a113892f1e5e58cf91a862cb46a54ab999ee2f246a08b2d1a9128e68e291832ff63fd219ccab900da0ccc15989c12ea65614095837f2c462524bc6828d067224ec2ef92ff1f662f1cb1181050d825f7c4c195bf17521b2c51c8d5322992f1e159837f04c20ed41c4838d1f612ea697d9156957301b4a0949d18a5a10ca19cd78d051a18a48c2406dac4601b426a8ba90672603435087e11cb208fc1bf833313a22f1c15949d182360acc4e8911286730acc13d84d530b201b4b118ba9048603d472c800f0be621dc11f9137235e1a843f0828f020a0ccc067911329b202a457e8339158e152c65c8ab8975301b4b1186a10f2e332a307c7e1291e1e7a2d3c5a7196d09366208c651902324c5d48d7b287101b61c482b3049a01b43158f1a849b0a3c082922f1f564be4091811b0c1e0cccb75837f056601349c6824d0bb23ffc191827b01f200b27d5d33715733eac88c97d90f8e28e49144a61a5764122307c3b5071a0dfc97c81230566098414783632c461354530860f271a4cdc6068fb125a64e9c3c34a6189aa0ed41c6837f25f20acc130828f06c6588c13d8ab914c24cdc6068fb125a61e1c3f0958094c3048c08d824d009a548cb1d8ac7274e4c0c0c88a61195d4c0e0be86a501422a627ffc5d50bb22744191460f8baa183cb4f98629f6331d46238c5b0bda2d327bbcfb11f263ffc7bb8871201d2f165e58bc50ab62cc2980c00d22a14bee7e48a39247d2ae63e28ab929b14be693f838d06fe568c99182b3138208fc093986305fe47c4979d86119114bc63cc94c6a5c71ea497147838f021e0c93552eba4c61dfc9324c67acf2319a534c8b3033629a2974c5fd0bea49a252cca59182143ee2a386270df61cca2bdc7a921f50d2e32c89ad0af61824bf5834b1dc2457a5b5c1f116d6079a50cc2431cb228624e2d623020a1ea433189c522f11c0e300870311994b9e26a8df6a5c72e8c6398c3d2872316a970cb530cc64b7e3b592dd8fc21e7a311c62308994b4e6998cf1074e4b4c68b52d9831e578c2274f5790ba345a459cf571165117e456809508bd4b5e5cf8bcb0c6e2f22948d291183d03ae68b83a719e234cc5e18d23078603aa6fbcb9f183a3094607981117d237dc60d52d5918e2f0a4e2cfef138a4bb21b4ccf1197e0da469a52d381d6348a39cc73928151b163629760a5a31a2c85752cf98e62e8c62d8c3d0cc61ea4a1c4a5b8d5654321d3cd1718da1a2c69940a981525bac1d38a5aa59b1ea491252c396a651a43314c2f985e2fa295dd61b1305440601b96172201367688080371b394136b0392128aef217463440ab8aee02aa64ad04d2a291fe630187f897c332541e283c317c13eb62fb8faca5733f1c933968f22a946962fd85f70bea4692917cd0322ae17d48aa51b38c1a1a7cba08e5926fe19ac00895b49fe72a6439e97b8974f4f04ab28ba692a3496c91e895124913d4e60e8c25173e48bc60d4df7845e3c8a3bdc6c90ef51fc691a926b23fe1fc48724c0da46a1f1c8ab45ef8bde5c4428043b7876e0f146064aaf890e48d251ac85d14692a9e55391f091673fd47f984851ea518ee4598df7155e211442387f3123618ec91e93db237537de6fb9154916748a48d993db1166247c6e09232a24b54248aa50c3804613bc8924df7a29637dc8974faba2aa1f1c9194df79f56370231dc63b1b8237da16ec2dd1d29149e2fc84208a1b067c293850d28d6430a403c567100d4adea74885e96b72d6c82a52a1878a54c24b2c965223344647dd528fb0a219acb53846c92f71b5c4bd90888517) (ReplayFast.packedGroup 6 0xd3e93a907d08dd0a1e87182a11ecd09f619989e5064633f4a2d845484172d8c4fc8cf28117082c3638021097e134c045838906fa0e2c887970d070a50b42c1879b079a1154143945d04fa53f42cf8be515d241948bd906084fb404c99b8ae30375022e10586d709a61b7c010808b064a0d3c306937f201600443e7872f04fa4dfc0088a0728ba1b7ca7e93e50c1a134c1d687230e4225ec529873d15c62a1a1d6c38f20960c2213ec60d20161f3ca7e837f071a0accbbf887d04fa170429c82170df621da13ec79b1f9a09f21a7c08b0416134c36f86c70042404c25f933703762b8c1ee93e5177106ee832902720c241543a08fd71e99022e10586d709a61b7c010801f03764dfc04586d709a64dfc0098f3b0dbe279400a860d166a53f41a785c10a72231c10b83ad071e1afc2678968875b0ccc898831928ba4c5c4d08b9a869f1b5c9bf801129fa183436f8a1d0b52281c4ec945d0cda26845f4408b80263cec4f28333002253f4306837f071a0acc35f985904fa170429c94e5042608543dc808b0cda550213ec60d309a28743e186292efe1ccc846800e837709f410586c70042404c99b81bb154a3c3c8ee8741284a17347a6427d804209f41bf820b004216ec14786d70dbe1b1c4f28a4707824cdc5718f7485970d44143427d83fa14fcb0692d48417008435084d904fa5d9c105427d8d421f84a04824129fa19ac86a85a9274e14e410b91b30a8e12f2105c6a128021f84010970104164ecc2e0821704fa58345e18d1716062dc450f8c1e84fb1a841e993b309b2008425f867b06fe0e34165827d0d865834403427d8d4209f452542cb897e12a459f960d199109f625e90fb19725fe2105c6a113860084b8094010ef20ccc0aa8cb918da2f0c571980718310086010920101b6077436f94c083bb5bfc06d4021865650b40104177a04e3d3c1509060804305dc2698021064e0cac0ee820b069e0e3a0eecf0f23ba1d040ee417780420c9c195836302ee082e39a81ddad42407c0dd8aa51e1e147c14c8427284a22ac37b884f23ea413c5609142837719f4a4191d682ef056425f96a102462a9478791dd0a3e4a443a08c2719f2351c5858b7902e6265410541238cfa29b47e34021871a0cac193837f071205dc35087792d420a3c159826102462a9478791dd0a3e0082091c1dd28021f842e08213024505de14786c70dbe134c15998592d420f040bb89c30eb206ec0eec5a92e6906eea0089c3051e1b1c1e085c109ba1e8410a85530eca11241d94177ad4206ec14786c709a60accc2c83c104c21b5c36f8455251e05dc2dd82cb30c60a3410d81dd028e006c45283ad191106ee15986c7051e007c1e081bb0d323f6c13e92a52e6906ee14786c709a60accc2c83c10ffa098436f845502ee16ec0dd82cb84f60b2a1e0caa51e1e477428f89648597007c16581732e690b2eb9a8d0b01f205747d841bb8cda54cc16b81bb30c505dea6085c1042608540bb82cb075e1f0c2a98c88876716141e041d1845a02fc0e842cb82ba3f4c6bc4283ab46049c07a8dbc820304041658a1705960b0c080823700da034c08d80d10802361456395d51e16014c1418dbd020a44c45da945d07664ae2141c2832e151006165806d285a0e3a165c10100da0b2a1d9d62314d90b2e11b83d707ba0f441c782cb064a515cad180f501ee36f48f8834fa0963222165c4bf01a6046c0688f9d069e3614a2e89d313ee28044fe941913e90406080942d020201b41c784d52c4644c43b9410182020f6406782cb064a135411f806d071e407c08284ef07661004a2e92d91f5510063f0806d071e0d4497843a3affe48d2080c2cb064a01b411f84d502020df40ff83cd08024cdc20892f528ba13bc626841d074513be0798f90883b135478d94350e5d0e8eb118bef25225f7a080c4d5047e0ed425f806d2c460e3c1ef810107461ff41d98227158e03d442e857a8767588c1d9410189aa1044080841c8823588c08287a91752499a165c06d05960f4c067823f0822242407a869d024d104626a83d9071e033c192962329b21074277901323e229b47e3906122aa438c8fe926723be48f49d281390822015c54444ef89aa08fc1c79623009a32141d9c34f0ee50b2e03682ca874b454c931924712ce417a165d623047e1354277860f07be0e8c1d282cb0d4a049c07880f307661dcea2e8df68d4b01343b942cb81ea0b2cb42812689df588c277837d03fe1ffca2e86a523e229b45f58bf717e61a1c93346a589aa0ed4b1195232d823d4a277c4d5076a588c082838f0e7a1a9499191f11fe629b427746a589aa08fcb11804d190a0d3ca2e8f528d3b013449e460f83fe0f34484450d91660a848b044efa0c24554924896724cd107635390848673066c871406d871a01b2174d73d305505be03c94611e41048e9618fb080db01b4b1189a7024502a611f91cc8133419424b923680db01b419582c3013202a40b4816f1f5d0086010911882ef159c17440a9824601b4193837f0132588c0548639114a1a8472c80cf05664c8c14682c51ee102a60368099065602a20abc23703f605a40b78b6a824701b404c832b0d065cd4054c2c302da05d472b96d4813301b40548099058608fc0259753025e289464240a9824601b4193837f0132588c79280a90d42396406794693076203415994d930c5)) (q (ReplayFast.packedGroup 6 0x201e4f080868fff0b0c3ee86470c9a39a23e5c7bd13991ee62da85b31ac51e5ea3c87650f391beeb9984288d7f0ac40014145828a2b1a31dd4410f390c8e01d96930645178e01d80351e9d0756147800322410426103810903a90a665778c7a837f0a6404481be88331f6494941bf88320a3c37d829901b618340df4419898a0a6630482990d661afc35082990c121064036900105651066a1382990df61afc304841928ba4b9a20cc2990df61064503823f09dd1066130813d019e457c94542998d7e10649d982990f2e531a20cc0030106049437d86bf083244d49d386a088331afc3508003054e0e2480b8081023a0494090860d0c1217cc2ea867b019e10642f19665014a3f6c1938afd0a82000c040828f024a12fc9d38f1b266e32ac31d45e3a52a26842f141fb83ee0cac0fd435786ae444a37dd40105331afc35041bb83760a6482a46bfac46182435f86b30df6011c3b9c00321360ac237dc60d0df6182435f86df23de588c29f83352af61d5463a85032c461b1c68881bb0ee62c5c05e93e517a91dceb1180c1018a4f9457046fb8c121afc359806f0eaa1a64b11860d097e1bec63a93371646363c6af80c10222207444c8a3328aa343237dc6bf0c1247ba35fd62301111ace15c81508d4b134c9c5469db0d6330a34dc1ef0e1919962b88de68b7f16fc2e087eb09b118fe53a84d88c5b0074372462989a6508a238c6ab098211c2307c7eb2ade4d643598bed0dd51616bb18c008af7000c0a84557800604aa267c003025d1336195942c88470cac34143f987d60fbc1b642d19d1e4eea076d7cf01d90b1e893897c830f481454a91448283588c3d440dfac46050406f8d2f3026133206fc003055a050426a864d01be093c3f3966d023a0484a2a823f0106588c7aa8187154e2e3c341918d12ee43bc163960f0bd616a485183df05a235c2163c683171e0b1c8c493831b3d0b1e290819d16fd061e06f81412c46000c3268f5509aa1ff4b3681210aed037e3f380030c9a191c0a084d52cda048425f82ad28aa0aac041862f2c4654fc8778187058e037c3179455097e1354a9f82c70fce5154b11885d192e604c2aa8bce81bf588c9f6891701be1f9cc359455179e5ec2163d62318ba2d3c63f8c3f18f2283411986b101da20e449a836711963124aab84510845061e4d093b323e1050687482c71e2603c4bd795592cda0fe400182ad28aa0aac04080832c4634bc58e802d030e05021bdc79b25190506078953f2c463044c0981410cc90b1e87482c700062b7cb36955901460aac1fc82ad28aa588c6979813099e300c26f837b169e317462483670cc90b1e0018083058e03721fcc00305560fe427ad39f10790fe61fc96231f6643a469743f98006093c26e84f521d20fe227ac23f2852008cade43f9899e59b41fc8c3318d10fe626796230cb20ab4a2a966d01020a3c58e82ab07f113760418e571ae2028478944cfac46196469784cd09ba0ab4a2a966d01060b1c26744dd847e3c4ca14971b23e11336b118659055a5154155812109ba13d44bb895f0e8e133227acc6909bb135409084bf2c46196415694552cda34bc1558aa710ba25e44d984690b42168c96743f989ba304c4828b59030e0fe226ec8550ad11336b118659055a515469e823f274e34bc34d80832cda133409095d9099f533c06e80a1082e1b0445f8854899b5154bd78aa710aa25da262c08d02a1107630489d73075104630f8f0088030ab400143c18e9a1b8432c43b3979a168c69684531a890eb62cf84eb0c7e17043e19708870b193c69e4339ac46036c4978c68864700ec9a142e3806a4e820a1c32b0285088e1bf828f0112088c35094fb15c64154a7d9027033e1f1c6c3892f233e140c31c80ad0f3649c213ecd1d15fe131468a422384460e241c6837f01122f7447387eb199e1f3c35b82b304c25dfc00d95bd1e7624bc63482e31575088e0448223051e1a84a7d81be84470a9ca79838d051e02243638bdd11ce1fac66787cf2b7a1adc875901f0c763cec4978c691a3e45c485885570f8d022600e86dd04fa47ca00ec01d044602c478f8dcf064602240cb8db106560b7433e43238446073c00e813d04c22bcc1594223803a088c758813d171e390c14a8be8844700741c6813d04c2088c1f687c104320fbc3e583eb171e0acc644973523024f942e093a7225a15441ef83230a5e0cca00ec01d0dba47cc00e827d8dba0e344d3426f8dae372200ec0211d02008400e9801011a0a3c3509401037f2b8c8139055099a419200ec021252a134c36b86df0d8e600480b801f011a4604a79828f054e007411d94c12802168c22a8fcd292a407c1c290d50f9e32cc3bb8dff2bb50076269802130021b5c36f808d054e4a54363801f003a1a6434b81bf0616295c10b826f274e2a3c69e41bf8d8e007434c808d054e53cc94a801f2b7a06fc19c8c891a7a26841959700837f53cc8c09017003e018ca4a872f17fa06fcad38769038209f219cc62d1b91007680f94f3011a0a9c1479295202e11547e6949506720c1c00e95a706be1f3c1c2c3850e650ce622a94951f9a407ca79808d054e0a3c8c092952b7a0ce41c2c5410c750ce66448d3d13420cac8df408b86723f1a010c08b03ba49bc04580db03ba5c3401081dd0dae1b7c78f8cad01b612fc26984f527ca500489d8cb91771) (q (ReplayFast.packedGroup 6 0x16022d2c6b52c46029400e83dd0446017c2d285ae80bf2bcc6db805d00be277a1eec7c107b916be35a80a52c461e44130813d044616bc032c261027a59ec032806913bd1e4605282b28d6b588c052801d0ad218349af80112c8a16be1bf80a5139203fe07f86992c8a0294b1182b90b5e02243ef85bc8b5f03fc34c9645014a0acc15c935f002210c43c7879b04c204f43ef80a52c465c0c00e89592efd03fe2d480ff0b5e1f7c0529623044600741eec7cd0dd503fe05283dd0dae03fc3c8876b056240dc38040ff87ba1b5c34c87df014a0ac4130887d027a4224c2980fe87bb16bc49486990d2e1f7c052962305fa1bac35a919f1186347c9ee83dd15c524a6b11905111b3500457145afac46036c2d78f1f0a7e588c7d448c3ac46007c4d94251a74609443a341fd83fa2e8a43cd70f062a0d6a3f1d74323c619423c1cbab0f064baa0c5c18b06b11e16249926c8e771cec86492c68e771cec95e851325511cee9a2850f254d1b6e5ce8ba0884b390c36a84251d2e1f0410c85c127a6393c3e346d5851e000c56144258f82086421246cfa2a6417c17692628d272bcc03086be8ccb588c5c28b4c82af285c99195a302ad183e11f8665298d171607a84ce8b4b239c3f58bdd17b115a63f594b08a97440c75381f48a770134b5c44c9812a24a2203c7e3080d127603682b8880f08f4203449b845608bc5a54357844e0ec41ab87ce881300ec1dfc2950d2505360a68330876f506403886890fae1ab41df8761076e1cec4da43b78ec21f5cb1e892d12961b3c3a1878487670edca9d4387997214ec69a42cb8f861ef443e82ca82a71bd47f4414985863bb207dc7ff141d038619a832f009607bc0a4400f84de040c0df86a30cd60294b1194fd001e03846348c6d18ea38dc900933681c33f34a7e81bf08aa294c26984bf2c460e1c5dc9337240226840f88d930b61003ebb28409020609bc26487eb037e588c26986d7097e2ee40078cf30ab2152a007c6a30cd63f3422a8a53003e265425f80fb1602345469680c1078a558c3ea941701c2003c64f40fba9fa12fc33d80fb15fe2c341e28d7f160e53dc06d921b07be3b940a98c0681f72ee42c1823501ca03ec69080c10226206441a88c30936127429083b30786075a07dc235078a558c3ea951101f653dc571454b95a62dec5b78b6d23ee2d8a204c1030992102463644c9814a588c04488d8881331bc2ac8b4c870f0224a2a426f8fd6040c2dd879b0812588c00f80a50d321a5c93c940101b616a421685a115c609bc2f0838713de326499b43879a2e34d45e18cf118da3e34698426fac462b8c36b801f2112414c5a983ed04de614cb9b979713de2f82081c1bb02050e0e59e8559184108a65818d171a46130c5dc41bb8fd60294820410382061fac2e28215042653e4a069623003e036c57181bb0d321a5c7c585a10f363ff40aa92c320a506ee08187eb0b8a086410b9623003e11540dd860d26be53f4c26838312c226540088d570e5d06ee3f594f9045216c4281962301b606ea19cccfb19ea40f45db41bbac462b8c05286c7037508a6a0687eb29f2198cb118ae301b617141148583014a167cb9a92a31a962de469a8cf9179605c40ad912a82071fac2e2822929f25034b11867b1a7a3e2c2cf944d0cc62f1c5c3855b1a3234e469f95d719e503ee6908d1b0d5e33b2052c3390cda182435186330c8a1b5436d896914a6554cc298103014a3f6c7bd84c8814b18cc19c866d0c121a8c4b4864501f60aa436a80a50db6294caa983d3255d0ce619c86dd0db6588ca7c80da8673040c31983390c8a193c4b486db0daa1824b11801f070e26549cc873330a6132607f8384870f040c31983390c8a193c4b486db0daa182450e87331f9a1e6c4d08c88820718cc07d82a906721914327828f12d21b7436d86d50c12588c00f83870992614cc2685f114a621e433590d521f6152c939810329f224bc5718b5a8207073c08180da89931b749569623003e182436a89690dba13249af80110c1e4082264c6db12d2588c00f86090c66191426485f10cd219ac07d8a530daa372415686dd281a53e42e280db04262a644bd44c98daa588c00f86330c8a25a46e48fcc870f1b74c3b40ff9d5e14d207dc6090dba61dc36d85c5042e1b5407d84bb099218cc10a962329f2036ca0683390c9e0a3c4b48a1d01fe179c336903f0a9e61344979019070d03fe30486dd30ee1b6c36a86332c4619144b4801f0be203fc35144c98cd61d6420786a281f718cc36e98770db6171410b82150672191432789690daa1824b11801f143a43ec2b4866b0d4613242d080fa8ad3355c91096e8870f2ca42b440ffaaa61e6c19740fb81fe03ec3ac43838cd610c49af94fd0d46004c29c85a508dd0ce64e69623003e1b54319864514061b7436d8609132a1a8c335866d070653e42e280db042642844d0833908620e1a19cd4f9067127361bf8632938b0f641c749b3932a1e8435149958cd228da4bdc92f15fe419c70f46338dba18244bd86a312d218cc3c7987692f725a436d962321aa617c3a584c48c671b6c3049623003e4e6497786330cad25a636e86db2d691fee29587fa92cb0a9c0014167853a059a49ac605006a0a749e049178556000a459c05705c521deabd879b1ec90c5e18b9100907315bc538470983361c22406d38f02c1) (ReplayFast.packedGroup 6 0x3340af451791421fea14dc29b10451106020852b088102be057855330c21f0c33c44e78276139a279c22f1c5d13962908e9689470fb45d88e9488bf036c00e44578fda1baa220c7f9270110fec2e8ada8867071c74a416f80ae05ba20dc0a51cb2194a1f2c47718550bce6d187e905e50f2e2cf94e484a710c419a40538e82014c86b851f216e099c451891b131a432c129883b1ecd014e30690e521ce42dc20d83cb21c21df428e87410bba175c1f28499091a120480a90dd21b60134a9180a326524bfc760853909e6127c86c802d00a637bc9b7441b851e0a840018f6687cb439c3a0860d21ca18bc1e590e10efa34841748d1e8797183487290b70bb20f2c21788272a46005486f9015235613fc46690db0aca2114242845e8797439c30690e50c5e1d041e590dd0dce1b2c61287ab1a8d0f2e873852d21be1bd43a085030be61c3c85b860d21ca38644a0884f119a405441486951ecd094e85b8043083e4cdc13388ab109e3d8c4b290d2812f4184248849900f6106c1e5825307ca10ac99394b50a6646ac8c893250dea14249d288451096235c4889353012e4b921f2c07b0932124420d83cb04a64c54a5a85332356461c9898509274a1bd424c9315108a212c46b891126a64b6c04bc1f10652025c76993c704d90f2e248849900f60f9421983cb087b17f40d28184886710f42158ff9262a10cc989443da64e4c948028433a35601244e843e587ca126403d8523033610f42159315262615bc2968433230d10f6248849900f64c9c992856f0a5a4644219c15511ba04e404b441ba65610ac98c43e58a2e04ec248807b033623741e5d1910856461a129d11d08564432122d1ab0a5a10cc00980151dc5058e30088e111ae213c49c8abb04bd051622085cd26d501ee33d800128a2492423e84850002424c54481630c0201ecb48901c80f742cc4998523034a2134854882d11d614b4ac18f5b03364ebc09c906b09fa15042b04001a49211f4919924908ee2a24000932b009a058c30095230a6614b488e9325007e069449993cd21324b9405093c280ef00fc4be965700f6213202fc54309c9000654481630c020004b48952321ce14b402f932e80cf0514b98405f80be403c0cd850b00cd01ae14e965680cf04ec02f86d32cad017e7a1882880032a240b18a950002560cb22852d0baa017c272806b0a825a1a02fc1211e5e017a000ca950a46058c01f867b15125a44033806b048a24cc426884b105a202c48883cb0b921cd43a28253020a0f940cd800100ed0f966ea81011fc10f2e3bf83cb148e401a1e5c52312662134416819b0002202c01f8077020a115a129d24908ee058c5448a9500ce091449988491246212c48885230c025a44026865f08ae1dfc9a986910b9a1bcc378808b1266212c48885230b921cfc3a2888f109a202c41688450fe600fc00081610386035c05083cb04a6375c6e9841b1eed0f2e7848f0523da4ddc356887084a70b8c03b843f087a128c46f825307ca0f2a22bc5231266213441680db2af6070c7f6841383360582122ca9500ce01ac291816315125a4434582e105d60914abd89d523d10916b11808b24b614b45c9406b82c613942a1923c80cf2a542918163007e01345448601048a4924209938d2a4617542968aa5062a1134029801b00ce01ac4ef8a570276069422b87f71266244455dc68d2e59277e79790072396277c0cd829301ae041403a4aa59512548c2968a9502c6150492d84e58a46180409d86f5034a139449988d70d1a24e40a34a9595125a448714a87ab0604845434a8facae002403a4a89a49212049304163a49212048ce924908fa058c9194a598386036a0b1d24908ee464492484852066058c7c98e5f1053048402f4163ad2249248628485206620a42ea8163230e468ca91852d23321bd409d85231cbe01bc544854114b12a2602689c1088e01ac03389df2bda59ea0b1c4852066058c523919882c7468c2918162905312149c6903282c704ec019819b0a8620a40b141478a125cb20a2c147028a32d2543c1731b6d29e694488ec94b3139479588e094af17f437a85170ee2238446b884f12723c444994a478a5a548a0d2c84b1222213401f86f5034a054a51bc4251cf128ce052875494531714a574225844a29624cec4251339289600a90c293eb08544fa4a1f884a469a50bc4251c591a963f586a4941b0124aa24a07936a543a501c0df011926d6b1189b49403107c482466f8cde4fba4fcd02114511f7e3ef8b3a82fb08dc0be41f9858607e203fc0a500fd1c2e2fb870a93ef109453c49f5844248624f2c4c7098634a24a2c23f0b3e607a419c37f20691bae37580a50dd118b631686ea83a303940d4845303a220cc46288ef094a1ec44a249e19b320b5a4ebc12500920b0c0fc9691157d273606d91f0814f11bc0538468939308ac116822f15a126d6350957f136706fc7aa41cb839643dc83b81c721fd18ce31991f292f715442a78627089525a6147800292b30e24001494b92961f6c3ea8d6e929734043e98d048187030c15b492d8662458cb3844f189e20822494cf8b0d41230e69d8d190d0e34fa3e6d623039d1f061508057006a0b8c9a1857f108a156cc3c4791a822054235ac0452d7116be36e91f287c304345b343dd8c125e4c3288ec707c10076b1180a5003a0f7411145818c2a)))) (q (q (ReplayFast.packedGroup 6 0x3d9c0b387c0884b02f45e4440bb096102a204c71715364edc5d18c5918cd0fe69129053092e485a1f8cd8b181d0fbe2eb86091db21a0a1f6c0930f210fae51b800280cf024c03343e5ac461b0c181830101be0ac21cec6b908ad0e463058b5683fb1a0c46381fc867b1e743b4879685df0e441778fc1067a588c5818d1709861fac69186b70dd50cf61778fc11a660cf40958b03098e345a19ec2ef067a1a821c8cfc905de3f0468b848909223eeca918f4e85df0e7468b83e50cf62c84b1187eb16060bbc1c88f4f017e125c2428bc31f763efc2d1947709561b921c8c2ef07ca19ec1ce8b210d4a348cb118b031a2e34dc25f80b12a460e440888fbb0b46205c40e847d1786231444c95572776328435d8cf085df0e741f28b211f8a43d417743e59a2e0e747e494fd1f760f947e2849508f63d3c7df80a322ba38ec55e86a087cb3f241ce800f0d410e76a008bc305de3f142d0839d072257b406d43919a62345c691940307210e766988d171e9e02fc58195ed2daa348c256839188a63efa177cbc31a2e0e447a780bf0932120c5818fc905de3efa1c8d5231f7611ec2498fbf1f920bbc06d433d9f82548c68b8fbb090e12242398fc51f923efc43b89c32d490ceeb118d3280cb024c147806500f6499c001833a80cb0cf4933806524660c8c147896f22420e7487184312d2217541c8966109322674830439d80ca48cc191828f12de0cf4933842b247a45541ce9261048a496c02f8706873b0194919833d24ce126429d9060867b024c032923330020cea032c28f0006024c0329267067700848904065930e0c8c14784970926418493080650146266c2e890e30ade496c001917d1f8d0c8e147800328b90c860e3880d1581014e871805321cd0bfe1708db485e33e1c42242ef8cd657b46088e3b2da90b76b2c88090ab63c8215fcb3116da03145a642998126278214ac30d2eb5095e3cd9870848f39f4b3e407d88c60a645d1407981260464b118079186e01f44d6824700da0aba123d62300f230dc03e89ad04420bfc154824717ae34ba123c0f500f203c4169831905fd01f603c8c370bbe03d47d380f30232046c0788217043a02c410f807d229e455c8a691550d9611dc1238ef904ae28a4be182fe84af0464b1189ce848f03c407a80f3043e0aec07b9623076a095c17882b310c22fec5d78c3080fb059c07880f5023203cc03c821f1f4e046c082807d1f923f1c7e08fbf0d9611dc12b8f9b164e247c46984d082cf18042fd926680fb01e461b85df0232046c10b8167052a01f402a8247237901f603e8166852b046408d8105052a095cbfd91b8852b00d408286cb136e03c407a80f3043e3e9cb11825705660f948db4257986e177c10b824794522b1417f416781e203d408c80f300f2087c61b85df05a603dc08d821724ce0bac911839d02ce015c02a923d2376113c51482ff06fe4e8a10fc28f1dfa51720b3c10527ad01f608297f080f3046407b80f50236085c08286c12b7e01f40b397df043e28a435385df1306015c12380350542235403c86cb100a1fcc6e292ff2495091e03e80f5043e1a9c4c1811b042e28a42ef86c102ce5f7c07b80f1020a455c89c86cb04ae11b48a6421f823256fc08d86c102ce5f7c03e8bb52c460414a2e8fdf048e185402a821f22ae44e4bc786cb0bea392c330904913fe27f44db8919009a20fc72b8033216e0ca40a591430df2454210fc105214d059e049807d023256fc08d86c101ee03d40788217043a588c082909d1fbe0154190898302ce087c01a829300f220143f98f3323b20b84925421fa2ae453423b917082cf024c236867302a101f608c95bf02361b045da80f701e2041414787ad057e0b74824807d120a1224243846b22ae43944c086070ade497428a816710be105c02a82a9237901f6147821f00aa01f414a90b685bb52cc15fc0930232127214ac28f0c0e4cc40d084170552464a10fd78f2a86181c8ab4153909624440a942198c0a01da0cbc601067904f64e48ad91595024e75c8e430432386430281971d260fbc1f58523027a3ac4049897d109a212c0d2882d12223aa4b398e910272590c9d787351b620ab41c74093812659b4561413d9c86086470c8605007e04f414a892b109606944888ea91bf659cc74842199d72390c2128b8f04323ac46f581971d260c9c74880930dee1d0415f851b2d223ab210cd6a30125065e1b181971d6208641fc8093027a09840fa421986c659320fad66d055d065e31783632caa04f4317836304c20ac41fc40939d7207d45c78deb1c86024c09e87410811024e04981971d6208642b08dea84333a5c23f848b1d3e256c7524197832e07d60588560832f024c89e8e968127024c19d8e9707da0fc474a8e751c1a3a7ca99966705aa3ad46f5865d0bfe0bbc1f683eb0daa390c1918703078e59e2049c09305760cec10c821f032e0b740fa409385760cec74b83eb084a1b5416e8e431bd627b4049884d1026551c0e184a283eb02c40fa8ba30866386219dc33b1d6213940cb8e970162122c89e8ea50dba19e2272c33b032e02c470c8e971c862e3c2728edc86773ac42128deb06763ad405286530cf33a5c24a847f1d5a3a7c3cd89628ca7109474b8e430daa2e3c4d7433b9d2e390c36a8425067637aa2b0c425032d1476977875682bf418c0869254819b) (q (ReplayFast.packedGroup 6 0x1fdc6d0405b8c1a3aec2d9805b10ea1dc443988e1128e395243ac5f71cb60a840cd807690e716cc3b888e111b620bc42788bb1ebe1a5475e8e491ef6390241ec5f70c1a2a4454198011562026c5548ebf309a2adc5408a970fef069434a409b8b66120c04d88bd26da23f43fb8ab70a5261f23fbc91d0a62140cc4c8a808e1b1c3455a47ed8b660c6c24a85252f991c3633589211d7606fc34f8eb32c461b7c3a0801f19d21c3202dc05b1b9911fe23f809b116e399a3d6c6032702509445185cd26d11cbe2da8603007a10a445088a7115a23a404d8ecb0e8a157a386c5b709a634aa380c5091ddd1bf69c093b52d191bbe4b893808dcb1bbc22d41c78b6a071c0ce8a790ac51b4647f859c8ba3213c48045c58fce2082288cab50a2238ec26a85d08a233c7c74c8ea10ba217140908ebb0a2236cc73b8ebd115a22846d446bd89aa348a2e2cf1f15062acc75d85c50a4a144c2958aa915024f4c55b45c58a222a7c75e88bd11fa4db4460884f1d761714350877931322a0435e8aa910ee4f4c5398ab7008224c454b46bd8b6611ec2cc45d183ba17162889623156a39dc06d81cf2802134c57984551c7636cc2258ea11d3a3af49b984dc8a233aec2888ab5136a028406c88030dba281c74c8db31c8a3acc0258e1b0a5620ea2a5c77529ed14464da81dc89f70b9c2dc872e89ef187c36e887530760ab4876961289eb5a349b98ebc89bb16dc2da9848896b11f422c44b182421ad21f2c38f02a10dc65bd837119f50eee792833486cf000c1b1815084db1df428d826c868345a424b91748677037c89b87ac865f1aec46384b109b21ae4bd2971109f50b3e25a8485092e142497b41f9846a5fa20dec7eb0dc906ce68a8ced1a422bfc63480e50faa0f14a8841b18e7e40820bec4d30d6e1fac375412f8b064a2a063c091018e307a03cc079025d05e601684f70379031e4c080911942031c1b88b70818f031c19d817904662dc20bcc7db2c46540c44c89151a461aac1d38d1709821b42063c4d5047e1712048cca11302274c063809103f203d41f996231e26504c0be84f512ca05e456f92d282f308fc38681791ae105f604880c707e60d8ca09808301be03d47898caf127a1374b3e958f06d1031e04881f907e6588c25f84d502fa06c44b78a63018e1a2c0d9823306ce3c8c66641b39666296c5c541b196fe0d9c4b78cc682fb07e426a83f32c464b4a07cc7c72409031e625836716a1024607c80f501220c14b8589b528b2515cac18f568123024411b80f504f209ec063952f285225940be40c784f609e404880f5018e515c036817d904607b40be814c818f09e41308091046e07e407a80df12ca21cc09080c71ae217440bcc85f0661031e11b80f5044e588c52880c7136a4de43e487f70d41031e1f980c70eaa0da2063c97718962d442f681311919024607c823703f203d4b11896f0122098413d89d101a206c4a2b8cbb044e25940bc832f0fea0c3437e85110d06322c6258b510fb60d9cb058340812308dc0e180f5020a0c14b85976b2a4226d4a2c905328ae50a44eb8091192a031c90b40f981ea06cc167827b07a203e44e442cf87a203d41dd41f981ea0fcc1da81f91332227c16783bb81f227441f2808100d90b3e1f9889f046e03d418289b5107a1af41da970b2ed651642a5945719765a4451a41f9876a03d4b11827904f626dc11b89cf13a2004c01182cf01a206c40fc945712ca1fb43fa87010bb20eec46e92dc87770ed4856868318aa0eec64749d1a1f2272419a887300d9273e4db827b076a03d407c81b3139308dc87c8f990666217c01649b7876a0fcc44f81cd0ed6284c4da92dc839b0fccc0483c30399266607a883d060a26d4b6643e581ea20f41f28304931b1a241e2980e92a71f4c4a949879ece43949fd8c2e9307588c06f806d0cb1260667881ff194125be07a827906fe5be441e830501be0c0231bc6371455258e517912321cd256e26f8a55159d25264958ba690532e8c117822d15d5024e04988288a3b024c28e460f8126183a1abc09306ad247e049973a893b024c24e41578126055a1eec09307b91a6e049869a8043024c010406d812601b220ec0930839188e04986228e1b024c38642238126088a141c09305050406049810091e3024c50c434b81260d2a366c0930d990f5604983d491bf024c88845ef812617ba46ec0931685235604988f083cf024c0f348d38126444a463c0931331223e0498e6290e3024c4fa48618126363242fc0932dd505f6049817c8ce7024c339483f812629ba411c0931f3920360498ba48a23024c28848098126379a402c093222d1fe60498a4a8fef024c8d647ed812627723f4c093172d1e6604987988f9f024c50247c1812632123d6c0931ca51ca604987288e5f024c3974573812615ca3cbc093267d1e460498a1c8eaf024c4a445e9812617a239fc093205d1c5e0498f288e0f024c86a4703812644ea37cc09322bd1b5604990c68da7024caad46bb81265e8a353c0932f0d19e604998528ca7024c97745ff8126554a2e8c0932b8d053e049814e8ac3024c6ff453b812650fa28ac093282113960498d9689a3024c9c144a381261f3a113c093044d122e0238f6a890f56cc27597d288c731d45e58ce51a8e2c2c52f8ca688af5194227c0932e8a614a212c42518e510ce85b90d921c6) (ReplayFast.packedGroup 6 0x125c23f8071038e02d4714852f1a2d02d62d980b4838f00f42fe84970852229c47e82df1156213c9d28e5c80e33aec21c82ed027600f42fe84970852229c47e82df1156213c0c28e5d1d7610e4176813b04ba17f424b847f1d4201c43db85b3041e15bc0e38d5b0b56134c26a8bd31ad22c4cace8c7c84bb00f42fe8497085222ac4278185114e23f416f85b304ba39742b78d5b0b5235aa12ec03d0bfa125c21488ab109e061423f8e54827704ec74c831305da10e475d825d092a09bc7088e3508b70b7c342890084df3aec21c82ed06263a6409d825d092a138c26d845b04de061442287f308563c0c2db85b508c23ce4b3698491ba1116e176843900b63aec2da877d09320b7c48088fd109e24940c28de31c8229c44f3845a89c7395478b8e2905be17440c244958a625a2a12ec4db0b6a160cb4882450a5a09bc7149477030a3c6442688eb1ed904ee74c831305da10e475d813b1e2a626447088db109e23ec16f8f172d2238a40c28e5482773a6418982ed08723aec2158495027613ac21584e304b913ae2da94772b06209c79884f71b99138e5cc87bd0759097602d89e7087216dc2da825d1a9e35f43468c8684bb16d426988c2827716dc2d985b502761ee46bb84d31b221a2c648413b94e210ac09d85b316e904ee09d8e8709d6378c49382de82771bd4c4c88e1109e153c2a682150f7a1cb42e0969102763844713803b04ba23342888e21051e5984709413bb132238442785b70b66061409d8e5109c611846d5966d1cc113ae7668f2d1dfe5a442888e310a9a39bc0cd819d0e5a37347e78ece892b22d4458884f26da23f4c4c82df04de3cb40c296911c61116e6b084eb1acd0c4e1768ebb08723a642db8ddf117a4db4c4c88c1109e121418993a51cb614b468b4313890a16dc6ef88bd11fa09dc72e82f18b6e0bc2176cebb0a061254176851f09da5a2c77842ed8a0610e475d84f50a3e0bb4b48814b06263bac2b7845b1aba12ac37f85b90da50c4e2db8e4d05e3377c34288c085db140c28f85230b6e388ca3b82451c22560c58d8e2905da0c4c1788f7889eb13d428f870089eb140cb48852309e914462db85b515e913deb2c8efe89eb209c71844958a363aea230c5b50e8225ccb46443980b63ada18dc531123901fe02d8ebb00fe3d0428f85b52702228445387f311d213742af8ddb0e8a100476b42df893209da163c5b51c722c6cc43426f9caa39741228e5a84b70bb47bc41c78b6e16cc2da8d4f1aa213ac6a641178a3e3aea03fc51f0355016e08b805b0a223aec24a81bf00fe3a64301851f08fe381423d809b1c121b740e388691bc9071e2d988a1114e22b447e8ebd038e166204dc5b50e82157c4a7852680ff3aec288805b022e12540df809b06360b1c16f879108c2096c6fa8e2304de140c2848eef0cf21904438872d00fe294c77a84f51cfd09be2db85b504de39fc75e88bd117223a4457855f2d1a10e439a8ef50c221c12137c9b50cda2b8ca0086a284b7118424a81bf0c06096c28f84f71d7a37a43368f5504de1a8a27bc5b70b6a22e445688af1142402421d44959522096c55944619dd2096c6fc42c780b63a6418d81bf05be3aec288805b0136045c23088d50f22189c12d8e031b06626416388db0ef222ec7e68ebd14a637a2230ce2304b6378218dc6df0f2a1a8216fc6d72e810b1e75d851f0a221bd4c4c936d11ae229c49c8da91f5a368427b8e0884b7180c28f847e822f1c345418ebb0a2237f402d8eeb013638a408b8f17007a06fc28f81ab1e32239436e898f07ba3c5412197410f1e1e5428a88210c81045e01e831b092a149445087f3022e3bec26e86fd1b8e3c64200872e822f1fb472a8525063622ac4278779007a2a0c0df81ab1e321b7430f86552c3e0a3c12d8e828137016c38685111d76045c6f6803901363bac29581ab8b6a1bba04dcebb0a221c3402d8ded022e17dc04d8e98822f045c2da8523035637f470486090dba24847aa97410cd234bc6f485150e6a3af46f888bd033a23a42b141c79bd21de4b0f41ab8a4606ac7758f190dba18244c789212e821de43348d2f0fda145439a8f171d964ecc0e38ede835706ac301847e8357025477a86dd0b6e16cc4c789210ef2197469784610e6a2ecc45e411795222a0c5598603013714ac23f405b8e1a144475d85b30c1a016c0d582c705be2a0c555809b15526134a7e8a810a06029454b8117276629ca16fcebb0a22016c38681ab02b250249bf801505be398436e8921131e34bc12186690a2a104e8678ad685bf0b7c4be828f0b5e3aca16fc2df0dba3aca16fc84b1222211445694fd0a06183412086a11eaa1de42e487351a5e3c6475e8e8a858f2a4470486dd124251dc4c785af1bca34bc2818779051e1cd416341ab83565a846f041ab8c1a16dc2d98431156e38e47148e110dba24842d780950c0a3d5432e828f1c2e118416f92971181016eb508e1b1d761444386883d29fa140c9bf8017002600443069645281216cc02d87290ee2104c72a81ab1cb91dc62d98dc71ba206ae24181aa8827140c34a884d105a1dc478b81c908251dc62d988451096244445685b7012a11842e780b68e5316dc6fe8de51b421a5442287f3115a3cfc75e8df91bd219b47aa82d90d461dac394405b9d76144438694fd0a064dfc30696450bee613402d8de51c06))) (q (ReplayFast.packedGroup 6 0x322437086d90d4a1aa41d6824b30b220ccb5580ae88b3068421cc64f0c96610c4a18a448853217442a41a18c9e192cc218313014a25dc155910503422de43a2934c8843192c218441186524e8a189d18b03de43d20c3c977030d0bc643e828885df26bc8ab42edac46007c59c42c785ea274c71542918e4a139202dc05b0ef509de02d865a84df016c412421180b6084212ec05b101d083e02d890e841b016c48641f780b6242a0e3d1f103da2ed20ddc1bb1f4645220ddc043007e435a0d5c1ab24aa2abc93141ab835648b424692308357122473d4165814a269a0b1c4c9270d05167ee82ee82770e345074117ac4606ec36e80890ea902d60a5804b2f561a040ed81e32216395c0c6822681470eb43de80a2804f009c2a640a38f76121a04dc4a900c613ea049c5a3036a08ec0fb407f977e056c5b640718bf2109a02dc0711bda01fc026987f00fe0134217807f012614b404d80b51d761ed4476884f11c622b403f8ab500b61a5408b842b1caa39940518e5c822f3aec3da88ed109e1a542308e50816b3aec03f80930a5a026c2308741016a01fc049852d156a016c75d842b022e37446e381631bb5045e03f8ab50242283205acab500b63aec2d98dc31e063c34090877d02c63bec83485c903861b4449f409b81362ad403f94b300b63aec7a08e391e72058c78c842b1e1202d42588dd6816b16d40cd84e909b9024e04d807f29663aec2d98093016a38e479880330336139a05ac09b1d761ed447188d7313221d47184093813614e455a80b50126373205acab51d76626446b893901263aec37a809b00fe52cc6eb80b71b4d026e05a8503013502d6a91807e813702d403f8ebb0f6a238c3f988d73132026a05ac07f29663aca04dc495156a01fc54394b300b63aec2da8dcd1e6a3cc4b2c8eff08565a44b458f151e5a140c0b1407f9d7602d403f809b0b35028e24084588137045c03fc07f013602d402d8ebb0146180c01b826f028a06ac09d825d038e3c7423d842902ca22ac4278934838f012cb5c413b816a028c03f803704de026c0a2804b00b63cf409d96b91e2d059675d86030852229c47e805b0b6609742cc8ed70f020cac7734145816a028c03f80371d7605940a241ab80b63aec72e825d1cc9051602d8ebb1c6a097471e40a3813602d4038805b1d7616cc6fa8ef71de21df405188f90289028e0388df51d76016c77b80b51de21df404d85b30146051652c859c81473aec02d8ef7016a3bc40b18eeb00e237d403f809b120223fc427893f0146264c0f6820c81473aec3f98ab500b63bdc05a8ef102c63bac3be807f0b6e16cc71180a31dd212a429f8d7313ce35d2051c5b70b6a015c0a2407f813602d4038805b1d7601fc6fa8ef71de236fc05181630d6a3baa0b1c4811b35028e03f80b505d901fe75d851f02c6026c00f80b500b601fc79e8dd1035638d472e804302763c5c051899303b6078c0b485608357016c05a8f3d156a3aec020813b1e2e028c6228f030dfa3ce448b8e710a221fcc28b407f956a016c75d81c71bb6399402181ab1e82245c200807f1ce63b5c7868291171a099423d8f1c838f3aec301849304ee23f4453842082c73aec05a80711c0a149413780431bc9026e05a8ebb038e058c10782c70a4a026a163c2c71569026e038805b1d76382c6d0849301be026c704420f956a01c470281211ba1071e0e380b5041e388c178805b1dee3aec05a8ef10efa17f4189893f128223ac427843908223b2221cc5b50e8a06842b1441180b63bdc75d832b041b083472643138e22172437b87451d190bc605a820f05db166c75d420f841e10e212ec60304b9083e75d851f006e3aec2da8da9041e06ac45381a111d223f42af873504ee3b444c18f3884ef124c13b42c7824236ca137cebb0c0601c402d8e0b1c0a097624986fb04ed071e0ac80b5156a16dcb06853f0d79058e55a80711bea04846df40b59d32058c05a8ebb038e0974137804b03de4f4ca668dc71e2a00dc472426f84ba3aec163826f1b8e059471442c7806e01046d3426fac463aec28f85b5035623949c088a711d2157c3a2826f02ca0b1c7188e212d1201b433941c782c602d412e81c71b8e266c137c26f1b4d0b7e2548411015616ec39f426f9d76147c02081ab1bae2ad42da87fb11ca22844538dcd0fe623a42b796890abe500c2eb87350e8a12a46dc8dc30a22610c6d641c7956a3aec01b8da902ca228447287f309ba071c1378e291b7638c2137c99b1cd9097675d851f00b636cc01b81650276239443f420f8a3e16d45468da8838f3bec4cd8e2682c72ad404980b580e2016c75d8e0b1bea02d46f080410a5604ec6fe8163107237a46f282e12c09059629585b502ca36a20b1c0711d7637d46f0804111ca380a09dc4b5116e5b9a05ac0711bca01c4021805b1c163aec05a8da11b5222ac42793cd126a37cc1958df0816b01c475d80430a3e06ac70480b51c06016c70585fd080237c43a2813b1142229c4568911096a1c3c3728dfc82773aec28f8266816b010c038805b1c163aec289989902c66232038c0711d76016c54580b515522a5c28d845a816b01c475d805b15162a5c05a8ab30a3e00f42fe849720e610a205ac0b51502091454182f1152d02d6284989911c2213c9d28a9680e33aec21c813b007a125cc468eab05da04ec75d84390bfa) (q (ReplayFast.packedGroup 6 0x182c3288621048259b49b08683055e013cb818333002a004c30f84371a5e007c16b8085014e094e23c8c688483182c05786510c3e188421b8d2f2f420c0ca5982412d464d7c12984d924ee0cccb818013002a0b5c042846f097a0884b8d82e525e50c2e18582210d064bca181c60b2c46037c32c86510c420c0a254c19b04310ece1d98c092a750336409882d0392126406642d9acda12a2145c0af140506c60d886b92c46007c26e85150c8602bc273828b0cea1d2c47b82d889cf0e0426e44e58cfa3ee20a2c003028913760d884b5815e0b8a0d8c7e5294a1ae4b1187e50c5a28ca0b5c21d02d506362a8854d031a40820c9c5710af206c42a640e7a5fa4e4c2b9815501ce064c82541cb81c60454a5e955682c714b4ac14049a42a600486984b50092137421589770396058a26ec4b53002434cac1852d2c8a25dc2f9816309ba00fc12f8845109a21240d288ad1026248c83a92c10b0e4ad226ed17522da121481441cbac8a560c29685f32cda60040e5916f22d645cc0069174839700fc12f8969108e069448d92b11c7e4afa0b1c4b53002485486981632c8a01248a291ab20a2072c9094163b002484c25a921521a6058cac1852d228a41440e5c43d2419058e90a85fd096a434c828920f241200e40e4877d02c50126b2285dd0baa600425a89772cda012426e8125023a000c04086bf1fb2515494594c70f7e2e8c0e584e38b5a0f7a26ed66d099301243b944b5a966048434944b387a6282a258c00307c900f635092cc806f00f401b80431e910d3e1a78624895302bc0a843678e8e0a04128402b86ce0d8c01584b114890d9e254935106cd0f46295923286cf0d9c25484b306c60f44b7c828f2c460ac415c827f2b4e021c57994f3005e012416990cd2162449485f852b0f590f46259836307a24a0a259c4b106c600ac5ac44b186c61d54254c0af06c60b8a0c5c27f0315121e0d382bd131511fe05782b488f702bc37344618d124a8222dd5ed227d0f6e68d83db177d116691a8f692455112e4da94d8888717dc1508076816f1d0401f897d2d76212c2e68911016d0eee2878f96870b02bc159430380da0aba180c0d113d658ec1dd424b8a0620fc65c40f58896588c1c284d50f7e037c07a93f306061964bc882af0602092c20b43038f7e5f5c07ac4590896588c1c284d501be041439c80f5176a5b3418187a9208503d606f861b09aa08fcb11806d1306607c22c86c501ea5b5417a8343070a1ce43e48105088607cc1958caf266e031cb4091bf0f521c4c8214459ac46037c22c444b81be588c2258459af42526403697dc88971efc11f85c12c460e1431784d518d6588c0678c7318d21ea463b926b246a15b428f8c710b3e31b2223c783191d110e06f844b2f0a1fa4a2b84ee870b1efc3e487073025083e42e866f1865064644e820e830f061c08b80af14420e340c3d623030e073c4818150830f000c1c083850fca588c00f80db195a10e4321864929661b6428a874b15261db436a8191030e05cc199419181b6070c65681cf0e0612cc0c8899d19723f748cb4439822e446a210c5350cf21122208c7d903f10e6e0f79602870b1f343f283130e9e1f3408b86a520410c4e3e187250c450b8eb1184c485b340e416c4195a1121e720c3c32b221105d667f8f7c81ab017425e40af85c6035432780af02ea5d2a057c31307360354052864f051e5d2c28180af1286061a057c64f014a0b8c05787eb01aa5d2c9f286a50c961914b11801f06c60e1422386a916725c5c0ca86e8870b1facba593e52c46007c5b68d1f0ab634644ba96010a5e26448878195897e0652057c7eb01aa193cba593e5014a0e6c18982e3015e588c14794f3055e5c5c1b18195070a2bfa1cdc42105c70354327974b07365034171439b87360d8c052864f01aa1fac9f284bf0712065635287eb2c4604f457f8b6d1a3e34545df8ced0ab61f6427980e507c63464c17889b075a065468d81a904210e6e052864f01aa0c4c3258645051e250c1cd82e2830f21540c3439b8db21facb11801f0d8e0cc42ff85f10cba21541cd42e3814a035435287eb27ca192cb11801f1f1616f4375859f16721aa4171439ba0a2484c5a4914486270354327974b0fd6588c1cd42e399da348457f8d19177e346c68a825d81ca15aa0d0c25d11250356052864b01aa4e3435287eb06261ba40d09623240255ec06d8cad0472500431f97c50e0632e411440d5814a1a9406a9623154e1fac327828f2e6a140c9f284431ee9035605286a50342192c147966d26c210c4a3b852d0022004c281859f204211ac13182e3247e439406a925c85c744cc0cd82e301aa454492f860100ed0b8e8a5924120ae10f491c41a18fd6192c052828f2c4661dca6084d301b625e4b36936108620044810841105c6454c7e2923b0d9e068487042e38932120480a90271e9e415c82c819b0c02015c3fe91f105c5104683192631f9243940e4927c83134e4c0c44313814a1efc36c86b706250e165f8819f23f62d6a189c6e92ef22412125c27916b106860cd8601116502be327864b3086029418980af034225dc3418385082251545ac41a1815e19dc189864f0c96610c052828f08723d420b6c51f269902be22c81a10626193c3259843014a05b40ba80af0d4a10c49a440af8c9e192cc2182ab014a588c00f8aed236a) (ReplayFast.packedGroup 6 0x52e30287452c9224d208bd14f022e49440a59255056e482c92b851b0e8a1df42e4893f11520afc16b922c857f010c6e542b78296045c8a7925705ae10047e0803524a2495428d82bf2459052e08b9251229e1824052814b24ae146c200831b238e0adc916414b82960b5e29886768297045c928922d0a320294304914f0f8e0a3c18890b8822f14bc92b814b0c123afc052884105b20b5c90587451a6a045c92b920b0e8a21048f38d35132e38044b642d7814a3afc30482d685b3037c9e9812a85af2104916914f0802471c15bd31b0f8d052e92b914f24aa052cb4a922d008610047e082b71b510afe13382b79156213c9e68265865648720a5c52f029619dc916414ba4ae453c297814b083e147c1328a011866357405a899a84cb09941478003239d07360e698088503287c51b42379e1608dca6280d1009101c61408070855724ac42589112c860a4619291f885031d0485d42578c3e0902128c26f10d60bea123cf7306d5045e06d81172dfd04fe281960d28f2232207cc13f2b1601c2061c0912802030c070879b04ae036c07c8609015e3d544d08bce81f3024412b80c30eaa2d62061c0e10f36030c3048251057d030e1238257280203843cd8795018619b4383855501b60f7407c82518d7e09fc40340c381c21e6c16187950f1e1cac18e8e7d0be20a0406142478f360b0c3ca878f0d321a5c395831d16710536304824081f30adc1aa93851c8d03862d4878f0f361e5407c97dd30d61d4c39087f50f2a03e4bee879b0f1e26d4b1187550ca60b0c20e954101c2037c99140f981221e6c203879501f2177c2eb86670b5234f41288b5881f3406c0df957e812302443cd8755280203e457180db149a41b463a8bcb078650bc67c40f98b521e6c20380910eaa03e472c82430f2a53f469e89c32dde55fc0df974104a20534201888128f20cca0a6d2d30b525004a178c4118d903e6b11940101b62b8c82840918f2a1e3c329860904821d542d494fd0f3650044e185c50122029406d824309f2100c03e905081231e3c3cd82c32c46090c12385a929fa1f7437c8725138661ac46384070cf647cc201957f012232fc5b88d3319e212fc5c840499ae2046442f402780c20124001969105561d54b2285d5150e12544bb96b31e36009c6444093812660ea034c0690dda12d2034c29100d21bb407c9031029903e607c86ed0b8903e616b828f0dda0a4431086510c1603e216bc6ed0af503e607c9144858f188412040f9882a03e2148c6ed0522122c0a8429185560a3c37686211f6e451401a82910c1619dc18d8241242a14cc90687350c0a483c9e0964707750a468a292050f8e147c90a4263858e4de2051c59f014507f60018fc083eb177c2eb8240810b194c1204005810a001416c408583fa02143f3860b000a4d7c00b9645296617ac2f3826303ea0a4411f932323520cea148c60b26be005c00280850fce191c2f585e704c607d400884d913c61d4c187986b062630143d3828c84c7182c9af801701ea3a120fac00503e90856c0f85390426082428041fd800a182c042935f002e26b47709612814f1f745644093b0421962042c4ed000b182ca598431085a4d7c00980a7010a19644c184d90126140c5718004812709042ef80930f1a11bc10e87e2810b029c042860b014e0904370865326be0c9405796230c3e610c209802f0026591421894b32b5a47c433e8f811f923d9c7a78fcb1f363ef47da8fa51a0623ca053c4130c1610b4281935f005e005cb22843129661cd43a5874d014e588c2f280af03621b64549890923e2063c192867d0429063e0fe852d0cfa098a053c38d0c16471c0c7841326be00bc009842d2c8a10c4a599499135a261c93b82d723e2029c0fe852d04c6066c5a640a7a3e21d3439a8503064a08540cd829127ca029a148c3ff2c11029e8f8873d014d08567c08fcb155a3ed20c7c60b26be005c008818f0c3e12bcb2882910481063e209860b26be005c009842d09ea12a412085e109ea182c216935f0026005c20984a90482260c4f385df08de063c05784d923361f8a0c7c60b085a4d7c0098017082613d425494b3048218744c1984313ce1f842518acd2b5a47c42ef876b08160c942d496450cb2271433e8abd1546063c13182150bdd12a63ee851509522b243b3846e89eb104c3059681085912a640289bd274e30d426c4413931e104c0b287dd0e961c1c4904413931e12a430586dd26be0054218841309db182cb2297e289531b74121430f89b2584c3f394b90e4e43c2002c28f20ca59b48138f4f000a12a480a4005861e0a3c276800520c913b682a828f0f8d0c3e281867718c24152002c6050c160c6c120905d0c42187c37a903b20ae150c002830e89d7000c14790572cda418481384eb20ca02dc193901489d70a3cb3690610c26409c2759015016e4192275d04f2d22419482f87410a36176a274c49120c1139e67784c315f513761788322886f1a9cbdf8a5087cf08dc7ec43bdac8a1754b43430b8fd618a20e6c1cd07790c0e5de919485cb0f9c2af42bf8c120ae2120c657015e1942053c2bf20fd02163058085014a2692042c3032966182c04286c7015e59b45ab86830cfa3f2c7e48f811f723d3c9d2884912461a4432f86611f7e33647d24085a966182cbd086590ca20214310861f06150216a598303015e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c12641238006048a148c8f10d410a166c38c3285071a742514273876a4b0a0e8c58d03a1099e18c8878821308b408442658fba18ea12fc7e713f1097618c835884b31d0c85f4255a7ba4142123c7bb0dd508f6779846a83ff028c611405b8fa618bc0ff805a80f301e4095421581b6418a0ffc7150e9d07f61ec8404804301cc50d4017802e47bc68f40178eaa0014b3693612d4651dc00888d11f165034aec87e721d25b8c296859f177e085c23287532fba594425d8017048e2d945c48ad517062e0412e8b7c802f001400b899104f9005e0fe800503fe1d540ff87e70c1a10b49af8017002a10c40fe80053002008435082431cb260d42d4821521dd0086b11802083ff183421881fd000a60040ff945505724484616920283ff07f4002980103fe127404441ff8c1a10c40fe800530020224b1191d301162db20fec09f01af1834494842c813f040cc3b40458d0e254a000c045299a0002031d5832469000606d8003008a020409080010e3e18f4031842f271a17542ee9495144a2b7c01640638242000c06f8063051e48cc92989ab2491000603180df0242334c06b80010cf64844929809f2491000692980012fe63452000c001264211cc98540d78242334c06f8045085e494c1a289610a5a2542031c0db00c6000c14780d703fa07fc04f89ab2409027e08f81212c46000c1478045054e045c11e89b50d42037472c809f019e3384a188b530bd20dec815423d935648d20ffc121001507f6090800b01ae000c03181fd054e48220fec12100060464b11828f008a492c8db922b136a1a84021830523b20374067809f0b02067ca188ce10982337206bc1212c46018cb0c800a80c707f403180db2c460484005847723c1018e0ff8a0d077a0114217938d0bba035c2ea94951e3e018cb1181210c7a50c49098a250f8a045c01680cf0cc6027c54c803c83ff07f46db812119a63c7c91f8045085e048400584a121d225845b78d2b0ab634920fec1fd1e3e492a06bc063008a3fac0508e1d01ae18f451241fd808a57f406d962302424764170800b0d9631ca07cc5f901f10766b1196fe834b038494641a1817e27ba0cec6710cea145201bc7c306520d72018c0371c4a3e24018902c82c34ff4442848682a71bdc220414b822e515209dc4d1142e35c409341398ffe04ea09bc4bf2c46133c07b97ec822f0e2c08b413589263f2208bc23d0fde256409a8117051e51741be949b03fe13bc1424135ac464a0208bc389022e588c5368b37099a022a08bd42d022e441c1c48003022e26d411e8683079a0a0a08bc38912b23e3c1c581172c461964bef95bf23a62ed419581350d1643940cd8b3c826b588c61241179f1e588c1c586592fbe2564adf91d31efe0a84345913903fe2ed43d48ca5079e0af46714107a52a405c39940d582a625f201fc06301a9002e92b808f21ba148c8a78605001648b401f8107022e3f045ca931b03361c245fa8dd916d2070c8fc800901720c946ce8011003636bc4cb411792d2041e005922d011e4374408914e80d730cc8cf80a5069500fe005922d229e023c86e85230f8e023c86e920b229e148c005922d1e0e25a47e0400b822e01ac005966d23c9002e04790dd229e00fc08b920b033a18143a29011249e0cc418685231d4625f41b29657108a2134425800b026e04d442c882d1222220c0b085c90e1e0de4168822f2776173c3788337112e226c496887b0422476c1a382f7059101ae04790dd022e482c0ce8745229e181401f85231d463f048e780b5151e24d4035836524a621344258137026a08d4a59882d1222416c0b085c9020e06849dd4117811e43748a78117051e25f4426882d034a3f040a593af243a04e414841a5a29e181404790dd022e0a3c4be81a5249e212c488803f0a4659b492987410556172490e877f2566613492a4117822e47e4192921d03fa052e04790dd229e148c0cd80b524a652cc190905a822f453c302808f21ba148c09c8117105620b4425893f12fa24ccb218dfb0e6a494cb3694b30c164c6c13980a52901045e04790dd275e07f205ac19b0a46110a047c1d92d42045c0a580b5229e494c2fd925524ae1d0412a91f92c86250442788cd0d2a362482d8fc1142a55c43608003243a028451b808e84ab045c92992570e8249540a580b5229e0ca490e95710efe449c12c41d9816a48b48a781170f8e052e1478003149102d642080b524a2146c92b40b584aa493c08b814b23ca140c8a78ebf048a29dc2ec8c990c8215940ec81ef016a036a0ecd24324aa416c23c88cd012a07620a5c14b249e095628492568297052c7e0804f0a06045c92997ab24ae0cac94a94010e82146c90e92511d7e4954ab896688297045c929914f24ae1d0428d92511d7e4954195833f243a173412f877f0e15045e08b924f0296141c28282652459052e08b924f229e095490592570dea18143a2814b0e1e3f0449f966d1152099c9164265ad2a494212ac25524a2453c132828f0f8e5a54916426584ca453c12a925124ae181408b924f0dea10047e0825f0e1e4d4c92a86090e6a106a12fd14f0c0a00d449f89411152213c6d4825f245a3afcab84255a29e5a8c9168583022e493c92b86f5056e482c3a2814b04aa3f048cf8475008e037cb5c42b78802045cb519257245a493c8a78fc11b52229c4888d5504c9) (q (ReplayFast.packedGroup 6 0x41c081801d020e040c05788e70fd61c1c4ec4107820e1a84a00814501b618343048223020505de4f2827c828b1a843f0810300da033c0bb97b3028905dea009433299e5eba0a2c1450206041c0368083136a1a844e180cf06fe0e343f085dd0baa52543ac928b03b20a420a2c9bd0d41041eba0869f0cd605dca198103028a0b0c72c89950d421f842518f55048601b480189c30106525408381d9aafe08fc08e8121101238ca0bbc0890d3e19ac35081452802036c1618e59132a3d5480194fd125e268463441458d421f843cd85bd0d421e6c945808882070764044817703b2040c1698f8b29fa500406d824323e6103c09884f915c627bc0a2417785a63e2c0ec810323e60b4ca0080db011a2b8c0bb8ae685a71a84081c7eb05a6040c2de42d3811207661708117000626d4b11867b05a6155cac280b103b218cc17a87c507622d4c8238c25181e2fa4605886528262fe217ac11700060b4c2ab8f1f0c66407c0ec82e1020a0bd4a2e98111f72451cbf091b085eb112c00182d32c46155cba995851cb21d5c14442d3ac460b4a170d62305a6588c350855710ee4a32169c2d305c20b4c2d78117136a12fc1b1867b2a7e0c8c61282f513420ed460784bf21062fe2169c1d905a50bd659b8be71fa22f8a170c0032646396493f823f11bd0b4e3668e592bc21a8408b89b505a6284c14442d386464b9a05dd227228e485c05d921e84af182c12b428b8ece1d946839440833b067497f8978843b0874aa44273afc60ae2107cb2f06e62caa0cec2730a6d00fe06f8e810802067430d803f2cda037c48b94f3041e0b2436184d905150b26bc182d2833b00fcb3680df29e6534c16484d9033a30cc169d1f118d10b2606f89172b3e53cc01f966d05a647c4634897910ba0b8461985b905910b860fa929b2e690b2606f94f32cda25e442e857528aa61ac16442d3922e567c06f94f305a60b84ad39162833b13640ce800a85935ec442e8815179d00fe31982ad0d421f8401f80c30b7900fe31980df055a0b240b286a10c12396440690ed27da136401f84bd042e607c9d9880685931824bee9742851709f400542738f0a1162138cb3d14d2306a11ec0db20bd071e0e393ba847315743f593e51a6d079e0398b7a833b284413e418f80061392065d623003e1d2c47b406b814a0674065962301b601ac00282c9031e079c42e83f9285a134c2d4859f02ba0b9c11e41e7814a0674634418fac46032c06d80a5033a01ac00282c903ce134c0c787df0aed063e06d85b118d250b442e83f91f4e1022035d6230196036c052819d015e063ca3b806a831f0294b1180cb01b6067405782392cda182c9af96a3031d08e605296230196036c0ce80af00d701ac63440cba80202bcb1180a5033a100433e8fc91f72032c7e541e7815e1ae40d88f27014a06741848271047228249c4839114123e840f382c884e350b4184828b014a0bd41398fb9244a451c8298303066e0c1c51d91b1119a01544298270860f0c24052819d036202bc1c88310860702bc0d884b084e706c4057838f060e0c3c37086b904e60c0c1a684a30cea0ea4c2d430384e64e2410e80a51daa1f0c1d7902502b909ce35c8307061e1b841a8834909460c0c1394307861202940ce81b10d7202bc183937902160e4410e821706925544504827306230fe48e84309ac46271c35c8f272c46267418481b1015e3e82184c6b903620c1c0fa8308861f02944c89727199d06763418bb5033a3ecc184c6b91e4e06c488180a12c4602bc06d899d04720e3c1af9746833b2ed40ce81f4860719d41d542ffa8ea054217bc6cb1a8d0b867d39783007d0b66af88755184d0b5e65787ce8567234c198421f8c1213c20ffc61d029907b66a3837519ed078e356980e83b71d8442141698b2e408a097c12f280205a42c88c2882d3307c614812f0b16308cb078c2701462cf42ad8c20825f2e7c05385971851029e0978b9f0b26307c2c18b9f0b2616346118169003e3e2c26c81db0ed2029c9d388f503c6084c39181bf09e105a660f8c230ed2007c3f0886d04265d5c0ed81690e2d078e3fc97eb21e5076e0ff8308838f5b4ca784195a4d20f4487141698e460652080c1c702d2588c32c8151025204ac35081012c461a8433186590f5237dc9768fef054245e20e3c1690cc6588c32c800302a2071c1a2858303b6588c35086590f524bb47f7917914da0fc41508c271852255459e41dbac4619640b48663000605440e394c30f76588c32c8663038e5784001823f2c465614ba9800b282657b454c86a7043e5fb20e3c0032c461a840e38101865604020e3d047185e48920b4c23f0fc255fc9d3928b000634f407383e48247048c1bf81ef03c617043df87bb0f7a048c0b482a903b61e5c15381c703da0b0c025817321f25ae421b92cb29ee5ac414685e12df905a60e381db03c6012c0b4853b010d05a6025812303da07bc0f19401070a0acc35094b3064e05cc0b485c10f7e4d04400965d176a25fc22341c782463f54090806c82470e6c0f7910f0246078c0ed81ed058607bc025838f064e43e43cb83610f7a5302091c39b024607bc87a8658824703440508fd503de580c04490f5038e048a168c48916490b263d2878312f2320a15fc78319050ade30082fe853f0a7c7fb42ab8e4614720e8c4c303a100a60148a24849b) (ReplayFast.packedGroup 6 0x226c449878711964ff402d84a505f6076c124875d0e3a07da011d62309aa01a404487e7047e607c03380f1089e190400e803d023a04044a28023018d040601e8e0f10b903c6296939708ad031e138850d020102ae9d3886d07a9019e11f8089303e160c3f3801d00d2052c26a84bf2c46019c4de960f128a03c43a78f61059602ac06381270d0e33ec5bd823302362f32093c0690296047425f96231f2a2ffa08dc8c30d0e34b465485451a8902ae03480f101121f9c3a782cb0646306a011c2e7015611ac25584ad044e006c0118282820301ecb6c40f18112019c4a2801d00d200f40a584d5097e588c31789ad000a11a442e80d2818f34a45e48d41194a2a746a44067847e0d8c0a584d52c46019c0638d171a662dc46918cf104664294238889b1a6e232c43691eb1a61019e11f803d023a019c078812680cf0074034803d0296135425f962300ce18bc4d6800508da034c075c9ef059e4c3a069d62316da03ac60d40678112034c03340eb993a33b468e86ad1455019e00e823f303e019c65c40d381121f9c00e8069007a1354b45842d085e5cf42eb801105e211b41c1811d020a267c7ca84b912ce2f7a068c9631a2d02260a5803d023a0e3c19b96230cb20074080940102ae050419583251ff501a601e823f023a44da033d73d2c465a44195930f13f61ea2022c23308e100f602280d101ea01a4b1186590a2a0f0411f85c1000a0d0c4d6811b0296135401e80dd0112019c069824b18d9037639a801d2c46140c4de89450f52198c3bb915724d648d491283a1293a47fa069d623029601a402280d10782001411f85c1007a19641a180f506c6046c26a808900ce092c075403da802048c9f281f3266e34dc01e8cf1078a31b2068c069003a0d8c058814b023a588c06880dd01a62f2467b8d1d16ee08ac639900d13d21ea41fa89bd113634cc41b815b0b26075a069c11d00d2034406e83630296135425f80d316da2d8c5b789a90d56135c3458b4c81bb0074b1194010f524032069c06906c6052c26a84bf01a62efc5e08bb70d5608cc26b868b1745034e068811d00d20074b11900d0f5226f403383a702b60a1c85b40d1823a0344034801d06c601140a584d5097e588c6128b3d1836034c3458c2f280226f45cf8067183e056c21940d3981e2cf460e82331459034626a9859064601a400e8045023608fc0a5962301ba500406980d1185e28f441195d50766489206ec4d530b20c8c022814b2c4637da034c045023a0542022c11b047e0474b118223049a03d40348045030649dca6c827b142e03740fa916322050376bae87e70c9a17ac16682b280d30934111823f2c461a840b280c3303d0116111811d055e0934310804500220a340259703049a18840228011051a034c02580f50446046c0a584e313ce40c41e982d6808b093431084d530b20474111915b051e08fc0a58105008a17cc2eb864d1f660374af087c1051a01a41a9833100ce140c5308a4481bb09343108223023608fc1804045849a188407a811d04465d7408d823f0296135425f96232fc61f9c02280d113d65c8cc0f40458c4218bc0589623195e57843e080dd050602846ca876f0eda05741ef8bb518e62e8c24d81d901da310c61c8045187d093608e8223057109060a092128447047403641738c160b1a09dc60b0481032e00e87e50196508a092c4c32ae9048635c81bc823b000c06f87ab00060494b1181212e6a32240a584d5274e20cc350814109be484c09081252e6a4e9c0a096230d4249ac0a58173038604ec08e84bf01be259418282230499048606f8121027608b48f7840d02e6000c09296230296135414888331a7a21549d380c51af656a2148c14b024204ec1168b59081905ce09d800302420a440b98ba3178a052c26a8833045a0dbc2064173852204ec0909623280205cc14e973482e75004148813b0242588c0b98c89053b1a848f84173800602040418121024a13542d5817307ce463cbaf96288523000c06f87aa845b00748f841d9987631746318c5f149e313a09dc13b01be000c4da828f024204140ec926b045a0a4414e91a522ae418c744803b246a2524b48849510960e9492e891107750a764da81d924d6000c147829121ca02dc8ab429183b2037c4da9266845b26d40ec926b01be088a0ecc1d90281088e3a092668277093c0018081023a04940568cd928b204ec4b2916283b3000c4da80830242047409280cf251607647d394010fc2279c2d4842f123e202442e8cb91a2d076694580cf280226d40018083023a049406f962324ee25948f787550fc2279c2d4842f123e20241c341cf83e607bc196419f868240a20b5d02314f903268c4819b2209001e00380c8828b1aac9fc94f4820f08c40834139853a067a094c3d321f9042611683f51136207c41b80bf19ae042408740ff871a1dac1e980ff13f5011e07b823f0d36247c0238128820f038c1c941038fba04e414580ff81861e82044c7e70e4a063430784a2803b051478f80ff2802115404481072c46040c0b5837f003a2bcc146838482d7041cb1181cf0289022608181072c4602240578568828b040c083801d0c1a385408381032c460074b5983850c1a0dfc07f9401003e11547e694fd1eb20a3417685a502d64de207fc103020e588c0a280ff29fa117a0a2c1072c460224083962301b6))) (q (ReplayFast.packedGroup 6 0x33ea022c0d316b20d8c5dd89b1148a03d435680f10126459ca00805d011e033c02289a90e9203b2067cb63176e08ac66a82bd034e033c1868397111621ac17c82610e8e040a067c2bd2746062c6798181020233bc08d80e315f6008c067893b062a1134313835a82370fa4128410187d203bcb67886b04dd0176049916716b20d8c18c82c504360174198409381ea034c52280f11362024c5ac8363076e04045b18cd52e1e040e2ad8cf2820303d434480d301e226c41db8b59008a0dd41e2943916c25d1c59840f1936203d43568cf916f2011411980f1131a459a078ccf9008a03d44d8940117960f0ca1c868b10a9024e0698b5906c61f0c3ad87c513622914049970f06321dac133835d06b6459c110826101ea1a240788cf916f2011411983c503c503d602c97a681e31f4434480f1008a0f14433820303c503c635683e919e61c64437827719de12fc25d409393620fa4522875b00b22d641b18093011e03c40f683750d5a1f5c66a82bd076e459c3b48cf52a0e222c443886b041a223438c82610e8e33ca078ccf91a8e329c1008ce481272d8c5bb820116c1023e5a994011961017602c83631776291402e8023011e0ae4049823f00f1023e02e8023148a2eec06f80f1049e26d4140808f28a2011467c8743269903c606f802317760d8c21a808f05020114892825919f101765228bbb16b20d8c07895a729e609fc894818b00ba097415881ff06524c5c5da40f181a601645228bbb06c60ae4157827303ea05cc04983ef01e20a644fb91f081e3291410b81e5139a3e9c16d842881a72eec1b18b5904f2016406996f916b1027605794a480b302741059623168a08d4022885516b22eec07889b1015e003c19b836306163e1452286b101c602bc147800f2c461b1c0609539102e4ff4462895705f6129c13080590c2e09d415d885112320a3c15a8e810afa37049fa40f1815e5be204ec00f177602bc1858b5906c640d2022c0f106ea12fc5dd809d008a2dda04ec4bf013a03c407a837515a6131c42a40f586ea2dec5dd8b5906c6588c4b78b7713621ab407a8b612e1e0c645b98a450cca1c641e2810113525d1c3dd94f882031f641ba83e307f65f4444988950e8607dc489878b0ebe160c2d38b7481eb0dd4b118b7716b22eec4b789b12f922912078cbbb013a12fc5ac8d4b01e22c2cb11896f1a8e26c442a84c11a5603d467297c918e903d607b96231a8e1a1c5ac8bbb12de2de411983632e1e0c640c58a45096e0f147d395d7196e350a078cb791776215425f84c7098607b4695800f015e61ca04ecbbb097e0274abf8b44814b2c1c1608aec813b018404e409f858231ca04ec855098e5e9a043c10502ed018625f8045801e11ea017c00f015e1e22015ccef09ce4fa4a5e8124801f003c25f809e801f002c269800b037e1b7c36b80452c46007401587910f86003c40180db29a607acabd81e1013a0d5c0e7400f805606fc0229801014a03d4b1186c7003a15ec0ea86bf05fa01840618087001e5154017885501e1030e00e80c28057011400180452c463a0402280a5003a0ac40df9801005501160058045003a1b7415c400f803a515436e96230d4619ac64b9467001e1d2431f859f15c61d545e3402b8dbe1b5c01585670cd6613c3ac8f3b0d46270c00d90371fe100ae00e94552c4631a408081b31eb22b8c015840c82031b74b11801d11b228cc12a8d1e81ff038c0728c9e81eb03fc05280f5305a616207fc003008903d600e80a5056103ce3e2824681e3481c90881c52409035e25f80d681ab181406a40ddab060ae2069c03f055d024e00e8092818f008c87440ab804641140558d1921d22572055c023208a5ebc67680ab01e608848748855004643a41a2957f12f6348426d974b2bb2167c1ed40ab80463c4a044c023001501a609f8d1680cf3f1409a8fba808b00740a8403da2ae49ac93380b721c9008e25f814b007a008c0348045193a135468a86b101de019cb118d1d19da31a43d494010fc22efc9df83c311264ff40b08da319b60aec206885501fe422a033d6231a3a33b43ed8b6d046629ac5c8886709ae603c65e826110aa422c1da89f302062c7a022c023008a588c35080e12515016e07086a0808b016c033811d007a01140fa96d518222172033c04500b6008c01e814b09aa047415c8bbb25562d1c0cf82a100cd0116011811d000a0ae4002805b004601a411f814b09aa047425f96231776019c0ba8d3d274e01145bb90d116f61a1c9644045811233e46a38d2b008a352a044c55b1a4a328c6798d3b0d6218da033cbbb047e588c6128c0f183a2cf4573823308e24e9c614405b8e6a008c01e84d5023a5b54079825f00b65ec44bb91451f6e481c002908080b700f408e96d501e6568c3f3814b00d2008c02d885d000a1d4415c896a80b720541128727179d008e08e806d0112008c02d80050261016e04480230262052c034808900461c9411f981f003a00f426a811d097e588c31780f5068614540c680d303260b9c64c8a6916c62dbc5bb8b5516ea1f6c07784530289008e11f8089303e1f9c034814b09aa588c033844f01e2008c07a89ad0a2a2974b0780dc8047135411f80890fce607c033962300d202ac2c18363029612fc0118b6d1296034c60d8c9d1a2a33b468e8d191a4218d41f486ad01de08cc852863109ae) (q (ReplayFast.packedGroup 6 0x8d4717889327fa1f543bc80af001e1fac185809d18d6027c61e80df01c61614a5b80b12e2601bc6388261047606d42d181fb08fd0286057800f061600bc3d9802b07e601643ea83c507ee2254489889327fa226c4658779001e588c3f5809d014203fcab1809e81431de457f8b0b16022bc4050955727d25b3cb768451160e2bdc1e58228805f1ecc01583f300b202bc00796230fd60c2c04e802f018a018457180df01c22bfc5858b0115e22b6c3ec80ef078613cc1608893160e058454d83d315ed038611a80ff03f2044c3ec881d17962264bed40df95da31d407f8410818b00bc00787eb013a02bc18587b300560fcc02c83e32c4606dc5868c771a962f346548d2d213e08d405e80ff0fb21ac444b889b1126505c087911f10f64ff40b084bf00de09840d68ce70dc60ad415d837f198a2dec0bf871b052a0842017c00f0fd60274057830b0f6600ac1f980592c4650045868c771a9634b469080ff0fb2030426181f8805700bcb8b802b176e588c57d8ced017e33ec2cb80ab0f6633e40078c5b0cc6036c3468339215e167c542402b805e5c5cb118afb015633ec057800f0fd60c2c04e8cef01fe33b464d84e718b6030434681130056205c67a93fd018a0bccb6782bb1d363352062c3b519622c3c2a540ab84622d8a050caff15da1a34586402f9fca588c57d8b63046200bc057800f061633b462d96232802289c57d8c9b001e00ac4f38cf4813f588c3638d2119da31a45b681b315c6027c3d9805c813f0174057823302e2226c40f800f2c46027c0508b0b018204941858d2a81430f141198171112a027c346805d07e602bc4898779001e588cb7687eb06164f94114409f80ba347c2ae8a751a2d01765bb805d0092016c69985c50ab234ea024c05d0fce0d8c639838b19ee0124a008b771a9208ccbe28d1d1b4a3502024c04900ba0e2c67b83b506c6016c6998bc9045e0fd444b8831071a0e046128b771982056c0bf81a3018e2c2202ec05b2e09012602d8b772e0e01246a494011792007454d8d410352016c699858916ee056c0fe838d13f633dc612876b18ae074a024cb7700b6012467b84052e0d012602d8b772e0e2ddc68e804906c6016c6998591071a0e046128cc102fe1f9c11987d507fa226c44888971062016c6998f832f8a12fc0118d411612068c4ed850b040e517a02dcd1d0142017467b979900b63504055809f179102ae68e805d19ee2ddc119805b1a8250046a480a101ea3694639405d80b6350402e85ab2802352468e86a10f52162c931405d80b631cc6a08bc900ba35242d48d1d02961634062823c8143016c6a0960f179202842c185a91a3a3524054805d19ed02a61178b2d038e0f1c24286ae8143583c8878b7719ee02840248d4881431f9ca638b09221e33dc46884bf2c1e2f2402d8d411a3a163405f808106c6007456683b527e2226c42d40818eaa585441080050e42112202dca7b0b3e02046a487690fc2016cc15981f1f160074109875521de0aac10f405b96ee028c02d8d3a8103028c69d80812c1e016c5bb408196ee5b0467b80499792012411987d50ef20fcc8bf83fb1136022458481691a39012611987d50ef20fcc8bf83fb113620dc5e480490106020469940838b2a5c62040c04907e61de455c84bf0146167c69d88d100b7156c6a34049816212fc5e48d1d017e2c24000812a808b588c02d4041804655fa000c045008259142eb8001047e008cba8801d285204b414c8c1123e2094a000d62301be010400e802300164a540229583010659142ee8503245e000c040828f06c601240298001038604cc8854083a2aa45648ab874105ed012601185330689011601180410016000c040801d008a01241958083023e04640f78a17299e2ed445f8c688107008c00e80a88093037c020801d00060a9c1478023001606ec024808101060d8c05082c3066608dc00080a9986629fa050c04101be007400182a7051e008c00581bb0092011408b8363015230cc0558cd9014102a60f98000814306ec91793c101425f7c0ca91c88143028491a83a30f8d02864248923109a22a4365941f056e4752024d155225e455c8a486cb05a10116020801d004606ac0228049065658347a340498f4a2ed415f4045808a046408f8023008200740d580030102093c50b80a12c1a35c40a7853d1a2d01160118041003a06ac08b8003054e31a41168cd90155010606380230016008cb118041034a1a82020d455008201240118045015205ec0709403117e5d2a022d455008a0902020c00301ee08fc0118041025903860228049004602a4070974a8083515402280f7093e08fc02480df0046588c0828adf086a481490883eb1ae253ac2fc90d3029e01044dd84271146233c26586a11825038601189cb01c241ba024d45501be0224b11804502063c7c001811f242648448a286bf086a1b2c1308c731a8e2ddc67b841705d617b4050855b198201249d18d3a8207011406f80892c4660040818aa118e5040e022840d136a25da06bc00f01ad0406303870881e3003c01181dc81c71f644dc8a3101c6327a076ca1b1a3d034e10790950db5033e00786e68127003c350408f817e049202ec77907e631cc1e4808f1612008c08b8b7721d21ea468e822b00ba42aa047c1c30ef2041421286a10f52085202ec05d0fa2515467c405da8aa) (ReplayFast.packedGroup 6 0x26b40818121080a047ca0090c109664a5405d860b013e1a0c08380a92906073205dc7cb09661e943ee87a3024204641a18405023e290c30f96fd021a50043bc842d16a602ea090c75521e600743e5411f823e1d5400e8acc823f1f7408c89ad159a040e00e86090205032e35b80ca823b1d0414d411b801e26ca08cc00f0291045e0079740822b003ca524091803a0242066c00f048500e601c80cc82274bd41a74027b002009a07ec0fd167d020e041805c821f0074a2a410d89fa190419940e3801e3962063c01d05625ac400e82b106ce0c52043d60d1a2d020e04380e30982020a055d401013d00a60558029019e12fc21c86c7013e006401783d7071d00a604f8123005250040e187a9003a0c943f840aba4de027c091802903e65834a0083b506c614fcb0194c1253e443c69986590f7e12fc154927719421ab46788b212a1500a604f81e903be01340f99165024614e49c685d50052530407087bf129a02aa014c73f1382151c2a48029018d0426177923480030004264401f803e0a2a083c001031d041600082fe8207007c2f540ff800220a207bc00112b503d6000832e81df007c0bc406580020192076c0011fb901f6000807c81cf000423140e5800204f2071c00104f9038600085be81bf000450640db8002480206cc0011d89031e00f888e818b0004c2340b18002241a057c01f212d02ae00080d88153000433e40a7803e0822052c01f1e15028e000957a81430004a25409f8002036a016c01f0059023e0008b0c811b0004569408980022bb2041c001160101e60008b2280db000458b404980022c42023c0011629011600084d88083000457c402380022c4a00fc01f00030004b11804900890006046800100461a1c5b680c71a3e157468b80a320f500060208089000257b40474023804643a404f808d008a00740118345298618642cf87bf00f25ebc02394332a4601b42b78b1916e101e60468023068a167c30c8089098201e402283632c4634ac89f952b1a4501b603c8023011a18644d483450b3e160c04480012c4602c403683c708b501b602283632a06226c41b80012c4654c43d8893700da4b5c0419290813f0004af68079018e2db4119804506c60004b118d150d5624dc03691d2811b01e43ed83e3008208fc02283630112008c04f808f011a02845b68d1b1a2a08cc852875f0d56224c44a893703ee244c62883c508c21ebc2c187370b86347a050c0890082027c0478079008a0d8c2608b6f1a4e08cc6d28c6a811f34b42608d20811b01040a04079808a045c044800119da1304af68cee808b0234022862b000208fc0118a3e808b008ca6187bd068a08fc00080452ea601e42a98023047e5b8c644407f80fe345a046c08d047e02240478136813f0004af6409d8d16345a047c001055d0236000829680c3003c34f4059801e06f2017c02b00b9001e01a810d000e0f82010c00f2e9e137200cca41005602240058019011a134c0078c0f15f62d8c6768cef015601cc07281151036205c42b93fd004200bc02c80051f923eec24b847d1e9e072c7df8c9b28064bfc2338f9e80b3022400c800b0056134c6778c0f15f62d8c03980e50156045440d8857102e4ff40108323005f0d8c0158c0f001e0984a5b82a5193618bc09040218112006457d800b09a633bc07280ab0056303c5b18073022a206441a881711de33b40468021280233ec62d868d0182003c7f18f5d030e0162010c02b181e2bec0398ced001e2edc05f802119f6036c5a08c5a80432edc3f5800f004233c4564812919ea4a149e58cd4804302fc0ad85932e3207441da8a9b19e900661f98089003204f403083630056002c269802f004202bc047881d113238bc050408f8112023c21f940f1781023e0478cd6804301841c0802f0016134c00c806106c600ac0448021179610fc20c4021805601841b1800b09a600bc04f800f13ce006404e858d014e2dd469380211a85027e044984701da345204ec00f00c20fcc0178089003204f41b1809d02d60ed41dc8acd19ca2d842ae8cde813b003c094402f81120064030800f15b62bfc017838116161f644f380a4805f2bfc56d87eb161a165c0548381160e2b4c585855d16060eb404f401980c20d8c015800b0112134ca008019015e031404e87d9005e037cc1795630cf9037e00c823500c20d8c00584d32802031404e8e2f1136207c01580af01ca2dbc60e80730222030463540c587020182057c089308e345479b8d208033500400584d300c20064050c381013900660449401161a1f54030836315a608cc1fe889327fa002c2698b0115fe08ec3f5802b001e1cd400c81f5000a156c0ce8b050b56039a00cc02b15ca003ca52832300322bc2047c08f16de01cc60e409d87e600ac5dd809c813f156c582409d8112309c5858d4b182e3cdc695406180560224262402f961a08d41f9802b18520dc41fe889b103e2dec030802f0fca003c690809d179a02fc08393d1195102763f294f880c300ac0308c28805f352c017823916f5018625f84d316f6276c0728d2c805f348411a802b07e62eec1fe889b103e003cb118bcd011e34b401780610b06164c55e830b09a634dc5e880a31e9626fa030cd2100560fcc5dd8bcd185206dc0f38108805f34845e68d45058231da015c061005e02843d98c7500560fcc02c962315da)))) (q (q (ReplayFast.packedGroup 6 0x58c01e80d520b900ce83280b52d224052006c0090032008401685f509221214005803300760034150825b108a213442588470fe6202c488891b05ba00d4122842b247249043a086f50a12171c3438fac806b493405a969121b50036019803b0922002c242800900320084016800d006a058c1228fbe801b00cc248800b090a0064004800d007210f401e8fbf08563ef201ed6452d22014a01ccfcb2482026c926400d801e00cc0048019004200b40068fcb2b065914b48805b0a0616a4029808f131100d692f8fc3248a1d044b4842b2dea48e2019c4910016121400c8009004200b4019915926024534215914a806709148a6402d803241848aa84e900160194466884511ae002404b807b048a496c000926900be142487190bd064e47f200cc00f001219ec01f9695000a182c005849129663d3c80a84790066066c122905d0a16409c300906500ee40440cb828f0e6a520481d4009801200140058491091a52cc82f40098042002482f848d0016120482c842b20ae418400084eb1e9e4a8c309833f204d002633d84910932002c8a986cf30aa49842158009005a438400c87410a62560c94e402d893202d47e28969016d00ae8aa802d004241849348001003a001c97493a50056212c488814724b60914193926104da47f2016c0210002007400395f522aa418493490e3011610f40c285230056496c4268039048a4982015c07b182a4922010c001009a10bc9af80bf0052175c2ec809f0b5627c493d823b27ca14e40708227035e1efc05284450439000600086b28033001c24c849130aa4964930800b0856003491d4009a0ca12649324007800e3f2400c92350012037c91f4009800e3f2400c92352cda499c93587410056184c01085030a62497437a854305ca157c00495df11c500860038fc900c6006693591570086001c7e4851f004246f400c92130006100414792670c2a01c200cc00f004246f428f91570086001c00c8fc88043147c00791570056001c7e48f6f005a1f1a00cc0f90041001e037803d0d66012c8318019007a455c0b3803500de4034933805124d61d0402a8f790afe0efc7a28845109a48fc8de85cb115a204c003800b0856492cc2c809508b90156015804b0845014600c803d22ae01bc8068c808097006401e806f201a00ac028810900961aca028c02b003200f405f8016803300f4037900d0056006405f82b905b1006600c926b007a455c0b3803500de4034933906300aa498c241848f2496002c215923f0e82014202ac02b2d220062028c57f018205ba01ec051007a0062028c051242600f491a813922ad014601580510096108a028c03d246a47048ab404b8246012c19595fd176900f6b51802ba2ae01441d1926b246a00ac7e490e52c0a006401e906301921fec455882f2c0a0c5c05e8ec2807b00f402a926722ae00ac7e490e500a248d49358811052646f439c819b0e1237640e191ff2bc202e202ad0e500a248d48ab802b1f92148441d4051a4d6455c0158fc921ca014405a926680a343940158fc90336003c01e8d030c1600ac7e48005238e52cc8de815f00aa0a4c03a403d805643947e49213033200f4028923f005643947e492130332015c93382a305722cf202bc00f21ca00ac7e48199211e0a3c8ab80570a0608649354057811a00ac7e4933d000a057a028d0e500563f24909805722ae340c33f403d80322db2015d0e5000600ac147803c80570ab4b36921322ae00ac91a402d807e4132015c00f053e008601f92668037003c01f4019a46a455c00c90e50042040400d95ee8043455cb02926a803704040e1809e803349ac007923522ae36a428f88a11156229c45187f311ae213c474891b126a484c05f9063186621744bc8ac1244a07c400d925d0dea006493382df247e450402b8543055210ec27086730ba5006e297807c80331d0408e8889237a48fc43185410abd003e08887eb00b2045408f802b00a201ac007801923e21a0c00d8021167a0cac064401980b200ac016806b001e02a47e48fbf1e9e121400c405980a20014079860b00b21fac042405980a2182c9af80130056003c016806b000a11e407981b105920fb200cc0cf097e00ac60d80190646445402c4051801e00ac016806b10ba03148828050815f05b48c6405180d6003c3638fc91f7e3e0432f85e3134500b60be802d18d6014425f802b005a11445f48019188e0e6461e87eb0ffa014425f8019022a1ae4015810b27c50146016800b18d202242618c6a805b0464067806b001e47c408f811102321ff41ca94591f4e29c430f80cb073a04ec0a18a710eea1ff406580ad00d600ac0288d81015e34f41cf80ef005a20e418f81b8823f00ac17141198232003c03591f08233134c3fe41118056000a035c02b00060444014811100d6033c0888029030e12fca16802b00320e3a088c02b02a1006e008801b16b902fe091809e805f421c9624027804e002c7db80031f6e02fc017966d0d964842013cfb7004e59b435f40bf9f6e6004909408f817e1a1c047410d8fb6163a083c8c912f2345a081c01f0fba3e2c9d385a92e02084c19589e305561d4c41097dd0af61c8421080450c9a029a07dc60b085a00147c540bb897e34cca6f889b103e01f4088401f803e00743e580bb0ffe43ca00fc0bb0fba03ec00f80c30f4102ee3ee81210232) (q (ReplayFast.packedGroup 5 0x44c02140038fc25f04012835d0fc21e7401b802313ce05540058031000600cc2168035085e175400880130512218484887a6806703a4076806700023eec76e8f80806300941ae87e10f3a00dc01189e702aa00b407480231a2e500404f8052805b008ca3b80dc804b1c9c3988d3d004716a4a008023013e00040298c688047002c00e80230eaa0014028402381c600742d4800b0fc2170408d857b037e085c01a814d2972018408b80c719a100863ce907901d10066a0080e5177e345c676800d071a1714634801900720124020802329ba5b4c5af4019817a01345d68268801b345c0068b6c802f345c5b6942d0019002e0058001009a31a42638088801b2efc0ad8ced17621574019806d19d60432000c00d0002024a006c007007600060008019002e0114006800700421b3c8c4934d0a52012a000c019002e0034a009777009e1a0c19597e50001006600b8045001a001c05586cf231a012c292934c802f500404f8019001a011400b87a507a60f64281800728021de402991f1269a1b3c0189105231a0aec0598ced177e2db42e786f30d1e3b6c02080bd00e62d6a00cc00d008a015400b947d0f4a008400c832b0a62585435982570a990086a59802080330034022801728021de49a6918901f600ac174801901921d04050401780060a3c006804528021de404f801b00a64d34a288017004a463200bd401001a011404f8053177e006c36787a5002e0cac8c481c900590156022800d0fc21e743b387a507a6500404f91f105aa03f4021c04300a901162d4800d000e0114025c09d00950116a00805702b2027c0068045015d015ea00809f001a299a022d401013e0034341918906565a54000400da8020034022809f00ae24bc8cf82850f3602b44d04057803a015c061857a80af01140069401013e159c33581bf00c101163f0801d008a15ec06185bc808b03c425f800d0fc20074a2a94010af606fc061897f0b82084c10b91a1023610345b680cd01c633b401a8d1706ea098c05380810089015601a800a807b00f4049800680a700244bc400f801e02ea028c00f02050136007805c8097003c6994047801e31ca022c00f01cd010e0078082807f003c4c2403d801e1ea201dc00f0f0d00e60078046806b003c0224033801e35b2016d061003a001c2fa801920ca4a8c2919027005a413cb218941109e25f44b28322805b0064016902700124194291801d000e2594191826b064a414a016d0652546007482a94a3209e0c9481386832c0900668308f4f204e02d483240098012001c006c01d01ae002c00280008013002400c8021001a00b48138021254641940198f4f12d2) (ReplayFast.packedGroup 4 0x500499b8d17002a0f641c4820516e2381c199879f2d9a523c4698caf269e28e200ad337001e00740119401002a4b7c68b801d013e07341fc40159a2e00743bc8029064a01f4003904f202a02640a99054801f002c01180030b7600542d0801b004232e4007402182aa4e8c35d8e6b09f1006e005802300064a1c00a85a10b06003c65c841502aa0ccc1da879b07a60e8c2bd80190036171451184f8803700fc34584de801f0cd40118003250e002ca0083b5014601f45b88a652892006c3aa825517b601e40078d0c802b560c00286b28027008cb9a40038006007c01180012e6900460118c6c8007000c011800b037e10b4000897f18d9000e0018023065600a4009842d085e279c2ec801509fe0042009c02300a6021a008c003004600a402980d08007000c011800b2802004c0089583000a0ad413283d9013e014c6164011804a004c00180230fc250041ec809f004e00443a3802100a6345a013d401013e008c2e2982b20f2041a012c0130006008ca0083d9065251f41ad96150021004e001802300161f84a008013013e272c0029583004e3df415a80a9025e00ba009cd1700fe434c19e968b0e75004604f836906de00fc4af84df01ee164c96840038006279c3f0879d0eca00b40119401013e014c03440038fc21e743b389e70006))) (q (ReplayFast.packedGroup 3 0x1c00080050016000c2d085bb0b06008c3f0940101b2003400f85c5076a03d400880eb0031003600a90710019006e00383d325bd005656e8d5909be0084075400f800a50040118104800f001400580030b4216ec0119401003a1e6c048810f2d42007c06d80c3185a0db41bb80b101a600840d04005801e0074a0087e10016008c00185a1002a00143e5833325be05543cf87650312007c68480090029001600295830ef20f641e9801b0f321c5400080ff00120004023801d06c633b463e8c530056001c1f195030fb61d8c364819080370f4c1ec80050b0655cc004800c802b003c00e800b000616842dd80230fc2) (q (ReplayFast.packedGroup 2 0x8c00185830b420014000832b0036007c00b800300020014195800f000e036c004885c8003000c0029691001a003c00187930fc2002cbe380230b761684256800509a2006c00094010c7222940e082270506004a007c007000a000c2d080230fc250043e5863910c100360028023280218e400d9287001e) (ReplayFast.packedGroup 0 0x3d2802)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37574 : (runProg 6 (evenMask 217) (s37574,get4 s37574 0) p37574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3342,Z6861,(R u1 Z3 1)⟩,⟨(R u15 Z726 15),Z4250,(R (R (R Z7500 u24 24) u88 88) u122 122),(R u15 Z726 15)⟩,⟨Z1645,(R Z5238 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2548 49),Z6078,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z173,Z3582,Z6983,Z173⟩,⟨Z952,(R (R Z4584 u36 36) u100 100),Z7605,Z952⟩,⟨Z1932,(R (R Z5388 u86 86) u102 102),Z1932,Z1932⟩,⟨Z2757,Z6314,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z346 79),Z3749,Z7115,(R u79 Z346 79)⟩,⟨Z1168,(R (R Z4860 u36 36) u100 100),Z7755,Z1168⟩,⟨Z2135,(R Z5722 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6586,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R Z7254 u82 82),(R u15 Z519 15)⟩,⟨(R u90 Z1424 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u111 111),Z5830,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3196,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3399,(R Z6900 u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4302 u86 86),(R (R Z7518 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R Z1733 u36 36),(R (R Z5271 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2624 113),Z6123,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,Z7014,(R u65 Z226 65)⟩,⟨Z986,Z4630,Z7639,Z986⟩,⟨Z1978,(R (R Z5466 u36 36) u100 100),Z1978,Z1978⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6371 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z392,Z3800,(R Z7157 u122 122),Z392⟩,⟨Z1280,Z4883,Z7815,Z1280⟩,⟨(R u44 Z2151 44),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3045 127),Z6630,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4050 u76 76),(R Z7290 u82 82),(R u44 Z585 44)⟩,⟨Z1480,Z5071,Z1480,Z1480⟩,⟨(R u112 Z2377 112),Z5955,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3226 u122 122),Z6776,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R (R Z6932 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4428,(R (R (R Z7538 u24 24) u88 88) u122 122),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1791,(R Z5325 u86 86),Z1791,Z1791⟩,⟨(R Z2673 u36 36),(R Z6175 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z263,Z3670,(R Z7047 u82 82),Z263⟩,⟨Z1031,Z4708,Z7676,Z1031⟩,⟨Z2033,(R (R Z5614 u36 36) u100 100),Z2033,Z2033⟩,⟨(R u127 Z2850 127),Z6438,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R Z7200 u82 82),(R u1 Z426 1)⟩,⟨Z1362,(R Z4930 u76 76),Z1362,Z1362⟩,⟨Z2189,(R (R Z5780 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u44 Z3085 44),Z6703,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z669,(R Z4104 u76 76),Z7340,Z669⟩,⟨Z1510,(R (R Z5149 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5994,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 Z3252 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R (R Z6956 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z917,Z4522,(R (R Z7561 u24 24) u88 88),Z917⟩,⟨Z1897,(R Z5366 u86 86),Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R Z6223 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3706,(R (R Z7091 u24 24) u88 88),Z300⟩,⟨Z1083,Z4766,Z7708,Z1083⟩,⟨Z2104,(R (R Z5667 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2902,Z6507,Z2902,Z2902⟩⟩,⟨⟨(R Z482 u26 26),Z3903,(R Z7221 u82 82),(R Z482 u26 26)⟩,⟨Z1393,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z5801 u102 102),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u63 Z3128 63),(R Z6731 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,Z4158,(R (R Z7409 u24 24) u88 88),Z706⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u113 Z2531 113),Z6031,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6826,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z6879,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4274 u36 36) u86 86) u100 100),(R (R Z7504 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),Z5247,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2568 113),Z6091,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3593,(R Z6991 u122 122),(R Z190 u100 100)⟩,⟨Z966,(R Z4594 u102 102),(R Z7611 u122 122),Z966⟩,⟨Z1936,(R Z5398 u86 86),Z1936,Z1936⟩,⟨Z2768,Z6338,Z2768,Z2768⟩⟩,⟨⟨Z357,Z3767,Z7133,Z357⟩,⟨(R Z1179 u88 88),(R (R Z4865 u36 36) u100 100),(R Z7765 u122 122),(R Z1179 u88 88)⟩,⟨(R u44 Z2139 44),Z5730,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2986,Z6591,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),(R Z4014 u102 102),(R (R Z7264 u82 82) u122 122),(R u79 Z551 79)⟩,⟨(R u90 Z1431 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2355,Z5837,Z2355,Z2355⟩,⟨Z3201,(R Z6754 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z6905 u82 82),(R u65 Z31 65)⟩,⟨Z758,(R Z4310 u86 86),(R (R Z7522 u24 24) u88 88),Z758⟩,⟨Z1737,(R (R Z5276 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2635 113),Z6139,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,Z7024,(R u65 Z237 65)⟩,⟨Z1005,Z4648,Z7648,Z1005⟩,⟨Z2004,(R (R Z5472 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u63 Z2808 63),(R (R Z6378 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z401,Z3817,Z7170,Z401⟩,⟨(R u90 Z1320 90),Z4893,Z7828,(R u90 Z1320 90)⟩,⟨Z2155,(R (R Z5765 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z6647,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4072 u76 76),Z7294,(R u15 Z622 15)⟩,⟨Z1491,(R Z5086 u86 86),Z1491,Z1491⟩,⟨(R u112 Z2386 112),(R Z5962 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 Z3232 63),Z6781,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z6939,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4470,(R (R Z7543 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5343 u86 86) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,(R Z6191 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z270,Z3684,(R (R Z7052 u82 82) u122 122),Z270⟩,⟨Z1049,Z4732,Z7685,Z1049⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5619 u102 102),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2860,Z6455,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z4939 u76 76) u86 86),Z1369,Z1369⟩,⟨Z2230,(R (R Z5787 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u44 Z3091 44),(R Z6714 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z689,(R Z4120 u76 76),Z7374,Z689⟩,⟨Z1520,(R (R Z5154 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2511 49),Z6003,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,Z6960,(R u65 Z128 65)⟩,⟨Z926,Z4550,(R (R (R Z7565 u24 24) u88 88) u122 122),Z926⟩,⟨(R Z1918 u102 102),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),Z6235,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3729,Z7098,(R u15 Z315 15)⟩,⟨Z1093,Z4782,Z7728,Z1093⟩,⟨Z2109,(R Z5679 u102 102),Z2109,Z2109⟩,⟨(R Z2909 u88 88),Z6535,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u90 Z491 90),Z3955,(R Z7228 u82 82),(R u90 Z491 90)⟩,⟨Z1401,(R Z5010 u76 76),Z1401,Z1401⟩,⟨Z2317,(R Z5808 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3153 127),Z6735,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z711,Z4170,Z7441,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6043,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),Z6830,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R Z6883 u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4282 u86 86),(R (R Z7509 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6103 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z194,Z3613,Z6997,Z194⟩,⟨Z972,(R Z4604 u102 102),(R Z7617 u122 122),Z972⟩,⟨Z1940,(R Z5403 u86 86),Z1940,Z1940⟩,⟨Z2775,(R (R Z6350 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z376 u24 24),Z3774,(R Z7144 u122 122),(R Z376 u24 24)⟩,⟨Z1248,(R Z4870 u102 102),Z7774,Z1248⟩,⟨Z2143,Z5750,Z2143,Z2143⟩,⟨(R Z2990 u26 26),Z6603,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),Z4026,(R Z7275 u82 82),(R Z562 u76 76)⟩,⟨Z1447,(R Z5035 u76 76),Z1447,Z1447⟩,⟨Z2365,Z5854,Z2365,Z2365⟩,⟨Z3212,(R Z6760 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R Z6910 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4336 u102 102),(R (R Z7527 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5289,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2654,Z6147,Z2654,Z2654⟩⟩,⟨⟨Z247,Z3647,Z7034,Z247⟩,⟨(R (R Z1018 u82 82) u88 88),Z4668,Z7654,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2013,(R (R Z5598 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u63 Z2826 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3829,(R Z7176 u82 82),(R Z405 u88 88)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z7842 u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2171,(R (R Z5769 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R Z7309 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1497,(R Z5129 u102 102),Z1497,Z1497⟩,⟨(R Z2399 u102 102),(R (R Z5974 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3238 63),Z6790,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3498,(R (R Z6947 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4494,(R (R Z7548 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1871,Z1871⟩,⟨(R Z2694 u100 100),(R Z6199 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z275,Z3691,(R (R Z7082 u24 24) u88 88),Z275⟩,⟨Z1069,(R Z4740 u76 76),Z7691,Z1069⟩,⟨(R (R Z2056 u36 36) u48 48),Z5635,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z2883 u24 24),Z6479,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1376,(R (R Z4945 u76 76) u86 86),Z1376,Z1376⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5791 u102 102),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3119 u122 122),Z6719,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z693,Z4138,(R (R Z7399 u24 24) u88 88),Z693⟩,⟨(R u90 Z1532 90),(R Z5159 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2522 49),Z6015,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),Z6810,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z147,Z3553,Z6974,Z147⟩,⟨Z938,(R (R Z4561 u36 36) u100 100),Z7570,Z938⟩,⟨Z1923,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6279,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,Z7103,(R u79 Z328 79)⟩,⟨(R Z1097 u24 24),(R (R Z4803 u36 36) u100 100),Z7733,(R Z1097 u24 24)⟩,⟨Z2115,(R (R Z5710 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u49 Z2914 49),Z6555,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z503,Z3978,(R Z7234 u82 82),Z503⟩,⟨Z1411,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1411,Z1411⟩,⟨Z2327,Z5817,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6740,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z716,Z4186,Z7472,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5203 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6055,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z6838 u122 122),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z6891,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),(R Z4290 u86 86),(R (R Z7513 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5267,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2619,(R (R Z6114 u24 24) u88 88),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z213 1),Z3617,Z7001,(R u1 Z213 1)⟩,⟨Z979,(R Z4618 u102 102),Z7627,Z979⟩,⟨Z1944,Z5447,Z1944,Z1944⟩,⟨Z2790,(R (R Z6363 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z380,Z3793,(R Z7151 u122 122),Z380⟩,⟨(R u90 Z1262 90),Z4877,(R Z7795 u122 122),(R u90 Z1262 90)⟩,⟨(R u44 Z2147 44),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3024 63),Z6619,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,Z4042,(R Z7280 u82 82),Z579⟩,⟨Z1470,(R Z5055 u76 76),Z1470,Z1470⟩,⟨(R Z2369 u48 48),Z5872,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3219,Z6764,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z6917,(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z4364,(R (R Z7533 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R Z5315 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6159,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z256,Z3663,(R Z7040 u82 82),Z256⟩,⟨(R (R Z1022 u82 82) u88 88),Z4692,(R Z7666 u122 122),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2027 u111 111),Z5606,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z2841 127),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z414 1)⟩,⟨Z1343,(R Z4924 u76 76),Z1343,Z1343⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5774 u36 36) u100 100),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u44 Z3079 44),Z6691,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4092 u76 76),(R (R Z7313 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1503,(R Z5139 u102 102),Z1503,Z1503⟩,⟨(R u112 Z2494 112),Z5983,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3247 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R (R Z6951 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z886 u26 26),Z4510,(R (R Z7553 u24 24) u88 88),(R Z886 u26 26)⟩,⟨Z1892,(R Z5362 u86 86),Z1892,Z1892⟩,⟨(R Z2698 u100 100),(R Z6210 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3699,(R (R Z7086 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z4757,Z7697,(R Z1074 u86 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5656,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2891,(R Z6490 u122 122),Z2891,Z2891⟩⟩,⟨⟨Z459,Z3882,(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),Z459⟩,⟨Z1388,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1388,Z1388⟩,⟨(R u44 Z2246 44),(R Z5796 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6727,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z697,(R (R Z4150 u36 36) u100 100),(R (R Z7403 u24 24) u88 88),Z697⟩,⟨(R u90 Z1539 90),Z5170,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2527 113),Z6022,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z6817 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3572,Z6979,(R Z164 u36 36)⟩,⟨Z948,(R (R Z4572 u36 36) u100 100),Z7599,Z948⟩,⟨Z1928,(R (R Z5382 u86 86) u102 102),Z1928,Z1928⟩,⟨Z2750,Z6299,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z3742,Z7108,(R u79 Z340 79)⟩,⟨(R Z1151 u24 24),(R Z4840 u102 102),Z7746,(R Z1151 u24 24)⟩,⟨Z2130,(R (R Z5715 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u49 Z2932 49),(R Z6566 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,(R Z3988 u86 86),(R Z7246 u82 82),Z512⟩,⟨(R Z1418 u26 26),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2331,Z5825,Z2331,Z2331⟩,⟨Z3177,Z6746,Z3177,Z3177⟩⟩,⟨⟨Z720,(R (R Z4214 u36 36) u100 100),(R (R Z7494 u24 24) u88 88),Z720⟩,⟨Z1629,(R (R Z5212 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6067,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z6853,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3345,(R Z6862 u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4262 u86 86),(R (R Z7501 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R Z1653 u88 88),Z5244,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),Z6079,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z179,Z3585,Z6984,Z179⟩,⟨Z960,(R (R Z4588 u36 36) u100 100),Z7606,Z960⟩,⟨Z1933,(R (R Z5389 u86 86) u102 102),Z1933,Z1933⟩,⟨Z2761,Z6319,Z2761,Z2761⟩⟩,⟨⟨Z349,Z3756,Z7125,Z349⟩,⟨Z1174,(R (R Z4861 u36 36) u100 100),Z7757,Z1174⟩,⟨Z2136,(R Z5723 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6587,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4006,(R Z7255 u82 82),(R u15 Z525 15)⟩,⟨Z1425,(R (R Z5024 u76 76) u102 102),Z1425,Z1425⟩,⟨Z2348,Z5831,Z2348,Z2348⟩,⟨Z3197,(R Z6751 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3403,(R Z6901 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R Z4304 u86 86),(R (R Z7519 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R Z1734 u36 36),(R (R Z5272 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R Z7015 u122 122),(R u65 Z227 65)⟩,⟨Z990,Z4638,Z7644,Z990⟩,⟨Z1989,(R (R Z5467 u36 36) u100 100),Z1989,Z1989⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6373 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z394,Z3813,Z7159,Z394⟩,⟨Z1287,Z4887,(R Z7817 u122 122),Z1287⟩,⟨(R u44 Z2152 44),(R (R Z5761 u36 36) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3049 127),Z6631,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,(R Z4052 u76 76),(R (R Z7291 u82 82) u122 122),Z586⟩,⟨Z1481,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1481,Z1481⟩,⟨(R u112 Z2378 112),Z5957,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3227,Z6777,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z6933,(R u1 Z45 1)⟩,⟨Z811,(R (R Z4432 u36 36) u100 100),(R (R Z7539 u24 24) u88 88),Z811⟩,⟨Z1808,(R Z5326 u86 86),Z1808,Z1808⟩,⟨Z2678,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z264,Z3672,(R Z7049 u82 82),Z264⟩,⟨Z1032,Z4724,(R Z7677 u122 122),Z1032⟩,⟨Z2034,(R (R Z5615 u36 36) u100 100),Z2034,Z2034⟩,⟨(R u127 Z2852 127),Z6439,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z429,Z3854,(R (R (R Z7202 u24 24) u82 82) u88 88),Z429⟩,⟨Z1364,(R Z4934 u76 76),Z1364,Z1364⟩,⟨(R u44 Z2191 44),(R (R Z5781 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3086,(R Z6706 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z671,(R Z4112 u76 76),Z7343,Z671⟩,⟨Z1514,(R (R Z5150 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5995,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3253 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R (R Z6957 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z922,Z4534,(R (R Z7562 u24 24) u88 88),Z922⟩,⟨Z1911,(R Z5368 u86 86),Z1911,Z1911⟩,⟨(R u49 Z2718 49),(R Z6226 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3725,(R (R Z7092 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1084,Z4773,Z7710,Z1084⟩,⟨Z2105,(R (R Z5669 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2906,Z6511,Z2906,Z2906⟩⟩,⟨⟨(R Z483 u26 26),(R Z3911 u86 86),(R Z7223 u82 82),(R Z483 u26 26)⟩,⟨Z1394,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1394,Z1394⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z5802 u102 102),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u63 Z3140 63),Z6732,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z708,Z4160,(R (R (R Z7410 u24 24) u88 88) u122 122),Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5193 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6034 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),Z6827,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z6880 u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z7505 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),(R (R Z5248 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2570 113),Z6095,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3594,Z6993,(R (R Z191 u76 76) u100 100)⟩,⟨Z967,(R Z4596 u102 102),Z7612,Z967⟩,⟨Z1937,(R Z5400 u86 86),Z1937,Z1937⟩,⟨Z2769,Z6339,Z2769,Z2769⟩⟩,⟨⟨Z364,Z3769,Z7135,Z364⟩,⟨(R Z1180 u88 88),(R (R Z4866 u36 36) u100 100),Z7766,(R Z1180 u88 88)⟩,⟨(R u44 Z2140 44),Z5735,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2987 u26 26),Z6594,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4018,(R Z7269 u82 82),(R u79 Z555 79)⟩,⟨(R u90 Z1433 90),(R Z5029 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2356,Z5840,Z2356,Z2356⟩,⟨Z3202,(R Z6755 u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R Z6906 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),(R Z4312 u86 86),(R (R Z7523 u24 24) u88 88),(R u15 Z759 15)⟩,⟨Z1758,(R Z5282 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2636 113),Z6142,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3641,Z7025,(R u65 Z238 65)⟩,⟨Z1006,Z4652,Z7649,Z1006⟩,⟨Z2006,(R Z5474 u102 102),Z2006,Z2006⟩,⟨(R u63 Z2814 63),(R (R Z6379 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z402 u88 88),Z3823,(R Z7171 u122 122),(R Z402 u88 88)⟩,⟨(R u90 Z1326 90),(R Z4904 u76 76),(R Z7831 u122 122),(R u90 Z1326 90)⟩,⟨Z2156,(R (R Z5766 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z6658,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4074 u76 76),Z7295,(R u15 Z630 15)⟩,⟨Z1493,Z5116,Z1493,Z1493⟩,⟨(R u112 Z2387 112),(R Z5963 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3234 63),Z6782,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z6944,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4478 u102 102),(R (R Z7544 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5345 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,(R Z6194 u82 82),Z2686,Z2686⟩⟩,⟨⟨Z271,Z3686,(R (R Z7054 u24 24) u88 88),Z271⟩,⟨Z1063,(R Z4733 u76 76),(R Z7687 u122 122),Z1063⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5623 u102 102),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2871,Z6463,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z4941 u76 76) u86 86),Z1370,Z1370⟩,⟨Z2231,(R (R Z5788 u36 36) u100 100),Z2231,Z2231⟩,⟨Z3106,Z6715,Z3106,Z3106⟩⟩,⟨⟨Z690,Z4122,Z7385,Z690⟩,⟨(R Z1522 u26 26),(R (R Z5155 u36 36) u100 100),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2514 49),Z6006,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z6968,(R u65 Z129 65)⟩,⟨Z927,(R (R (R Z4554 u36 36) u100 100) u102 102),(R (R (R Z7566 u24 24) u88 88) u122 122),Z927⟩,⟨(R Z1919 u102 102),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3730,Z7099,(R u15 Z317 15)⟩,⟨Z1094,(R Z4788 u86 86),(R Z7729 u122 122),Z1094⟩,⟨Z2110,Z5700,Z2110,Z2110⟩,⟨(R Z2910 u88 88),Z6539,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z492,Z3971,(R Z7229 u82 82),Z492⟩,⟨Z1402,(R Z5011 u76 76),Z1402,Z1402⟩,⟨Z2318,(R Z5810 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6736,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,Z4178,Z7442,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5199 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6831,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z6884 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4284 u86 86),(R (R Z7510 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5261,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6107,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,Z6998,(R u1 Z200 1)⟩,⟨Z973,(R Z4610 u102 102),Z7619,Z973⟩,⟨Z1941,(R Z5415 u86 86),Z1941,Z1941⟩,⟨Z2776,(R (R Z6354 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z377 u24 24),Z3787,Z7146,(R Z377 u24 24)⟩,⟨(R Z1257 u26 26),(R Z4871 u102 102),Z7784,(R Z1257 u26 26)⟩,⟨Z2144,Z5752,Z2144,Z2144⟩,⟨(R Z2991 u26 26),Z6606,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z567,Z4028,(R Z7276 u82 82),Z567⟩,⟨Z1452,(R Z5039 u76 76),Z1452,Z1452⟩,⟨Z2366,Z5860,Z2366,Z2366⟩,⟨Z3213,(R Z6761 u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R Z6914 u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4340,(R (R Z7528 u24 24) u88 88),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),Z5296,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2656,Z6154,Z2656,Z2656⟩⟩,⟨⟨Z249,Z3649,(R Z7035 u122 122),Z249⟩,⟨(R (R Z1019 u82 82) u88 88),Z4676,Z7660,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,(R Z5599 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z6391 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3830,(R Z7180 u82 82),Z406⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z4914 u76 76),(R Z7852 u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2180,(R (R Z5771 u36 36) u100 100),Z2180,Z2180⟩,⟨Z3068,Z6666,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7310 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1499,Z5131,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5975 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6791,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R (R Z6948 u24 24) u88 88),Z88⟩,⟨Z876,Z4502,(R (R Z7549 u24 24) u88 88),Z876⟩,⟨Z1873,(R (R Z5354 u86 86) u102 102),Z1873,Z1873⟩,⟨Z2695,(R Z6202 u82 82),Z2695,Z2695⟩⟩,⟨⟨Z284,Z3694,(R (R Z7083 u24 24) u88 88),Z284⟩,⟨(R Z1070 u86 86),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7693,(R Z1070 u86 86)⟩,⟨(R u112 Z2064 112),Z5650,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2884 u24 24),Z6482,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1381,(R (R Z4950 u76 76) u86 86),Z1381,Z1381⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5793 u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6721,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z694,Z4140,(R (R Z7400 u24 24) u88 88),Z694⟩,⟨(R u90 Z1533 90),(R Z5160 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2524 49),Z6017,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6812,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z6975,Z158⟩,⟨Z940,(R (R Z4564 u36 36) u100 100),Z7588,Z940⟩,⟨Z1925,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1925,Z1925⟩,⟨(R u113 Z2743 113),Z6287,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3738,Z7104,(R u79 Z331 79)⟩,⟨(R Z1100 u24 24),Z4827,(R Z7740 u122 122),(R Z1100 u24 24)⟩,⟨Z2116,(R (R Z5711 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u49 Z2917 49),Z6558,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3980,(R Z7235 u82 82),(R u90 Z504 90)⟩,⟨Z1412,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1412,Z1412⟩,⟨Z2328,Z5818,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6741,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,Z4188,(R (R Z7489 u24 24) u88 88),Z717⟩,⟨Z1606,(R Z5205 u86 86),Z1606,Z1606⟩,⟨Z2541,Z6059,Z2541,Z2541⟩,⟨Z3318,Z6840,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z6893,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z4292 u86 86),(R (R Z7514 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z218,Z3618,Z7006,Z218⟩,⟨Z980,(R Z4620 u102 102),(R Z7629 u122 122),Z980⟩,⟨Z1948,(R (R Z5454 u36 36) u100 100),Z1948,Z1948⟩,⟨(R Z2800 u102 102),(R (R Z6366 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z383,Z3794,Z7154,Z383⟩,⟨(R u90 Z1264 90),Z4878,Z7801,(R u90 Z1264 90)⟩,⟨(R u44 Z2148 44),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3025 63),Z6622,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4044,(R (R Z7282 u82 82) u122 122),(R u44 Z580 44)⟩,⟨Z1471,(R Z5057 u86 86),Z1471,Z1471⟩,⟨(R Z2370 u48 48),(R Z5887 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3223,(R (R Z6765 u24 24) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R (R Z6918 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4368,(R (R Z7535 u24 24) u88 88),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1787 u36 36),(R Z5316 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z6162,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z258,Z3665,(R Z7044 u82 82),Z258⟩,⟨Z1023,Z4698,Z7671,Z1023⟩,⟨(R Z2028 u111 111),Z5607,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z2846 127),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3843,(R Z7189 u82 82),(R u1 Z415 1)⟩,⟨Z1344,(R Z4926 u76 76),Z1344,Z1344⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5776 u36 36) u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3080,Z6694,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),(R Z4096 u76 76),(R (R Z7317 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1504,Z5141,Z1504,Z1504⟩,⟨(R u112 Z2495 112),Z5986,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 Z3248 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z113,Z3521,(R (R Z6952 u24 24) u88 88),Z113⟩,⟨Z887,(R (R Z4516 u36 36) u100 100),(R (R Z7554 u24 24) u88 88),Z887⟩,⟨Z1893,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1893,Z1893⟩,⟨(R Z2699 u100 100),(R Z6211 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3701,(R (R Z7087 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1075,(R (R Z4758 u36 36) u100 100),Z7702,Z1075⟩,⟨Z2083,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨Z2896,Z6495,Z2896,Z2896⟩⟩,⟨⟨Z472,Z3884,(R Z7218 u82 82),Z472⟩,⟨Z1389,(R (R Z4982 u76 76) u102 102),Z1389,Z1389⟩,⟨(R u44 Z2252 44),(R Z5797 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3124,Z6728,Z3124,Z3124⟩⟩,⟨⟨Z702,(R (R Z4152 u36 36) u100 100),(R (R Z7404 u24 24) u88 88),Z702⟩,⟨Z1542,Z5176,Z1542,Z1542⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z6819,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3575,Z6980,(R Z165 u36 36)⟩,⟨Z949,(R (R Z4578 u36 36) u100 100),Z7601,Z949⟩,⟨Z1929,(R (R Z5383 u86 86) u102 102),Z1929,Z1929⟩,⟨Z2753,Z6303,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z7111,(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R (R Z4849 u36 36) u100 100),(R Z7747 u122 122),(R Z1153 u24 24)⟩,⟨Z2131,(R (R Z5716 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6571,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3992,(R Z7249 u82 82),(R u15 Z513 15)⟩,⟨(R Z1420 u26 26),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2343 u111 111),Z5826,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3182,(R Z6747 u122 122),Z3182,Z3182⟩⟩,⟨⟨Z721,Z4222,(R (R Z7495 u24 24) u88 88),Z721⟩,⟨(R Z1630 u24 24),Z5219,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),Z6070,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z6854,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z6866,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4266 u86 86),(R (R Z7502 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),Z5245,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2550 49),Z6087,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3589,Z6986,(R Z188 u76 76)⟩,⟨Z964,(R Z4590 u102 102),Z7608,Z964⟩,⟨Z1934,(R Z5390 u86 86),Z1934,Z1934⟩,⟨Z2762,Z6323,Z2762,Z2762⟩⟩,⟨⟨Z353,Z3763,Z7129,Z353⟩,⟨(R Z1176 u88 88),(R (R Z4862 u36 36) u100 100),(R Z7758 u122 122),(R Z1176 u88 88)⟩,⟨(R u44 Z2137 44),(R Z5724 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2968,Z6589,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4010 u36 36) u100 100),(R (R Z7256 u82 82) u122 122),(R u15 Z530 15)⟩,⟨Z1427,(R (R Z5026 u76 76) u102 102),Z1427,Z1427⟩,⟨Z2353,Z5835,Z2353,Z2353⟩,⟨Z3199,(R Z6752 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3405,(R Z6902 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R Z4306 u86 86),(R (R Z7520 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),(R (R Z5274 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2633 113),Z6134,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,Z7018,(R u65 Z232 65)⟩,⟨(R Z995 u24 24),Z4640,Z7645,(R Z995 u24 24)⟩,⟨Z2001,(R (R Z5470 u36 36) u100 100),Z2001,Z2001⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6374 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z397,Z3814,Z7161,Z397⟩,⟨(R u90 Z1315 90),Z4891,Z7820,(R u90 Z1315 90)⟩,⟨Z2153,(R (R Z5762 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z6639,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R (R Z4058 u76 76) u86 86),(R (R Z7292 u82 82) u122 122),Z618⟩,⟨Z1482,(R (R Z5079 u86 86) u102 102),Z1482,Z1482⟩,⟨Z2380,Z5958,Z2380,Z2380⟩,⟨(R Z3228 u122 122),(R (R Z6779 u24 24) u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z6935,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4464,(R (R Z7540 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5341 u86 86),Z1809,Z1809⟩,⟨Z2680,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z267,Z3680,(R Z7050 u82 82),Z267⟩,⟨Z1046,Z4726,Z7683,Z1046⟩,⟨Z2040,(R (R Z5616 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2855,Z6443,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1366,(R Z4935 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2193 44),(R (R Z5782 u36 36) u100 100),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3087 44),(R Z6710 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z682,(R Z4116 u76 76),Z7360,Z682⟩,⟨Z1515,(R (R Z5151 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5998,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u127 Z3254 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R (R (R Z6958 u24 24) u88 88) u122 122),(R u65 Z126 65)⟩,⟨Z924,Z4542,(R (R (R Z7563 u24 24) u88 88) u122 122),Z924⟩,⟨Z1913,(R Z5371 u86 86),Z1913,Z1913⟩,⟨(R u49 Z2719 49),(R Z6227 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3726,(R (R Z7093 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1085,(R (R Z4774 u36 36) u100 100),Z7715,Z1085⟩,⟨Z2107,(R (R Z5670 u36 36) u100 100),Z2107,Z2107⟩,⟨(R Z2907 u88 88),Z6523,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),Z3927,(R Z7224 u82 82),(R Z484 u26 26)⟩,⟨Z1399,(R (R Z5003 u76 76) u102 102),Z1399,Z1399⟩,⟨Z2295,(R Z5805 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6733,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z709,Z4164,Z7411,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5196 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6035 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z6828 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z6881,(R u1 Z15 1)⟩,⟨(R u15 Z737 15),(R (R Z4278 u86 86) u102 102),(R (R Z7506 u24 24) u88 88),(R u15 Z737 15)⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨(R u113 Z2573 113),(R Z6098 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3595,Z6994,(R (R Z192 u76 76) u100 100)⟩,⟨Z969,(R Z4597 u102 102),Z7614,Z969⟩,⟨Z1938,(R Z5401 u86 86),Z1938,Z1938⟩,⟨Z2773,Z6343,Z2773,Z2773⟩⟩,⟨⟨Z366,Z3771,Z7142,Z366⟩,⟨Z1235,(R (R Z4867 u36 36) u100 100),(R Z7767 u122 122),Z1235⟩,⟨Z2141,Z5736,Z2141,Z2141⟩,⟨(R Z2988 u26 26),Z6595,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4022,(R Z7270 u82 82),(R u79 Z556 79)⟩,⟨(R u90 Z1435 90),(R Z5031 u76 76),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2357,Z5841,Z2357,Z2357⟩,⟨Z3203,(R Z6756 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R Z6907 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R Z4330 u36 36) u100 100),(R (R Z7524 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5283 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2645,Z6143,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R Z7026 u122 122),(R u65 Z239 65)⟩,⟨Z1016,Z4656,Z7650,Z1016⟩,⟨Z2007,Z5587,Z2007,Z2007⟩,⟨(R u63 Z2815 63),(R (R Z6386 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3826,(R Z7172 u122 122),(R Z403 u88 88)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4908 u76 76),(R Z7839 u122 122),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2167,(R (R Z5767 u36 36) u100 100),Z2167,Z2167⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4076 u76 76),(R (R Z7307 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1495,Z5125,Z1495,Z1495⟩,⟨(R u112 Z2390 112),Z5967,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3235 63),Z6784,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R Z6945 u122 122),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4482,(R (R (R Z7545 u24 24) u88 88) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5350 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,(R Z6195 u82 82),Z2688,Z2688⟩⟩,⟨⟨Z272,Z3688,(R (R Z7068 u24 24) u88 88),Z272⟩,⟨Z1064,(R Z4734 u76 76),Z7688,Z1064⟩,⟨(R Z2053 u36 36),Z5625,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2880,Z6470,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1371,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z1371,Z1371⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5789 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3115,Z6716,Z3115,Z3115⟩⟩,⟨⟨Z691,Z4124,Z7395,Z691⟩,⟨(R u90 Z1527 90),(R (R Z5156 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),Z6007,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6807,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,Z6971,(R u65 Z130 65)⟩,⟨Z936,(R (R (R Z4556 u36 36) u100 100) u102 102),Z7568,Z936⟩,⟨(R Z1920 u102 102),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),Z6255,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3732,Z7100,(R u15 Z318 15)⟩,⟨Z1095,(R (R (R Z4789 u36 36) u86 86) u100 100),Z7730,Z1095⟩,⟨Z2112,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2112,Z2112⟩,⟨(R Z2911 u88 88),Z6543,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z495 90),(R Z3974 u76 76),(R Z7230 u82 82),(R u90 Z495 90)⟩,⟨Z1403,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1403,Z1403⟩,⟨Z2319,(R Z5814 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6737,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,Z4180,Z7458,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5200 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),Z6836,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z6887 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4286 u86 86),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,Z6999,(R u1 Z201 1)⟩,⟨Z974,(R Z4612 u102 102),Z7620,Z974⟩,⟨Z1942,(R Z5417 u86 86),Z1942,Z1942⟩,⟨Z2778,(R (R Z6358 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z378 u24 24),Z3791,Z7149,(R Z378 u24 24)⟩,⟨(R Z1259 u26 26),(R Z4873 u102 102),Z7791,(R Z1259 u26 26)⟩,⟨Z2145,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2145,Z2145⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z574 44),Z4030,(R (R Z7277 u82 82) u122 122),(R u44 Z574 44)⟩,⟨Z1464,(R Z5040 u76 76),Z1464,Z1464⟩,⟨Z2367,Z5861,Z2367,Z2367⟩,⟨Z3217,(R Z6762 u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R Z6915 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z766 15),Z4348,(R (R Z7529 u24 24) u88 88),(R u15 Z766 15)⟩,⟨Z1782,Z5310,Z1782,Z1782⟩,⟨Z2660,Z6155,Z2660,Z2660⟩⟩,⟨⟨Z250,Z3651,(R Z7036 u122 122),Z250⟩,⟨(R Z1020 u82 82),Z4684,Z7661,(R Z1020 u82 82)⟩,⟨(R Z2024 u111 111),Z5601,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z2837 127),(R (R Z6394 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3831,(R Z7185 u82 82),(R u1 Z408 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z4919 u76 76),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5772 u36 36) u100 100),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3071,Z6667,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4086 u76 76) u102 102),(R (R Z7311 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1500,Z5136,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5978,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R (R Z6949 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z877,Z4506,(R (R Z7550 u24 24) u88 88),Z877⟩,⟨Z1874,(R Z5356 u86 86),Z1874,Z1874⟩,⟨(R Z2696 u100 100),(R Z6203 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z294 u86 86),Z3696,(R (R Z7084 u24 24) u88 88),(R Z294 u86 86)⟩,⟨(R Z1071 u86 86),(R (R Z4742 u76 76) u102 102),Z7695,(R Z1071 u86 86)⟩,⟨(R u112 Z2065 112),(R (R Z5653 u36 36) u100 100),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2886,Z6486,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1382,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1382,Z1382⟩,⟨(R Z2241 u111 111),(R Z5794 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6722,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z695,Z4142,(R (R Z7401 u24 24) u88 88),Z695⟩,⟨Z1536,(R Z5163 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2525 113),Z6018,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z6814,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z162,Z3560,Z6976,Z162⟩,⟨Z941,(R (R Z4568 u36 36) u100 100),Z7591,Z941⟩,⟨Z1926,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1926,Z1926⟩,⟨(R u113 Z2744 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3739,(R Z7106 u122 122),(R u79 Z334 79)⟩,⟨Z1129,Z4836,Z7741,Z1129⟩,⟨Z2121,(R (R Z5712 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6559,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3982,(R Z7236 u82 82),(R u90 Z505 90)⟩,⟨Z1413,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1413,Z1413⟩,⟨Z2329,Z5822,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,(R Z4190 u86 86),(R (R Z7490 u24 24) u88 88),Z718⟩,⟨(R Z1627 u24 24),(R Z5206 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),Z6063,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6846,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z6898,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4294 u86 86),(R (R Z7515 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5269 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6117,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,Z7009,(R u65 Z221 65)⟩,⟨Z984,Z4624,(R Z7631 u122 122),Z984⟩,⟨Z1950,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1950,Z1950⟩,⟨(R Z2801 u86 86),(R (R Z6367 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z386,Z3797,Z7155,Z386⟩,⟨(R u90 Z1265 90),Z4881,Z7806,(R u90 Z1265 90)⟩,⟨(R u44 Z2149 44),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3030 63),Z6623,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4046,(R Z7287 u82 82),(R u44 Z581 44)⟩,⟨Z1478,Z5062,Z1478,Z1478⟩,⟨(R Z2371 u48 48),Z5919,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R Z3224 u122 122),Z6766,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,Z6921,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4422,(R (R Z7536 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z6163,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z261,Z3666,(R Z7045 u82 82),Z261⟩,⟨Z1025,Z4700,Z7674,Z1025⟩,⟨(R Z2029 u111 111),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2847 127),Z6411,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3847,(R Z7191 u82 82),(R u1 Z420 1)⟩,⟨Z1349,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1349,Z1349⟩,⟨(R Z2187 u122 122),(R (R Z5777 u36 36) u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3082,Z6695,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z659 79),(R Z4098 u76 76),(R (R Z7318 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z5990,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u127 Z3249 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R (R Z6953 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z888 u26 26),(R Z4518 u102 102),(R (R Z7555 u24 24) u88 88),(R Z888 u26 26)⟩,⟨Z1894,(R (R Z5364 u86 86) u102 102),Z1894,Z1894⟩,⟨Z2700,(R Z6219 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3703,(R (R Z7088 u24 24) u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1081,Z4761,Z7703,Z1081⟩,⟨Z2084,(R (R Z5664 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2897,Z6498,Z2897,Z2897⟩⟩,⟨⟨(R Z480 u26 26),Z3886,(R Z7219 u82 82),(R Z480 u26 26)⟩,⟨Z1390,(R Z4988 u76 76),Z1390,Z1390⟩,⟨(R u44 Z2258 44),(R Z5799 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3125 63),Z6729,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z704,(R Z4154 u102 102),(R (R Z7407 u24 24) u88 88),Z704⟩,⟨(R u90 Z1545 90),Z5177,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2529 113),(R Z6026 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z6822,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3578,(R Z6981 u122 122),(R Z166 u36 36)⟩,⟨Z950,(R (R Z4580 u36 36) u100 100),Z7602,Z950⟩,⟨Z1930,(R (R Z5385 u86 86) u102 102),Z1930,Z1930⟩,⟨Z2755,Z6307,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3746,Z7112,(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),Z4857,Z7750,(R Z1154 u24 24)⟩,⟨Z2133,(R Z5718 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z6578,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3998,(R Z7251 u82 82),(R u15 Z517 15)⟩,⟨(R u90 Z1421 90),(R (R Z5021 u76 76) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2344 u111 111),Z5827,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3194,(R Z6748 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z722,Z4242,(R (R Z7498 u24 24) u88 88),Z722⟩,⟨(R Z1631 u24 24),Z5236,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z6071,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z6871,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4270 u86 86),(R (R Z7503 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1655,Z5246,Z1655,Z1655⟩,⟨(R u49 Z2551 49),Z6090,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3591,Z6990,(R (R Z189 u76 76) u100 100)⟩,⟨Z965,(R Z4592 u102 102),Z7609,Z965⟩,⟨Z1935,(R Z5391 u86 86),Z1935,Z1935⟩,⟨Z2767,Z6327,Z2767,Z2767⟩⟩,⟨⟨Z354,Z3765,Z7131,Z354⟩,⟨(R Z1177 u88 88),(R (R Z4863 u36 36) u100 100),Z7764,(R Z1177 u88 88)⟩,⟨(R u44 Z2138 44),Z5727,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2977,Z6590,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4012 u36 36) u100 100),(R Z7262 u82 82),(R u79 Z550 79)⟩,⟨Z1429,(R (R Z5027 u76 76) u102 102),Z1429,Z1429⟩,⟨Z2354,Z5836,Z2354,Z2354⟩,⟨Z3200,(R Z6753 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3408,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4308 u86 86),(R (R (R Z7521 u24 24) u88 88) u122 122),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1736 u36 36),(R (R Z5275 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z6135,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,Z7020,(R u65 Z233 65)⟩,⟨Z1004,Z4646,Z7646,Z1004⟩,⟨Z2002,(R (R Z5471 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2806,(R (R Z6375 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z400 u88 88),Z3816,(R Z7169 u122 122),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),Z4892,Z7827,(R u90 Z1317 90)⟩,⟨Z2154,(R (R Z5763 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z6643,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4060 u76 76) u86 86),(R (R Z7293 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1490,(R Z5081 u86 86),Z1490,Z1490⟩,⟨Z2384,Z5959,Z2384,Z2384⟩,⟨(R Z3229 u122 122),Z6780,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z6938,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4466,(R (R Z7542 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R Z6182 u82 82),Z2682,Z2682⟩⟩,⟨⟨Z269,Z3682,(R Z7051 u82 82),Z269⟩,⟨Z1048,Z4730,(R Z7684 u122 122),Z1048⟩,⟨Z2046,(R Z5618 u102 102),Z2046,Z2046⟩,⟨Z2859,(R Z6446 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u65 Z437 65)⟩,⟨Z1367,(R Z4936 u76 76),Z1367,Z1367⟩,⟨Z2229,(R (R Z5786 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u44 Z3088 44),Z6713,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z688,(R Z4118 u76 76),Z7371,Z688⟩,⟨Z1516,(R (R Z5152 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z5999,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z6959,(R u65 Z127 65)⟩,⟨Z925,Z4548,(R (R Z7564 u24 24) u88 88),Z925⟩,⟨Z1917,(R Z5372 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2727 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3727,(R (R (R Z7094 u24 24) u88 88) u122 122),(R u15 Z314 15)⟩,⟨Z1086,Z4777,(R Z7722 u122 122),Z1086⟩,⟨Z2108,(R (R Z5671 u36 36) u100 100),Z2108,Z2108⟩,⟨(R Z2908 u88 88),Z6527,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z485 u26 26),Z3931,(R (R Z7226 u82 82) u122 122),(R Z485 u26 26)⟩,⟨Z1400,(R Z5009 u76 76),Z1400,Z1400⟩,⟨Z2300,(R Z5806 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z710,Z4168,Z7419,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5197 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6042,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6829,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3365,(R Z6882 u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z739 15),(R (R Z4280 u86 86) u102 102),(R (R Z7508 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5258 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6102 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3602,Z6995,(R (R Z193 u76 76) u100 100)⟩,⟨Z970,(R Z4600 u102 102),Z7615,Z970⟩,⟨Z1939,(R Z5402 u86 86),Z1939,Z1939⟩,⟨Z2774,(R Z6346 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R Z374 u24 24),Z3773,Z7143,(R Z374 u24 24)⟩,⟨Z1247,(R Z4869 u102 102),(R Z7768 u122 122),Z1247⟩,⟨Z2142,Z5737,Z2142,Z2142⟩,⟨(R Z2989 u26 26),(R Z6598 u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4024,(R (R Z7271 u82 82) u122 122),(R u79 Z557 79)⟩,⟨(R Z1445 u76 76),(R Z5034 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2358,Z5852,Z2358,Z2358⟩,⟨Z3211,(R Z6757 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z6909 u82 82),Z35⟩,⟨(R u15 Z761 15),(R (R Z4332 u36 36) u100 100),(R (R Z7525 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5284 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3644,Z7032,Z244⟩,⟨(R (R Z1017 u82 82) u88 88),Z4664,(R Z7651 u122 122),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2009,Z5591,Z2009,Z2009⟩,⟨(R u63 Z2824 63),(R (R Z6387 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3827,(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z4910 u76 76),(R Z7841 u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2169,(R (R Z5768 u36 36) u100 100),Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z6662,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4080 u76 76),(R (R Z7308 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1496,(R (R Z5128 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2393,Z5970,Z2393,Z2393⟩,⟨(R u63 Z3237 63),Z6785,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R Z6946 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4490,(R (R Z7546 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5352 u86 86),Z1817,Z1817⟩,⟨Z2691,(R Z6198 u82 82),Z2691,Z2691⟩⟩,⟨⟨Z273,Z3690,Z7069,Z273⟩,⟨Z1065,(R Z4738 u76 76),Z7689,Z1065⟩,⟨(R (R Z2055 u36 36) u48 48),Z5630,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z2881 u24 24),Z6471,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1375,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1375,Z1375⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5790 u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6717 u24 24) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z692,(R Z4126 u86 86),(R (R Z7398 u24 24) u88 88),Z692⟩,⟨Z1530,(R Z5158 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2518 49),Z6014,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6809,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z6972,Z141⟩,⟨Z937,(R (R Z4560 u36 36) u100 100),Z7569,Z937⟩,⟨(R Z1922 u102 102),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z6271,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,Z7101,(R u15 Z320 15)⟩,⟨Z1096,(R Z4792 u86 86),(R Z7732 u122 122),Z1096⟩,⟨Z2113,(R (R Z5709 u36 36) u100 100),Z2113,Z2113⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z502 90),(R Z3976 u76 76),(R Z7232 u82 82),(R u90 Z502 90)⟩,⟨Z1404,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1404,Z1404⟩,⟨Z2326,(R Z5815 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6739,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,Z4184,Z7471,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5201 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z6050,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6837,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z6889,(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R Z4288 u86 86),(R (R Z7512 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5266,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6111,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3616,(R Z7000 u122 122),(R u1 Z211 1)⟩,⟨Z978,(R Z4616 u102 102),(R Z7622 u122 122),Z978⟩,⟨Z1943,Z5436,Z1943,Z1943⟩,⟨Z2781,(R (R Z6362 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z379 u24 24),Z3792,Z7150,(R Z379 u24 24)⟩,⟨(R Z1260 u26 26),(R Z4874 u102 102),Z7794,(R Z1260 u26 26)⟩,⟨Z2146,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6615,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z577,Z4038,(R Z7279 u82 82),Z577⟩,⟨Z1468,(R Z5054 u76 76),Z1468,Z1468⟩,⟨Z2368,Z5862,Z2368,Z2368⟩,⟨Z3218,(R (R Z6763 u82 82) u122 122),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R (R Z6916 u82 82) u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z4352,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u79 Z786 79)⟩,⟨Z1785,Z5311,Z1785,Z1785⟩,⟨Z2665,Z6158,Z2665,Z2665⟩⟩,⟨⟨Z255,Z3661,(R (R (R Z7039 u24 24) u82 82) u88 88),Z255⟩,⟨(R Z1021 u88 88),Z4688,Z7665,(R Z1021 u88 88)⟩,⟨(R Z2025 u111 111),Z5605,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z2840 127),(R (R Z6395 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3832,(R Z7186 u82 82),(R u1 Z411 1)⟩,⟨Z1341,(R (R Z4921 u76 76) u86 86),Z1341,Z1341⟩,⟨(R Z2184 u108 108),(R (R Z5773 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3073,(R Z6670 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4088 u76 76) u102 102),(R (R Z7312 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1502,(R (R Z5138 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5982,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R (R Z6950 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z885 u26 26),Z4508,(R (R (R Z7551 u24 24) u88 88) u122 122),(R Z885 u26 26)⟩,⟨Z1880,(R Z5360 u86 86),Z1880,Z1880⟩,⟨(R Z2697 u100 100),(R Z6207 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3697,(R (R Z7085 u24 24) u88 88),(R Z295 u102 102)⟩,⟨(R Z1072 u86 86),(R Z4749 u76 76),(R Z7696 u122 122),(R Z1072 u86 86)⟩,⟨(R u112 Z2076 112),(R Z5654 u102 102),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2888,Z6487,Z2888,Z2888⟩⟩,⟨⟨Z455,Z3881,(R (R (R Z7213 u24 24) u82 82) u88 88),Z455⟩,⟨Z1383,(R Z4980 u76 76),Z1383,Z1383⟩,⟨(R u44 Z2245 44),(R Z5795 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3122 u108 108),Z6723,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z696,Z4146,(R (R Z7402 u24 24) u88 88),Z696⟩,⟨(R u90 Z1538 90),Z5167,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2526 113),Z6019,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6816,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3561,Z6978,(R Z163 u36 36)⟩,⟨Z943,(R (R Z4570 u36 36) u100 100),(R Z7596 u122 122),Z943⟩,⟨Z1927,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1927,Z1927⟩,⟨(R u113 Z2745 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,Z7107,(R u79 Z335 79)⟩,⟨Z1141,(R (R Z4839 u36 36) u100 100),Z7742,Z1141⟩,⟨Z2122,(R (R Z5714 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6563,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z3986 u86 86),(R Z7238 u82 82),(R Z507 u76 76)⟩,⟨Z1414,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1414,Z1414⟩,⟨Z2330,Z5823,Z2330,Z2330⟩,⟨Z3175,Z6745,Z3175,Z3175⟩⟩,⟨⟨Z719,Z4206,(R (R Z7491 u24 24) u88 88),Z719⟩,⟨(R Z1628 u24 24),(R Z5207 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),Z6066,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,Z6848,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,Z6899,(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R Z4296 u86 86),(R (R Z7516 u24 24) u88 88),(R u79 Z749 79)⟩,⟨Z1712,(R (R Z5270 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6119,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,Z7010,(R u65 Z225 65)⟩,⟨Z985,Z4628,(R Z7632 u122 122),Z985⟩,⟨Z1977,(R (R Z5465 u36 36) u100 100),Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6370 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z390,Z3799,Z7156,Z390⟩,⟨(R u90 Z1267 90),Z4882,(R Z7807 u122 122),(R u90 Z1267 90)⟩,⟨(R u44 Z2150 44),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3035 63),(R Z6626 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4048,(R (R Z7289 u82 82) u122 122),(R u44 Z583 44)⟩,⟨Z1479,(R (R Z5063 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u112 Z2375 112),Z5954,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3225 u122 122),Z6767,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z6929,(R u1 Z43 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4426,(R (R Z7537 u24 24) u88 88),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1789 u36 36),(R (R Z5318 u86 86) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),(R Z6174 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z262,Z3668,(R Z7046 u82 82),Z262⟩,⟨Z1027,Z4706,Z7675,Z1027⟩,⟨Z2030,(R (R Z5610 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6414,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3848,(R Z7195 u82 82),(R u1 Z424 1)⟩,⟨Z1355,(R (R Z4928 u76 76) u102 102),Z1355,Z1355⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5778 u36 36) u100 100),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u44 Z3083 44),Z6702,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4100 u76 76),(R Z7331 u122 122),(R u79 Z660 79)⟩,⟨Z1509,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1509,Z1509⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z5991,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u127 Z3250 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R (R Z6955 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R Z889 u26 26),(R Z4520 u102 102),(R (R (R Z7556 u24 24) u88 88) u122 122),(R Z889 u26 26)⟩,⟨Z1896,(R Z5365 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R Z6222 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3704,(R (R Z7089 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1082,Z4762,Z7706,Z1082⟩,⟨Z2086,(R (R Z5665 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2899,Z6503,Z2899,Z2899⟩⟩,⟨⟨Z481,Z3895,(R Z7220 u82 82),Z481⟩,⟨Z1392,(R Z4989 u76 76),Z1392,Z1392⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z5800 u102 102),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u63 Z3127 63),(R Z6730 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z705,(R Z4156 u102 102),(R (R Z7408 u24 24) u88 88),Z705⟩,⟨(R Z1550 u86 86),Z5185,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2530 113),Z6030,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z6825,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3579,Z6982,(R Z167 u36 36)⟩,⟨Z951,(R (R Z4581 u36 36) u100 100),(R Z7604 u122 122),Z951⟩,⟨Z1931,(R (R Z5387 u86 86) u102 102),Z1931,Z1931⟩,⟨Z2756,Z6311,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z344 79),Z3747,Z7114,(R u79 Z344 79)⟩,⟨Z1167,(R (R (R Z4859 u36 36) u100 100) u102 102),Z7752,Z1167⟩,⟨Z2134,(R Z5719 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,(R Z7253 u82 82),(R u15 Z518 15)⟩,⟨(R u90 Z1422 90),(R (R Z5022 u76 76) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2345 u111 111),Z5829,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3195,(R Z6749 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z723,Z4243,(R (R Z7499 u24 24) u88 88),Z723⟩,⟨Z1644,(R (R Z5237 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u49 Z2547 49),Z6075,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z6860,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37574 ok37574)
