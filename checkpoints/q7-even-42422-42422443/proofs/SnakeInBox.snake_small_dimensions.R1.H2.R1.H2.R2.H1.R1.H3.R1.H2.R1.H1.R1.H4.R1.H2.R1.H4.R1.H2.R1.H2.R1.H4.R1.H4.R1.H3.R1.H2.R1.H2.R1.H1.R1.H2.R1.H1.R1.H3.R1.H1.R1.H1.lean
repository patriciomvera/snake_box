import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22018 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855391997673941401616) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 1117009263874277460) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096337) (lf 7748515291257270468616) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982863588) (lf 990895278289190972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624254603) (lf 1135012667535654936) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 122605479264276) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 1098959680723877908) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445872513900345000124)) (node (node (lf 46731190509573) (lf 92365419610152) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001394393267) (lf 122608163455024) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 1062947375842476068) (lf 942183) (lf 942183)) (lf 3522871)) (node (node (lf 1826977) (lf 837765192095268910) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 115461539381328) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 107757508788272) (lf 16175177963) (lf 16175177963)) (lf 117660831105048))) (node (node (node (lf 1089541) (lf 963856087935844376) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 14966128703) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 666609713886167052) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 1098986069003206724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 1117012562409111576) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 108864469516324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967253) (lf 8707709960891962720276) (lf 8120967253) (lf 8120967253)) (lf 2023647)) (node (node (lf 14429642899) (lf 100067235512366) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 860290894866645042) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 120952453726244) (lf 1990819) (lf 1990819)) (lf 3227987)) (node (node (lf 10805813393) (lf 105559559241780) (lf 10805813393) (lf 10805813393)) (node (lf 7047094341) (lf 129757338239080) (lf 7047094341) (lf 7047094341)) (node (lf 16040911055) (lf 134148203872304) (lf 16040911055) (lf 16040911055)) (lf 1335392))) (node (node (node (lf 1105927) (lf 14227767320) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 1004423672310235144) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158293) (lf 1062926485121531916) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 1062970465587003472) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 783712100559470620) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 105014500917286) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 945837292588253204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018049)) (node (node (lf 14698111115) (lf 12214599734) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 1004411581708681284) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 945847186716491814) (lf 1892455) (lf 1892455)) (lf 3260781)) (node (node (lf 30239724216359) (lf 864791190456238134) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 828737101985251336) (lf 14698504331) (lf 14698504331)) (node (lf 1990771) (lf 846774591849726002) (lf 1990771) (lf 1990771)) (lf 9663873040))) (node (node (node (lf 2751668233) (lf 117653515960344) (lf 2751668233) (lf 2751668233)) (node (lf 133603213631667) (lf 1062954524816015372) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 882786895388770324) (lf 134704470319253) (lf 134704470319253)) (lf 68726792364093)) (node (node (lf 5570207763) (lf 11274715176) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297257) (lf 105014501376038) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353237) (lf 101158828245028) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 103914386137229) (lf 131955623329876) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 108864469598278) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 97863514603568) (lf 7315742763) (lf 7315742763)) (lf 3391869)) (node (node (lf 31338833174565) (lf 9150539936938691559502) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 990866690986606600) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 9002857885863061717048) (lf 68727329415221) (lf 68727329415221)) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 9150548910053085855760) (lf 1106053) (lf 1106053)) (node (lf 12349415590) (lf 9150566962934502342742) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 891787498379329544) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748884) (lf 990895279094595644) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7453250302387237781643) (lf 1080977167783411736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 122605479460884) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 801722104512135188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056879)) (node (node (lf 83418980840614172431630340) (lf 7600923341861002149928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 122608834625584) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 101162049536036) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 1826971) (lf 864786792409727022) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 14966128720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 1062957271447273520) (lf 16980517101) (lf 16980517101)) (lf 136352529055768))) (node (node (node (lf 1409392645) (lf 11274616856) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 122604673597448) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206032956583854226) (lf 8707529812508821061644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 990899677141106756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723147) (lf 138546787385368) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 12818448420) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120868889) (lf 8117450179329202356244) (lf 8120868889) (lf 8120868889)) (lf 1827007)) (node (node (lf 963870385950048390) (lf 11677728814) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 105015306682418) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1098999263142838308) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 319523) (lf 1080977167783411764) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 5460866824533992112136) (lf 7046995977) (lf 7046995977)) (node (lf 1974385) (lf 120953259130928) (lf 1974385) (lf 1974385)) (lf 116559171977268))) (node (node (node (lf 10134560903) (lf 16107044888) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 105012755988492) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 9002857861673805905932) (lf 7852433477) (lf 7852433477)) (node (lf 16980599003) (lf 1099008059235991632) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398541) (lf 927827291588378652) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953542185) (lf 860288695038050342) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 9003001981259928535060) (lf 53332555816989) (lf 53332555816989)) (lf 3219847)) (node (node (lf 33537050976269) (lf 131953878499386) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 122608700489796) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1098969576328986662) (lf 16040911015) (lf 16040911015)) (lf 3457393)) (node (node (lf 100616656707719) (lf 9298239979323086733370) (lf 100616656707719) (lf 100616656707719)) (node (lf 13624713357) (lf 1098953083654012936) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 9002857882564526833714) (lf 16577896691) (lf 16577896691)) (lf 6420223621556246741008))) (node (node (node (lf 79174032212100) (lf 136347495333912) (lf 79174032212100) (lf 79174032212100)) (node (lf 1089973376620322978) (lf 1004396185324437524) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 1098959680723779604) (lf 134704470204565) (lf 134704470204565)) (lf 139105067180253)) (node (node (lf 12013707411) (lf 113260972589096) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 1099000915765919782) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 111055640854564) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 14362083414) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 108864469794886) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 891813885987192880) (lf 15906726091) (lf 15906726091)) (lf 3473791)) (node (node (lf 26940786663433) (lf 9150548944137946316878) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 7231925392399170682888) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 1062950674377605176) (lf 68727329169461) (lf 68727329169461)) (lf 8855220860888101011472)))) (node (node (node (node (lf 1138823) (lf 1080943082923098128) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 9150666042126304673878) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1062924286098538504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 1098981670956892220) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206973497100812292) (lf 1080980466318344216) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538661720085) (lf 105014500835364) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167513) (lf 828743700665794580) (lf 5839167513) (lf 5839167513)) (lf 2105583)) (node (node (lf 117108525670533) (lf 8855364989270316662824) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 14965932080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 103359462211620) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 1564815) (lf 9150548926545760272430) (lf 1564815) (lf 1564815)) (node (lf 4765294601) (lf 990907379560972370) (lf 4765294601) (lf 4765294601)) (node (lf 7584211023) (lf 1062958370958917680) (lf 7584211023) (lf 7584211023)) (lf 11275624488))) (node (node (node (lf 4630683653) (lf 963862685005709336) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 882810539452432392) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 1062926485121433612) (lf 5704933445) (lf 5704933445)) (node (lf 141303956283577) (lf 9003074065242245660740) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 10469408796) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 120959097602084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991257) (lf 891794097059708948) (lf 991257) (lf 991257)) (lf 8658034801)) (node (node (lf 6107144219) (lf 12214255668) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 105015709335608) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 828753594659766310) (lf 7315693605) (lf 7315693605)) (lf 3162467)) (node (node (lf 1400995) (lf 981902372551442484) (lf 1400995) (lf 1400995)) (node (lf 860169) (lf 8117197971152999383048) (lf 860169) (lf 860169)) (node (lf 62129454063665) (lf 134148204068912) (lf 62129454063665) (lf 62129454063665)) (lf 105564055797824))) (node (node (node (lf 13355835527) (lf 963865983540641816) (lf 13355835527) (lf 13355835527)) (node (lf 62125695639569) (lf 105012756086796) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995510293) (lf 990868890815528972) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 1062970465587101788) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 9298113862040845713436) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279119913) (lf 1004410480183771174) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057749) (lf 91262686642212) (lf 68725987057749) (lf 68725987057749)) (lf 3260685)) (node (node (lf 86322065875085) (lf 131954281152576) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 107764958167108) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720617126) (lf 990885382684278826) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3228021)) (node (node (lf 127005875364007) (lf 9150548936441364922432) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 747672311913824264) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 1062947375842721842) (lf 16577880275) (lf 16577880275)) (lf 756683908678221840))) (node (node (node (lf 92368641532036) (lf 1080963973643681816) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538930286643) (lf 1004400583371014164) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 846758097833033748) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224653533)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 1004411579963850794) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 6979715108) (lf 1827035) (lf 1827035)) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 138553095848026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 1099000917913403462) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 1098979471933243440) (lf 15772246187) (lf 15772246187)) (lf 927831143100301328)) (node (node (lf 31339370061861) (lf 1135020364117311566) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998018190) (lf 828737105206640648) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187076642734132) (lf 882808888037507132) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1080943082922737680)))) (node (node (node (node (lf 1204363) (lf 10469212184) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 1117024657037197408) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 9003001974662858768392) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 945863679390908484) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 1080981565829988376) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 12818186276) (lf 1499191) (lf 1499191)) (node (lf 991319) (lf 7231970434992514236436) (lf 991319) (lf 991319)) (lf 2056431)) (node (node (lf 954848892909928580) (lf 963862685677174824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026805) (lf 129757338239024) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 1098981670956531748) (lf 1990891) (lf 1990891)) (lf 3162443)) (node (node (lf 2214797329) (lf 100062001020980) (lf 2214797329) (lf 2214797329)) (node (lf 860231) (lf 1099000918718709842) (lf 860231) (lf 860231)) (node (lf 16175194319) (lf 115454224498736) (lf 16175194319) (lf 16175194319)) (lf 837761900606865448))) (node (node (node (lf 13221568645) (lf 426008) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 1004413776705437704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 909804095509233676) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905708437688) (lf 990907372917112912) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13892706443) (lf 119857237147676) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 129757338239012) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 81370840432660) (lf 138003407855819) (lf 138003407855819)) (lf 17249050873)) (node (node (lf 14698127515) (lf 786484) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 1004411581171810364) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 6936804525309719674918) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 10773348921001831055364) (lf 1080983764853276724) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 8707529810309797806088) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175186156) (lf 828760194950823986) (lf 16175186156) (lf 16175186156)) (lf 131952334995552))) (node (node (node (lf 1122313) (lf 102258474123288) (lf 1122313) (lf 1122313)) (node (lf 63225878470707) (lf 909832137485139980) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206611) (lf 81367081975828) (lf 134705007206611) (lf 134705007206611)) (lf 2072701)) (node (node (lf 87970662170760) (lf 1080949679992864796) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023577) (lf 105014501179430) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861204) (lf 91264834125860) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227925)) (node (node (lf 88521223348365) (lf 131955220676686) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 1098986074036666436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032745) (lf 828760191729549360) (lf 8121032745) (lf 8121032745)) (lf 3252619)) (node (node (lf 8486322021408760414342) (lf 9298239982621621616704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129755929673868) (lf 846751500763267080) (lf 129755929673868) (lf 129755929673868)) (node (lf 16309182643) (lf 1098976173398753330) (lf 16309182643) (lf 16309182643)) (lf 105562780467216))) (node (node (node (lf 5033517067) (lf 963875879145439256) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834789) (lf 1004410478975811604) (lf 33538661834789) (lf 33538661834789)) (node (lf 5839151175) (lf 945837291111579668) (lf 5839151175) (lf 5839151175)) (lf 139104664395965)) (node (node (lf 1220629) (lf 819747494782468136) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1062972119015325738) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 846774590507466788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359023)) (node (node (lf 1319067) (lf 136355548954736) (lf 1319067) (lf 1319067)) (node (lf 5839118407) (lf 111063493050442) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441600868458) (lf 103361072824368) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 1335320)) (node (node (lf 57728185999397) (lf 8855401042256591503444) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465169) (lf 8117414143935113560072) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028069) (lf 891816087292264508) (lf 139104933028069) (lf 139104933028069)) (lf 8855364976076177129488))))) (node (node (node (node (node (lf 548869) (lf 9298113855443775946768) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 1135023662652194900) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223377) (lf 8117450172732132589576) (lf 6510223377) (lf 6510223377)) (node (lf 1135043461982863572) (lf 103361072988220) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11476787339) (lf 954876376337989656) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 945860935041040404) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 6789203541226405904404) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513899808129212)) (node (node (lf 46732801187861) (lf 1134999473396023336) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 107764957872176) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1098976173398310948) (lf 942187) (lf 942187)) (lf 3522875)) (node (node (lf 1269911) (lf 864786790262145070) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 122609640030288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 945863679390810160) (lf 16980484331) (lf 16980484331)) (lf 10939531288))) (node (node (node (lf 872488965) (lf 981870486713761816) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 860268901815189512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056162730178) (lf 7231790286609372577804) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 8117513256112264724548) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 1135026961187029016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 122608834625572) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510256153) (lf 9002857866071852417044) (lf 6510256153) (lf 6510256153)) (lf 2023615)) (node (node (lf 12282159239) (lf 102266258800686) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 882810542271004722) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 6979977252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293523)) (node (node (lf 12953329821) (lf 1080969471201902644) (lf 12953329821) (lf 12953329821)) (node (lf 5436383241) (lf 134153237332072) (lf 5436383241) (lf 5436383241)) (node (lf 16040911023) (lf 990907372917112880) (lf 16040911023) (lf 16040911023)) (lf 1597536))) (node (node (node (lf 4765048839) (lf 14362001432) (lf 4765048839) (lf 4765048839)) (node (lf 26941189333009) (lf 105012488110088) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820741) (lf 846753701128798220) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 1098999263142838352) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 85768349843484) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 122606686961702) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 9002956945263654748180) (lf 1810525) (lf 1810525)) (lf 17248952513)) (node (node (lf 14698373275) (lf 131953610063926) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 909834889686761540) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 91266445082662) (lf 7047274567) (lf 7047274567)) (lf 3309933)) (node (node (lf 100617059377319) (lf 8855301946572114755638) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 846751500763168776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 8117414167024857743410) (lf 7852679251) (lf 7852679251)) (lf 1116971880478343184))) (node (node (node (lf 92918464454791) (lf 119852807651352) (lf 92918464454791) (lf 92918464454791)) (node (lf 133602945163411) (lf 105013292859412) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 81369229459476) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672658288700)) (node (node (lf 5570453523) (lf 100066832859176) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184553) (lf 122606687420454) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832803997) (lf 103358119936036) (lf 14832803997) (lf 14832803997)) (lf 3440927)) (node (node (lf 121506572181645) (lf 136353669906516) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 122608834707526) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1062947375842476080) (lf 7181262891) (lf 7181262891)) (lf 3416479)) (node (node (lf 22542605918217) (lf 8043744299713359953998) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 74773770403848) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 882806687403638840) (lf 68727597867093) (lf 68727597867093)) (lf 136349106503696)))) (node (node (node (node (lf 1138821) (lf 981863890047156240) (lf 1138821) (lf 1138821)) (node (lf 11342758024) (lf 1080981565830070358) (lf 11342758024) (lf 11342758024)) (node (lf 50033618231379) (lf 891787499989942280) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 8707854098070271393852) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 1135020364117164056) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1062954525352886292) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272597) (lf 8707664924895688933396) (lf 6510272597) (lf 6510272597)) (lf 115457138689183988937637950)) (node (node (lf 83418980840616371454885892) (lf 864783493874843688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 111063492804656) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1062950674377408548) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 1237135) (lf 8855301942174068244526) (lf 1237135) (lf 1237135)) (node (lf 5436399685) (lf 129755190755408) (lf 5436399685) (lf 5436399685)) (node (lf 16980484325) (lf 1098986069003108400) (lf 16980484325) (lf 16980484325)) (lf 138546786885656))) (node (node (node (lf 2483134469) (lf 92362466721816) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 1004393985495842824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 76969035464716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 9003002007648207601732) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301723143) (lf 1117024657037197336) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 14965932068) (lf 135802102669479) (lf 135802102669479)) (node (lf 991329) (lf 882786897804951572) (lf 991329) (lf 991329)) (lf 9445859000902036996286)) (node (node (lf 1677893641) (lf 131953073193006) (lf 1677893641) (lf 1677893641)) (node (lf 68723570810909) (lf 122607492726834) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 129749620686884) (lf 7047258149) (lf 7047258149)) (lf 3490145)) (node (node (lf 352291) (lf 963886874261880884) (lf 352291) (lf 352291)) (node (lf 860241) (lf 630578717038575624) (lf 860241) (lf 860241)) (node (lf 62129722695761) (lf 1062970465587003440) (lf 62129722695761) (lf 62129722695761)) (lf 10939531316))) (node (node (node (lf 11208302727) (lf 16643981336) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 860278797688422412) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 990868890010124300) (lf 5704818709) (lf 5704818709)) (node (lf 16980598971) (lf 990907373722501202) (lf 16980598971) (lf 16980598971))) (node (node (lf 44533509398537) (lf 8855364982673246896156) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953542169) (lf 1004403883113906214) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 1062930883168501780) (lf 68725718605909) (lf 68725718605909)) (lf 3293443)) (node (node (lf 51129237020685) (lf 138550948364346) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 945863686705791044) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 828755793683021866) (lf 16577781959) (lf 16577781959)) (lf 3482023)) (node (node (lf 127005875314855) (lf 927847082797678656) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611403) (lf 747672308155727880) (lf 15906611403) (lf 15906611403)) (node (lf 16846332147) (lf 891810589734125618) (lf 16846332147) (lf 16846332147)) (lf 756683905725431824))) (node (node (node (lf 756683911430455428) (lf 138546787024920) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089971177395601554) (lf 105013292957716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364932) (lf 765693303735009300) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139105067180221)) (node (node (lf 14161191059) (lf 11275075624) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780456) (lf 122606955397162) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826911) (lf 5369102372) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 122608834904134) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 101160438923312) (lf 15906726059) (lf 15906726059)) (lf 3506559)) (node (node (lf 57727649128487) (lf 981897974907617358) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071978770998051014) (lf 8707664918298619166728) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 1098979471933440056) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 927820693310439440)))) (node (node (node (node (lf 1204359) (lf 1116971880478933008) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1080983764853325914) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1098953083654373384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 9003074060844199149628) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094170578948) (lf 1117009263874179096) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299813) (lf 122606686879780) (lf 64325524299813) (lf 64325524299813)) (node (lf 794711) (lf 828743702276407316) (lf 794711) (lf 794711)) (lf 2105567)) (node (node (lf 85771907383428) (lf 7896161319033439420456) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 122609640030256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 990895278289027108) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 1826959) (lf 1080959575597514798) (lf 1826959) (lf 1826959)) (node (lf 663623) (lf 122609640210514) (lf 663623) (lf 663623)) (node (lf 7449731119) (lf 1098987168514752560) (lf 7449731119) (lf 7449731119)) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 92365419511832) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 891817738707189768) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433491) (lf 828739301008605196) (lf 7852433491) (lf 7852433491)) (node (lf 140754200477940) (lf 108858631127110) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11745239183) (lf 102265050841116) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 122610311200804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 909808495569223700) (lf 1794139) (lf 1794139)) (lf 8658034785)) (node (node (lf 10537361555) (lf 12482723892) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 122607895380024) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 882796790993518630) (lf 7852564549) (lf 7852564549)) (lf 3195235)) (node (node (lf 1466531) (lf 117654187327540) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 666607514057605128) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991999184976) (lf 1099008059235991600) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 113260637192270))) (node (node (node (lf 11208417415) (lf 95663954444312) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 882810539720867852) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045589) (lf 8707854071681992327180) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 1098999263142936668) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 963856088607408156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279119897) (lf 1004411579695415334) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555767837) (lf 801731996492808228) (lf 53332555767837) (lf 53332555767837)) (lf 3293453)) (node (node (lf 103914386186389) (lf 136352327729216) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 122608700686404) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121032807) (lf 801734197529428010) (lf 8121032807) (lf 8121032807)) (lf 3277173)) (node (node (lf 6715398561535624495238) (lf 1080969471202164800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906414733) (lf 9002758780282980319240) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 1098976173398556722) (lf 16577880243) (lf 16577880243)) (lf 8855193839290336739344))) (node (node (node (lf 1138699) (lf 1116992771199516696) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 860288693830090772) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 882786895388868628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224653501)) (node (node (lf 14161240211) (lf 7084333443002902364200) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 105014769614890) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 129749620228132) (lf 1827031) (lf 1827031)) (lf 3326245)) (node (node (lf 8117414157133615890572) (lf 16107044960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369674949) (lf 111063492853834) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 882808885621522480) (lf 1941613) (lf 1941613)) (lf 89619862126608)) (node (node (lf 26940786647049) (lf 9150666037728258162766) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 7231970428395444469768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 8707746011679214305340) (lf 139104933028083) (lf 139104933028083)) (lf 8855301925681393827856)))) (node (node (node (node (lf 1335435) (lf 85765396856856) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 1135039055815114848) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092925651) (lf 1062924286098735112) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 990899676335702084) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 1117010363385823256) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796951) (lf 105015977410596) (lf 31339772796951) (lf 31339772796951)) (node (lf 712729) (lf 846758099175309332) (lf 712729) (lf 712729)) (lf 2056415)) (node (node (lf 116558702747780) (lf 8855419032465845207080) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738222026781) (lf 134153237332016) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1062957271447273508) (lf 1925315) (lf 1925315)) (lf 3244363)) (node (node (lf 4362346521) (lf 1080963973643681844) (lf 4362346521) (lf 4362346521)) (node (lf 581641) (lf 122610311299164) (lf 581641) (lf 581641)) (node (lf 16175194287) (lf 120952453726256) (lf 16175194287) (lf 16175194287)) (lf 92369916264488))) (node (node (node (lf 10000375941) (lf 12214255640) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 105012487913480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 76971183046668) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477880) (lf 115455700910160) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11745222791) (lf 10469769244) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813337) (lf 134153237332004) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 1062930883168305172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050865)) (node (node (lf 12550627475) (lf 16107044916) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 122608163815484) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906676933) (lf 828753597881057318) (lf 15906676933) (lf 15906676933)) (lf 3260777)) (node (node (lf 88255274414891845003001860) (lf 131948912312372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 747672307484622856) (lf 14698537163) (lf 14698537163)) (node (lf 140753663541484) (lf 8707691962986127622194) (lf 140753663541484) (lf 140753663541484)) (lf 136350381572192))) (node (node (node (lf 22541666230281) (lf 105557411659800) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031301390908245950482) (lf 105012756348940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 801722100888141844) (lf 121510330785941) (lf 121510330785941)) (lf 68727329366109)) (node (node (lf 87970662154376) (lf 1134992876326617116) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524279021593) (lf 945860936248999974) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 91266444738596) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 103914654638229) (lf 117661971955796) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151776) (lf 1099000917779185732) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 108807751488355205487820840) (lf 846774590507466800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 7896161339924160348238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682572) (lf 882780298319101960) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224480056519836713138) (lf 9003074055346641010738) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113259361976336))) (node (node (node (lf 9597722763) (lf 105559559241752) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 1004411578487455764) (lf 33538661834773) (lf 33538661834773)) (node (lf 7986667603) (lf 990873288056373268) (lf 7986667603) (lf 7986667603)) (lf 139104127525053)) (node (node (lf 29139004497941) (lf 864783491727261736) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 105015306240048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 97861903990820) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 1319063) (lf 138554572243056) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 122609103339594) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 1062952873400696880) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 1597464)) (node (node (lf 57727112224777) (lf 981901273442500692) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 846751503716155400) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028053) (lf 909830484191166524) (lf 139104933028053) (lf 139104933028053)) (lf 9298086833846011674640))))) (node (node (node (node (node (lf 155659) (lf 963849491537641488) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 981902372954128470) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 882780300735184904) (lf 7583965201) (lf 7583965201)) (node (lf 1117027414004498644) (lf 1062952873400860732) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11476885643) (lf 963883575726948376) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 1004418175557320724) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 6936777493816350752788) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9335178535360133824700)) (node (node (lf 83418980732527781374738436) (lf 7600878305864728363048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393259) (lf 122608700391472) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 846777889042399268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1269903) (lf 954858784151732270) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 120959097602128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 990899676335603760) (lf 139104396091621) (lf 139104396091621)) (lf 13087014936))) (node (node (node (lf 1409359877) (lf 85768349646872) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1004384089891045384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043744303020015894674) (lf 666609716033650700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440393785) (lf 945863680867319876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1171471) (lf 131948912312344) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 111063492804644) (lf 101717107957911) (lf 101717107957911)) (node (lf 991317) (lf 882786896194338836) (lf 991317) (lf 991317)) (lf 1958111)) (node (node (lf 14429642887) (lf 105564793733166) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 891817741525762098) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 129749620490276) (lf 7315726437) (lf 7315726437)) (lf 3293533)) (node (node (lf 12953329809) (lf 1116998268757737524) (lf 12953329809) (lf 12953329809)) (node (lf 860229) (lf 134155384815720) (lf 860229) (lf 860229)) (node (lf 16040714415) (lf 115455700910128) (lf 16040714415) (lf 16040714415)) (lf 16107462768))) (node (node (node (lf 79187223900077411688054791) (lf 14630469656) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 62125695688745) (lf 122604674154504) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852499029) (lf 846753702739410956) (lf 7852499029) (lf 7852499029)) (node (lf 16980599027) (lf 129749620686928) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175837705) (lf 8855274910680699322396) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772715033) (lf 860285396503117862) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817045) (lf 990873288862040084) (lf 53332555817045) (lf 53332555817045)) (lf 1157563659344281792)) (node (node (lf 1286173) (lf 105565599039546) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1004413780731969604) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1062940778772955174) (lf 7047274535) (lf 7047274535)) (lf 3342701)) (node (node (lf 96218610196615) (lf 9150449851752004452406) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722117) (lf 74772159692808) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 846774593460338738) (lf 7852679219) (lf 7852679219)) (lf 1134986279256260624))) (node (node (node (lf 92918464454789) (lf 6442876952) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213598867) (lf 122605478903828) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 81370840072212) (lf 121510330671253) (lf 121510330671253)) (lf 139105067245805)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 1062954526560845862) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053717661) (lf 107756703318052) (lf 139103053717661) (lf 139103053717661)) (lf 3473695)) (node (node (lf 121508719730837) (lf 138552693194836) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 1004418178912763974) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1098976173398310960) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 57727112241189) (lf 963883576398102606) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 1062924286098276360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 882806689014251576) (lf 68727597867061) (lf 68727597867061)) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 8855419019271705673744) (lf 1204357) (lf 1204357)) (node (lf 12349415560) (lf 1117010363385905238) (lf 12349415560) (lf 12349415560)) (node (lf 63228026216531) (lf 990866690986868744) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 9003002003250161090620) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 981901273039798296) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 1062972117538930708) (lf 64325255864357) (lf 64325255864357)) (node (lf 712789) (lf 9002812830075578630164) (lf 712789) (lf 712789)) (lf 2105595)) (node (node (lf 83418980840616371656237060) (lf 8855301938875533361192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7010609527555859234970) (lf 122609103093808) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1098979471933243428) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 1564823) (lf 8855364992568851546158) (lf 1564823) (lf 1564823)) (node (lf 581701) (lf 129757338239056) (lf 581701) (lf 581701)) (node (lf 1135039063399416036) (lf 108857020432432) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 138546787147800))) (node (node (node (lf 4630618117) (lf 927833887449874456) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 860280996443275272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 882782497342259212) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 1062957271447568452) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301985295) (lf 1135039055815114776) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 115461539381284) (lf 100617327796375) (lf 100617327796375)) (node (lf 794649) (lf 9002893894868871446548) (lf 794649) (lf 794649)) (lf 8658067553)) (node (node (lf 3825410069) (lf 136351119769646) (lf 3825410069) (lf 3825410069)) (node (lf 106115557187741) (lf 882810542673657912) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 134148204068900) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 417827) (lf 116554675683380) (lf 417827) (lf 417827)) (node (lf 663561) (lf 6936606350433440595976) (lf 663561) (lf 663561)) (node (lf 62129722695729) (lf 1098999263142838320) (lf 62129722695729) (lf 62129722695729)) (lf 100066497658934))) (node (node (node (lf 13355786375) (lf 16912449560) (lf 13355786375) (lf 13355786375)) (node (lf 35737416572945) (lf 1004393985764278284) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433429) (lf 76972793921548) (lf 7852433429) (lf 7852433429)) (node (lf 16846315739) (lf 9003002015344788996178) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724190736521) (lf 8043735265026314502172) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023605) (lf 860290894061338662) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 1098959680724336660) (lf 51133398294557) (lf 51133398294557)) (lf 3457287)) (node (node (lf 51131384569877) (lf 116561118134336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1004418178778546244) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 882798990016774186) (lf 16577781927) (lf 16577781927)) (lf 3178869)) (node (node (lf 127004935774343) (lf 8855365002464456196160) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906463885) (lf 6936723444023752441864) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 945853783786258482) (lf 16443662547) (lf 16443662547)) (lf 7084306408210998558736))) (node (node (node (lf 92368171745412) (lf 864791188308672536) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376418857106) (lf 122605479002132) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 801722100888240148) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224719085)) (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261800) (lf 882810541734133802) (lf 136352328261800) (lf 136352328261800)) (node (lf 794719) (lf 115454224236580) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 8117414157133615939732) (lf 14630518874) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 1062958376529264710) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 990893079265738800) (lf 16040943787) (lf 16040943787)) (lf 3539327)) (node (node (lf 57728185999399) (lf 1080977167783559246) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 9002812823478508863496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434528969722038816768052) (lf 1062950674377801784) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 954842291477315600)))) (node (node (node (node (lf 1335431) (lf 1134986279256850448) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1117012562409160794) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 8117513223126915891208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 891820483728162884) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 1135023662652096536) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 105014769303588) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967255) (lf 8707691946493453205524) (lf 8120967255) (lf 8120967255)) (lf 2105535)) (node (node (lf 116558702747794) (lf 954855486422417448) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227823600260169882) (lf 120959097602096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 103361072824356) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 1116988373153349678) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094343) (lf 1062964973599031378) (lf 7047094343) (lf 7047094343)) (node (lf 16175194347) (lf 111056043720752) (lf 16175194347) (lf 16175194347)) (lf 92369915904040))) (node (node (node (lf 9463472261) (lf 1080956277062172696) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 1004411577682149384) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933397) (lf 846753699786522636) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284664) (lf 990902974870585418) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892722831) (lf 105563585773596) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 12818645028) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 945837291111841812) (lf 51133398278219) (lf 51133398278219)) (lf 8657969217)) (node (node (lf 10537361547) (lf 12885426228) (lf 10537361547) (lf 10537361547)) (node (lf 105565801365660) (lf 1098983324787834936) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564517) (lf 91264834207782) (lf 7852564517) (lf 7852564517)) (lf 3309923)) (node (node (lf 10773132748219717271556) (lf 1080981565829988404) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12175328519692063694914) (lf 666607514862911496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541484) (lf 6936804531906789441586) (lf 140753663541484) (lf 140753663541484)) (lf 1080977171206242382))) (node (node (node (lf 13355901063) (lf 1116988373152940056) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 891817738975625228) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9003001976861882023948) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 1099008059235991656) (lf 16846119099) (lf 16846119099))) (node (node (lf 79724123619464) (lf 981870487116922908) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953443865) (lf 909832139229970470) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 828753594659684388) (lf 68725987057693) (lf 68725987057693)) (lf 3326221)) (node (node (lf 121506572230805) (lf 138551351017536) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 1062957277017636932) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121098345) (lf 990885382684540970) (lf 8121098345) (lf 8121098345)) (lf 3309941)) (node (node (lf 8486322024707362447522) (lf 1116998268757999680) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611341) (lf 801715503818473480) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 9003001997752602951730) (lf 16846315731) (lf 16846315731)) (lf 95667175669776))) (node (node (node (lf 2885787659) (lf 954865381221548056) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 1004406080929234964) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 891794094777827348) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664527069)) (node (node (lf 14161436819) (lf 783718700582027304) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 1004423674591936554) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 134148203610148) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 221207) (lf 16643981408) (lf 221207) (lf 221207)) (node (lf 14295801989) (lf 122609103142986) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 103359462211632) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 1080953530431176720)) (node (node (lf 57727649128485) (lf 9298239990318203011150) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223439) (lf 7305757404690416893960) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320661) (lf 9002893916859104002108) (lf 136905641320661) (lf 136905641320661)) (lf 7822347307946563190800)))) (node (node (node (node (lf 1335443) (lf 927827290380009496) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 122606687084582) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118211795902611) (lf 1098953083654569992) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 107759119499332) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 1135024762163740696) (lf 9731940485) (lf 9731940485)) (node (lf 30239992635415) (lf 107764957872164) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120885273) (lf 8117414150532183326740) (lf 8120885273) (lf 8120885273)) (lf 2056383)) (node (node (lf 3691192343) (lf 1080956277062631464) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 134155384815664) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1098986069003108388) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 4362346513) (lf 1116992771199516724) (lf 4362346513) (lf 4362346513)) (node (lf 7047012361) (lf 1098999268176199772) (lf 7047012361) (lf 7047012361)) (node (lf 16040943823) (lf 6979977264) (lf 16040943823) (lf 16040943823)) (lf 1335348))) (node (node (node (lf 13221601413) (lf 12482723864) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 122604673957896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 990868890009862156) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200461496) (lf 1098993765584617552) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13892706439) (lf 131951865233436) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136309) (lf 134155384815652) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 1098959680724140052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050817)) (node (node (lf 14698111123) (lf 16912449588) (lf 14698111123) (lf 14698111123)) (node (lf 138551351550108) (lf 1098983325056270396) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443547845) (lf 846767994779959334) (lf 16443547845) (lf 16443547845)) (lf 3178861)) (node (node (lf 10773348927598900822020) (lf 136347495694388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772278987) (lf 74770012209160) (lf 15772278987) (lf 15772278987)) (node (lf 17181843694) (lf 9002839868166017318962) (lf 17181843694) (lf 17181843694)) (lf 136352529055840))) (node (node (node (lf 1677860873) (lf 113254932578328) (lf 1677860873) (lf 1677860873)) (node (lf 92487031319405306755432466) (lf 105012756545548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319301) (lf 828743699055018004) (lf 134704470319301) (lf 134704470319301)) (lf 68727329366077)) (node (node (lf 1204243) (lf 9298239962830412316700) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 1004418176765280294) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853149) (lf 1098969576328445988) (lf 14832853149) (lf 14832853149)) (lf 3293461)) (node (node (lf 121506840682645) (lf 119860995244116) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 909835989198389318) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 882803388063301680) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 1384489) (lf 954876377143345230) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 891787497708060680) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2007157) (lf 846777890384609336) (lf 2007157) (lf 2007157)) (lf 116557896908816))) (node (node (node (lf 10403029131) (lf 1080969471201902616) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 1004413777510744084) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839151127) (lf 81370840170516) (lf 5839151127) (lf 5839151127)) (lf 9445872513900345131228)) (node (node (lf 46731190542357) (lf 954855485616848936) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 122607492284464) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 990889780730806308) (lf 876645) (lf 876645)) (lf 3309875)) (node (node (lf 1319055) (lf 138555109113976) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 1062972121162809418) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868452) (lf 1098981670956531760) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 95668450738200)) (node (node (lf 31339370061833) (lf 9298140914424935563348) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750412305) (lf 7305793433487435923464) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641205973) (lf 9002920938456868274236) (lf 136905641205973) (lf 136905641205973)) (lf 8043735258429244735504))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855401004873196158992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166412513416) (lf 8855419057754612645974) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192721) (lf 9002893888271801679880) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135041812513980628) (lf 1098981670956695612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13624500363) (lf 113256140750872) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 1004423673115541524) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 801722102901522452) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872510601273245884)) (node (node (lf 83418980840616371656237074) (lf 819747497601056808) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001394393243) (lf 108864469516336) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 101160438923300) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 1564827) (lf 1135002771930906670) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 12818645072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 107759119401008) (lf 16175177957) (lf 16175177957)) (lf 136350381572120))) (node (node (node (lf 2483101701) (lf 1134992876326060056) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 105012487553032) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 666609717644263436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131113) (lf 9002956971651933814852) (lf 8121131113) (lf 8121131113))) (node (node (lf 1140973575) (lf 136347495694360) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 122609103093796) (lf 135802102669491) (lf 135802102669491)) (node (lf 696345) (lf 7748515297854340235284) (lf 696345) (lf 696345)) (lf 1958079)) (node (node (lf 14429905047) (lf 116559910174766) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 1004411580500721714) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 134148203872292) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 303139) (lf 113256140750900) (lf 303139) (lf 303139)) (node (lf 565257) (lf 1099008064269221996) (lf 565257) (lf 565257)) (node (lf 8855513644349823500462) (lf 1098993765584617520) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 95668451147822))) (node (node (node (lf 9597689991) (lf 786456) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622097) (lf 1098983321566609416) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820693) (lf 8707709956493916209164) (lf 6241820693) (lf 6241820693)) (node (lf 16980599019) (lf 134148204068944) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 8855301932278463594524) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 1004400584578973734) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 8707854076080038838292) (lf 68725987057755) (lf 68725987057755)) (lf 3162371)) (node (node (lf 18143888187405) (lf 12483035194) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 107764957970500) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1098969576328790054) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 127005338443943) (lf 8855301948771138011194) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463941) (lf 74773770305544) (lf 15906463941) (lf 15906463941)) (node (lf 7718199347) (lf 8707709977384637136946) (lf 7718199347) (lf 7718199347)) (lf 92368640737296))) (node (node (node (lf 756683911430455428) (lf 131948911951896) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837769598262853778) (lf 860278798225293332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 1062930883167944724) (lf 134705007206549) (lf 134705007206549)) (lf 139105067245757)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1098983323579875366) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 108856349163556) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 121508719730829) (lf 119861129461846) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 1004423676470984774) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 846777889042399280) (lf 16846266603) (lf 16846266603)) (lf 3383707)) (node (node (lf 31339370061863) (lf 8855401038958056620110) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717255) (lf 1098953083654111240) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 101162049732664) (lf 66528305913909) (lf 66528305913909)) (lf 7084333429808762830864)))) (node (node (node (node (lf 1335429) (lf 9298140877041540218896) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1135024762163822678) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 74773770665992) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 1062952873401057340) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 116554675683352) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 1098983322371915796) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120885333) (lf 6936804515414115024916) (lf 8120885333) (lf 8120885333)) (lf 2105591)) (node (node (lf 117108525670547) (lf 927833888658145320) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 12818448432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 882808885621522468) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 1826967) (lf 963865984212058158) (lf 1826967) (lf 1826967)) (node (lf 7047012421) (lf 134153237332048) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 108858631045168) (lf 1957999) (lf 1957999)) (lf 11274616867))) (node (node (node (lf 2483200005) (lf 954855485616750616) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 105012487651336) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 76972793561100) (lf 6241820755) (lf 6241820755)) (node (lf 136905775554745) (lf 1098986069003403332) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956875) (lf 1135043453861691416) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 122609640030244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967193) (lf 891794095449096212) (lf 8120967193) (lf 8120967193)) (lf 8658067521)) (node (node (lf 3959660571) (lf 138550143057966) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 1004411580903374904) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 1099008059235991588) (lf 7315693637) (lf 7315693637)) (lf 3539297)) (node (node (lf 1368227) (lf 1080980466318344244) (lf 1368227) (lf 1368227)) (node (lf 7047094281) (lf 7231754255613330292744) (lf 7047094281) (lf 7047094281)) (node (lf 62129722499121) (lf 129749620686896) (lf 62129722499121) (lf 62129722499121)) (lf 102265520914490))) (node (node (node (lf 11208351879) (lf 954858784151683096) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 860280996711710732) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 1062926485121794060) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 1098993765584797778) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 954848889352650780) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638497305) (lf 882810541465698342) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 9003074038853966594068) (lf 68725718605853) (lf 68725718605853)) (lf 3244301)) (node (node (lf 51131384569869) (lf 12885688384) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1004423676336767044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 93463857463338) (lf 15503777959) (lf 15503777959)) (lf 3195253)) (node (node (lf 100617059360903) (lf 963875879816708160) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 747672310303211528) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 97863514849330) (lf 16443662515) (lf 16443662515)) (lf 7600815242275805528080))) (node (node (node (lf 92368641532038) (lf 100062001020952) (lf 92368641532038) (lf 92368641532038)) (node (lf 8929061901273685835922) (lf 860285395295158292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364884) (lf 828743699055116308) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719037)) (node (node (lf 14161207443) (lf 136350717116456) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 891817740988891178) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 120952453464100) (lf 778319) (lf 778319)) (lf 3260709)) (node (node (lf 8117414157133615939724) (lf 131956025983066) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1062972120894373958) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 101162049536048) (lf 16846250155) (lf 16846250155)) (lf 10939924496)) (node (node (lf 57727112241161) (lf 1117005965339394126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 828737103596027912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676543674628493180980) (lf 7305793462074738245692) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 79171280076816)))) (node (node (node (node (lf 1597575) (lf 9298239956233342550032) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 1135026961187078234) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 9002956938666584981512) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 891820485338775620) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 117654187327512) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 122606955348004) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272537) (lf 9002839851673342902292) (lf 6510272537) (lf 6510272537)) (lf 2056439)) (node (node (lf 116558232961156) (lf 8855392010868080934952) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 12818645040) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1062952873400696868) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 6509830173) (lf 864791188308672564) (lf 6509830173) (lf 6509830173)) (node (lf 5436399625) (lf 1098993770618060882) (lf 5436399625) (lf 5436399625)) (node (lf 16175194343) (lf 111057654333488) (lf 16175194343) (lf 16175194343)) (lf 819747502097350696))) (node (node (node (lf 10000343173) (lf 11677319192) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 909832137216704520) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 882782497342357516) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 111057654382666) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 116558702215196) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 14966128676) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 990873288056635412) (lf 121510733439179) (lf 121510733439179)) (lf 8657838145)) (node (node (lf 12550643867) (lf 14227767348) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550138) (lf 882810542942093372) (lf 138551351550138) (lf 138551351550138)) (node (lf 6778560549) (lf 91266444820518) (lf 6778560549) (lf 6778560549)) (lf 3342691)) (node (node (lf 10773348927599102173218) (lf 119853210615860) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12175328513094792527882) (lf 7231790284410349322248) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 828760193340211250) (lf 140753663541484) (lf 140753663541484)) (lf 117660831187030))) (node (node (node (lf 13356032135) (lf 100059182432280) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 1004411577950584844) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785989) (lf 1062926485121990668) (lf 121510330785989) (lf 121510330785989)) (lf 9298289549712696230074)) (node (node (lf 87970662170764) (lf 9298140883638609985564) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023593) (lf 1004413778718703654) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 846767993437601828) (lf 68725718556701) (lf 68725718556701)) (lf 3178773)) (node (node (lf 103914386186381) (lf 13825212494) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 1062972120760156228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161833) (lf 93465468338218) (lf 7584161833) (lf 7584161833)) (lf 3342709)) (node (node (lf 8486285992611741450374) (lf 9150666030031676768320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120959836651660) (lf 828737101985349640) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315699) (lf 1062947375842918450) (lf 16846315699) (lf 16846315699)) (lf 9664102416))) (node (node (node (lf 5033271307) (lf 954868679756480536) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 882810540257738772) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 81369229557780) (lf 1761367) (lf 1761367)) (lf 139104664527037)) (node (node (lf 7748434236364146507923) (lf 8855220874082240544808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924883483) (lf 105014769811498) (lf 67623924883483) (lf 67623924883483)) (node (lf 6510321745) (lf 828760191729549348) (lf 6510321745) (lf 6510321745)) (lf 3309867)) (node (node (lf 86441664369572614215221262) (lf 16912449632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 1004418179181199434) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639371844329750628) (lf 990895278289027120) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 92369915805720)) (node (node (lf 31338833158153) (lf 963886874932985940) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 846751502105542664) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 891816085681651772) (lf 139104664576213) (lf 139104664576213)) (lf 927820694518611984)))) (node (node (node (node (lf 7158066364012550996100) (lf 954848888546885656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 122608834625599) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133604958691475) (lf 666609713080860684) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577650871) (lf 1062957271447371844) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537279629) (lf 119853210615832) (lf 10537279629) (lf 10537279629)) (node (lf 65424633258023) (lf 122608700391460) (lf 65424633258023) (lf 65424633258023)) (node (lf 794709) (lf 846758100785922068) (lf 794709) (lf 794709)) (lf 2023663)) (node (node (lf 12282159251) (lf 11677368366) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 860288695843356722) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 115454224498724) (lf 1990851) (lf 1990851)) (lf 3162451)) (node (node (lf 6510092321) (lf 954868679756480564) (lf 6510092321) (lf 6510092321)) (node (lf 663621) (lf 129755190755432) (lf 663621) (lf 663621)) (node (lf 16040943791) (lf 129749620490288) (lf 16040943791) (lf 16040943791)) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 12885426200) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1004418174752014344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 76972793659404) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 120953259130960) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 138548935098396) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558569) (lf 860280998456541222) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 8117513229723985657876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018097)) (node (node (lf 12550627467) (lf 105565330604086) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 891820491177246788) (lf 532543) (lf 532543)) (node (lf 134156258156740) (lf 846767996390572070) (lf 134156258156740) (lf 134156258156740)) (lf 3244397)) (node (node (lf 1368103) (lf 138546787385396) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 801715503818375176) (lf 13893197963) (lf 13893197963)) (node (lf 17181843692) (lf 7231970451485188653106) (lf 17181843692) (lf 17181843692)) (lf 1117024657037197347))) (node (node (node (lf 2751602697) (lf 116553870114840) (lf 2751602697) (lf 2751602697)) (node (lf 102816619585683) (lf 122604942589964) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 846758097832935444) (lf 117112149942421) (lf 117112149942421)) (lf 68727329235005)) (node (node (lf 3422724115) (lf 95668786282536) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 1004423674323501094) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 97859890708516) (lf 139103053766813) (lf 139103053766813)) (lf 3326229)) (node (node (lf 103914654638221) (lf 14227865684) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 1004413780866187334) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 97861903990832) (lf 7315742795) (lf 7315742795)) (lf 3375485)) (node (node (lf 26940786663461) (lf 8855392031758801862734) (lf 26940786663461) (lf 26940786663461)) (node (lf 129757137633420) (lf 74772159791112) (lf 129757137633420) (lf 129757137633420)) (node (lf 66528306159701) (lf 846777891995222072) (lf 66528306159701) (lf 66528306159701)) (lf 9664462864))) (node (node (node (lf 11476770955) (lf 1116998268757737496) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 105013293219860) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1062930883168043028) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345131196)) (node (node (lf 46732801155093) (lf 981877083783725096) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648923) (lf 122607894986800) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 97863514603556) (lf 876647) (lf 876647)) (lf 3424567)) (node (node (lf 1564833) (lf 819750793317351470) (lf 1564833) (lf 1564833)) (node (lf 127008023044231) (lf 1099000918181838922) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091627) (lf 891820483057057840) (lf 139104396091627) (lf 139104396091627)) (lf 117658683621400)) (node (node (lf 57728186064937) (lf 1080980466318442580) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434513) (lf 882780299124572168) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664461525) (lf 945859281344397372) (lf 139104664461525) (lf 139104664461525)) (lf 954842292282884112))))))
set_option maxRecDepth 524288 in
private def p22018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5de39681768de71c1437946d58e0a1b52003c727000d1c9639387248da71c9c36947238e4e1c8a022c74b00891d263a587488e3b1d2c38e47478ec61d82398c7670e611b2e3b386ca8e6f1d1c3a946cf8eb21b3a373c75d0dcd1b1e3ae86c68e3f1d7438f468b8ed21a2a39ac76d0d151cce3b5868a8e631d9434545058e661412373c7310a091b9639b85048dc71cd428241778dce05da370c6e502ed1b3637181768d971b840bb40458d9a0112003c6cb000d1b1e363800685f30d0417c42fb86820bea1f2c4ef07c90ee61b183b8876b0d8c1da441786ca105a250c34909410dde1b383769d8706bc7614ec783623b2275fc3491d7d3ad61b68ec69d57153c7554ead834a3ad2747c5d91d593a0e1af8e829ce314c4747411b869a046a26fc4df1ce108e61a68238847f0d3411f43f389ea0fca10ec1b1043908860d88220843f06c410f44bb89e212ea1e1c36b078521ce0d9887287db13d41f643eb89ea0faa1f8c4f507e10ac61a582b085670d2c159431586920c52187c349061d0c361a4830c83b306bc0ec41d5835e07520edc1af03b5088e0d8822284cf06cc133426b836609aa215c36d085510961b6842483a706bc0e9438786d20e1a244c4f30911121e2798486890b13cc24242af86960aba137c1b304dd09a60d9826884db06cc1364225836208921c4c36907110e161b4838487030da41c0438386d20e0a214c36d085112062798480890713cc2414357868e0d5a1acc34706b10d561a38354897f13c425f44bd89e212f2260c4f109813b761b48edc88470db4211499d83622672759c1a31d6539f62798e7c82e706cc0b94e8786963a1a774c59b0b7908ee0e981d90a9208ea773c0eb02313b9611b80bb0166019a3adc5130c011bfe3ad86fe9dc7068c1ad4ee18dba1d522bfc57f0b0a148a76fc6ab046a065276ec0570a9e0e2276dc0bb016e007a76ccc7b1aee052461e4ed7869a02cc08d4ed58882388a250c64b061d0dde01c8376891f12a4250848f112d3b4e2cb85950a453b46025803700cd3b3e6648e2b087e3932766c68f0d2e19f2765cd8b190210fc6d34ec986d615c4291431186920c425d9ce6d1766102c5064ec781d610a2762cab3085e2aba761c04b03b1108e27884f308453b062a685490d55096e0d6825a9d7f192c188442786da109a189c349062526961a4864b062526762b88087044508f61a6823c90db0d1c0d1835490af08e410ac5a30b3e148a0d5c1ab00ea0852161c86d0586215c4cb82d91339215e16082c713490b0e436886910ae0b0c42d4ebd8d2e1a3431d4ebb805a306275cc6030b9a11b260cc52f06e11c5639387148dbb1c9c36e4c158a7219dc30046df8e0a1b7a601cc15183210f460146578a22144c32b4e6f8a9e39ba75bc6bd0d053ad605980d69d670ccc758c6bd06b53abe357834e9c631bd437446fb8c8a1ae4355421386d213d4279838880f301e410940db8eba1bea06ac0db02fa03523f3c245049e1f9a68ec0b501a5346e68d85350a6238c268dcd1b0a5a3472756c0f508550a861a182a09d570a8c7374ea9803e39cc13182ae8df313cc73a801f02660652323c7670df1191632386450a453a9e0d280b301b13a966758d3503c62f7a0ebc1af03ad39be0d78e6e86bb0d1c36082df06b91cae1a3835c87df13d405f83ee8e171c2c396872a9d47069406c41738bb203d4135417182e205e40b94e938a0a3a4c2bd4ea18a5606ea31ec03b02c2044a31cc63d0d1e18e274fc6bb0cf93a7639f86ec9d37196c2bd4e998046031c0484e9783ea06e274ac5051d271cf43ae87309d2316b42bb4e8f834e00ac0de4e8d8b56157c2bb4e8b8e221cfe3ac873e9d13057c06780a29d0f187c09382ae9d0b004400580688e331c643ae86e89d0714cc018845506e13a0622080e1021539fe29a8297037939f630f812709091b6e085857d8dde15e63a386da8237166c11e41158236003408a407180fe028a037c071001201ba27ec57d09fa15e22dfc0e5022516e62dc86910b7d039e2af857a81cb039c072819487df16941f74e7b869a08ea343c4f50b4a0fca342c6850d1a1a1a735c1b31cd539e627a83ee8e731d7438c46f58eba1bd2390c0a30032044a364c6c90e711c6e38d87590e4108de1a682369cef0d9c1bb4e758242049400f4e738246047c00f435b868e0d6a738c649027212fa737c05703b1271627883bb07dd21ce074826a8c13018c032801e8c071824285860290db21cc4e282d3057a21b24e2c873138a0aec43f4873859a0adc16588729cdb128c250848b113537b62d885af1bd939ae07485cf04d539a60bd818302dd005e0d780170a2a076a733c17d030a05ba732c2a305cd06e60d381b89cc706bc289826103b539766de8e631cb9396e72d8e6504e20a1467d4e659b8209cc6884e639cc634641398dc89b7b36f41448271050a340a72fce5f05120a1467a4e6384ee0a3467c4e6199c60a046ad4e5d9cba36f66de827d052633da6decd0d04f236f272fcce1052635c272ecd051b6a0a046f04e0f9c1e16bc2d58d789c1f35ec2d88e0e9ac739746b185b11bad39762d785ab1ac1396e6db8d0704f2377272cc04f00a606525d9cbb30942123c5024bb3942a122c5044bab807604625d4cbab1752008c0138c1e97532eac5d9802b17512eae0128029005e2eaa72bc19f069d) (ReplayFast.packedGroup 6 0x3dc27d2c28116453e8e1a4834b069a3e8613482670a263e7e00981da9f3b0d241a58b5914962c8a7cdc07501213e667c4834b069a15042a181db009628ca7cbc349069a15c404382249f2b009c0128a629f270f8c5c284b517013e465c2814b14fd3e3e06280c7161d3e362578a049027125c50a48098a6a0a040dd4805893a12bc40247c390121f0c24b88129f171a9c34a85bd03220fc452e8a5514b229441f185b10ff13e261a5834d1f0f153c02b81da9f0b144400881da9f0714c40de8e9d01cd2b2603b8ac895cf16ac2bb4ae1809a0e1a56ac71506e12b36313844d0bd92b2637886d301252b161a4834b158303d42ec826e957f2b3c0484a9186920d3477642bf857e2a42533c5251d21292e2e7826891f301d404943398032045a15fc2bf03ba23e45628ac104fe09e41408a67159a2b9c5648ae10a560ce40b08a4b005606e455f8acf8d9e1bb219cc349068e0ce408a4abf86920d340a281611496024c039807500ee2afc56a857104492b2647c8ac5158209cc5678ac895cb00fc47d4acf86960d1c1734ac195c22b041d28ace95b700dc7b94ad98c4e1f9a12cc2590dcd2b06570852b15b60afc0ee834b068e2b04173862315ca2b0457086a703221a540bf83d314962b6406b85bd019216c43f84f818dd61b24376873f0a5616b47c04ae595ca16b40db86ed0dd61cfc3648f818aee3dfe27f855a8afb00bc084857d03753dde01b84611ee703ac08b4f0f90c6131c4354adb84120afa47dc53d1e1d23e615f81dd06920d2c1a3826902e63ccc2e78adb14ce2b9c2208297005e14d40dd86ef0e6e23ec31182e705862b2215fc8f9158a3dcc15f4997837a17b44bfc7370ddd23e6548834b068e3ddc15fc34b057e0d1c4cb88f9069a25fa7bac03f1ced25fe7ba897e857f0d2c1a382e5057d3df629e83769ef717142f64f798cee0cda47dc349069609a42e085cf0bda2b9a15fcf79068e2b2447d82bf058a216a47dc82b058223ea7bcca911ee62b141a583471eef09cc7bb43398bf60ce27bbc2e515913dd61208ac09ee70d241a582691e66173c5338ae7052e2a427b8c34b069a012c0e9433f864e0cfa210c513070a10827b7c1b1035e08e2210c42109113db635f85b68ba7175c2e94f6b8d1e3da634f85b69ecf027c0d0816e9ecb050c32a84be9ec71ae42fd8636816302bc058801e97af06943a4c2e317ad1b9637986e48d17363c1c88d868b6716cc3a4868a83ef07dc6784bd78d821caa5e0cbc117ae34240f98d6e97af08040fd8ce097832f5c5f881f51781280e26784cd140527ce20089f2919710041fa88ca9ec3126444b4f5f893612c4506497592ea12c44234f5d9eb625c426488be9eb7131c26a88b8913712b444d4f59892620c27abc127091122be2638826913712ac079c493113503be07980ef03292276457849511391abe01c806c869f002c008806c8337066c19386af05960d3a7aac349026e06527a9c13706253d4627180a106ea0f7a7a7c68d0b793c0e45784c71141398e7318f029e2308842ce8f1093df0fdc4f74f4d813e03524f9c3f513e53d2e2d280bf07e13d2609a8e8981723a227a3c15b01c93d1603f8f438ad60882780c3311e013d0609b8ebe9e7f173c30241cf8176073c11e4f3d806a028a20cc41909093cde79b813d04cd3cb62d28f2c9e7708dc0c582b29e6f05cc79b82689e7315bc1114f378bae12fa79ac03700d104ce099810f02d53cce07482669e63049c2434f1d9e3a25d2797cedb04793cb605f823c9e5712b44254a11892e2842794c3ef133a215a1e0c3c102821302793c03700d23c9600981129e4717a40818cc89e43092c4964071807601c278fc03b0145141636485049e33070c11c82370d3e3c6278ec49f12c53c6e0e1823d1e33062c1584f178a9e015c1c34857817e215a68ec09f1a393c5601b86e3003d3c4e0c280d89e2315c473c4ea18c923a82787c4691ced3c360748116979f303c5e281e5179d3c2e27186029e1316643a34f07826604d430446f981361be217dc12f05f53c160998135003d0bee19182fa9d6306947584f03855a09aa780c13713493bfe099810f02d93bf634786970d053bee36a87449df3185c35545d38ba61aaa115c59304553bde36486ea9deb01340344ef38ade0892778c65306253bbe26a86ad09d9190634c831285f7190417d4eed8ad6087a775c53d1ced1d1e36185bc8e131d1c3844edf814204440b54ec9846e08f42cf82229d5f1bcc38b4ea98096075a750c3bb09813a6e2988e711d2f3a742bd4e89877e022273fc3bb07dd395e05a8c19813e035a5d9c1430caa13024dec0b31cf51c2e38584ec90af169473d47e790d212b44de476d83de33c2399c1a30e551b8e02380490329001e00386e282ef05dc399476b8b320fc23b4c43d18e51d9e2cd82388e5f1c0c397476581ea1d8e2ec826c8ec30d3476f475d86963aa211dc1af04751d662478bb28ea70d3442b474b8a5a3a6a396c2510fcd0cfe19f8eae86bf0d7c60c40798ac601e2393c02f1cfd1c360d38ea089f300d474443458a563a5a0dac1a7036908ae1a2822a89db13b427c422d868a08b21dbc363076d06ee0d381ba836f069c0db41bd834e06f212ec1ad04b91c1619f8e56869f0cfc1a7437186be0dc220ac365082910461b2841088270d9420947038e1a1c0a380c70d0e01)) (q (ReplayFast.packedGroup 6 0x22bc4124aa988ba0dda402c6bf0c751f0e40287c2954b0bbc1114aa18dba1c8c084849d08292a5606480908da3140c20b45798af21b42022c0450dc12a3e17e899c95171b6c7384a8385fa0a8c1334a7f8d7e3da43194a739d2a2b9a537c29102921b6c0de4a6b9dee06e2531c20119e915d67bf857494c301dc0484a5d85fa09b21dbc0770abe0eda0d5c5610355296e15181d894b3192c33f4a55854609aa529c61f1ead009e0158027175d29460ef81b894931bc438a8a3b806614dc1b84a378a6a17140dd825b01b61ba23a2c53700661d12516c349068e3de2511c0e30b8e105a4c3c5390c0d26164998935063622c23a2c7450379260e2b0857a93030c7449a48c1953a0e9455a47418e6e1d02389c10b0af21c4c1b842bf857e2924562834906960d1c1338f3304d200642e788c1066e2ab454e8a63087e1a741a486a90d2a0d1c19a816709be2ac4239867d079a2a9425a895c91830d2428c834d044a2a5455d8aad153a298c21f800315360a544608229153123061a4834d068e26144c0898308e60c7418d898709ca230215fc255057e14dc29a8f9c857f28b451182bf000628ec5288a3703be2c5a51bc297006628da528ca31174515de2b08576949f0dc4523ce8b0aed28ee5628a8314622a3c21e8a6b0066000c0ef8a32946f06ec37887151d0528ce3a281b894630d241a58a4a945b288c562825500062d2c53b802f146228b451981bb03be2c0a519c5c30882038437486f10dde1c7c36e8737082a042424e85ec94630a5c7ce4a2d84aa3e72511c34906963cca15fc34906963ccc15f474b8c5217b215fc2bf0e960e8453f474b857e00cc00181e50e961c3437887151d0600cc00181e50e1a2b141a4834b1446292c5cb4a238de21c5421f83708e970afc0198ac506920d2c14b82690b9e2e5c21f8745068a2c6a3a2cad50de10afe12a834906960afc7998f9d052e29da15fcac516960d9452980030a8a07940d4834906960d341338f3304d2006453b85c10a3200bc112870d15da1ba437385610ac62d541e68b42836b15843a5407580ee12d41dc400380060afc7c480751f462c92073c1b7002f3a742bb4003954206d429581a70006288c00b803d07920f443a283610a8628b40dc86e90dda1cfc518839516e62e142af80e70dce196c2e38b8f170214f422e8e76946306d43a28a23002e0f4c52e47459446005c1e483d300062a840da852b057e3e245b68b6116ba16ac2af85770e8a1bcc0dc81dd03f63dc4519401780062a840da852b057e3e2400b8a2d037201d43768b070e7e299c2b0855f15de3e5c5ae4a2d836a2a8415f81dd03ea07ec51d4075873206d2010c093099e039a00bca8b144606d415f8f890d4e064434a817f069a0d1c1e383f101ae16f400b8a5514b629647c58a510b620f8c4e682471319005e0c88a23078e0f3c0018aa1036a14ac15f8f8906960d3400b81af030e28b47b8804b007207740dc86e90de21ce43698a730112007c51880751f3623e40108b6116e63e442b180eb07723e4c1db402180ea0afc7c480c9160e00845854a31836a0afc7c48aef072a2bca516c6a70d2a288c2de819102fe035c1e38003154206d429582bf1f120d241a68a3703f63e3c0dc86f10da63e6c0488a2d00e63ed2516c1b5057e3e24577839d1459288e0da82bf1f1228c45114a3b9ee228ba518c1b5057e3e241d0838f16c100862b183e3076d000e00182bf036a2a840198f890042288e59f8395168d008615f81b5154200ac7c483d314aa0e5452d400380420afc0da8aa10a563e245118f7103ba06dc0018b07072a2c3a511caa1004e06d415f8f89147500865508027006600841398281149e288c51888fb148d293e55082bf0d2a0d2c351834d00963e9c0ed8b2d14de2cd4283851308d218ec3024003954200ac01981b50dda1cfc5548003149e2982554caa1036a14ac5aa8e910ac2157c7db4003836a2a8415f80271f121a740c383c907a213040018a3b947628ca001ca8b036a0afc7c4834b069a012c0ed85130006157c5ae839516e52a2e15f81b51f122db452ec3951715000e376873f0dd20afc0da8aa1004e3e6401780030a56069c37385c50b8e3a445458ba7172a118475a4a43825a04220dac1b5173e2aa4550853115ee0afc5218f7103ba06dc376873f0af619641a5834d0096076c2a081a71f122da41b086e90dce144c2838fa70d2a1a8c7d18b290b8a2e8c31d8600836b2bdc52e81b495ef0afc5218fa716622a841398f8494bb2a84019802b16a20f4c52e41b5857e290c7b881dd1f122da455081b515ee29741e98b5107162e1a57bca7315ee01d4550802b162e1bc4369809101922e1a521cb1f14852de655f81b8963f0afc7c48b69072e2e1a554c5610abe2bdc7cb8b78949f299c2b0855f149d28ee1ce839514752a8615f8f89156a2a841ca8aa8949f293c7cb8a5894e71bfc15f4a3783221a9c1f88a33145e28ec51b85b101920f8c3fc46f78dee1b4c47c4a6f9f4629bc539827f163d29be1458a6e944700bc7ca8a229f0719847c14fb98a320892537c2731f4629ba7dbcaed1f2e2d0a7dac56b04493e167d18b288dff0d241a5834d043e3e1410e46cd8dfe1b327d9c8df048e239a7d8c6c90ab53ebe31a86290fcd3eb628981d49f571464300442781d611842134fa98012004c08b4fa7840a) (q (ReplayFast.packedGroup 6 0x34c35086930c66103c0208b7b0d3613cc1e283c700872e6c5c48ba10cfa13dc32d8a0e80830f945b5800700822e6c0218b9308f2019c1f18b8880cf13cc27a8ae713d1010e00384f309ea115c5c483e313c212744ed404180ee0f945b5836100720d9c00384f309e212d45c98e8f067e2cac54481ad0506037c014814b025a042c59986d70db21b1c36780410086023c57180c3040a019a069c6930d4218cc5228a5f000e064c27981811712034c06387c2884f2e94213844d1511109e5d2833f08662e4a207c0070d2613cc35084f10c66103c4098a08881f13cc278849d1f19084e0268212876b157c25a83b487cb13cc27a8ab0826304c41c68b6a86bf3dd4544433f88be1092199c4f109ea021c2b883c2815719e427440a98b9e09b2003c00706be279c0548709000e0f9431f835f0bba13c4199865909d2130c51086a5032613cc0c0818909d613d423c847b16d63b74205888f11061ab419f80ab02d20c5c331875f0e62164c11e884e81570ccc352869307aa2e242da80aa867f1a843498007087e18ec38483e506be13c419980a90cb213a40b2833f16750f96278889f0916223219fc2b50bba1a6c0c4840b111e217c19f832110ee21d416f8e6b06210d7e00386930d421f143198a89087e10945c9400786661c2427984f506be0d9c232846308ae0f441e783c515122e943128b9314be2e845bd83e506ca103c23c802900ee157c2968b6b1dba0e041c18ae30a8201040d4800686bf1c24249835e87cb13cc278840d0b8a2e4c7478b2a86bf0d7c5d286a10d2618cc58f80a886bf2d4c199870908b22e4c23c8b6b026313cc27a83a70706013452240a9884e0ccc352869309ea1d5454480a90c16139c5c485b5015604c440e810310b904c61fa83f7114902ae27a888f11060fec44840a98eaa2a242138ba10666130c3848a2109d613c427a842d09c2138c451878b0f1a222c45488270262065c3ac846308b22d4c5c9803106be038423c847d0e1e02a436586e10e521c7405583e50d1213b2055c8a909ea222c352869307f616d445640a9815202ac36347598666138434986a10c6622a4279889c8eab0ccc34984f30d421d542708467115218cc44e47558e1213c42128b930eaa228c20588948eab206c199443f8e1213cc27887590ea9109e199843f084e138440dc4e7022910fe21f8a888f8b2e9438486930d4218cc226875591261254447462589e2227c38486930d4218cc42c443f86660f3c1ea8b5314be109c27084e70cf610fc59d8149103d109e1998b8907aa064c0c084f5111622a41fe80d70f890cce21383330c1722a42498708884f109c5cd45b385fa0cda213c4f1108a131c4234333956e2e6c3128a8906662c1c13f8b2b10d22e4c21d88410c4a2a241998b0704fe2cac4348b9311021c22199c42710360ccc0a28625151200bc32c8b9b0e12288434d8693174a19f429a8453052e2194086885b0dba1adc3aa85b30c1617c240dc62515122e6c2788a07174a0a5c43288630992206a503c62515122e6c3848b0704fe2cac4348b930876281c440c88115ed281e2788b0a91032e6c3128a89160e09fc5958869172613c42fd876316f612d457788a090d313cc2788ab48ec713cc27884f507020e0c2888011078518963128b9b10321d8c26488468ec713c442246b3806628ca312cab70c4a2cac5cd84f110720a045d286b3108e131442246b38e12211c42085fb092a212a312c427066203a413687630a261c245c984f309ea11e41c08b6a884f2e6c384869b0d2613cc0c0818909e22cec3408683160e1acc312816f00760f3455b8b7b04f22cac2e780e9084e045c5c985fb096a227c42cc49511411896359869b0d261a043128709031e13cc0c086a109ea04542fd8461172611e45b58edd10b203a4159835b05cd216627a84f3022600241c146b38d361a4c3408b0716762a241488ab68c873b842f7462595e61a6c34988810d0219f43508635174a2ccc5cd8a21140e21a431288650d6616ce2b984eb09e213d4431885d0992206c198858910b2219c321859107f616ca440c6930d422bcc31a8ba5173613c45928f031102131c2f2886291032ccc349818110d60b343958880964b22a458fc8650bca229a579caf3160d208e4118b1f113e13544514b1f8992133c4544b0b911a223c264881e960f2e6c38484f110ca218c26384c510d6217c2fd849510d12bce5cd84f115e6211c42284c710992bce5998709031e13cc35084f515e62adc145827315122cac08a8e6b08c22c1c1584af396662bcc59d8285156d2bce5cd84f115e6211c42284c510812c1e76e8b9315ef11e45b54af386660cc4599818f0d4217ec2fb82c315e60abc087826c95e72bcc544422b815a08aa579c28b156d281e1468ab6887f115421f8ba513cf108c5c949e593ca0fdc50549e387ea279a442c4f309e213d45028a0707f6278a384c6a50d2616f427a84f3110a225c44c83fb17110cfe0cf86b70c7e131c193833f0e12198a577c4f3093212ac258889695cf188c27984af1ebd2b56025806c958b03ac2154abb85460b924d9c49d1365109627984f10849108e2e68422884b03ac2124ab586da3a3a52bc2970375293652b8edd14992ac6026838291a32e6c1d28b4e919b234426388cc955b19540a18312949f157c2978a4e915f06bc10448239046) (ReplayFast.packedGroup 6 0xcfc3acc3a50c7d1d565938edd158d03ce2a185450e2204b435086930c7618b445384f301e51d2e27984f515ba3b745b247419f5e11f2398c4fb0a021d2a394c4f309ea28d476e8a2a8e3b177434986a10c662b62388c4f309ea2cbc76e8aca8e1f13cc27a8a4c8dc30814761449989e613d424c46d980fe0882367c0e902c22eaa23cc47909ee2d8a365c4f30af715ec4d988648af712542578860884b1184212450580961aba205c2a304d10f8e27884f501020f0a0dac1650229019e282855a804300840118067078e0f8c003406780ce008c532406780ce008c0108333000e1a943498a9708162acc1d28a9f067e2abc76281b5157a11a42da8aab0b5613dc4ff41b58a4a189c2e181b50e820602205c3c507c70e9454f41818cb617aa033c00700ce008208cc0190231008e01080070302008c033c76307322dba011c02314da0f8c01081810046001c35286930b6e102c589833f00cd102e0d3852b08161d8c584440b8ac2150c588836509e613c42d58a7312d610344b743e380420ccc0118aea8303001c3448021078e2c14011c02b000e008427884f5068a1bc436980230ad20f1c1e1868900e62a545a44023800e0d14376873f0a560084199802314d20604546402386661a9434985b7000e0d14376873f0de21b4c015852b00460f8c57c86cb1f350f8e27885ad1d2213f44b9896f0ac2131c57a41818ac23a42011c6a50d2616dc00383450de21c540fa802b0a56182c011842d08ca119c1b88b5b16ae189c7c04023878a1a242058b4c8043001c0108457004600ac1f18181068a1bc4369857b16fa01dc04886cb81922e322bdc007034e14ac01583450dd61b240fa85ad0af6198c3708b7f0c4e156a0c0c02108ae008c1f1802b000e14ac0d38b0d1632157c2bd8181160205940558b1d0d9e04522bdc55f00ee182c2bd842d08ca119c365418183021a4c18b835b005614ac0dc8e7103ba07e40f2827915fe2b0c55d8afc87c7001c1e783a507c5164e0748112868b00ac1a243e387562d22011c02307c5102e582808b032606045a480d70b6203242054023800e008c51483e507322a8a205c4f309e21b621f1c02107c62ae42c983cf153d0f8e22b8021000e1a9434985730b6e0f8c205842d08ca119c5bf8b1d16b616b4527440b8c162a9c387840b0b5616b4588470f8abe14945898e910e861b4c53080c91705102e27984f112c225ac205896e87c7008422b870f154e15cc30583e28e1f001c010845708ca1b3c2af83a516891b3e010845708ca10b400385250c161b3c5bb8b0d168a0d942d68a471d751b3e35085dd0d26008422b863308ca1a942b985b7000e182c1b183a50a4a2d3431f8b050b86189c74885ad0e7a1efc37346cb86c61ba4378871506e22d345ad863f0b861b9a1dbc73d0e720eda1f1c0070a4a1a943498aab0b6a3a3436786cb0e7a1ce41db83e307ca2a8a2bdc4f10de21bb4369873f012615ec384c1450cb213a2370c467000e182c5bb86f10e2a1b8451c80370e123bac5a2470986ca10c475d46e1875e2dd236cc801101a102c40346cf80ee14947468efb1d311b2e29284f3147228fc51e80770abe16ac746873d0e861ce436983b7077229841fe89ff0816282a055c16509e2119c05546ad8ad6088a344c3a9071e0e84312cb6307ca28f2305c45b084912662a2854315263b7455140218042115e0038a81072a29ec1f283af1449008601084570c4a1a2424c80070d261a84319833f0c1612d41d88399147e0f945b2449988ae00843128689067e001c31384f309e22e6425a84ab09322812344c00707620e6451c83e516bd198e27984f50a8a150c56b8edd16bd18fe27984f50a8a150c5688edd1681189622b8021000e1a4c27986a109ea18cc2c98b4516b6189c30584b5169a0e6423d8b410a260e02305c4f309e2282450a84971141164e1d2800689db00dc261c20515a911f627984f515d23b745b8447b89e613c45624457800e0ec452083e507322d9a213c03f06c314ec73b413189e613d42a2854315be3b745b34021804204c41b08426887f15ac2c6442781160f5a1b0c53d1ee904c6211808b030206245438a7d02d62a1425a84f112ba22e4269896c8043022c0038181031210b40988a8714fa05ac03b8021151a109c22e8a790a5200b41b8870f0e2e1b54049814f06c229d2213ca87011606040c4816b150a12d427888b912da053c7ad8a750cee25c2207c4b514450d8633b871f0e7210b419d8361150a12d403a8a230ac629c417e8a6886c311741d28a78804301dc21680070a4a157c1b08a8508ba29e401683710e1e1c5c38887390daa1cfc01083b886c3157c00380750e721cf42af85251d2229b21afc5cf01d209b2010c077004104c62308469000e23441d284f309e22d345a284b512da124c4b340d3854639aa033c3a5160901062e78a5c800f001c0988b52800f019c02080070d4a1a4c231845d08d22e6c5c98a89025629141f28b6b08f2034c1e483d316f616d45c484b51109034e033804108ba2e4c0038469151204ac52283e516d611e42318b9b09e606040c48a5f02d6052c25688d280cf01040988b530a7a0d7c020813116a614f4003812b06ee2912021c5c30c863a02020c04102622d4c5d2869b0d2613cc03383d307a2010a033c49b000d0106003849b174a04c45a9842714be)))) (q (q (ReplayFast.packedGroup 6 0x13262648a028c7f138c76f42038d861caa091c1230405182e29e8aa8804f00cc0134197832e3bba26dc4db1d4116760d387268ac71adc38244f1816a1daa26fc4f109bd150e0d781b11aae08a46a1454182f2061406b44fb866e13d619e81370629010e220804289d72f040f881ff178d130e764821c893300dc08b447d8c3e3cc2150c60d054111ee03f807b1cf511e635c863a88af04e425f442b807201a2212c69f0d32176c769442380aa0e0a210c18302f605aa20ac01302421082206c40d082a0fe420289ec882b10343fb83f710211036201840107ea1fe21b3c54707090d9602881948407072415841f783fa080c0fb4359881a0d641b3839d06c90d66206835917fe0e54602440d882a0d9c2068364882b0d645fe440d86ce0ebc70a436586ca38721b3c3a306cd0f8e06f80a687670ecc13f82971ba50ece65e8281190d0e461c88dd9052e32221c8c28104fe33321b3c3a9072238ca1b2c3af072e385a1acc359181e0e3c604435987420e2c60543338006078c0ef8a2e8537174c136425b89ea02d40ca42558efe1e04291423b8c463d7c7b042139cda229c7368491141906b62ce8522832701fc111418f8d221a6433e41478d7218ca098c1a11a3904be0d18358821313940b54043805e0a5c02140f3809601a2069c5cf14a902ae2e78600814f00bc36d81ba80f32334467407593be27fc1fe8800808b12d436880748047069c3938e3100f100861cc836707ca2d8c1f2802116722c242d886930d4a16f456980a7008a14440798aa30a56008c0fa870f07c62d7c055845705220422055c363034e13cc27884f5084a1d2c05589a9136a26e40db83b3081a1b92055c279050a198c069871080430f9458485b10d261a942de8ad3014e011428884f1154607d4097802108ae1c3c21280ab07c61d2c5b38b5f096a246c4dc81cb040a39ac38882730cc504be1f28ad315461a4c35285bd1612012c02285130d52064c084827f0516198c38882a3040a09a417e823a821316c427a89a901bb0fd44dd4023814e0114289852b004603740178a6f085a108c21a874a81bb13cc27880dd01c210ac3a540a7808a145423e810907ca029a084c4f309e2170c2e2874b1d1e198a053caa3034e2b4c025847d0a4e011428b85150a2614440798109025e008422b870f006e11ec05383e30e962d7c1b286e70ac62bc403f801f01ba03a42a18662825f2a8c23e8297005e149c58481f503761bbc39b8acc82132b4c29386e90e9a04240178297037607e438884c3168211542ac85ec82131d343748ad30a4e0114289850708ae150401b80a7037600cc5a084ed0e2218a42f6842d1ced029e140828d0cc61c441518872808b084c55180450cc604c4388821315a6029c084828d08ae11f409783a51681029e022866302621c4410986930d421a245a080a708ae1d04097c6930d4214f4234863b1e7d029e022866310d21d2c0988711005e07e429581bb0de21b7407084351485024622085ec808b084c569804b00b2105407986a50326063c27586a1035a095424c8711055e07640ed81dd154639ec295827306662d7c1b184fb08fa11e406f802f03761ba437880db0dba1b4c305874b0b8e096c12e854305361c3c03b86c7012602440978147014e01122a1c33316be0d8c03f85428c17108c2168a428a87036c0d686e704ba1574552447986662d7c551852b03ba09540d680f309e613c401084570e1e10943a585c70a8602ac5b384b5136e11e44d8454380fe0ccc5af83630d36062418881b70dd21b9c2ae822289f71c4434986a10bba3eba24cc21315a61b84551849915a6081402584f309e214ac13f802f161207d40dd86e901b613ec2e085c70e9610ac006806c8a8307d4584449995a613b422b40f38a8215142a183b10e52084c56980f308ae126433186cb09da1c4224cc5410a8a150c1d88729042603cc22b81310e22182c31f847d08d21d62079c5450a860ec439480f30a822b4c24c810984fe0a2c33181090e211b2e07982730931198e27984f50ea918fe07985430a8a008422b870f093209cc1428b270d9e2ce2305c0f3051a1262261c039098513ee14c82a3164e037c12d441589e613d450f8edd14390cfe4bf81ba81e7150c2a280f30e3a11f2098c3e515a60426102804b14b503ce2a1854501e61d2c211845d0eb103ce09880f30a86151427d85010a8213cc3ac810909320cfc22b8469135a102624b89aa867f1b2c3f38409031e062407c80e1005e04ac39483e515a61b8414c82a305be2c9c07b825b067e1bf436e8723021610540a28497135a105e2fd833c82131d6409881090a8a150c1b3c3b10e51042607985430a8a14042a083e515a61b84102804b14b60a64593849901c6096c37e86dd0212008422b870f08d23b4404f8114821300bc084433f805e0d9c352819302561ca41f2803915a62ce40d7820500963aa4537801f0e1e01fc73d41318a861514216813108fa108c19f874b086218fa098c5430a8a10cc222844d0e9604c43058456867f10b42a1854508461d2c21a842f004204c41e8870e81e7150c2a280f300421c3c19f874b082e10bc218813107a218fa20bc5450a860cfc3a5871101e612640fc845700421c3c01d84fb0a020e9431f83c90cc623ec23e87310e9a1d5c38f86f30376000420b84b507a204c219fc0f308ae) (q (ReplayFast.packedGroup 6 0x9244e74a7d80fa01ec0ca47cf8fa20fd43e74a7b81e20bfc133405180a20e1253cc56d044129d6042819494e73b040ed4a7182f23c4a4dac46d08ea1734300496f82f625ba400c6990d2219fc1ea86808f4706c40d781b31e751de62568778893f20042cb85990b2a26d434f849f14e2211c3d18a3d0ef529c624f8847093e129c4af449f9002165c2cc8595093d2006400885c94df01a401c83d894db100c3ed4a69802a0e12532c5130a32169a530c94d124e091c3ee4a5f8b9e3afa52ec4e70b12063a459c8b311620c6c49948b3864a0c6445946d1861e1b441884a5b827e0882515c18b01b104ce04f84e301aa035c2a0813302d600dc058496f8316035a4b4c6990d3e098452d82b29097212c41bc8370f81245e5158952909712bc494481f8836121240ec4ad107120360bc835a900325a440e880112d2203440e884b17ae207a40ec969103a12b44b7481d92d2245c4068bd71039296e0c18314949f068472b4a4d8076044a523c5650b192916271817093db24d4124891e901b25a440684ad13d906b62d081ac92d725ac424849712e5290e420848d1085290619588b4894b3c7425884a5108125a62cf85a30b4a26d434f8a410f46211c24d84a712d228f44af4a418b3e168c2d2849f936a1a7c256849f0926210c3bc8a3d108128fe0e1820a947b106c092c485090204941c2436d86da0da42404a3983660db42ec85228ef7126c4b447798ef21dec29147a38f421e8c2914a37806a01b2512ca25146b129c519c4ad12bd15662aa8558820706c40d7875881ff03fc41c884102062062517ce75090d13ae2e6860483fb13ac0fe8bc094571f8c123892c925324a43ef4a298b0e16e23edc3f50fb52896420849f108d288e0418220944317a43f34a1f83ea077c5e8477f8efe0b641668838814f038405346cf8d9e348c0ef8d428d9f07d43674a1d840207a40f98cda89bb04e426e84c0906f20dc123883e9253253c1238928942b0bf410f4a0f895a1f7a3eaca0f142a1f6412087d4942b1f1c507cfb3049a090c4924a0d824e0aca504c495113103fe50480ff1161282607d80fd126d281e16e8a0583860822500c2df0c6924ae1d985b107230e444958a011a590ece1d98d2718c60a0c67d4a03809a0fb2500c283052e33fa4fcc4ab13db1f7c125892893d3068460c49e78342096a35bc6b7040207d45e2470b823a0a8235bcd2303e6303a2b1c6b70e16158a495c39118c9233e10581c305ce08323c0c36706b11d363c087e10e9a25423e2c8cf0f8a2544120892a93c320fc41b82491091277e09281da93b712ac43249d7892e27e21b8c03306e1272e1fb89ca939b0c240ca49b981e206524dac97d0d221a7c4da8847093e18cc2fe8840936b1a4434f84ad0c66129c2fe895e93670fdc20089569097211c255884a93631a7c348863a93570adc41c497d92ea12ac795497191da082a4b7c94f12cf09244944965824e0ac24b1c4010fbd257601981ba81e700e4079494b8932246e0098068922f12b44ba48fb82ce063a476c1c305cd234620283f70fb522060788880919f1f1447648cd80563e6c56781b891732ee413f8bea916f24ec08189608e331c641dc48ad805e06e23b5c8ef0ed620a23afc75f11d51dae25788ea8ebb1dac47687e1048624aa370c75d11da1b843f048a9870a02ec11b4711911a015c38848a393521fc41fe89ba83ff04ec30441e783fe079c66d48a19bda37a42d68de6913b014c0ec482780fa209a44dc049091120d641a89170946247244ac891095a27fa449c91d095a20d20a1c1430629223602b81d691172eec0f58bc6910b27341fa89d29037014c40d4303830a0c0c11b4883828604e419d488185fe09b2247c9bb11b227fc2478a1a90ef0e141ac48759c8e16b472448698b5a387a11dc87510d1084e109889b0476280243ac5b10b5e332a434ccbb0b5a32e2431c04b00920aca42ec84910b312b44b947f78fee25e2427c6910d3e18da422c2cb11cd209e0ab80a28ed71dac12282510fa91c8601d8720903f20dc1228828903b207412284ad1251207625688ea90370aa40ec476b8f8e092c46f474b8e961dac6954813913625d23a5c5ad0e95204634f86910c6520363e08807849620da400c83f049220da181c303010a3b223fcc30304451fde25589728faf20fc12987c08f8b1f14124824f11bd1f164738245124915662ac88ec8f871f5c12989348e57069439547bf84a61f8a3c6c93712ca17944b1472182c21c823c5c01901451e063c0824b04921f623c0c92504a61f523bfc93505a620fa07fc0ff116d1dae2d78d228ec70ff44ac475d8eba1f6412787c68ebf12b4414475d84a2094c4734759816608da3aac7550eb20b3416588aa8eb31f9c16c88668eab275c4d182d310f91d36123892a8e9716c469247418462169a190c321064e0c644a54321928a0c844aa473192a61f9c165884a8e1f1c3c4764729834203622f3c5e90bce25f2068c179030a0342393c0ed04d51c8e0d081688e3b01341c247118b4a0d9a387c55511dd1c16085800501251bf60d080d08dc309344a846db9c420ea460946d1810a0882367c1eb19b1039e29880e68d9700ac54546c78d323d3a354c51f0eb9060629681808d430a0451b469b80a6398a247c4d71e45084e24782128d2700ac0dc4689805a0dc2331c5251d19) (ReplayFast.packedGroup 6 0x2c0c18c8b55038216b45a841c1868e0c645aa822900060bc41a5893f03820d244a2834d043e146410e801904de2c8c12b855d01ce2a72178c34d04520d2c4908349043e146410e801904de2c8c492892284530c64581834906960d34576822912462484178891f1e66095c59142f185e22cdc1a5834d12420d244918a77063a2c8c492c257123d0c7634e83490d2a0d2c1a68347158228c45a58b59066e0cd4220867d09ca249a178c34d0692248c1a389250d3a1a5418b831d05e224bc5918a310cfd0c665818349069a0d1c5168a91045224944918319123d2c3600c800b022528b65818b37152208a41a68a9d145a2d645868a77052e247a586c34906960d3448f8f331f4908a6001822915d9272e072849891eb23d4610814d18690cfe29a833f13952c2e2fd814696131b0c2db4b07911a02fc56f4b058bfa17d42914b01869a168c35541419da616f209ec1410279020601a808095e314f473b800f0a450dae1b5853915e104f609e801e8ca30fac1f6869f03161222326c64d0ca2148a57fc5991cf12bf629a84390cbe0a4c4e54af9816a0fc208cc00b023116ee35d85ba95ef00e477a4af5806e3bd2579c03d1ced2bc62b48522951b058454640818102007a577c07b010239e2528c55f0771158e29b8a50833f067c2b14aeb8be617e40d64ae9869618543554ae78b36041a56fc05715bd2b8e72c81da95bf153c1c24add860a3ce2510c5d304d1265e29a89968bab178c51045d18baa174435545c98b9617243554ad9840a01ba56bc64b06292b4e08781111db52b46308860f0a452b3e3098632959b1b04395490d8d7219f247bc5f3028d1f263098486848f1f2447b87d3048e24324c0cdad0886362a388c9810e2207e40f68cd0878715a41e148f38a961aaa3e6c50907851f263e6825304921f223e6c8f304961f32455cf17047a16944554acb886e113c7274ac79ede007c76d804b0479228e0ef81f11a7508fe0d7823e8fd7228c20283f70fd51f0e3e1893a929b1f744a6825312c129a628b8a68958b144c0284a7994f236146d6845518f52ace28385110b1926066b78ab319c124ce1908933130224f2561c5670b192af634c868d0b6d2aee2708684821b383c6ba40218042001a083c6bf0b7900060868001020d23d60a5814f18e1237618e88dc9117222c47a481f9bc60e946f340438a6a010a34dc0ed0d351d062b6874088b7058c22d470b8c2e207a163c2c70e15105630b8414957314c434949658c3e2592446c54f11192ade1988f4095430384550489b809a226a388cd3703c233c22a4c5490e212ace0f28d30955f18ac3168db094670034009806c908328cc42049d793ae38541cc8e1c93af0e941c68e328d9f1b3c4eb4aab801e00540364aa9809a0d9a549c38d074a0e7c7194947928e27fa4f7c99d07ad17c60db897f0be1023e0a5810b000a023a250c9ef09423b2a53cca791902113c6394a7988a611446c549d799d636740f28d34932715240ea4947928e224444cc48b1131251e25189d69117251c120824f13251db6445876c91eb23d44854a43892224623a0c5490e81256e521849b094e256a477c8e710520b644774a5b88ea129217cc2f9129d111e21a84471c99287e2268445086632fa17dc2fb12a128762278437182d222e50e8a1f1115286629a8db2942314ac72a49d38a92075a22dc03b08b63b9a3b6c76d17c6274c5de476d94221db46684a1183f6078c69b49f397c607e45de49ef9d96110422a8d8293a707ec0f28bca9397170c2f7498993122fec5e181e5179926264c48d1503de335a4c4c1e303f634fa4a3c9d3048a262247ac91d049223d245ecd870e8a33c2345c68b110b2f7c6ce83a91b011a2e34583a1075e2f6a345cbe30746361a1c7c68b17c62f741c78bda8d171a2c1ce83a91afd1da65e7876903de07ec66c47699a46078c6a14735846229e2397c1b315250e2e2ec8a1086831cbc1a08d870716363a397cd811b1a0e3c6ce42fb85f622f2381ccbf087a32a2380c8850802272a350c4871025183606f86a089431da463c4341872a0e846bf42f985f222ea17dc31b12910be618d8946857b128452d8ebe832f065c39782fa854327cc4f78a1882eb0d0430682bd04ae1cd43808703054205d417c4aa780d2082a552ce85041527464e88812954716c42d78e54953f0a4465e4a979bce189c6f54a95991e36d413f8d0495271a9400f4a8d81d22932508c0f50851282601a8068932b1384302499187ea1faa443c40107ee221a4c7c0b501ad1a9635386a501da26e243cc127102507fe09f81fe90ab0abc10282b290a716bc72847878f7612b43c34851836603c430444af9ba609e4693449d9a2237041408e06892b1254257849d1412214a257c495132a284442a449593221274429849510f20924428449d895e12744c74991932a215424b89909517151c1c44a899c0a16b47014a8798ce0a0c6804a85950a16c42d68c10950b303c2d78c1a9503173c1354a2f8502322a515c41d090927664ec83a507622fca4eccdf1074e2fea4e3c47d102522ae2a3838090ab215445548c78a0e2a02191c9d9118e0c8c4e3485590fe092442a4853914a21ec124885293a30db451749cf82f628aa4c8c991049227424c7c9cf131d2a0628485a694e71a9c34c86a50d2229ca4caca1913aa09244ca49cf9416))) (q (ReplayFast.packedGroup 6 0x12ac3c4425584aa1eda286c6c11dc5095628f850d0a36145425682548ce3126c3c2418983121aaa32bc53712b9069e0d385310abe1b940de45d18a6e1aca2d7c6c106ad096630a82588abb1a5c346863689731a5c33f41e783ce1c4225bca310d99123e15581d88853068c3a443e58d7a0cbc4068ebe86db184c1b643698b320faa1aec0bf0d0d0abe16f8356848b0b7c30a82af02f60d72030c0610b7209140308b13069a0f941b481eb0d7e1b1c3554369848a01841b4854f08510e260268a3686d301841f28b13048a1c747968e6f0d5e215c2b58389069e088c093834d06d20bf418282af0d560d4c1764369848a1c7442b8f2d1cde0e240308b131ede0d3c1b4871d10ae15ac1a7848f04450da62b5822306d23a1c13089cc891f1c747968eab009a2b6451b85410d8e0c4222ccdeb1a4e0a1470344299dae01ba1c4cf171e5a2ac2030c245009a10a4030806e855b328468b82971c2501860308adf048a0ab4794436b86d60a4c366436b86d631a413e8c5a86d709ec14a8d0286372404256882a855b3c5c73781270d5e12147558adf009a0da41f281af160e152451b8a330a9e215c10c834d0a82035c73c8ead03420bb453a833d06221a3425c805f0711018656f804d048a06bc5838f170a9239bc42b86af00da00dc093854f00c23a1c73c8571090a28e43b586390bfa0dac41a887d105107c6796836704790186122834d07ca0da422c81af15be153c73786af00c20c6c53a87f706d20f94122834d035e2b7c2a78e6f0d5e29d478b8127090a01bc1a788570a922c1c0f88127069a0ab4157855d127d0ab6156876483e301340368039006e01bc73786af0a9e2b7c0d78245069a0f941b481a503e216bc3a5823b1d56112c3a2892b0f8e0bb218dc06108b23c5c73781270d5e121456f806f009a28dc03680391466091442b85490a9e2c1c06b81a11cf239fc1ef84b709d214fc3858ec680c3116456f8549160e17441f2824508b239bc357806f009a28dc519806d006e00e4030867115be293c1b481af160e153c78b8e6f024e121432b84750a920d342a08e791d5a228c34686c50c723aac247833d06220c6c54484ad1121228e35584b9071119c61b4824508b206bc583854f1e2e39bc09386af090a195c026806d007200dc2a4834d07ca051c3348a5a80c311645838adf0a92174403046698ce219a435548838962276a2e8c3cb1cf101861278369048a11640d78b070a9e3c5c73781270d5e121432b806f009a01b401c803714b6174431c8eab009a01b401b803908ea01842ab83908caf173429c88c48ba306941ae455d95ba3ac222cc245009a10a67968367047a02cc0374245848a01ba1c4c5d108510c1e44183070cad09161c4876b0712127c22c888d0aba228c58487f7048a12ac49648a38b722c422aec389111a079c24f855d05d91abe2a5861f15c115760268a37068e15742a589c315c115760d283e51146157428386ae9147069428886af931e1c722aec55d0e8e16322aec6bd0aba3ac222cc38912e907ae2a5861315c1079e45181e703d5106602686ae87130f940268b190f8a0d1c36081a500da28dc1a7835b007215044b7825b07122ac41c283670c661fcc28385130d56199c303841908b12c6635f85bd1627166455445678aca159c3554b118f8a1b84581c49f14ed27362c385229393138c1eb48dd8b9a181a22cc4590631231610a85230ad639ea191c32306d60f2c23642ad855a2732191c3cb08e90c6e191831b118a0ca44e4431b863623723b1c76312e514262848faa95bb2b741a986aa93472834438c0f51cf9219e438886705820aec4d14a0b8946282a0f8c74b03e2228243ec87d114128ae09087f292a7184c51548698be617e429145af8b5e16c443445af9c3a16bc716487d825a08ea433c867056e21f23dfc9530f7e25e2544ca89193211246514a89889611346fa4a599c1e2a224e1c61f05d1266e35e8a5890e3266c43882cb13850e262a5861307112bb627084749317185415947f38c2612123f4c6bf02811cb62b58aec849b319413d8cfe84871cb4126824304821fca126c7e9049a262a0f5c8a319aa07ac68448a383ea228a1b5c5cd06d52a86347869f0b7910d621a8aa095db1ab410f808304792b063b28e86953b05cc6af4a998b322a2a53bc0b3047929d63e38146933f15ac0c947c795d617e437d406190b6129c4cf405f960a2b3a02ec05d0f8e01843e0405d80be01744144a0d8c3e2832533cd6504fe320237bc6f7035512de22c85cd096e10a2518c28105260a5c64246cd8d9a09fc1488dc88d9b328c13c8c8c858f070c11e411d823a1b341634a2d8a12146430346019d721802513c469022904662328118937300842e444f389e63be24a4c0b313d1250e216811514f124fe093861f1d0e0acc0e182ec924f039408b41e98006289c0f48a98924b16642de49238d860d5a490c64b1d6d247e56f847c8e7b0a0c67a455d8cd61aaa299c59b0e8d14be28385130c0d087610e808314e90c7629581b686330f5c1e183de85e314bc29485331ca908fe0d8823e84b31afc170863a823f0d2c08f89b90c2a0aba114c531002e2ae20e0c2f1160607041248349069a08a410f85190696087400c826f16460c645aa899d16860d8c2ae800303521a9c34a8b510b6e151453385251286252412c873c8383) (q (ReplayFast.packedGroup 6 0xa436e86d30e09090612086409117198432f8e48906329b41fc89568fb71f6c3ef4743852e299a392c535005e295a26cc4d90e4a1d0a002c7390e3e294400284128e33025c00f47018abe1c621bcc379123212b4418437989260de4487424f93221fba120c7011116090412783f51319277614b8c9a9353174c13548c987ee232206ec9a907ee03724d4c9a90802269a27ec66109f915e603b814b0052024c2bc800093b71934260404581c2052c01480450dae042a4e6c977095a21324e5c76517662ad24e1c291052632024e0c9c1051609cc64349c1992209fc6db49b9893624623e7c7cf07f2100c48749119bc604b465247a186822aa434544f589ea0c3a355c1a10d5512de25b87a118bd1906320840107ee1f4457c890e8c8324743e983f515f2244209fc217027e190473d48f78a761de20f9c8f703e607d460e49b785fa1d924c5c053009e06524bfc0f50bb229524bac151032925762428121022d24fe59e8281164124b601b84968e071c0c4968cc3089e329a496c437087232b2381c703199124ae325832f0d01249e4468f8705c23a1a48ac5991cf20fbc5114913810a0652480c615140123de67a8db103f62f9a02ac69f0a9605dc1c24007800e01523bec0070ef91eae00387aa91eb001c5104567800e159a451c007114519a6003866891e7001c493421d800e0872462c0071601230e00389ca823f001c08f429b800e0a6a448c00714f9172600385c8905f001c5714761800e2ba22e9c0070ba51b8e0038f468d57001c7aa40ef800e03ba354c0070d51182600386e28b7f001c3b044a3800e182224bc0070b7d039600380e483fb001c3554195800e06520fbc2b503ee07f44f94133834204ca245c48b0946245424b89128947128c521448b905e20c4245883290fb0fbc7884869800e06bc332866d0b063b04291419f8652067a430c02b157d214624984ad10c109762e3825c836b11940da483588c63df232bc5390cad20ae0048f24808b1ce438f80448c4b0aec4e04007800e0eac1cc83b10c49195e2b586770b190dc629a828106e23abc32b480f9492195a3dac7b513b91ff63fe84d1101d1e0e3c189be8fd313842fd8ecc8f772a1c14b8a2e8f7316042c385228f6f160c2c587108f6b0ff41ff89fe8f67223423e46178c2e048424147839186133c4db44ab89561e0a3d8c29719051ebe0d9879b9abe36841408cea8eef35c467082811ab1005600a84470eee12b43cd47ad990231b41408c5886cb0a343f3405580aa0d923d5c6a902d51e8e0438571044100860df80211d811e8668c828319f11e6605e801e8e47027c3914797911a0fbc56f4617890211f430b826a8f2b25fc0db4789807e03ac22f81168efb151c479425584aa1fa23bcc25511891dd612a88688ee70954797405f84aa017a3b8c25516091dbe12a8af081030954040464d84aa193209ec2550279050612a81408ea70954563473d84aa2b4a37cc2550df11cbe12a8f048e23095456846fb84aa2baa35ac2550e5d07fe12a81fe8d63095478341ad84aa06b2099c2550265109612a842481630954058421584aa0852354c2551e2915fe12a857e8c8b0954769460f84aa1d4a304c2550df5164612a86448af70954739456384aa39d22a1c2550c11007e12a801e8a47095429145218af61f9a277c5410111134e39e8cde888f07740d78aab0ed9062601785c50e21061e0c3818886d706cc0d7898a868711142694333862e0daa17bc00313710bd60198562847f183c11f42f38a8602920cec52103390abe09d8788853f1b0415741e9866607a214ec59b058d095e30788f684a3095411380a51db5023e014808e847f144c51e419d8c321aa20ccc44d088d05de05a8e78802b00540d7800f154d05d63d085210a1e147428b8778823b319c13a8d00814b1df4052817502061dc408e83fd10561dd20bac77d02ea040c3b7417584a21df40d981af03623dbc11b869f0d3206143d1831502ee1e643cb81750f2905de0d780c30f6e082a0bac257093e357a08ec23f035e06c43b387b4814b1df411f87b304a21e6c41587b90b2213bc0d981af0362040c7b782370ee61dc434f86910d3202940c2817d0f460c543d687af068605dc3d8835b0e920c5c3c187bb0f560664358817504ae354c17b811c82ef0d0c0d981af0362094c35a819d1abe353c69a82f305ea0a7414f8176905706bc0d8876684a31df40d781b10ece0942406cad7066909463be823f0206094440687710eea0ff43da480d835e1b3a128c77d020607740d781b1001e1ee43b982510ee23b9475247718efa08fc40687710ee520363be823f080e0ffc3d947ed99f6341c13a8c628ee30fec3b847c78bc6381a11fc0bf0b4a08fa3d3ce0d1a260a046e1477d8f4e12b43be47bd84aa02d41a581270c3e215412d885100fa035a3dbc00f002a01a23c4c25f062914de05a80d88a5314dc2948cf08f0b26b420387ec80d700e403547459cc235f2388c281132d134e22484331c45110e2228443085e389a266c4cd09ae134c50b46e591ea3b62366c599020d091e6218e010296326a121c243048d1ace35f86348d5f1a6434046878c2a0ac2338c6970d01147e0ed820a89cb1394239451b859e0b6c3f3451581660b1a1b6c3ab1c2d09561b6867104a90db6249825584aa0db428a84ad09621ef228ac36d0f0a) (ReplayFast.packedGroup 6 0x1f14401806c805b00b416b48bf805600bc61148b198ee114c6d0486f8d2e1a34319486992be101c4b048438162280a416c69f0d32176c0d642c1905a24141608908904b232c46488d88ffb260422484451b091ee61cc8d8c8f67142c2c6478f8f1e361a3c9caaf1ade189c6b84791842a08f23c7cd3303ca33923c3c50503ce1daa3bfce7d07161eca3bdc419138d1de602f806e8ee71dcc148827919111dce6e2827f193d1cc663e8cf104fe3582383c05f093e2c1a37fc10311ed1aae2c588688c1f040c3bc422f845e1bfa2ebcf6f0ee5075e081860e827f175c0eb40b7816e04fa352c6bd1255191e2e087b88c4b04844a945c180be0052081c103002900860df8020895712ac4e8459585220a4c64b42d185a223ba2c7cc7319ca09fc6ae45859b16339414b8c728aff0a4c13e8cfc89df007c05884ee89e710ec5548e2689a700ac5bc44ab8f0e12c425542b78c4a134c43282b710dd134e16082cb1331111e0788194882b05d4058438997ce0e9c6c54327904a126c46943259f0e082a175c563090909567678a491daa1c0a116c77f0e6108ae2c286bb0afe1644279405f92fa017c108caa1100902b63fe81fc80bf02b44be805f0b72081406a81f987a6041c3668594833724f4192893481f303e4269405f80be082c056c4470ebd019e0fc8a4112a9017e056817f034a019c2dc8a290b02017c031897d0d8e16e435f86cd020e18642cb81750829017e223879105d61afc12a851300bd02b61c4806792fa16e416f82e10b12111c76b88df0d7e16f42cc88e9015a127c2c788e110521e4c3c8878f11ce188c2dc86c70b5223c40cd83270e0e191c116822b041e24e42e084f512d2338c6bc88e50a56151410880668a6f1a94133405f82ea289402f81ec882b28940f687c90c26017c0c68566871325f42dc838900ca018c3668107093e2ca406b80af0b7205d400f8939082a07b21c4c2e90d7e16e429b85bd07120f4c2cac49f0f4114de363864d0a82263c30482e90d7e16f40368619093e00e41a041d7860209a204dc98b03ad025604a809b003d111e223897c89e30cf43558336888f1afc55085bd0c6616542cb84470ee22892187c3cf0f4107b60f6830f108d0e264c784f1071214da194c61310090c9619488b0861f07b43bd41f9864e0c9445f41ed892612b442141e183c2341466b81ed1a29078618781f903c234fa406c80d0679220e0df81d50043000c01041a786c6069a43fc883066d1ece3d98a0c90b72b3c22e87f2861f34e40f28dde82770c4c09d89a9061d0de61bc8d8f10670ec45ee461b9066242c160890683ef07dc5e0436d93ae2a4c1c9836c8a370e7c1d28b8685af00c460f42d18a360b5c16482d110fd0b5e16b87e685b7186c2a842d785b60b5c42d48d786920652262c4c511ad247e48f8a0c965f35e45ec83a91ae52cb66718d7903f62f62595cc71052e35f2594c3d30f412c9e6ba8d79164b0e846b94b23878e1e82590c03118b12c7e1d58d86963b15343504a198a622862072c0cf01c91fe62b48e788ca702143fc464f9eb220ca0c9c2fd04d214640c9421984320bf42d182b28407068c10140e5819a03942a14315862a193c329487190e23a1a58cc49f0b792c4e33b85390ace163237cc0950df1195604b8562828719540a14b118a7214242c64b098b16160c2d1451d8a3a143c2c64129802204a2583c7470fa92c167438f1696031e8c48a4af1877e39e2560cac11cf92406360890095d7097c0584ae985ba0832571c98b03a52b760d0816a95b300844174ad39f3e09aa37fc6ff02fa288c288882e95a3168c0fe44f5866e098427a48038022200a141cd0d19ee0a0c62e4aa79a162a9c64a4ac78d721d8255fc7110c65076601081d8956b0aac0fe461782e6185a554c4510e05292638184551d9d18964d0862510f5200e0048a488ffb13cc30d85228447146411144c78ffa131426388028feb1dd442746538ca6148a30ec7f507f61ffa1eec4e107b918663be83848b47187430c85228b3f089c05285a30b3e1dc44084aa784fe36ea544c62f0c6207f2543c58b14ad29f6396823894eb15ac2914129803204a252bc227014a0d342b5823114ad299e335867303f9190e533862d0c563842022c04518850e361c68df1073237ba1c6c38d074a37e2085c643021526be0ba81ff06250e761e983cd02ee26ba1cbc39717f629d45fb4397873a37e41cb8e02873b29d41ce40459c0237ec64d80451bfd29d61ca83af17e929b63888634873b0e746fb4a679bc2189c6ef4a5b988603240628bf6891f15342474a57942e1632528c6b90cfd29260098752948706140be816c935f2b7c1ac47858f0a26ba51ec615028d1ad634c8175006a033c03181ff0d6a0c42518c28b0af928be1e48e789443378414b8c8e93bb27747034a178e22128a38dc66d0b91103e38d840e8a3f2acc28f4a03834a035a500c2a31f0d27fe1478d1893e700840ed49ed9cf210324c8c8050c7214e4388498d9e863a14106495781d2007a49cc58704a91d0e32d86611af9134e3a184d29233011c50148dd8a7a117446e490f921e30c42928c2e921f14ac2988c569107068409b816a906327b449d481d903a24e23edc28b051e33d2382c28b19d51b7641887da8c83190437844bf91061f9a09ec13d097d19360bf819101ad12ee32684ba8c83))))) (q (q (q (ReplayFast.packedGroup 6 0x327a11bc251046d1ffe3ff88150996202a192c2dd064903166cd8c4b018a30324a3c1b1038e08c450b493f84160b847c3493985463e8249ac27b05ae337a498cf171cfa3e1a495c2ab05cd242e1f683eb017a274a0ebc85715be075c562823691d306140be81688f4f082c170882e8e331adc6758d9d03f62f7a185c59f04a239ea0f2c00b022e15ec07482b282bb05740f283a507622ffa0f2c15d1c3a0e9c6074187854a0a9c18581870329078e0f28293183a078c6a441e5852607ec0f28bd283df1e9c485827d0e32334c0f78cfe9043301c1d78e2e87e709ec6314327864e12b4249882083a722340e98993009e0fca3e9c40308021f4a2d3c5a703f91e6605c879885b706b416d46db8db6391a357c6910d5d19c6347867085b70dec16d47a79312242c47444af927e2a6a24ec4af093905761d6839f075630120aac15d02aa065219cca0d0f4e39f2005c00b0671169e01085a6886311242188b968617065418582d492270524628490b84f20a4c5f681fb1bb1110e565890a8687110c1a1490b9c4a10e471749099ca638a421e8e4a920f28746008439180d23c634788f091b739f41094343868638ac2188e4c897b38e4721843d1c3504e609c84bc91ab236c26588d4920b10e470c48f18d2e1a7c05647a787162ab43b2457f8afe1e9a474cbc91a5a07bc66e4719979209f45df413b827609a453288f482770c4c09d818514ca1c62257c8e9095d15fe2bf8d2904f237523fdc6970d3e1a8c056451b8a360702208c41104d512de25b87fb1a4e0a5463140178abe005a471c1651d99229e273816a9123164433f487b94b603240658bac90cb30d46ba80c717b1020e04189128f1700343c543bb87be0eec1ec42d991223c7a169ce79114a02f41c342cd9afa35ec32d8d7685970b6416582cd10f50b2e16982cb13a90b663f389a105b22192166c2cd114d23860878151000e007a0dec5f70bfe148a00bc531002e06f2465c18b0fe50eee1dd84e88aaf155c4bc48458042026a158cadf05611c66076826a8847397c46588451af90e0604e8718856325941c084230a960ac2327c64f095a26e20e7c1cf003d22762c1852290d70f241f548298526377215cc2b903ee1daa167ce7d1cde1204241854d11390ae615c82c907620eb46f342c997e20eac5f742b993623af415c42c590d612b44df42bb84ee337a15cc2c90d821d8416282bb059e0ae441d42bb90520aec47148398166288a162c83911c20b1449848ef8c7225f246bca211a0921161468ce285ab03b413642c985aa0b2442248cb9cbe359a097c6c1025d22960d683ea898b133426884c48f6714643d948a39b9e09fc6914825910e03ec41248899b8209fc64d47fb85262a7a25bc9dd1a210ff60f281b687f70ff41fd881507fe27c21fdc3fb080e1fea17fc2a505fe0652199c333096d219e3b98d14908719b433288ca8ef7169454543f592e60fd44ac406d8ef601b451b804d00921f223bdc86700da00d456a877a8f8b017c58187c4902f16ac6d548038b5631fa3edc6a30d2a18ca3dcc15f02ae06523c9c43f14ce3afa3c3c3670f261f9a3adc5070eb50a6e1368a6505350ff640b8a1b07fa27d2223c8ef18b103b607684468e07191c279c5970aa1095612a870308a613ca3bcc8690ee11d4e4e382e88d0f324c684827f1b7118d629c85670cca1632248c491128d0b5649a883905aa23822c7cc7511e2364a282c731074a163a20cca810b9e104607880ed11ae09a21b3c7db19c231bc14b8d7085af0a4416b42c9859e0b2441f42d784fe356a043c71f082101b603785410c9a219c01c806d0ef20b5c4338087083209063dc8d9c83cf1ae431a408780de15043268867007201b4037886708320d9c0438af90d3e1a4431d8786810f01bc06181e70a0a1de4043868703ce219c01c841906ce1de44d882408d0f219c1b3878683cf219c20c836700de1a1c0f388a315f226c416841e78d0e01bc4b785410c9a219c01c836700da00e43bc8ad503cd1a1e433841906ce200a120ca330ea60902160c5cf0c0d079e16881e70d0e0b023c7cce118de09fc6ac43678f1e01bc4448aab1466210c01c834712de15040d2825b0a0a2294360836d03d60d9a452c4a50f1f01bc4448aab1466210c01c834712de15040d2825b069e1aa43bc80dd110e18fc41280fb0f1e0e7c63948a3816a280a444c77911120b5e3c7803905ad021e043849f137a1f12444c2e50c36106423e81ec86cf01341b38ab111461fca443c88711120fd445247db8fb631641468c8091ef16141d087ac91e30a5c67348ef852a33d2422c845105123a613e829319f51c163828c768f5b1eb467848e7918a206c2df48e5958e0b92282c86708321414037896f0f91219e3c7861b8c362c7c6c0461b873e0e946ce42c190ce0b041fd861a8d9f2cac67144a38bf2128a036c1a50c1201b2282c5050ef61b3a282c5050d9f1b3c3c7c06106d91b3e367877b0a0a1b3e472876b0f1e0e7c36748e58f2e0db23bdc77b0ed60ba40f348df98ee0a5c6d048698ade15b454447dd90d21f723d6cc7d052e36c207cc0f90f5922fe01988be91b31ae453647c98f9207b2469c6b90d01232e1a58ad0919338046258149196d09be1848fb904dd226642b899d06b9200e6b58d6f072a35a216bc49f05ad12462488899114912462488a0a85af) (q (ReplayFast.packedGroup 6 0x4c40b2815312921ca418a83d7015e0f0c3d181428a3b139c342439781aa13045eb80250076027c08981150c4a14dc55d806704163c5c1cb42f988020be21cec3d500be27cc1ce44c181aa009401d8097013e13040d28497030a02cc0d2820b064a254c2a684aa89830094173820b147e0b9c155803b013e044c0758097126212aa248c56f04410a664a7896712e5064e0ba814710de1edc5284025804a035209ac05f1049009604f8135004a0b840c9820b1002095c14c8f8706b10a6635c805f038e26f4543853e804b064c012813484af0f4c1e88684845f1fc4687402580be082c5388eb11cca0b9c75f8333130a00920c9c135045e2f5c19a864b0d720b8410580210532064c12b881104d626f47cf4299845e04d45eb83350c961ae410581af14e22b5c03f873503fa1edc33e83d102b908be09a820b14e208bc19a82e71cca2b5c0e182ab00fe1cd43d18177013a2b7c255422f939e082c75386db14e206947538952826b04d414c8491034a0b741ad8ea71d46082c538868d1f4208bc1894491853204d4033820b139e25fc73287f302ba017c1e983d1021a11bc24844158b62205a0c4c5070a162b4a09ac299026a06945eb82dd06b63a9c10589cf1f0e266209ac29900ce017c01282e70c4621bc0ae8a7106660f241e884c1026a20543c14135826a062214cc33d034a2f5c16e8ea7082a082c4e786da804b0a6419981dd147e20c46ad8bd918e235f40128ce2815b19cc33580ac862b2acc29d851d087e0c52220c9bf088120ce1518410902b12b47878814810b0a94042819487370e6c1cc88329167271c1734853925e2554124897a8e8716c4429431f91660c7c4c2465f8cbe1d0c6d948b59b5619746d648159c120ec45fc419b833631ca34cc05f13c11056538881482ab10540aa467f8d221a6433f442f885e111471e48918a623a5c55c410d94b2043229fc1750a7e22422f3c2a31f5a29522eac5d50bce24f23ddc7bb1bb634bc13f8cce90cf06bc02b801e8fdb2034186459182ea16444694085810a0c2411182d48e831d040fe42f185e2346a0cdcc7d07522ed2033c06703351fa62fd8aba8ee73c5c105470f857a10fa2acc9c10fd9155e38785590aad1a5e3f48f62849b1dcc1268866863f251418f88b48c6b1a5c34686348bd7149c2f545258a56149c2928d2e93532864679852519e10e6e5f1839b1b1d17ae31385ea8a6f0cf419a84e10c962432137c19501da09ba0c4ce0d1a2632740c48dc2880f3d7420343f38a6e33ec1f98d10930f062c07b87988c2f1ecc4c345298a5233942958d86883b006420e82ea88fb11f430b49578d7e255a42fc099048d10264d6840910bd266e13c8c6c858f127c163874c92ef070c7964965976a274c5f347e392ca1f8a056c583015925b624f874d069a07f24b2cf2112f10b5e63882d719c522764b289a88c23095c0a386110b1622724abca990b79030603d80c0913b005444e490983960b9a46bc6bf0bea0502462c7750e22231246ac02103b518366758d75052231da064ce6711ad031e31584590fcd031606280c9018d110e221890886bb0d7430643fd8a560ff2137c08504dd1e4608187908f4b02647a4456d865e266a117c185045d08ce2b682328d6b06cc4ab4649836229d230ec01500be1e921bcc06d06f108660d88218898b033435a407980f2131446a440792ee25b426788ba80eb01d4203861c87832ecc32483c10d5927ce46387b493e316542c98e5c849724bc3f2824b12f51ed63578a46880f101c3da460f95661ecc307416f8e5e05ba46bc089048d23263478ee2848f0444087801e8197091c46440c9819603245d84829893e29f43a642bd8ad60af477647fb893e08e43a646218fbe094e4b98253129d03c6135826901e226922dfc6210b7d08ce1198a2284fb09f466f45958b2a27c43fd89ff18bd1fee144828718d1165646b82958b2a343414a8c5c8c5b1a3c3fd44598c5a1164144828d1a2118ae3158a968c5b11644148d068c5718ac3168e4693e30a2c142828d1945241e4838c0293bb27cc10541ef83de26224ebc1910d4e39e24eac3ab075a2fea09acc9d089a3832044c13501110e1e73c83ed0b420e1a4e9c2971779010e0218d98937f26fc2298439196901ae025806a9217380c3138e0683a739bc1ae81d2916322c46cd488d827e29ec56c488987de2234485460d87d60fb40278a72804b009430642479112091a220c9bf1c72110465b40239c6a34846aa8e43004632da063cbe1018e30f24e8cda318f611046d649bf997a38f421d8e4293770b9c73e88128fff2b7c1f78930898f131c3ff49b9850235824d0cd790c4e35f24ccc68f0d41264e0ad81530c11246e006891a931f0a9c18081fc93031e641f847f199320a5c6fa4585874216123f7c7ef0fe2100c4dd47ef880a10043f7497199de17446c249699b02174467549658692099a4afc01f0f322bc2455c585074a1eb22a3c54715c102063cc808107d9208610582ec8d8b0d4c36246db864a2c720ebc1d71f0d0e8e36d882107420e8c60e41d790ae075a1c1c8ab017602fc1c148a992e20bb20ebc1d715be141c4544959980e0a045f448e182b22382432c87b10c922260a6814f184914de444829104f2321a0f9c1f31a5a298c5e442359f4223d411a853692a70d1c16e8815905e082a405c14b029e) (ReplayFast.packedGroup 6 0xfd63d3820c85a706b41694325864a0832040c0350101079601d88e0801f003c0f243c1927e08321d6c1a10df105be0ba816e846b3e8c11a434f862e24d212fc17d0c7e1e62118c5fb121908860418220843f3a7445641f1807e117c77341cf878e0d020dec1bd039e23ba0e8c639018d073e0e8843f039e06f40f8819312f907c6036856b036219cc55f821f03e23d1450a896f05ce168c42a41d1839e15ac41c858b03a201b44f4897d17ae0cf20e8c50b039e06f4477806d040a25f42b582e1102221bc53b872d075a1b420e7c25f039e15ac41c8ea301b205ec278858b03420cd41a781d1046208621a7c56b10723a8c1a741cf87823ac412f856b1072073c1a7ca91037a0fd41a782b887eb0094172425f9e8a03520e7c3c101b205e40e780d483a308f40e881c314ae0bb415c41cf83622c242c58a91037a3d144cf807f013a20043c9825f039d0f0621f853b02b907c6036820500c602cc53b81f1102222ca10fc56b1d620cbc10f899f1d590d3e1a681bd004a083217bc99f13dd08566d08ceb1b0235ac146880e837b14e421f86570a7215ac0d8866d069e148c2e781bd037e0bdc118870e837b085429c81b10ad60d3c0de83770a46173c03680630cae2a4415e871b016607c424f8340869f14e4289866d0cca00841bc86570ad62a441a7877d0e1e088400c89c71501085629c843f0cae06c41e080d51e8a267c5388a5f04290f0629c843f15221c6c35581b10ad6210c32b8a770e1e0eb6110801904d50de60598790869f19d42fd81b10a721ae42b58665118a1dd4010834f0e222a4438782210f4607f43be83c10716006424f86fb1502294c23c82e10eda0de21a7c5390ad61c3c1108019069e2a04170881886f706b40bb42a180be08fe4d983f482673df431c40dd81ba0ddc287803906f60ffc1bd80dd075a03741bb85070e3a121c1bd40dd854200e41bd806d01ba22bc1ff848715be206206ec06d054200e41bd805f12fa2f5c1708625047e03741358b0b02ea189409983ff02260cf442d863106650ffe32a896e85430dec30982a0875b184c252437d890a120c2a583848543017c15084b1110d04d609a80dc86f7017c443849b13ca10044f14169817205a41ff83ad07562f8a0b4c5a107d60dec05c854f0ed2082c32740b98b420fac1be81770856133c26885070a2216844eb817707d6152c73c80b902d23cf42ab858c899f133c2d083eb06f60df44ab41698b420fac1be817709a2133c73c837b0a96275c4ab817d030a14442838a0902d2299c2c644d18b420fac1be8177141229ba267c5a107d60dec40941699e6a05a2263c2971c5d0ffe2d08e7902fa0fac1bd817707de0ffc263874d0e92204a263c3ef0b4205dc1f5837b06fa255c3a38396895f290c1ea88e887ff1c1c3ae43fb80ea0fec26884cb098e27ac1ff8a1288a333341d58cbc80ef01dc55c87010abe1a4c2678890811b030c046443d83ba01b221bc2730dd510c62de85990f410fe639d87370bd50dc60b886e485eb0a5c40742d982e21b74065c0cb0c45093e12783f90806269a166c18502fa05aa15fc40d093a12fa0f4c015011605f40c5807b017a091c16c41df859a197c45a41c18116026435440df82c61a12045c08b095e230400181df01be0704228845b08621742045c4af0382114404584491635022e25788c108a22c6c04584af057e2bec25781c1050207a440740df811612bc15f81c108a207a446080df16362bec58a844f06e1037e22882f5173a12bc0f481c1007614fc216843d01bd0bd625781c103d22304228800305ea1bc438a803b0a7e10dc216844f1ee62e5a0f4c1dd00da07a2257c4af08a21f6a257c4a5031a1a8c22f884a86430d241a38321095d1146572851a81bf3dcc5c8403181be053422880310e25178e504804b1031174e6ee8e030c52381a0c3c5d3030d04a6094808289671a3c153889c877324dc2f1893c8123170c04840939ce21bc436986e90e7200ac2af807707723a6c04984b30e11120647884808e171c2c40948f588d23c3245dc677162121de29c8ac3148e2a2458846eb9bb20eac6e946cf802a00dc48d898089ff08140364229957208a437584ff1f61111e36789c3088d212e2428812904b19fc2dd44b98d1e12e240cc20900d915762ae867c8d2700ac5648692902f23e477d89828dcb1b9431148158d321fc625682988f0700dc4a5464380ce190a208c6390f0d061e0c384108e83083415c472982e63d9479b46db85d2171604c857a894706fc00181af09450cee180833a8217171406f810a8cd301b415c4623903212b445d45ed844220322b7c06d01a9124603680d8803b12440fe400f801e007408b422384ce09a400c82228aaf19a41eb402d917e00b20dbc535036e1bbc39b85ed1ef6170c6e6454d8e160e1a29fc1c10ba2230228fcd8b0ba233d2260c06f057110de21b8a3a878707f415388f4873b139c0b843979096245a18ac185130d0aae02e855717c5050e155874082633cb42d28ab4804b3d3401284c105c20e5c098814300be045418a858b09c21ed406a83cd02ee0e7410543159056017c28f414392920354105882b079a0f4c0e383ef10ed04c67a6802509820e5c5eb82e10262160c2c581430ce619ac41589dc82872f5c4a480d514e2082c19a8a8d128e2b5a098c05f0f660cf419b8873013e))) (q (ReplayFast.packedGroup 6 0xa6c3f7810f0f590a6e6d08c771b020bd467542558b121aec41288fb0b6d04a61ae820a821f001c2c2405380a60294308400d87a60f1c1b0800d03d2099c05ec0f90fdd014e0a384e71d99001e0038053028e25f2047c40d011d02262e4820a80a7238c25c404980923cd2003c0a5002a160c2c580070d722afa003c31900a60814003810f0b12029400a8eb31cca0b9c46782bd0392091c3d282be80a7139c0038671021e04442c580a506323acc02982e7041600547428af50af61a82029c6710d5e16441058af50aa1001e2c585830b12022405280bd06323acc198815b02a619cc0ca8129000e110c0298829071d04a600a8f350251043e2c58583014a02f418c80151d66043c0ad81530ce612f40ca812984160aa455f82e6821f02f4087803b02b21332087c4e701120f5c2c480a5017a0c640ee8eb3021e1aac22787fd0fb9043e27386af1d660bdc3d1864b156e08f44698e648113109c1e983cf08be02247348671090a07b2044c45f017a0f3c2c483d3078e02242c1853b0632029400a833102b6054c339866b0d5a3bb40ca80111e521864240812903860a9458485db0f21022601f831903ba029400a8eb3028a1aac04481e9021e056c0a9848d003e103400384ea821f1abc4f640bd817a0f3c0528eb30b120f4c73383310ce6043a0f4cda119d630ec6ca85350d25043e01f8185002a0d84087873d04be1d34206829b0f36207205ec0a5002a3acc2c480bd0e9a1cf451240bd8b12139c052831903ba07a41eb844f081a02f41f48f35071d07a62c484e70632077405280150076113c20681e9017a1e643ee80eb04a9113e6c08da11b36113c4b443198cd23acc1728a3d05d9092605280151611042e07c82a306cd010e6758c7700863682084c02f0215035e3e4897c814b068404f8541114e139c0d0809f01ae02bc2b780d500ca15042218109016a3acc0528f7309be0c62052c247014a29a430e879f04920d02084c1a1013e035c05780b50ade0354032854108861b7c759810909ce2b743c484df0dca091c052861d0f3a1e7c12487ae8dcb109c73b87cd07b5042657281091ef9037e0b080de8dc7035c05a82a08dbf293c15046d58d1a1aec27d448f893e1d1a0ebcb0503ad05b624788e6826f04dc196816c875b0eb437e46d18c7212922f7c7f50bdd07662e481d8887314c474b81b8830727440c18c7908721142355c49f1cf61d320ccc199143e1142079c0f304110a0e14186ab08a209fc37546ab85021ec2354caf704151a9e151813e8307274421d84531b4d000e00181828d47000c4f34129800604a234ec0031325020e00180828903000c24040ad800602b2012c00300491a56001888c8787000c1e14085800602120c3c003030d0bfe00182fe8263000c09841438006050a0aac00302a91a3e00187788d13000c4c7409b8006026a137c00304dd079600181e48b4f000c2d3413b800604ea1fac00307e9197e001884485ab000c16a40ed800603b21d6c003075918d600186348cab000c434429b80060a6a326c0030f7118fe0018b128457000c115462d8006299a30cc0030c3118a60018ad883b3000c0ec461380062a22304c00315c517be0018a168b93000c4c54579800624b2003c003000d159e00187aa89ab000c2b344cd800623ca10ec003043912f600188c2894f000c2e44497800620ba12dc00304b5123600186e281df000c0774443800618221d4c003092d07f600181fc832b000c0ca43a38746129c24d89f68747225c246888e84ab110c12a8f350746241c1d783a9120a12f20cec19d0a451326397872280f301e426484cd13fa13544fd451b84e60a2c64444f1851a1142248c7d30fa2101448e444b80061aaa224ca6b0ab5022e045806c833f13540cf434d8d7217ec567434b8892112c228434983ba01b43b643479e2e189443343218756327a138cc9f0756326a119c9630fc1088601f8592837f000c1104191850a09c41438c5a811f367c61d8ceb1a9e016e0158531102d000661d8c771b360a5c29a80010e2e1a246c0805b1b3e0f1c6ca812b0af1016e32d81908003052c14b86df0daa1bcc047800100b61c920c8cc77052e14d42ee8e711d361bbc281855f0e6e17bc6ca83c511610636001887682ff14c42958dae803b000c119801c8007000c28d818d03221a540bf863f01b2035c0df80dd170e0e645b08ab110b625f20dfc51b0d4e064451740038c2606440bf834d068e18b400184910485000e31f851b000606fc10583770a1600e41b08f7d0c5a184c0c6869d0692064434a834b069a0d1c314867d106209a427883208c7f0d1c1a686130e9a18b635386950b7918a6309851b0d4e1a541a6834707a219342de874c8c272c5c1d58b0e8293052431145a187323642275c79907d9053e31682ea829b1174275414982923284614814f198d05262d0814d0292314a2d0cc470296382a29fc53f1c19155e2ab814d029631122abc9131c1114fe0a6814918a9143e6138cc51016188a268c97d0c2607b2267c889081912ce1d28c72886b11f44e54183830605ec0c580ed054a269413340e5945639f413540918dde1cdc378802f052e170c21a80908117022c07240778a6201da0f4c0b503d11076006841c89631a7c259447985c201b21ffc32f124100b61b7802c837b017c0de40a38076028c0ac808b12e9) (q (ReplayFast.packedGroup 6 0x5f41f841d39cde127c1a881d311322be43ae41d383a60cbc0ec885703aa1824183888283b315c4329830503b106fe24f86c10c2a240416f8245053e1d840568733067506a60ce86c1124906760ee806d033a08fc35b419d893e041a0c3c4551b0d060e15a8183040608b20c1c2b500be00540c181870a3226420c3c18300be005415a81870a2226420c3c64703070ad40b7cf6b10090446720865d1c8502560d08eff02ea02540b8811102dd05b62c585830bdd05ae0de89bc829703a454141498abe0d8c293854503521b9c74986e90bd20ff2030c0610faa3d2c36e40c1809e0302050c0a10132152c1bf841d003d04ee40989c713be1a82051ce8500923cd402380a2824b017c00a812505d60efc092848503162bfa089c167015503c60b8814881b3360c4078cec812738146888c43012637ea042c0371e6a1a740894083851613c2021c89b141100d601a8e85104e13e40214003800617e40a5400382ce000c2e7864b08160de413680191de6061c134400380061ae44be40038006059c34185cf132a00f62fd8a24803b39944104003800605e40b385cf0cca06f407883130eca3ac404280cf01b1000e0b38eb100be173c01e801d0cda19940de816b0276000c041819506261d9404280cd01b30f4c0ae408581aa11e44dd4083837a061416a808501b100762e78167003a106416a82a50c9606541848083010b26bc036408381b200762e7818502ce020c4d2876506be03c4151801d03061814270846c8107062c00e85cf007a059c75887a3037e19541738085013a173c1ee8604803b173c00e803d86f202cc419401d82ce3ac42e7819d007a1c9c173826f01061ae4317801c807b06740b6803d010b0a940d9821d15d602120b6c19d054a020c15380070442059c758805f010a007435c816c833b173c0b380f10546061e4be81838bf60ce44ad416d82ce173c302814d08c60dc473e849482d706cc0d680b5030d059e33c86670cee25f41188a24829717fc252410f829631da084c05f002a191205ec16d0cbd02b6337866703f9001e0038a250bf625f2052c20d0416184c495408f91b60b9a029c5b90819010e2218a08806700cc5908ce4806700cc0178c72801b0b5c1a7899b18b1001e27380430b12014c052800d1d66001c0218015011e1ae43db8636811f1d343c34043800e1a140218331011e02b43b28e87102502b67668319000e023c0918053014a0034759818f0b761d341b38183126e11cc215820c811f003418c86850662001c0478fa10411023e0298007014a0034759818f0b761d341b380430cb205141618d6d1ae233846378d590a6a114c0844053815a014c342833101be02940068eb302ce1d3432c814507b6267404740ad80a61a140ad815301be029418c8007041a0054056891b0acd02b63d280490105014e052800d000e0c6400a8053015a3bb405e867302a6056c3358209041a18a42e48021006e092426a858b0f4a067205ec6af00a6001c18c80a5017a0fc41f583cd1ccd02f6104820d00ae3cd2056c00d000e0c64052898d1e01014e056800d014a3acc0b380070632077400a814500a602f43c1820680a71d3421187eb00a636842228d9a817b160c339815302b619ac2d38b090c5102b600680a51d66059c3a68007063207740a2842d00a602942064053842a0f1c1e981e8801b001c18c8a05001a001c24f85a50b360294759884f058610346b5400d89ce014c00680ad157a3a7a056c0530b120032029c4e7000e0c6478d81c31d9a19c41988a7c801b001c0528eb3001a0cc402982c3015a3ca42068de91bce35ac2d687f6815b014c00680a5002a162c056881280a7003400384e7014a005402187b70c59010e35c855c801b139c3388007014a3acc0f382c3001a1f0c0858458801b35ac6b38e5f0fdd001e05e800d021e010c029800706323acc273818f02d605f4476823c82d705ac4768302821708cc201840512e502f608780531d660b9c05281670e9a0cc400380bd01f21d9415382a5090a139c2378212817b014c25f400d821e0cc402980071d6619cc335800d0d3e0f0c05e80f905ce187c29040bd821e059c198805306320294759882911da1d32006c167021e19ac0528eb30ce625b43168007008619ec198831903ba05142c5800d085a042c239829b0eca02f2085c015078e01d420687ef035a03e42ec846e80eb07740f4400d8086043c0b3858b0cd60294759867312da18b4003867b06620c640ee814500ea0f1c0f4814503ba00341bb87ef0216082a03aca7907ae0a6c03a83e70681059e2c48a5d0b75043e02180070739010e00380a51d660954154833102ce0af415f876500861d3405f840d08de11044a6404385520cc415f8765021e059c0c78255000e0c640528659028a0b1c272876503061f7402142c78eca0f24021840d07de0fac49c86a8857f043c154816704aa001c18c81dd014a051415f80f90fde03e46758d5f18ee22c450c83e2857f0af412a8007014a3acc3a687c3017e10341d942bd8552014c759864d10f20b9a154c51d021f09540298007063207740528eb309ce043c3398a4305520b1c173410f814a09547598007063207740878a430d02192c4cf86ab0553111c1e98a790fde0a6a087c053014a3acc00a866b021e07f458482e6821f0f4c0528255093e001c18c81dd14f2) (ReplayFast.packedGroup 6 0x25aa057c27102e201ac31183ab0aad029e01c8087002e0f6c48c8463021a16e4053806982ee01a2053c49f102226844bc4087879e0f1c1e9853b002e029c04380af15ca1ed40704087814e0f3c1e9823f010e2b940354087802e029c1e783c707a614ec216823f1c0638046218dfb1c0e3444057800108be0d140f68dff0dd211dc2e184b5010d038648c81771e69032e57b86ce815f05d4035810b0ade25bc37182a100c605f42a6837a814f14ec00b8175014e235c550805f0125029e550805f02ae024e01c8af71d0a12aa048c3991bed01ae0b880ca803322941f685cd0b9e0c5200bc017003200e41b0805f04e205d4036810d00c6258442480fd0992188a00bc0391efa005c57b891b00d2012c035801904e20d8408685b901220f240b888b70c450246342891b02ea13ac4bd87e112f208543e3896080d70d840ba83c5021a16e427587e112f208544b08e051c0e37ec7018d111a7a177c0a4401780323df400b8479007239dc285891b04d60ccc1b0810d0b7224ea00bc13300323df42ca827100720d843f3806b0792174c00b8f7d00321654035825707721f9a00bce131c2234646fe85ab005e005a035cf7d003216543f3803906c2024c03581e10121024e7be803906c200642ca87e703ba02462ca8271126e024c1dc893d1892384c68c809103fa188c6fe83c502e1024608084d70121024e342867f078a024c2dd810a8123384c29f8e111a320f142a9855501ce37f428181a68033045400c809f01450066036809112de00e40488019078a05d435881a106c23df40aa825b01d2037424e8092812300e44a5401982ea1ac47b3400584e22a54145827519f100060008249015d00066ce81cf000202446d08f7d0c35000667580190122368430d853d000231dc22e8d9901c2118c6cd842d03ba367429581f11ad60014306827f1abe173c0b380ab05c20394394832701f6208a002cd9d0a56006463b802f0122368430d845d1b3203842318d9b085a15f438680a70dd2001438f83c91b2a12d424d841283e304b4518409183e2087c6ce862700da006463b8ceb052e1f9c29a844d03ba0b8439286ef01221cdc6cc8f7b1539087e00c85dd082107c61248bde839f0ec45ef40199b3a186c00c8627039d006630d821f07a6186c0f88d5f007e36741d8824117be013400c86b4846f00fc47a41f18c36087c0fd81f119d636740e7852b05023dec3ab86f3101200ac1e98c3a843f07ec0f88ceb1b3a14ac10f8da10c4e08dc6af879b1ef61d5c379831c846f367410f8da10c4e367c30d81fb03e233ac11b845f08ca36646cd85c303021d5c3798ab9073230ec6c6824917be01341108a8d012a2bda124c3b11b3908de30d803f1e19087e572861a83f70774036871883e3186c0f88d990866073a0f8c1f117be10b456d41f19b3a33ac0fd8ae51b4211142198d9b1b320f146ca8ceb1b3a14ac22d81f11876051434941cf95ca36820a6c53d029905fe73c88cb05a5057e2c580151e96057c3a6817f039e22920bfcf4b02be17cc2fb85cd02fe1944109417f8e9a073a0afc6770cda0d6c0be83f107da127c0e7415b894e112a0abc811020d054e1a484cf0e3104e617c82fa8257138433a86d08233207c1cf83ab1bc9043e02f881481db150c06680ec820b0a24143845081eb2464215407582a6056c0ca4005821e30ea000c0750002001203ac4e3085a31dc0038145187601d467580011b3e0f7c1b9845d1b320384365827f1abe02ac2e780e503d901d66d08c3b085a31dc0a28ceb11be19042ce40059b3e138c6cd8007000a368432d8ceb11be0b12002c09f002a3d446cf84e3085a31dc0038ceb000a36042368075023226d4382860d04fe16e46b5815f02ae357c36281730eca03d44db897f05fe1a2411b825f118d0016017809f09c6366c216814508ba0f246cc81391b2a038425a82491aea00d45ef812b020a227c36b8493000901d6675842d18ee360423681190e0a09fc6b58d5f02e611e4442400199d6138c216800700020f4c23a8d810a720464300870503f206346b5400199d6138c2168007028a2914210817f1b4211d400083c717be01d4036417f82fe17d429c8ceb085a087c6c083d7023215a4382858d1ad6170436386450c25087e22e87f303d905fe3858c148233203c0ee83a7015f01b45ef401b90fe05c200ccaf7009a00e400c801b023209f40bf80af0233006c00c8af7009a00e408c83c702ff06f4277411995ee01b403980c303ba05fc1378cf119d603741f083bf19d20edc33140af80e605fc03681dd15ee243c61f8c2b04fa30e405783db13d230ec08c8663043e308213ec3bf01ba30ea137c861157105fe57b80c300da07741378c4102fe134a137cd2b07563492134c4151b510956148829308a1092601782911f05091647282ec84670a3421b42318b2a190c3f3421d885e38e42198e42842b23443b14203833a1a2a0fac1f50a5611220fec5310d25068e64983ab192104de0d1813683d30454228419d8ebe0186030819d12f90186030806d01aa018403687c5139e07641e4879701ad0766036815c83a71dc455f40618dc216e40e987d50dba01841f783c702b9074e370849f020e01bc02e82d105da2fba0dfc1dd069239bc036819d073506a6149827c833b1b040ee806d033a0d240d4849f037e39bc0fb81d306b6)))) (q (q (ReplayFast.packedGroup 6 0xec26a81eb01ad014e02980ec80771b0401d410982a6030206fc68d06ad03460ce80c181a2000205ec0b91e1902ce28c8261044900c66d48d871af2358463e85290061021648d80848163391c00080a38b5a217204dce550756392204cc5311421023e03a882a8113103c1da407b850605fc14681a680771c4431d40179b62061c63e400f81c20522005c09f0016003c03d82ed002e0b940b0815902c63bfc0ba81510076083c2e2819480f705840ac816300163bfc0ba8151038205640a8800b02ea022442f40178d7e07e453f85b50bea17f4084400f81ba05840ac816300163bfc0ba803b00da005c007807b0e7a1e6405881e50182023c3b4831b093a11f4327408f8f9e093c20681ef0d861d4c2588632801f05640a881750076065400786da802f05640a881610076005c0ca850d02ea1b6a00bc00b08d201b40ba807b03ca0d62005c08f0016003e0b0850c8017002c007850700da2bcc0ae400f811e05d401d800f01323dcc3f9400f82a205840b18f6702b2054400580a3001e090c04d83490279003e007808f102205640a8800b014600ec786816102c602cc05f840d093a005a059c195103608f200bc25101d60874204400f82b20544005806d011e00ec09680070a5e18bc3188fa905ca003c05e85cb0ede0572005c08f02b200ec266800b022e005c003852f0166246c00b8ae502b902ce0ba815102b2022c05983f4802f002c0ba80170116009200bc08f00763dcc08b8a2b02c2028c7868163042e005c3c2857f09ee0e8a00bc217011e00ec7b9816102b213340518f0d02c605441a183d301be005c4378457042a02fc1e0881110d5005e00b886f062224ca10bc16100763c3424e80a30f860002047c03b1ee6023c1098161007623244ae40a38b72017c1e980a302b908561fd857f0fd5026604c8562841f00541288799048601a200fc01f038a175a0fec4c500d906a60d48e60814f07c4053415b8cda056a0fac5310aed04160828294839f145c0e7402d809201b2014c02d005107c6048869880c3077403041e980da0aaa0f0c4170a6d03260ba80c883a72ac43b941cf8a0e0b6a0d3c277051e316a0bfc4510dd609d41414169835a05a40bf419791120d220b7c337000e0cd20b5c5350a623922056c4a303cd029605280ac82ab1ddc11982bb19e903462488f090f9d02e6068819d006e00fc106820b01720244012846112620d6205cc03702aa02e40ce820d11520e5a068c16f01a205540ce803702d6233c48b416b82d605bc0688155033a00dc4678a6082d700dc0b780d102d6055445484a9106d05be06880b982aa05bc57380b882df127c083874c81a305ac0ce8037007603440488025022a0684003852f07ea180a0b5c19d006e08320aac037033a08340a7c0dd033905263f189f90fed04f62488000826724cc1c6412d822a001c51641038e8609a2080c067067a006207fcaf9054103ee0e98e76805322fc616802918c103ce4a8805f0fb101fe03f897c81db03fc0f4407f833a03b42148659095a03cc3ef805f00fe0a62079c0c304a62b9c49440ed8cb2188c19580fb01da03cc080833d04e220ac5868f1f1e6a21ea080c19d05c603f636084d10c7503ce50780ed833a196402f807f17ae1fc2073c0fb0c4503860ce80b901bb0b8c4be40b9812202be05384ad0c41029e3eb8848812301fc0ce849f14ee071c4de81030122029c0128087119e19543ba40a78172024603f849f14ee13fc0b5897d0d2e289203fc97d033a127c53b81c7137a040c053884d108e2894048807f042e086c41e8771015e13fc31c40af81661bf424f89bd041e188c05781968123029c4268a2503da211c0ce8bd7107e024424f8a77038a02cc08186250a860eb431180af1356067a053ca35033a127c53b81c7137a040c05380dd0d1e009206ec0a7017308340ce40af893e29dc06a847b00be08fc57c809d068d029e24f8a7709fe06745eb851502d6029c45084ad056d029e02f8858812b07fc2b181948123127c0ce8515107612b44a0408792fa2f5c040c2df037e1d7a029c5d50f1901260d980b880870eac000402f82ee0a8200cc0170092118c23480af002e0124234827108ba020400c808702ea014c03684ff079202e415083f31b8237fc6888e051c0637ec69e85c7005e010a034c40d0001014e043801915ee014c0344049802e024404a8af708be021c02484830b72038204ac0170122119422f8019007201b4031809503da0df40bd818b075102460438017085a029c048801901b9029e00c8087002e10b4029809184e204346888e071c0612dc4858001005e07d4280899680df03cc0374081803225f4043808101ba05bc206408192fa005c31c846308d209c42fd845d1d7a00e40ba8ddd1c0204b4034804d15ee04f404a882280d3024470140438a8a069a00cc01702ea029c00c806906e600e41e483d1035a2464021846f083e106c3cc838680870f2448c869f0072117c416804301d2151c04040b9819e025c0764069814e00e41e4891900d100660538087002e00e40ba8ae50c1614f423183c91232006405c8ae100861a7c073404385d6025c02140e782ea2bbc4af82eb029e189477e8508814f005c1b980a6819714c411440a7814e0f1405780e700be166406540e782ea00e405383bf077a005c1e280af08be053c04380e1821a) (q (ReplayFast.packedGroup 6 0x350c6a086270a5a170c2f5874f0ea21b2439f80010b5a15d2050cae500120234232842d08be01cc00085b9014202c472440a180ee02f469180a102d60a4c3ca40bd8a8a149431380bd1a3e1d2c2e183f90ab502f614985f08143391c71f8afd1c75023601f8ae5094a1e2408b8f0d14561274050407791160442039c01900210126039804908be0562039c07312fa000400485b909da2b9401282e3015d012603984ed00122b944be88111eda01dc01282e3009101de039803f1cee141c4be848b10361e243f9407395ca18e457280c68057012c0fd802b15ca25f4039878902b20004276800905c600942dc80ae80e72b9431c402b83f6012c0158d4300e600246a2811d000101ce5728126805704bc3c4802b1a3e170c21981071a4a01dc3138ae50a4a1514000874b0ab606d439d8d210e6e0602015c077025e189c3c48ae5020e00fc1d880010b7204cc0da821d10ba16b409d81b3017a164c54681450d3a091c627807300560d1437886d3011a021209dc1b705023742099c5b904162a14449412f820e2b9472485b90161041e5728009024d01de5728d2300ee0024083407795ca391c6918e4500020bcc0ce820b0f1238ec0da84331c7e196c0978c4d005601dc19f8e3708720a042b08dcf151e355a097c1610e422c3404541278c7208243b541079c8e379c31c862b06c9012e4be8107000206740938e1f00120834097836d0172012c0d7849f0a9e3c5c38e895f01d2249c0488f34820f00040938e1f0012127c099813b020e2444053413b9c3e00241168de28267049c0608e1e825f00040ce81271c3e04a60048208824f15cc0008e1d023b16e4051411b88020002084c11d1a1503d6145827319150346004820c81930674171800e814321441d1408f80162932027cbb704fe2fa2023c04f011d00c6171812e802327540844009808e0f4c01880d1000e0f3c08d81330d8e00442c3805f001210ac07a8f750142032207ac03100be03440238007079e0f4c004842b02661b1c0088171014303040bd404781a200c4363811b09ba011c07a811b026600c40948aa101a2161c2c0805f002a0b9c05081d306d9028648f8127090e39f451c838b0142272207ac0f50061046e06080310266046c02f8397027505ee00e84fa82770f1c30d41338062041c366849f02762c8c099413b8062041c24f86cd061d04ce099803103f204a402f83d7041600242154133806204a4363800902750046018811b1e8604a402f80110b2e041c3a389091549004608d8f43025200c436380110b021e8c48a805f070a2a9409d89c703b5046e018859b02521d1c573811b11da1d9a08dc03102522b9c2cd8747023623b4396411b80620344004812915ce166c3a3858700be0b9c467829d03863cd40c58219095d03ee1e388570ad62452079c56b1601011e0188599020e25f2004c129008e002410581cd0392015c07d836c808f011c08d8031018203ca08dc031025208142c080d10b0e011c026805f002a001c16e85a310c61c0c130816f0265011e02380310252081408d804d0022002406880070d8e2a843818f4309e6030407d886309ea0984499801881f700c429d858100be005406082e70d7e03ea09dcae70d7e0b8446a40d180621624094803101a204ec079815785c225f2079c0f30d7e0b9a09dc03101a203d636180f3963210c2068c3d3006204a407a813b01e61b0c2998b19064a0342079c6230062017c2d482b500ce0cf443280f30fbe1f944ea819e827700c409480f504160f3c1e383d300be2b9446e80c10ffe0cf41b482d881eb030408040d1806200041e38aa100be0da412780d1007e2c340ab84aa81a303440004049815e0002018c03101ea02bc0858000806304a4018802502760f4c04381bd013e29c40c68677134a0c7c4ec4031827604a403180cd019e0f340bd82a102ee0e1c3de849f0d221a7c04f80cf019a021c094857905ce012401880f90c7e0032018c04907aa025c04f80cf019a15e424f86910d3e0f4c0bf803103fa04e4592417f837a203419e816f0c7e0d340ff89430f5105ee0de8129040a1d64043817a827706f409480d5040a1d64043813b02f72054000413b8a8206f406a82a11d121b7c09482050eb201940318087103a04ec2c58539067a019c0bd81f100fe214a0bdc4470d6a1d1209dc08702520354102881d0a8206f41508e890dbe1d644b7813b093e291c2b2817b05ce05fc2f687ed02ea06a409c86fb1af905fe24f80650366000c2c98543035a111c132816e82f71a7c15981b30a86098c0d6413b81aa0a8407f81770ad216344be86b9027607ac31941638a26072c0e740f582520b8c07a4159859e193a094c12902a70674000415185d206fc172413d87a60db2094c13d02521b7209ec13d0b321b343a382ec827b04a42068491032e0f1c0ec413b8c6a184a096c31f0c96019a094c56f07a60762084cbf70762380a068c7ad075e2592060c03b01820b7c0df82e3010e0342060c0f5091e186c07a848f0076021c36185bd002a161c0a085131dd22a84049810901820d242a4881b0d4104261058325027503d601d8087001e01a408483c701e9042601d8087001e186a07ac10905ba03d403483ef025a04a2084c08700da0422096c325021103b61a4876a807719a44be803b0a7218e201dc74902f62b3400a86c10e82) (ReplayFast.packedGroup 6 0x1efa025c0031d0900be0018720805b000c79e402580063c7a00bc7c10007012c0268017010e00bc012802d01c60cf43338003012e29c4105880d0e6a0292026c05f010e005c0178025009a06947538bd705ba3ac4538820b0eb6125a02fc087002e00bc0128a27011501360168087002e00bc012800901160f4402f8631009a024202fc087002e00740458087005a005c017820b14e2273c0ba8025029a0b9c07b81c907010136033812d0d0500be04380e305da005c0ce80e3012a017c0178067165900be04e805f002e29c4071804d0112045404f802f0641027e0438009063e02f40018ebe813b017c00b89cf010e038c172836b0012027c033812d017a0274309409f833a025400b8b2c813b1bec33f405f81c60cd419e802d012a02244ad8097013a1ae4325808705ca185400b89cf090e027c02f88670691017e043805f055e050c4d1409f810e027c098877e813f005c53884da812b017c449804d080223aa048c04d002e2752044c087001202c41764087810e005c1064087802e0ae2002c53d000901e655380f50211019631c80ec80c7005c57b405593aa2fda025c0171e9900be026805f026900b606a8017812201e40438001002e00b4150802f009615044b786a3067a0dc441a808a8097024400082a1016a005c036806300ca022c30583c9012e0fb41c38055006705d4175402f802e2b94045402d811601e400b80871efa182c2fd89ba802f024403c80010012005c01683d1079200cc0c7802e806701e400b802d013e021c080402d81220004371801700f2021c0d0897d09a2051c0804017802e024403c8001001200b41ec8095006605f4371403380be01e4004885d0a820244000806d00c6019404389e905420efc35a880d1c1e0c3409c402d80da019406780cd013e0ea200bc079001202444d4800100da07741028033011202b406780cd005a025c07c81bb002e1ba40d884c301b6150c17780ef09420364407804b1ab902b60488079001201b40ee80010112025447b8016812b01e400483d90122000403682050f463cb41504017806626a40dd8095002e22f204ac0950742362204ac6ed0e7e16ac1d081f51a99022667883a119c901e60488001011226c415080ff00f220640bb83bf011207ac05a89e900da0254032805f0a9e02b41a38f7d0c2e0eea03cc2a102ee0efc04480ff03d602d44e289e9012a01b403281dd0122017c06181e710320d1c03c84e9187a36a46d68cef0a4e23346a881bd0206217204ac08900da019404880cf019a025c00088af0a860a8408f80fb012a3e1c40c40fb81220004150810f0111025605a8f29012a0e0a044c0890117024430d408981120434048805f0596046c3aa4089834a022404886e30001022602f80fb10ba0f4c0488daf00da22bc00080cd019e0fdc016809707a20f246b1808b0a8636a46cb8c7d01de369421d808881f703ec40c8091000203341e98395024216ac6c8802d012e0f2456f887d03ad03ee04880010e560a8434880fa8243017c3aa810d812235bc1d5804c81f70f240bb40bd817a019a079c36f13b101ee03d80210216380a068c021021a2172062c015021501ee0488d7880af14f4089404d81220002010c5b9002b008400a8369078e0db2010c02100be1b72010c00900be00541b6806f001208340a9401b8cca008200ac05f0012130400a8f1702510056004804d056225dc079801b00be00540b18e7d1d0e21c42ec80570a4615a457f81851de209b202bc0090b3216f435d8aa1024625dc07986c704b2248c02f8539041a3cd41188f5315810136004805f002a04a42a780571e2e2b7c7c383290b3202fc11580fb15fe161c1e5815d002a002479a83230c021b4200dc04501a2013402f8015001204a42a78f1700360ca43ff83c71e6a0c8c252404580da002415c401b95be166423f862d0e8e002402f820d00de0cf40c18118800b044c002805f001201bc0974005801200ec1e983cf0242001400d80c500f60f1c22e842d02e21fbc03380448243195c03d8635018213ea03dc01b079e0f4c002867700f50316090801b000a14ec1bb80d10cee0f1c00a83cf07a6002446e852f097607dc3e5890311fa23fc26580c48243006c1e783d3000a01ee3f7806a80370f4c29d801b06ee035200dc005003617ec25f401b879e02441e98371079e0f4c004801a800b0024099807b024e001433b83d3079e048400dc03b0035048600a8009026601ec0908127000a19dc46e83c70a7622ec3d98169081a1562099cae500123974097815501220212097c0090e8104861b78009024204bc0158558825f002472d4125824e0012090c009024204945728e5c824b04843c48aa10d8e017c00a853b00122b940aa85db0d6610940ce81410e8e082436a8649038e0e5a090c009024e001403d81210249049e0c881a3052209ec67b4125801201ec33b82110c050486550800908ba201409086770eb60dd4092881282430eac126411d8cfa04fc34240998a6a0262088ccb104fe372a083c8a3197102460488106821f26c457c4107821e038e0438acd12f9031e1528418817b0c5c0968a50816307843f440a1853212b4053408d85ba2a0203bc32f0489006e00d833c80e7004c090837c8097038c12e40498056012c0fd8ae503a201245728009011a10b4232845f00e601dc0508d471a8a))) (q (ReplayFast.packedGroup 6 0x28c04d82811b8d002e00580351eee39ac73e81ec8017207400b800b00320a4401a80290072000c7758835085a00c41e480cd006e33046658cc5197232cc33084fd09ee12d426c4037903a005c00c829107560e640318cae80630dc407880a30075002e005801b002e20745938031052231f2018c017103a2c9c14884b28017005c40e800b006100d60018017103a00d400f8018806b012401b8f0d085a000c00b881d087a007c2e88df3006a35ca024c017103a00f612a80b100120ab42238035814601ea017c9b91b61005e04280168053053401e88dc802f005c014802f006a207402481070726018c088404980060124025c0cd0149012640e8017005e00a401a8043000609fc0518dd707563742021c0430e6100d602b8479019d00be001881d005e0e4407c80a30f7500be00b802f07a20f2401a402188de06640104041818a0a5c11d403580c611f421a846f12b500be017801b005100be001881d087a014404a87ad009a189c61080cd019500a603780178052005c042801b0a0a2072014c017010a000c40e80790052028c0174029903a1e3c139828b18d9005e044843d0ebe00d45408157012e10f43af8089006a2a040208f1901520c041778167010a000c40e80290096014c301842d0ba2005c02440538d8226c43b0404b887a1d7c78c833d013a00540a2804b1a961bdc619404b903a0a2c63586f71841012640e805900920a2c6394035810a022421e875f006a012c40e835305ba227424f88aa8097021401a8071011212c427f804b05ce014c15282fd136e09b428980b31e5a1c742448471042501c6042803509fe022421e875f08f20b8c13382fd00a7207404f88aa806b207404180308067207402c8049050a09cc6df403180b20122005c285001500be28d8686805b0d243af4025813206e200bc0a5011601fc00b4015813a0142005c28b04e100162f285e103010006000808d000a000404040058cd20006000820d006a002a000c00b065a20740438009005e0b8c16e80051502053c398803300010016196832f00a600bc1a9881d000a053c07c4005903a021c0b9889d093e00141e888aa80170094018802d103a002c09b801500ee3c2c223402d90da0096048802d004a01c403e80df062500b604880b101220d5c2d7868d005902c62ca881c8123021c16e881d149a006c2238a81001900b6043802d00360b74540881d149a0032016c091016e00b41064091802a0d540bc83130a121b6200ac007002a02360ce8090802b0cbc00a86bd010e0f94046835680a7180c02940af8316031a019c0a50b6200ca056c4c71955003e003805f001e0452034c85700d100860108894814f008405740a38042028a052c02110b9028601080a6813f008405e409180420242045c0210115027601080a080bf027408a809d08d2017c0ae409d944a002c004846708d20f7a049c021013a0002026c297012900ce2d58050803f007c01984470c460cac08a800f139900ce00d89f10172041200fc021000e0134019819d093e024c4368dbd020a028449980e9017202dc00f4093809a00cc03bc021033a038405784290185013600389cc8067111c02881df009a197403384e301d2045c24c803f0711006e01080ac801f008400d803300061384003800f01621ae416f80c9023a03e2007c01b0066029427080031d9a063c04f800f01f2024c237876512fe192c1058076803700cc052836700360672019c0a508be0dd427080031d9a001c586803303d90296270846b013e2bb4075863d014902b606480ae814b000c27083de813f000c55d400f8042003a04acdb1012a0e946c54095800236c41d7839517ce018c2c74069804201a2035c5d1085a027a033c1a90e8a015613c86ea80a301446d783b117c901466d7805100c61682028cdaf074a3622026ccf319c6197467a4049823201bc1644045807a064a00ac0150ad900ee0b8850e80470154596401b80de083200ac00902561a92002c46b044211ba001c01b001200140118003033a082431c8adf002a14e421f80c110ae0282011c023002a006c559800500a202fc06080a10005008e002801b002a0024022820915be030401185390006013404e862a804700542c68a470ff10016002801b002a000c04e836d06de0f4c29d83cf009210fc16680c10149001609e8015013a00040ce800500361ecc55980d506da1bfc1b783cf02fa01243a4833d00d5001600a809d0002005404e801b15660db41b783c70a760f3c024843f00d6001401d82270c1e06140338407004500ee00a80c280370054001809d001201141048095003600ec315804c812b162c00a80090cee112c0ad85cf093e01a42d280b50e1e075a00dc04500121ae4104858b0b0602b400d809481ab005406080a08007000c00040cd8476033463e405580aa080403d40cf81122a02047c0e9011d005e4038016819b200c00040c5954621d2001c003018901be001806e8193000c064400f8006003a057c003015d02160018084803f05d400f4069800601a2061c0030291024e0018092817b000c3fd40b58006057a056c17502d900d60018034814b000c355409f80061e0a04ec0030215025e00185e2812b05d446c4091800607a2045c00304950226001891a810f000c3c54071800601c2033c17513b5017e0018f2680bb000c02e404d8006) (q (ReplayFast.packedGroup 5 0xec41d2800680130dbc00283ab0055001640e800504fe00240254005814a0024000800b076200142d68bd4800f0004005804e800b000400588b88007000414980548003000400582b9002a00060038005001608341058ae9103a000c0068001011e00f2000c35306a2000411a40038026000a006c00b041a2074004800d003e0342006c007000a002c106881d00122ba410581dd06a60d4411a82ef05fa0cb41108ba9004a1ba437a800c800f001c0078032802b0064013400f80320b92003c007000a002c106820b054620744bf800f011e00f42e7872707921ffc06b400f903a001c002800b041a002400a853d046e003c2318371006205c407380a0802b002c1068009000e207400f8010800f0014005820d0012082c4bf881d002a004c003809307a2010401040138d4e0a8c2e7853d02ce015c06986070c62184c009859f11a90056002800b041a082c151803f01d2052c786801506160072003c00b041a207410582a3001207745d480250dd21bd40b7800705de003600d8051009a31ac0d58c208007000c29e82e305ba003c0558a4b08c60ffa003c2fd0445001600b800700be2074002801b0069001e40e80050016001c011829303e5001e3af8017001220740068005001628fc10581c5000e3ccc05b801f0d6a02e45934007800e2072006c81d001a005c002803701d2017c2f3802d005100de006819d103a001401ac00b165e0a440cd402d8016078c3af4029801626243af400f9e7e0114160400d802e002c1058a0106b1001e005825501e608ba002c00d000a39ac0b9800702ca11ac1a18840800f001c00680051e660bf42c980b900d1001e0068005000e0054007802782a21d7a00ac8730a263ccc0ed869b008d003e005820a800f003400288731cd6002c106851303aa0192002c005003200cc002c00d0016003c0038005140e25dc0e18207054a01d42d980bb0f0208e2002c00b001a003c0b0802702ca001c0a281dd103a000c014805f05ba0bc40dc86ef0e6e005404e85b30ffa25c42e8851f000a353402d8c36801f0034014881d05ba003c19e400d801a002c1014019854600b2006c00d002e173c005820b0d4e25fc06982a308160bf401a81130312215c00e8073003100d6005820b01a6004c151897f0b9e18c430980e511aa1dec1ac403380160ae2014c00b041900661a880af06a6059c3ad85cf1102002c10582dd0d4e16fc34a401780161d02006c81d001a22ac1a580610ba1003640e800d076202b2006c00b176e0a5c603400b802e003400c805f001610f4572806b006500360058017103a049400d800c8033002c00b881d1cba019c004801f00f6) (ReplayFast.packedGroup 2 0x400180dd12fa03f40014001833a01b402e80008007029c0494001977a000c00080328007002c1068001903a000c002805f0036000401740058036207400080428007001c40e800b000a017c0018010800f002c40e80010012001c02f83b1074a2562003c009103a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22018 : (runProg 6 (evenMask 217) (s22018,get4 s22018 0) p22018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h104 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22018 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z5848 u112 112),Z989,Z989⟩,⟨(R u36 Z2047 36),Z6842,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3013 u90 90),(R Z7714 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5011 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1297,(R Z6144 u104 104),Z1297,Z1297⟩,⟨(R Z2236 u108 108),(R Z7094 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3226⟩,⟨⟨Z477,(R (R Z5231 u90 90) u112 112),Z477,Z477⟩,⟨Z1480,(R Z6360 u88 88),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z7225 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3579⟩,⟨⟨(R u79 Z746 79),(R Z5419 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z6630 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2782 102),(R (R Z7524 u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4915 u76 76),Z35,Z35⟩,⟨(R Z1072 u86 86),(R Z5942 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,(R Z6887 u88 88),Z2125,Z2125⟩,⟨Z3068,(R Z7753 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z291 102),(R Z5049 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1364,(R Z6198 u82 82),Z1364,Z1364⟩,⟨(R u44 Z2254 44),Z7126,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5314 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,Z6406,Z1507,Z1507⟩,⟨(R u113 Z2538 113),(R (R Z7274 u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3701⟩,⟨⟨(R u79 Z786 79),(R (R Z5538 u90 90) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1830 36),(R Z6704 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2849 127),(R (R Z7551 u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4945 u22 22) u76 76) u86 86),Z88,Z88⟩,⟨Z1187,Z6016,Z1187,Z1187⟩,⟨Z2146,(R Z6957 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z7828 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R Z5088 u90 90),Z349,Z349⟩,⟨Z1400,(R Z6238 u88 88),Z1400,Z1400⟩,⟨Z2345,(R Z7160 u116 116),Z2345,Z2345⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6536,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z7377 u104 104),Z2594,Z2594⟩,Z3814⟩,⟨⟨Z922,(R Z5604 u112 112),Z922,Z922⟩,⟨(R u102 Z1906 102),(R Z6752 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2912,(R Z7581 u104 104),Z2912,Z2912⟩,(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4973 u76 76) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1274,Z6094,Z1274,Z1274⟩,⟨Z2172,(R Z7043 u82 82),Z2172,Z2172⟩,Z3197⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1429,(R Z6282 u116 116),Z1429,Z1429⟩,⟨(R u102 Z2391 102),(R (R Z7203 u82 82) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3460⟩,⟨⟨Z714,(R (R Z5400 u22 22) u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6574 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7498 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3874⟩,⟨⟨Z972,Z5821,Z972,Z972⟩,⟨Z1977,(R Z6802 u88 88),Z1977,Z1977⟩,⟨Z2972,Z7642,Z2972,Z2972⟩,(R (R Z4796 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4892,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5855,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2083,(R Z6849 u104 104),Z2083,Z2083⟩,⟨(R Z3017 u90 90),(R Z7727 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z244,(R Z5033 u76 76),Z244,Z244⟩,⟨Z1301,(R Z6160 u116 116),Z1301,Z1301⟩,⟨Z2241,(R Z7104 u116 116),Z2241,Z2241⟩,(R u63 Z3234 63)⟩,⟨⟨Z483,Z5260,Z483,Z483⟩,⟨Z1490,(R Z6368 u88 88),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z7235 u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615⟩,⟨⟨(R u79 Z750 79),(R Z5460 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R Z6644 u104 104) u116 116),Z1817,Z1817⟩,⟨(R u102 Z2793 102),(R Z7529 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,(R Z5964 u82 82),Z1130,Z1130⟩,⟨Z2134,Z6899,Z2134,Z2134⟩,⟨Z3086,(R Z7763 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5053 u76 76) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1375,(R (R Z6206 u82 82) u104 104),Z1375,Z1375⟩,⟨(R u44 Z2258 44),Z7133,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3262 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,(R Z6438 u116 116),Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z7289 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),Z6713,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2859,(R (R Z7561 u88 88) u116 116),Z2859,Z2859⟩,(R Z4394 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z6034 u82 82),Z1191,Z1191⟩,⟨(R u44 Z2150 44),Z6991,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3153 127),(R Z7832 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z369,(R Z5168 u112 112),Z369,Z369⟩,⟨Z1405,Z6246,Z1405,Z1405⟩,⟨Z2352,Z7169,Z2352,Z2352⟩,Z3320⟩,⟨⟨Z688,(R (R Z5360 u22 22) u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7396 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3829⟩,⟨⟨Z951,Z5706,Z951,Z951⟩,⟨(R u102 Z1957 102),(R Z6763 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),Z7587,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4977 u76 76) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1283 u90 90),Z6112,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2182,(R Z7052 u82 82),Z2182,Z2182⟩,Z3211⟩,⟨⟨(R u65 Z440 65),(R (R Z5200 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6292,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2397 u112 112),(R (R Z7207 u82 82) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3488⟩,⟨⟨Z718,(R (R (R Z5404 u22 22) u86 86) u112 112),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6590 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7503 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3884⟩,⟨⟨Z976,Z5826,Z976,Z976⟩,⟨Z2016,Z6808,Z2016,Z2016⟩,⟨Z2984,(R Z7671 u104 104),Z2984,Z2984⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4898 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z5860,Z1038,Z1038⟩,⟨Z2104,(R Z6867 u104 104),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R Z7731 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5039 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1305,(R Z6170 u82 82),Z1305,Z1305⟩,⟨(R u44 Z2246 44),(R Z7111 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3250 127)⟩,⟨⟨Z503,Z5289,Z503,Z503⟩,⟨Z1496,(R (R Z6376 u88 88) u104 104),Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3635⟩,⟨⟨(R u79 Z754 79),Z5497,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1822 36),Z6658,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2814 63),(R Z7537 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4931 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,Z5990,Z1168,Z1168⟩,⟨(R u44 Z2138 44),(R Z6915 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3110,Z7768,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R Z6218 u82 82),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7142 u116 116),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R Z6482 u116 116),Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R Z7308 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6727,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2878,(R (R Z7565 u88 88) u116 116),Z2878,Z2878⟩,(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4960 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R Z6046 u88 88),Z1201,Z1201⟩,⟨Z2154,(R Z7031 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R Z7849 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z400 u88 88),Z5177,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1409,Z6256,Z1409,Z1409⟩,⟨Z2360,(R (R Z7174 u82 82) u88 88),Z2360,Z2360⟩,Z3376⟩,⟨⟨Z702,(R (R Z5370 u22 22) u86 86),Z702,Z702⟩,⟨Z1644,(R Z6558 u116 116),Z1644,Z1644⟩,⟨(R Z2645 u116 116),(R Z7407 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3845⟩,⟨⟨Z961,Z5741,Z961,Z961⟩,⟨(R u102 Z1968 102),(R Z6776 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),(R Z7616 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4988 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1289,Z6120,Z1289,Z1289⟩,⟨(R Z2186 u108 108),(R Z7084 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3217⟩,⟨⟨(R u65 Z449 65),(R (R Z5207 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6316,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3495⟩,⟨⟨Z722,(R (R Z5411 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1737 u38 38),Z6600,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R Z7511 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4018⟩,⟨⟨Z981,(R Z5834 u112 112),Z981,Z981⟩,⟨(R Z2028 u104 104),(R Z6826 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2991,(R Z7694 u116 116),Z2991,Z2991⟩,(R Z4823 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R Z5869 u112 112),Z1064,Z1064⟩,⟨Z2110,Z6880,Z2110,Z2110⟩,⟨(R u127 Z3057 127),(R Z7748 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z5044 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1341,(R (R Z6178 u82 82) u88 88),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7118,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z510 u90 90),(R Z5299 u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1501,(R Z6396 u88 88),Z1501,Z1501⟩,⟨(R u113 Z2534 113),(R Z7247 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3661⟩,⟨⟨(R u15 Z763 15),(R (R Z5517 u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6672,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u127 Z2840 127),(R (R Z7546 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1177 u88 88),Z6000,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z6951 u88 88),Z2142,Z2142⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7819 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5083 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1396,(R Z6228 u82 82),Z1396,Z1396⟩,⟨Z2338,(R (R Z7155 u104 104) u116 116),Z2338,Z2338⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),Z6500,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),Z7332,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3794⟩,⟨⟨(R Z887 u22 22),(R Z5578 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1896 u38 38),Z6746,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7575 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,(R Z4710 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4967 u76 76) u90 90),Z141,Z141⟩,⟨Z1248,Z6070,Z1248,Z1248⟩,⟨Z2168,(R (R Z7039 u82 82) u88 88),Z2168,Z2168⟩,Z3177⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5187 u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1413,(R Z6266 u104 104),Z1413,Z1413⟩,⟨(R Z2369 u38 38),(R (R Z7181 u82 82) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3415⟩,⟨⟨Z708,(R (R Z5394 u22 22) u86 86),Z708,Z708⟩,⟨Z1655,Z6566,Z1655,Z1655⟩,⟨(R u36 Z2667 36),(R Z7489 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3854⟩,⟨⟨Z967,Z5751,Z967,Z967⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6795 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z7631 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5006 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1293,Z6132,Z1293,Z1293⟩,⟨(R u44 Z2191 44),(R Z7089 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3222⟩,⟨⟨Z459,(R Z5222 u90 90),Z459,Z459⟩,⟨Z1470,Z6344,Z1470,Z1470⟩,⟨Z2478,(R Z7216 u82 82),Z2478,Z2478⟩,Z3536⟩,⟨⟨(R u79 Z742 79),(R (R Z5415 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1770 36),(R Z6618 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7519 u88 88) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨Z985,Z5840,Z985,Z985⟩,⟨(R u36 Z2037 36),Z6835,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3002,(R Z7702 u116 116),Z3002,Z3002⟩,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4888,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z990,(R Z5849 u112 112),Z990,Z990⟩,⟨(R u36 Z2048 36),Z6844,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3014 u90 90),(R (R Z7715 u104 104) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5029 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,Z6146,Z1298,Z1298⟩,⟨(R Z2237 u108 108),Z7095,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3227⟩,⟨⟨Z478,(R Z5234 u90 90),Z478,Z478⟩,⟨Z1481,(R Z6362 u88 88),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R Z7226 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3596⟩,⟨⟨(R u79 Z747 79),(R Z5420 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z6632 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),(R Z7525 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4916 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),Z5958,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2130,Z6891,Z2130,Z2130⟩,⟨Z3071,Z7755,Z3071,Z3071⟩⟩,⟨⟨(R Z294 u86 86),(R Z5050 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1369,(R Z6200 u82 82),Z1369,Z1369⟩,⟨(R u44 Z2255 44),Z7127,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5315 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6410,Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3704⟩,⟨⟨(R u79 Z787 79),(R Z5539 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1831 36),(R Z6706 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2850 127),(R Z7553 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1188,(R Z6018 u116 116),Z1188,Z1188⟩,⟨(R u44 Z2147 44),(R Z6985 u104 104),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),(R Z7829 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,(R (R Z5111 u90 90) u112 112),Z353,Z353⟩,⟨Z1401,(R Z6240 u88 88),Z1401,Z1401⟩,⟨Z2348,Z7162,Z2348,Z2348⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5349 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6538,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3816⟩,⟨⟨Z948,Z5605,Z948,Z948⟩,⟨Z1923,(R Z6753 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z7584,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z4974 u76 76) u90 90),Z173,Z173⟩,⟨Z1277,(R Z6102 u82 82),Z1277,Z1277⟩,⟨Z2179,(R (R Z7046 u82 82) u104 104),Z2179,Z2179⟩,Z3200⟩,⟨⟨(R u1 Z426 1),(R (R Z5195 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1438,(R Z6284 u116 116),Z1438,Z1438⟩,⟨(R u102 Z2392 102),(R (R Z7204 u82 82) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3463⟩,⟨⟨Z715,(R (R Z5401 u22 22) u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6576 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7499 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3875⟩,⟨⟨Z973,Z5823,Z973,Z973⟩,⟨Z1978,(R (R Z6803 u88 88) u116 116),Z1978,Z1978⟩,⟨Z2977,(R Z7645 u104 104),Z2977,Z2977⟩,(R (R Z4797 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4894 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5857 u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2084,(R Z6853 u116 116),Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7728,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,(R Z5035 u76 76),Z247,Z247⟩,⟨Z1302,Z6162,Z1302,Z1302⟩,⟨(R u44 Z2243 44),Z7105,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3247 63)⟩,⟨⟨Z484,(R Z5264 u112 112),Z484,Z484⟩,⟨Z1492,(R Z6370 u88 88),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z7236 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618⟩,⟨⟨(R u79 Z751 79),Z5461,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),(R Z6646 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u102 Z2796 102),(R Z7530 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R Z4117 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4923 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1153,Z5968,Z1153,Z1153⟩,⟨Z2135,(R (R Z6903 u82 82) u88 88),Z2135,Z2135⟩,⟨(R u44 Z3087 44),Z7765,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z5054 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,(R (R Z6208 u82 82) u104 104),Z1376,Z1376⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7134 u116 116),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u44 Z580 44),(R (R Z5324 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1519,(R Z6440 u116 116),Z1519,Z1519⟩,⟨(R u49 Z2545 49),(R (R Z7290 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5566 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6714 u82 82),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2871,(R Z7562 u88 88),Z2871,Z2871⟩,(R (R Z4406 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z6038,Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R Z7018 u104 104),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3154 127),(R Z7837 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z372,Z5169,Z372,Z372⟩,⟨Z1406,Z6248,Z1406,Z1406⟩,⟨Z2354,(R Z7170 u116 116),Z2354,Z2354⟩,Z3325⟩,⟨⟨Z689,(R (R Z5362 u22 22) u86 86),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6546,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7399 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3830⟩,⟨⟨Z952,(R Z5728 u112 112),Z952,Z952⟩,⟨(R u102 Z1958 102),(R Z6765 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2943 113),(R Z7602 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4978 u76 76) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1285 u90 90),(R Z6114 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2183 u108 108),(R Z7068 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3212⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5204 u22 22) u86 86) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1445 u76 76),(R Z6296 u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2401,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2401,Z2401⟩,Z3489⟩,⟨⟨Z719,(R (R Z5405 u22 22) u86 86),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6592 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z7505 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3885⟩,⟨⟨Z977,(R Z5828 u112 112),Z977,Z977⟩,⟨(R Z2024 u104 104),Z6816,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,(R Z7672 u104 104),Z2986,Z2986⟩,(R Z4818 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4899 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z5863 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,(R Z6868 u104 104),Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z7732,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5040 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1306,(R Z6172 u82 82),Z1306,Z1306⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7115 u116 116),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5292,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1497,(R Z6380 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2531 113),(R Z7244 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),(R Z5503 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6664 u116 116),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u63 Z2826 63),(R Z7538 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4191 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4933 u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z5994,Z1171,Z1171⟩,⟨(R u44 Z2139 44),(R Z6947 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7779 u104 104) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5076 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R Z6220 u82 82),Z1393,Z1393⟩,⟨Z2295,(R Z7149 u116 116),Z2295,Z2295⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R Z6484 u116 116),Z1542,Z1542⟩,⟨(R u49 Z2549 49),(R Z7310 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5573 u90 90) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z6731 u82 82),Z1885,Z1885⟩,⟨Z2880,(R Z7566 u88 88),Z2880,Z2880⟩,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4962 u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,Z6062,Z1202,Z1202⟩,⟨Z2155,Z7032,Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R Z7850 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z5179 u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1410,Z6260,Z1410,Z1410⟩,⟨Z2361,(R Z7175 u82 82),Z2361,Z2361⟩,Z3378⟩,⟨⟨Z703,(R (R Z5371 u22 22) u86 86),Z703,Z703⟩,⟨Z1645,(R Z6560 u116 116),Z1645,Z1645⟩,⟨(R u36 Z2655 36),(R Z7416 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3847⟩,⟨⟨Z964,(R Z5747 u112 112),Z964,Z964⟩,⟨(R u102 Z1969 102),Z6778,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),(R Z7617 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4781⟩⟩,⟨⟨⟨Z194,(R Z4989 u76 76),Z194,Z194⟩,⟨Z1290,Z6122,Z1290,Z1290⟩,⟨Z2187,(R Z7085 u88 88),Z2187,Z2187⟩,Z3218⟩,⟨⟨(R u65 Z450 65),Z5211,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,(R Z6322 u104 104),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7213 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3496⟩,⟨⟨Z723,(R (R (R Z5412 u22 22) u86 86) u112 112),Z723,Z723⟩,⟨(R u102 Z1755 102),(R Z6602 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2753,(R Z7512 u88 88),Z2753,Z2753⟩,(R Z4034 u112 112)⟩,⟨⟨Z982,Z5835,Z982,Z982⟩,⟨Z2029,Z6829,Z2029,Z2029⟩,⟨Z2992,Z7695,Z2992,Z2992⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4907 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R Z5870 u112 112),Z1065,Z1065⟩,⟨Z2112,(R Z6881 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3061 127),(R Z7750 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,(R Z5045 u76 76),Z284,Z284⟩,⟨Z1344,(R Z6190 u82 82),Z1344,Z1344⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7121 u104 104),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5304,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1503,(R Z6398 u88 88),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z7255 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3665⟩,⟨⟨(R u15 Z764 15),(R Z5518 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6692 u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u127 Z2841 127),(R (R Z7548 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R Z6002 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,(R (R Z6952 u88 88) u104 104),Z2143,Z2143⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7820 u104 104) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1397,(R Z6230 u82 82),Z1397,Z1397⟩,⟨Z2342,(R Z7156 u104 104),Z2342,Z2342⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6524 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),(R Z7340 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3797⟩,⟨⟨Z888,(R (R Z5581 u90 90) u112 112),Z888,Z888⟩,⟨(R u102 Z1899 102),(R Z6748 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7576,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R Z4714 u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z4968 u76 76) u90 90),Z158,Z158⟩,⟨Z1259,(R Z6074 u104 104),Z1259,Z1259⟩,⟨Z2169,(R Z7040 u82 82),Z2169,Z2169⟩,Z3194⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5189 u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1414,Z6270,Z1414,Z1414⟩,⟨(R u102 Z2382 102),(R (R Z7185 u82 82) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3417⟩,⟨⟨Z709,(R (R Z5397 u22 22) u86 86),Z709,Z709⟩,⟨(R Z1656 u88 88),Z6568,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2669,(R Z7490 u88 88),Z2669,Z2669⟩,Z3861⟩,⟨⟨Z969,Z5817,Z969,Z969⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6796 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2961,Z7632,Z2961,Z2961⟩,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5008 u76 76) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1294,Z6136,Z1294,Z1294⟩,⟨(R u44 Z2192 44),(R Z7091 u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3223⟩,⟨⟨Z471,(R Z5224 u90 90),Z471,Z471⟩,⟨Z1471,(R Z6350 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R (R Z7220 u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553⟩,⟨⟨(R u79 Z743 79),(R (R Z5416 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z6620 u116 116),Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7520 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨Z986,(R Z5843 u112 112),Z986,Z986⟩,⟨Z2038,(R Z6836 u116 116),Z2038,Z2038⟩,⟨Z3003,(R Z7705 u104 104),Z3003,Z3003⟩,Z4882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4890 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R Z5853 u112 112),Z1004,Z1004⟩,⟨(R u36 Z2049 36),(R Z6845 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3015 u90 90),(R Z7716 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5030 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,Z6148,Z1299,Z1299⟩,⟨(R Z2238 u108 108),Z7096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3228⟩,⟨⟨Z481,Z5239,Z481,Z481⟩,⟨Z1482,(R Z6364 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2524 49),(R Z7227 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R u79 Z748 79),(R Z5424 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z6638 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,(R Z7527 u88 88),Z2790,Z2790⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4917 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5960,Z1075,Z1075⟩,⟨Z2131,(R Z6894 u104 104),Z2131,Z2131⟩,⟨Z3075,(R Z7756 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z300,(R (R Z5051 u76 76) u112 112),Z300,Z300⟩,⟨Z1370,(R Z6202 u82 82),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7130 u104 104),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5316 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,Z6414,Z1512,Z1512⟩,⟨(R u49 Z2542 49),(R (R Z7276 u82 82) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3747⟩,⟨⟨(R u79 Z792 79),(R Z5540 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6708 u116 116),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u127 Z2852 127),(R (R Z7554 u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨Z113,(R (R (R Z4947 u22 22) u76 76) u86 86),Z113,Z113⟩,⟨Z1189,(R Z6020 u116 116),Z1189,Z1189⟩,⟨(R u44 Z2148 44),(R Z6989 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3151 127),(R (R Z7830 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z365,Z5135,Z365,Z365⟩,⟨Z1402,Z6242,Z1402,Z1402⟩,⟨Z2349,(R Z7167 u116 116),Z2349,Z2349⟩,(R Z3316 u112 112)⟩,⟨⟨Z671,(R (R Z5352 u22 22) u86 86),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6540,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7381 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3817⟩,⟨⟨Z949,Z5606,Z949,Z949⟩,⟨(R u102 Z1955 102),(R (R Z6757 u82 82) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),(R Z7585 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4975 u76 76) u90 90) u112 112),Z179,Z179⟩,⟨Z1280,(R Z6104 u82 82),Z1280,Z1280⟩,⟨Z2180,(R (R Z7050 u82 82) u116 116),Z2180,Z2180⟩,Z3208⟩,⟨⟨(R u65 Z434 65),(R (R Z5196 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6286,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2393,(R (R Z7205 u82 82) u88 88),Z2393,Z2393⟩,Z3464⟩,⟨⟨Z716,(R (R Z5402 u22 22) u86 86),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7500 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3880⟩,⟨⟨Z974,(R Z5824 u112 112),Z974,Z974⟩,⟨Z2002,(R Z6804 u88 88),Z2002,Z2002⟩,⟨Z2978,(R Z7649 u116 116),Z2978,Z2978⟩,(R (R Z4798 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5858 u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2095,(R Z6865 u104 104),Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z7729,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z5037 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1303,Z6164,Z1303,Z1303⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7106,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 Z3248 127)⟩,⟨⟨Z485,Z5265,Z485,Z485⟩,⟨Z1494,(R Z6372 u88 88),Z1494,Z1494⟩,⟨(R u113 Z2528 113),(R Z7237 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3620⟩,⟨⟨(R u79 Z752 79),Z5485,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6648 u104 104),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2801 u86 86),(R (R Z7532 u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4119 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4929 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,Z5970,Z1154,Z1154⟩,⟨Z2136,(R Z6907 u82 82),Z2136,Z2136⟩,⟨(R u44 Z3091 44),(R Z7766 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5055 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z6210 u82 82),Z1381,Z1381⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7136,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u44 Z581 44),(R (R Z5325 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1529,Z6454,Z1529,Z1529⟩,⟨(R u49 Z2546 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5568 u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6720,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2872,(R Z7563 u88 88),Z2872,Z2872⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,Z6040,Z1199,Z1199⟩,⟨(R u44 Z2152 44),(R (R Z7019 u104 104) u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3162 127),Z7839,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z380,Z5173,Z380,Z380⟩,⟨Z1407,Z6250,Z1407,Z1407⟩,⟨Z2355,(R Z7171 u116 116),Z2355,Z2355⟩,Z3345⟩,⟨⟨Z690,(R (R Z5366 u22 22) u86 86),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6548,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7401 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3842⟩,⟨⟨Z953,Z5729,Z953,Z953⟩,⟨(R u102 Z1960 102),Z6768,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),(R Z7612 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4980 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1286 u90 90),(R Z6116 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2184 u108 108),(R Z7082 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3214⟩,⟨⟨(R u65 Z446 65),(R (R Z5205 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6310,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7209 u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3491⟩,⟨⟨Z720,(R (R (R Z5408 u22 22) u86 86) u112 112),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6594,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7508 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3886⟩,⟨⟨Z979,(R Z5832 u112 112),Z979,Z979⟩,⟨(R Z2025 u104 104),Z6817,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2989,(R Z7685 u116 116),Z2989,Z2989⟩,(R Z4819 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4900 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R Z5864 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,Z6870,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z7734 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,(R Z5041 u76 76),Z275,Z275⟩,⟨Z1307,(R Z6174 u82 82),Z1307,Z1307⟩,⟨(R u44 Z2248 44),Z7116,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5294 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1499,(R Z6386 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R Z5504 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1824 36),Z6666,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2834 127),(R (R Z7539 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4934 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1174,Z5996,Z1174,Z1174⟩,⟨(R u44 Z2140 44),(R Z6948 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3119 u116 116),(R Z7799 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5077 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R (R Z6222 u82 82) u116 116),Z1394,Z1394⟩,⟨Z2300,(R Z7152 u104 104),Z2300,Z2300⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6490,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z7313 u88 88) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3773⟩,⟨⟨(R Z885 u22 22),(R Z5574 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1892 u38 38),(R Z6734 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7567,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4964 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,Z6066,Z1235,Z1235⟩,⟨Z2156,Z7033,Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R Z7852 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5183 u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,Z6262,Z1411,Z1411⟩,⟨Z2364,(R Z7176 u82 82),Z2364,Z2364⟩,Z3380⟩,⟨⟨Z704,(R (R Z5372 u22 22) u86 86),Z704,Z704⟩,⟨(R Z1653 u88 88),Z6562,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2664 36),(R Z7470 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3848⟩,⟨⟨Z965,(R Z5748 u112 112),Z965,Z965⟩,⟨(R u102 Z1970 102),(R Z6793 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),Z7629,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4995 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1291,Z6128,Z1291,Z1291⟩,⟨(R Z2188 u108 108),(R Z7086 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3220⟩,⟨⟨(R u65 Z452 65),(R Z5218 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z6336,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7214 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1756 102),(R Z6604 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2775 u22 22),(R (R Z7515 u88 88) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z4038⟩,⟨⟨Z983,Z5836,Z983,Z983⟩,⟨(R u36 Z2035 36),Z6830,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2994,Z7696,Z2994,Z2994⟩,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4913 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),Z5890,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2113,(R Z6882 u116 116),Z2113,Z2113⟩,⟨(R u127 Z3062 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z5046 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1355,(R Z6194 u82 82),Z1355,Z1355⟩,⟨(R u44 Z2252 44),Z7124,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z518 15),(R Z5307 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z6400 u88 88),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z7256 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3684⟩,⟨⟨(R u15 Z766 15),(R Z5519 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1828 36),Z6698,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2846 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1180 u88 88),(R Z6004 u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,(R Z6955 u88 88),Z2144,Z2144⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7822 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5085 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1398,(R Z6232 u82 82),Z1398,Z1398⟩,⟨Z2343,(R Z7157 u104 104),Z2343,Z2343⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6530,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R Z7346 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3810⟩,⟨⟨(R Z889 u22 22),(R (R Z5582 u90 90) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1900 102),(R (R Z6750 u82 82) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7577,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4971 u76 76) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1260,(R Z6090 u116 116),Z1260,Z1260⟩,⟨Z2170,(R Z7041 u82 82),Z2170,Z2170⟩,Z3195⟩,⟨⟨Z406,Z5191,Z406,Z406⟩,⟨Z1425,Z6272,Z1425,Z1425⟩,⟨(R u102 Z2383 102),(R Z7187 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3418⟩,⟨⟨Z710,(R (R Z5398 u22 22) u86 86),Z710,Z710⟩,⟨(R Z1657 u88 88),Z6570,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,(R Z7491 u88 88),Z2700,Z2700⟩,Z3866⟩,⟨⟨Z970,(R Z5819 u112 112),Z970,Z970⟩,⟨(R u102 Z1975 102),(R Z6797 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2965,(R Z7636 u104 104),Z2965,Z2965⟩,(R (R Z4792 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5009 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1295,Z6140,Z1295,Z1295⟩,⟨(R u44 Z2193 44),(R (R Z7092 u88 88) u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3224⟩,⟨⟨Z472,(R Z5228 u90 90),Z472,Z472⟩,⟨Z1478,(R Z6352 u88 88),Z1478,Z1478⟩,⟨(R u49 Z2510 49),(R Z7223 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3560⟩,⟨⟨(R u79 Z744 79),(R (R Z5417 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,Z6624,Z1810,Z1810⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7521 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,(R Z4062 u76 76)⟩,⟨⟨Z987,Z5846,Z987,Z987⟩,⟨Z2039,Z6839,Z2039,Z2039⟩,⟨Z3005,Z7711,Z3005,Z3005⟩,Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4891,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5854,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2050,Z6847,Z2050,Z2050⟩,⟨(R Z3016 u90 90),(R Z7717 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5032 u76 76) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,Z6156,Z1300,Z1300⟩,⟨(R Z2240 u108 108),(R Z7100 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3229⟩,⟨⟨Z482,(R Z5243 u112 112),Z482,Z482⟩,⟨Z1483,(R Z6366 u88 88),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614⟩,⟨⟨(R u79 Z749 79),(R Z5430 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R (R Z6642 u104 104) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),(R (R Z7528 u88 88) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4920 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5962 u82 82),Z1129,Z1129⟩,⟨Z2133,(R Z6898 u116 116),Z2133,Z2133⟩,⟨(R u44 Z3085 44),Z7758,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z5052 u76 76) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1371,(R Z6204 u82 82),Z1371,Z1371⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7131,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5320 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,Z6416,Z1513,Z1513⟩,⟨(R u49 Z2543 49),(R (R Z7277 u82 82) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5562 u90 90) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6710,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2855,(R Z7556 u88 88),Z2855,Z2855⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z6026,Z1190,Z1190⟩,⟨(R u44 Z2149 44),Z6990,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3152 127),(R (R Z7831 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,Z5145,Z366,Z366⟩,⟨Z1404,Z6244,Z1404,Z1404⟩,⟨Z2351,Z7168,Z2351,Z2351⟩,Z3317⟩,⟨⟨Z682,(R (R (R Z5359 u22 22) u86 86) u112 112),Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6542 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7382 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3823⟩,⟨⟨Z950,Z5660,Z950,Z950⟩,⟨(R u102 Z1956 102),(R (R Z6761 u82 82) u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2932 49),Z7586,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4768 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4976 u76 76) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1282 u90 90),Z6106,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,(R Z7051 u82 82),Z2181,Z2181⟩,Z3210⟩,⟨⟨(R u65 Z437 65),(R (R Z5197 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6290,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2394 102),(R (R Z7206 u82 82) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3465⟩,⟨⟨Z717,(R (R Z5403 u22 22) u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7501 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3881⟩,⟨⟨Z975,Z5825,Z975,Z975⟩,⟨Z2015,(R Z6805 u88 88),Z2015,Z2015⟩,⟨Z2981,(R (R Z7670 u104 104) u116 116),Z2981,Z2981⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5859 u112 112),Z1023,Z1023⟩,⟨Z2096,(R (R Z6866 u104 104) u116 116),Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z7730 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5038 u76 76) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1304,Z6166,Z1304,Z1304⟩,⟨(R u44 Z2245 44),Z7107,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3249 127)⟩,⟨⟨Z492,(R Z5288 u112 112),Z492,Z492⟩,⟨Z1495,(R (R Z6374 u88 88) u104 104),Z1495,Z1495⟩,⟨(R u113 Z2529 113),(R Z7238 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3632⟩,⟨⟨(R u79 Z753 79),(R Z5495 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1821 36),(R Z6650 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2806,(R (R Z7536 u88 88) u116 116),Z2806,Z2806⟩,(R (R Z4189 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4930 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z5974 u88 88),Z1167,Z1167⟩,⟨(R u44 Z2137 44),(R (R Z6914 u82 82) u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3101,(R Z7767 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z328 79),(R Z5056 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,(R Z6212 u82 82),Z1390,Z1390⟩,⟨(R u44 Z2261 44),(R Z7138 u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5326 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,Z6460,Z1530,Z1530⟩,⟨(R u49 Z2547 49),(R Z7292 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1837 36),Z6721,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2875,(R (R Z7564 u88 88) u116 116),Z2875,Z2875⟩,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4959 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z6042,Z1200,Z1200⟩,⟨Z2153,(R Z7020 u104 104),Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z7841 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z390,(R Z5174 u112 112),Z390,Z390⟩,⟨Z1408,Z6254,Z1408,Z1408⟩,⟨Z2358,Z7172,Z2358,Z2358⟩,Z3375⟩,⟨⟨Z691,(R (R (R Z5369 u22 22) u86 86) u112 112),Z691,Z691⟩,⟨Z1629,Z6556,Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3843⟩,⟨⟨Z960,(R Z5739 u112 112),Z960,Z960⟩,⟨(R u102 Z1967 102),(R Z6772 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4776⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4987 u76 76) u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1287,Z6118,Z1287,Z1287⟩,⟨(R Z2185 u108 108),(R Z7083 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3216⟩,⟨⟨(R u65 Z447 65),(R (R Z5206 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6314,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7211 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3493⟩,⟨⟨Z721,(R (R Z5409 u22 22) u86 86),Z721,Z721⟩,⟨Z1712,Z6596,Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z980,(R Z5833 u112 112),Z980,Z980⟩,⟨(R Z2027 u104 104),(R Z6822 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2990,Z7688,Z2990,Z2990⟩,(R (R Z4822 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4902,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R Z5865 u112 112),Z1063,Z1063⟩,⟨Z2108,Z6873,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z7738 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z5043 u76 76) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1308,(R Z6176 u82 82),Z1308,Z1308⟩,⟨(R u44 Z2249 44),Z7117,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5295,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1500,(R (R Z6390 u88 88) u116 116),Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z7246 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3641⟩,⟨⟨(R u15 Z762 15),(R Z5510 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1825 36),Z6670,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2837 127),(R (R Z7543 u88 88) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),Z5998,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,(R Z6949 u88 88),Z2141,Z2141⟩,⟨(R Z3120 u108 108),(R (R Z7800 u104 104) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5081 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,(R (R Z6224 u82 82) u116 116),Z1395,Z1395⟩,⟨Z2326,(R Z7154 u104 104),Z2326,Z2326⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6494,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),(R (R Z7317 u88 88) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3774⟩,⟨⟨(R Z886 u22 22),(R (R Z5577 u90 90) u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1894 u38 38),Z6738,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7571 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4966 u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,Z6068,Z1236,Z1236⟩,⟨Z2167,(R Z7034 u116 116),Z2167,Z2167⟩,Z3175⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5186,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1412,Z6264,Z1412,Z1412⟩,⟨Z2367,(R Z7177 u82 82),Z2367,Z2367⟩,Z3412⟩,⟨⟨Z705,(R (R (R Z5393 u22 22) u86 86) u112 112),Z705,Z705⟩,⟨(R Z1654 u88 88),Z6564,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u36 Z2666 36),(R (R Z7471 u104 104) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3849⟩,⟨⟨Z966,Z5750,Z966,Z966⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6794 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z7630 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4785 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5005 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1292,Z6130,Z1292,Z1292⟩,⟨Z2189,(R (R Z7088 u88 88) u104 104),Z2189,Z2189⟩,Z3221⟩,⟨⟨Z455,Z5219,Z455,Z455⟩,⟨Z1467,(R Z6338 u116 116),Z1467,Z1467⟩,⟨(R u44 Z2465 44),(R Z7215 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3524⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),Z6608,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7518 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,(R Z4054 u76 76)⟩,⟨⟨Z984,(R Z5839 u112 112),Z984,Z984⟩,⟨(R u36 Z2036 36),(R Z6832 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2997,(R Z7698 u104 104),Z2997,Z2997⟩,(R Z4879 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4914 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z5918,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2119,(R Z6884 u82 82),Z2119,Z2119⟩,⟨(R u127 Z3063 127),(R Z7752 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z5047 u76 76) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1356,(R Z6196 u82 82),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7125 u116 116),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,Z6402,Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3697⟩,⟨⟨(R u15 Z768 15),(R Z5535 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6702 u116 116),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u127 Z2847 127),(R (R Z7550 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,Z6008,Z1181,Z1181⟩,⟨Z2145,(R (R Z6956 u88 88) u116 116),Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R (R Z7827 u104 104) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5087 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1399,Z6234,Z1399,Z1399⟩,⟨Z2344,Z7159,Z2344,Z2344⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5341 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6534,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7350 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3813⟩,⟨⟨Z917,(R (R Z5583 u90 90) u112 112),Z917,Z917⟩,⟨(R u102 Z1901 102),(R Z6751 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7578,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z4721⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4972 u76 76) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1273,(R Z6092 u116 116),Z1273,Z1273⟩,⟨Z2171,(R Z7042 u82 82),Z2171,Z2171⟩,Z3196⟩,⟨⟨(R u1 Z414 1),(R (R Z5193 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,Z6280,Z1427,Z1427⟩,⟨Z2384,(R (R Z7202 u82 82) u88 88),Z2384,Z2384⟩,Z3420⟩,⟨⟨Z711,(R (R (R Z5399 u22 22) u86 86) u112 112),Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7494 u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3873⟩,⟨⟨Z971,Z5820,Z971,Z971⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6799 u88 88) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2968,(R Z7640 u116 116),Z2968,Z2968⟩,(R (R (R Z4795 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5010 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,(R Z6142 u104 104),Z1296,Z1296⟩,⟨Z2229,(R Z7093 u88 88),Z2229,Z2229⟩,Z3225⟩,⟨⟨Z475,(R Z5230 u90 90),Z475,Z475⟩,⟨Z1479,(R Z6356 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩,⟨⟨(R u79 Z745 79),(R Z5418 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1811,Z6628,Z1811,Z1811⟩,⟨Z2781,(R Z7522 u88 88),Z2781,Z2781⟩,(R Z4098 u76 76)⟩,⟨⟨Z988,(R Z5847 u112 112),Z988,Z988⟩,⟨Z2040,(R Z6841 u104 104),Z2040,Z2040⟩,⟨Z3008,(R Z7712 u104 104),Z3008,Z3008⟩,(R Z4885 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22018 ok22018)
