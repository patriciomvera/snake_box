import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 129749620490296) (lf 57349)) (node (lf 2214830097) (lf 138551888470140) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 117659824472116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 8117197971152999383048) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174032212100) (lf 3506557) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452175) (lf 117657408552976) (lf 11745452175) (lf 11745452175)) (node (lf 5973401625) (lf 112163608428588) (lf 5973401625) (lf 5973401625)) (node (lf 7986798647) (lf 972854491232010252) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 13087506460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252212596902) (lf 14362001432) (lf 135252212596902) (lf 135252212596902)) (node (lf 121510733389981) (lf 1117004871196672076) (lf 121510733389981) (lf 121510733389981)) (node (lf 1139548161054703836) (lf 7748524305053594992660) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338296188937) (lf 119857706909740) (lf 31338296188937) (lf 31338296188937)) (node (lf 8486466154191170060422) (lf 1008892084880769052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 76972189941772) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 9003001990056021557284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204359) (lf 3391835) (lf 120959835799626) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1135020366734786638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 101553901350691461298487312) (lf 113262180548666) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129722695761) (lf 115457848393736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 878287698908119056) (lf 10403029131) (lf 10403029131)) (node (lf 30240126951443) (lf 7600869285471334072336) (lf 30240126951443) (lf 30240126951443)) (node (lf 1117015867454570696) (lf 1117010363385823276) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 70926621122617) (lf 945832893065330700) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957909034) (lf 963869282075574296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778319) (lf 1117015866312949856) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 9003074038853966594068) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 10537361547) (lf 10537361547)) (node (lf 99740291233316286277107722) (lf 7896125283639350624284) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1621361844068098148) (lf 14966669354) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375405) (lf 11408965674) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 14496366680) (lf 9463472261)) (node (lf 819750800901554310) (lf 1117015865977405536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852499027) (lf 117661435084876) (lf 7852499027) (lf 7852499027)) (node (lf 16577880243) (lf 6272631652368769122316) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000833945388945089052676) (lf 927848735286345744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579221) (lf 1080973871396290576) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855771) (lf 1080973873812209716) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 8707601874500905631764) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980074677) (lf 1008918473160097816) (lf 16980074677) (lf 16980074677)) (node (lf 876647) (lf 9150666036628746534988) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 97867541135396) (lf 3482023) (lf 3482023))) (node (node (lf 10478164982626875768844) (lf 878304194132918326) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928820162635) (lf 9298167905236374257692) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 655423) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 1062942977796407338) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 8707854105766852788298) (lf 13355786375)) (node (lf 1053944578863022218) (lf 1116971880478343184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415315) (lf 123159932829786) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641320629) (lf 765688906225369100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918820095354028164) (lf 107214061027352) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443154597) (lf 9150666003643397701648) (lf 16443154597) (lf 16443154597)) (node (lf 51133398229021) (lf 8855446060660679245876) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 81369229623316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910035) (lf 16644333688) (lf 1677910035) (lf 1677910035)) (node (lf 1728707) (lf 95667980976156) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 9298239994716249522262) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 115459727441956) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 1008913531397734458) (lf 221207) (lf 221207)) (node (lf 129756131049612) (lf 98967723868206) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057873101) (lf 1004421477447696454) (lf 132507057873101) (lf 132507057873101)) (node (lf 3227975) (lf 655416) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3195219) (lf 1098997064119550008) (lf 548869)) (node (lf 6509830161) (lf 1008918477656555596) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434573) (lf 136351522422836) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 666607515399782408) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576454) (lf 3408255) (lf 109960827576454) (lf 109960827576454)) (node (lf 96218744414351) (lf 136349106503696) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967257) (lf 131954818023468) (lf 8120967257) (lf 8120967257)) (node (lf 16712130775) (lf 1098955282677432332) (lf 16712130775) (lf 16712130775))) (node (node (lf 44532435656717) (lf 810737553593761820) (lf 44532435656717) (lf 44532435656717)) (node (lf 31339772813337) (lf 16643981336) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 1008919579651211342) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252196339615170568) (lf 131954482479148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 118760746303624) (lf 7896017197248293535772) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911015) (lf 14966489108) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8707628905994274553894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3318163) (lf 14093533264) (lf 1335435)) (node (lf 98967120789636) (lf 1008923977362178134) (lf 98967120789636) (lf 98967120789636)) (node (lf 5839151123) (lf 131953878499386) (lf 5839151123) (lf 5839151123)) (node (lf 13577380161132323209296) (lf 1062924286098538504) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 8855247882485865283600) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694859) (lf 1117015860944044076) (lf 67626072694859) (lf 67626072694859)) (node (lf 66527500640313) (lf 1098955282677628940) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 14161191059) (lf 14161191059)) (node (lf 12550824091) (lf 1135006070465789976) (lf 12550824091) (lf 12550824091)) (node (lf 1827023) (lf 1135043458961997944) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 8707610890496253411364) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 918833290969448500) (lf 14698111123) (lf 14698111123)) (node (lf 113813212455051) (lf 8043708243428550230044) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 1062947375842844722) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1062942977796014122) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 129757136912476) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1117024662070427760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241853461) (lf 136353133035596) (lf 6241853461) (lf 6241853461)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098436) (lf 981891930814890000) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64324987412501) (lf 8265060158517142978576) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 8265060178308352278580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 765693304271880212) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465157) (lf 1638595) (lf 29139004465157) (lf 29139004465157)) (node (lf 2072733) (lf 963883575726948376) (lf 2072733) (lf 2072733)) (node (lf 1925349) (lf 8265123242996786741326) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 11006312484) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 963877534855512118) (lf 10537361549) (lf 10537361549)) (node (lf 59928551710733) (lf 12080021548) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930661) (lf 14966997074) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178809) (lf 972875381952938034) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 1098997064119550032) (lf 13355901063)) (node (lf 59926403964941) (lf 7600761199080276983824) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415255) (lf 131956428636256) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205941) (lf 7969759128750899150860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154255887) (lf 13423370264) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 810733698323546136) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 1080973873946427446) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 81370840236052) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5838659603) (lf 98966985670700) (lf 5838659603) (lf 5838659603)) (node (lf 12027736546106338197510) (lf 13423050780) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 9150666047623862812768) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 129753378816036) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 112163609141324) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 113261375242286) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 122609640030288) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162443) (lf 852024) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 13288210502) (lf 548875)) (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 113261912113206) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 738665109437841416) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 1071952929991475342) (lf 918813493921415184) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691900407449987498008) (lf 981896874993221676) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 118756651761676) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 878304192388087836) (lf 9731956877) (lf 9731956877)) (node (lf 1405154423445291032) (lf 112155286667288) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1135030266232520860) (lf 1008923977697722454) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 1062930883168305172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 878304193596047406) (lf 1946378259) (lf 1946378259)) (node (lf 1663051) (lf 7600896313666168111132) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 1099000914557960212) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326245) (lf 1062940778772758566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 15838576720) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1008926174237950042) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1089990970954113218) (lf 13826064462) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 6051198665889813790732) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 878300893047848976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 7527109330774125920272) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 8264961099116549947444) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 1062926485121990668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 1597484) (lf 14161240211) (lf 14161240211)) (node (lf 16845856923) (lf 117661166649368) (lf 16845856923) (lf 16845856923)) (node (lf 106390194929471084095537184) (lf 8043744298613848326220) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 7305676355290286866468) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 963869287243235380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 8855401011470265925660) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 122609103093816) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 11409358890) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 134156257230956) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 702640708586242064) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1531287651155116052) (lf 131955220676686) (lf 1531287651155116052) (lf 1531287651155116052)) (node (lf 8389599349) (lf 738667311682322444) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321394720901) (lf 1134996725959720976) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 7896134284241535614992) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321755) (lf 8043708256622689763380) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 97866467393556) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626117) (lf 13826023502) (lf 99516339626117) (lf 99516339626117)) (node (lf 516151) (lf 1080981565829988376) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 9298167932724164952142) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 972867685371543588) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1080971125167358006) (lf 121506572181645) (lf 121506572181645)) (node (lf 59929625468941) (lf 13690830892) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792429613) (lf 14967079004) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 129754318340146) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 9003074076237361938520) (lf 13745036271623)) (node (lf 1351139264859291660) (lf 9664036880) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 801717703244398604) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956871) (lf 117658683621400) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 360472) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 918844287629230138) (lf 8389369933) (lf 8389369933)) (node (lf 16980599029) (lf 9932767252) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 107214866432044) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 119857237147676) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693605) (lf 1826879) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 9002920925262728740900) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 117661167542358) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 131953073193006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152652) (lf 1062964968028889170) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342667) (lf 108857020432440) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 134153707094086) (lf 1204357)) (node (lf 1400995) (lf 1008919579315667022) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 136351656640566) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 9127264264) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 119859854393379) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 6715425569931664982032) (lf 1974417) (lf 1974417)) (node (lf 136904298930377) (lf 1008919572671741996) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 134149814779916) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 927848736091652124) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 136347495268376) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1080983770759037018) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 8707836061681529323540) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 963877534318641198) (lf 3959644179) (lf 3959644179)) (node (lf 58829174300683) (lf 1008916278163537948) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196226605860044900) (lf 1004421475165995044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 129753513033766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 14093713490) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1135026965952036954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 16107765872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 81373255860236) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 878304191582781456) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061900174174208146) (lf 927851484065415184) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 918844287226576948) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712106200) (lf 90169885884436) (lf 16712106200) (lf 16712106200))) (node (node (lf 15944596496403) (lf 13087703092) (lf 15944596496403) (lf 15944596496403)) (node (lf 1532085) (lf 136352864600088) (lf 1532085) (lf 1532085)) (node (lf 15101313244) (lf 9298140910026889052236) (lf 15101313244) (lf 15101313244)) (node (lf 3293443) (lf 765702103586127908) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 1008905283517022260) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058123378647646346) (lf 8855419025868775440412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 13288333382) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 990885382684540970) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 945866977925791818) (lf 4765048839)) (node (lf 129204361715851) (lf 918813493921251344) (lf 129204361715851) (lf 129204361715851)) (node (lf 103366625961301253300994070) (lf 123159664394326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 91268860657676) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 702640716170477700) (lf 1335320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154611) (lf 9298086833846011674640) (lf 16443154611) (lf 16443154611)) (node (lf 6241869901) (lf 8855401024664405458996) (lf 6241869901) (lf 6241869901)) (node (lf 9298289549712696230074) (lf 9002812830075578630164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966046916740) (lf 15033720928) (lf 98966046916740) (lf 98966046916740)) (node (lf 614467) (lf 1117015860944044056) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 8855419057754612645974) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1098968476816965668) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 927848738104918074) (lf 270363) (lf 270363)) (node (lf 130305886871693) (lf 15033172012) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630434348) (lf 15839518828) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3350935) (lf 945853783786258482) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496839159814) (lf 3391869) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11142328850567594852390) (lf 102264245534736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 981883680853491756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 9395699724) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 123158389325848) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 12482723864) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977997) (lf 963882483865796684) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664527069) (lf 9932963860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759301653) (lf 112163272884268) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393151111) (lf 138548935098396) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 1004421473286946824) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 972867686445547556) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 123158725681248) (lf 1826967) (lf 1826967)) (node (lf 131405532717199) (lf 102266661453876) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 111057654333496) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 134148203872312) (lf 90117)) (node (lf 6509830173) (lf 927853686511222860) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998018190) (lf 119858847760436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 3539325) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 119856431841296) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 117661166649388) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 990868890009927692) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 89620667007004) (lf 1187857) (lf 1187857)) (node (lf 135252212596886) (lf 14630469656) (lf 135252212596886) (lf 135252212596886)) (node (lf 139103053766813) (lf 1135019269706186828) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 8707754996888236507156) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 119859854393388) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486466157489704943750) (lf 6715425576528734748700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798663) (lf 1004392886789505044) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 1062939679261524004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3473755) (lf 13556842570) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1135020368882270286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12396716473473078771728) (lf 117660227125306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991999184976) (lf 118756383326216) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 7896017190651223769104) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354476007624) (lf 1008926169741606956) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528306077785) (lf 990868890010124300) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 981883680853491736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 1135030264822464608) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 6272640672762163413028) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 878301994975412276) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233317385788735498) (lf 8265060165114212745244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1062972119015325738) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 93463857528874) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 129756868477016) (lf 10000343173)) (node (lf 1035927981531652258) (lf 1135030262339436640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241804309) (lf 119860458373196) (lf 6241804309) (lf 6241804309)) (node (lf 16846315731) (lf 6567779557548658819084) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000834017446539126980612) (lf 963859940119330832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864371) (lf 1117002668415320080) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407790235) (lf 1135017069340753972) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332411) (lf 9002749779680795328532) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946361877) (lf 1638435) (lf 1946361877) (lf 1946361877)) (node (lf 16980074653) (lf 1080976068271767576) (lf 16980074653) (lf 16980074653)) (node (lf 942183) (lf 9298276018015710412876) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 7305712384087305895972) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 109964250497078) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921869) (lf 9298239962830412316700) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 778320) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9003074050948594499626) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 990907372917112912) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 85771570872336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748119) (lf 131956025983066) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 93467883945996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918820095555379332) (lf 107214463729688) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443154581) (lf 9298239956233342550032) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605853) (lf 918844287360794678) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619436) (lf 945837291111645204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677910023) (lf 16644595832) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 98966515908636) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 9298276023513268551766) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 118758262374436) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 1062970472097464460) (lf 100067235512366) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 1099000917913403462) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260743) (lf 14093533240) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3277139) (lf 129749620686904) (lf 90119)) (node (lf 1335331) (lf 1008918479804039244) (lf 1335331) (lf 1335331)) (node (lf 44535523155985) (lf 138550545711156) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 81372987424776) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960827576452) (lf 3441023) (lf 109960827576452) (lf 109960827576452)) (node (lf 131403384971431) (lf 138548129792016) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288921) (lf 138551887888428) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 111060070252556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 16912449560) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053652125) (lf 1080977173689270350) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007727) (lf 9002920916466635718676) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 138549404860460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 13490503816) (lf 8043591149838238384156) (lf 13490503816) (lf 13490503816)) (node (lf 16577781959) (lf 1004421474092253204) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 11140530214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3375457) (lf 14496235600) (lf 1597579)) (node (lf 125356406513826) (lf 1080981571400237142) (lf 125356406513826) (lf 125356406513826)) (node (lf 7718264915) (lf 136351925076026) (lf 7718264915) (lf 7718264915)) (node (lf 16175194349) (lf 8707836055084459556872) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 810727101253836816) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 9297969740255699828752) (lf 100617462112403) (lf 100617462112403)) (node (lf 104575551798932480008470554) (lf 1135030259721961516) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950943320) (lf 8707836057283482812428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 360483) (lf 12013723795) (lf 12013723795)) (node (lf 16845856947) (lf 109963377033240) (lf 16845856947) (lf 16845856947)) (node (lf 1843297) (lf 8265069198701746569292) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 6567806592340562624548) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 918841538447507508) (lf 12550627467) (lf 12550627467)) (node (lf 120410282221707) (lf 8265069172313467502620) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 516152) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1098971775351849002) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 134155183489116) (lf 11074183301)) (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 7852466197) (lf 138552156323916) (lf 7852466197) (lf 7852466197)) (node (lf 8121131123) (lf 738667310071709708) (lf 8121131123) (lf 8121131123))) (node (node (lf 86321394720907) (lf 1008895936393117712) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 8855355968876922372112) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 8855355988668131672116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 93468420816916) (lf 16980599019) (lf 16980599019))) (node (node (lf 3557007381) (lf 13691543628) (lf 3557007381) (lf 3557007381)) (node (lf 16980025501) (lf 1008919572671741976) (lf 16980025501) (lf 16980025501)) (node (lf 1990885) (lf 9298140911126400680014) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 891802890870915108) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 981891933365026870) (lf 121506572230797) (lf 121506572230797)) (node (lf 59929625501773) (lf 12214255660) (lf 59929625501773) (lf 59929625501773)) (node (lf 68727060930637) (lf 14496292952) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211577) (lf 1062947375842525234) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 1062970465587003472) (lf 13356032135)) (node (lf 59926403915789) (lf 8043483056850111528976) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 136354475212896) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 8117333081340843999244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 112161125400600) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 918820090991050776) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 8265060179407863906358) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025498824900700) (lf 1062930883168108564) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838921751) (lf 98960543219756) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504384708614) (lf 112160655638556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 134151425392676) (lf 3490073) (lf 3490073))) (node (node (lf 778263) (lf 112163609403468) (lf 778263) (lf 778263)) (node (lf 44535523139655) (lf 117659421818926) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590605) (lf 122610311200848) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195211) (lf 15838576696) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 115462009143366) (lf 77978150488493595035746308)) (node (lf 417827) (lf 981897979403911246) (lf 417827) (lf 417827)) (node (lf 62128917192781) (lf 117659958689846) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 8707601867903835865096) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 89619861889040) (lf 2885787659) (lf 2885787659)) (node (lf 1433745) (lf 927820693310373904) (lf 1433745) (lf 1433745)) (node (lf 123709622509769) (lf 1008918473160097836) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 120955675049996) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 109964250284060) (lf 9731956873) (lf 9731956873)) (node (lf 1405189058262908980) (lf 117653515894808) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9298167940976811278492) (lf 1117010368754810966) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056439) (lf 1098959680724140052) (lf 2056439) (lf 2056439))) (node (node (lf 1946378251) (lf 109964250431534) (lf 1946378251) (lf 1946378251)) (node (lf 50033081294923) (lf 918844285615964188) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 122606552809508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 11140726822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3490145) (lf 16375513168) (lf 1089541)) (node (lf 1368103) (lf 1008926176385433690) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 14362935382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 6272559594774731063308) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 7600896307069098344464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 8855256909476329340980) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712122612) (lf 9003074034455920082956) (lf 16712122612) (lf 16712122612))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 119860189937688) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 8265105227498765598796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 765702101975515172) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 963877534721294388) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456770) (lf 9150548916650155622428) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 6375997496) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 129753781469226) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 945864778902536262) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 9663873040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 136353267253326) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112709673787525) (lf 1135014318145765392) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716797751741530132) (lf 8265069165716397735952) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555817037) (lf 8265069185507607035956) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 7305712375291212873748) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 14362632278) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 1117010363385823256) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 9150666037728258162766) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 990882084149461028) (lf 3293453) (lf 3293453))) (node (node (lf 14832345237) (lf 1135014320695902262) (lf 14832345237) (lf 14832345237)) (node (lf 100344827939109294114947084) (lf 13825065004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 852063) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473723) (lf 134152364916786) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9003074078436385194076) (lf 9739988966106397196292)) (node (lf 1351139264859242508) (lf 95667175669776) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8191327264458147414166) (lf 138555109113976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 97865930522636) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 117660831105048) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 11677319192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 9150666026733141884986) (lf 6241755165) (lf 6241755165)) (node (lf 139105067180253) (lf 115458653700116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 13423108140) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 123155772080156) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 122604673761288) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 990882084149657636) (lf 3440925) (lf 3440925))) (node (node (lf 1269903) (lf 119860190535770) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 136351119769646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416012) (lf 1099000918718709842) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391821) (lf 108858631045176) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 13556645962) (lf 1335429)) (node (lf 1466531) (lf 1080977167783411747) (lf 1466531) (lf 1466531)) (node (lf 12396716473473078771788) (lf 138550679928886) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1974385) (lf 1062924286098341896) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 123156241842243) (lf 5033385995) (lf 5033385995)) (node (lf 16107552912) (lf 6862999522521609830416) (lf 16107552912) (lf 16107552912)) (node (lf 123159866687688) (lf 1080977167783411756) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440393833) (lf 8707754992490189996044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 138546786959384) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 1117012567778066522) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 9002983966861419020308) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 981891932828155950) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385855918146) (lf 1080973872201596956) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1621357445551800420) (lf 11140849702) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162411) (lf 134151559610406) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 129756465823826) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1080987066810892384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241853523) (lf 16644636792) (lf 6241853523) (lf 6241853523)) (node (lf 16443662547) (lf 8117234002149041668108) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 109964250185744) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 963880281084444688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 927851486481334324) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 7305649324896429572116) (lf 2056315) (lf 2056315))) (node (node (lf 1677893651) (lf 12215148598) (lf 1677893651) (lf 1677893651)) (node (lf 1532061) (lf 138551887888408) (lf 1532061) (lf 1532061)) (node (lf 15101313240) (lf 8855446073854818779212) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 8707628904894762926116) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 1008913530995081268) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058124478159274122) (lf 9298140883638609985564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 14966898758) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 1062942977796210730) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 990902974870585418) (lf 9597689991)) (node (lf 837765199679471754) (lf 927820693310210064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 103367511432038939215151126) (lf 131955757547606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 747674509326467084) (lf 8389566517) (lf 8389566517))) (node (node (lf 7526974222789667537028) (lf 1597464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573477) (lf 8855446040869469945872) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369947) (lf 8265123228703135580212) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 9932570644) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 680003) (lf 1117024657037197336) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 9150566962934502342742) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 108862657576996) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 963877535123947578) (lf 270359) (lf 270359)) (node (lf 130306960629901) (lf 16107044908) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 16375513151) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3547567) (lf 1098976173398556722) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188963496839159812) (lf 3416479) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11142328850567594852366) (lf 13422952464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 1008905279020367916) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 891789696731381772) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 136352529055768) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 1638424) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218715) (lf 981896882375311436) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549869) (lf 129752305074196) (lf 16980549869) (lf 16980549869))) (node (node (lf 31337759301641) (lf 113260637044780) (lf 31337759301641) (lf 31337759301641)) (node (lf 8486466157489772093634) (lf 810733698323677212) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134156258156708) (lf 1004384090159480844) (lf 134156258156708) (lf 134156258156708)) (node (lf 3359007) (lf 8707836070477622345764) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 131954818703472) (lf 1826959) (lf 1826959)) (node (lf 131405532684431) (lf 13423247412) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 6272523563778688778248) (lf 7584211051) (lf 7584211051)) (node (lf 3490127) (lf 1062960569982206008) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 118754235842616) (lf 155653)) (node (lf 2214797329) (lf 963882483530252364) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 123157382692916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 6051198663690790535176) (lf 7449731119) (lf 7449731119))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 123154966773776) (lf 11745419407) (lf 11745419407)) (node (lf 53332287348761) (lf 119860189937708) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 76972793724940) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361898505) (lf 107212853051420) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252212498582) (lf 15033171992) (lf 135252212498582) (lf 135252212498582)) (node (lf 139103322218701) (lf 963883583377424462) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056887) (lf 9002902902068126203924) (lf 1056887) (lf 1056887))) (node (node (lf 84628054144109948558278664) (lf 123156241842220) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 119310502125705) (lf 900818891990007836) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 122605479067668) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 1098968476817358884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3490139) (lf 129755928952906) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 981902379597906006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728595) (lf 119859250413626) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 129751499767816) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 8043591143241168617488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 1117012562409111596) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 76972793921548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 1080971123422527516) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1008905279020367896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827035) (lf 1117024662405972080) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 6567788577942053109796) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 837768497676632116) (lf 14698127515) (lf 14698127515)) (node (lf 120410416455883) (lf 9298077833243826683932) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 11946156082) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 972870983906426922) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 134154915053656) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1135030264486920288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852417045) (lf 123158993305676) (lf 7852417045) (lf 7852417045)) (node (lf 16846315699) (lf 738667308461096972) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017453136398098442) (lf 963877532305375248) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 29140480991253) (lf 1135017066924834832) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 7896125296833490157620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 91269397528596) (lf 8255266875) (lf 8255266875))) (node (node (lf 29138736029701) (lf 1638563) (lf 29138736029701) (lf 29138736029701)) (node (lf 1482909) (lf 1117004865827602456) (lf 1482909) (lf 1482909)) (node (lf 106994141370981130044981282) (lf 8043744299713359953998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 801730898994544676) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 918841538581725238) (lf 10537361557) (lf 10537361557)) (node (lf 59929625469003) (lf 9298275991627431346204) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930667) (lf 1826896) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 11945836594) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 1062964968028782672) (lf 13355835527)) (node (lf 24741897609229) (lf 6641530507245635469328) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 136354072559706) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 7305676342096147333132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 107214597963800) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 10469212184) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321741) (lf 963880283634581558) (lf 6510321741) (lf 6510321741)) (node (lf 14020102025499227619420) (lf 972858889278521364) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 56630687948871) (lf 100066027552796) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 9298167939321234718810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 120957285662756) (lf 3375385) (lf 3375385))) (node (node (lf 516123) (lf 1135009371618508858) (lf 516123) (lf 516123)) (node (lf 1062970472097464460) (lf 13423198254) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 1004418179181199434) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293511) (lf 14496235576) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155655) (lf 3342675) (lf 1099008059235991608) (lf 155655)) (node (lf 303139) (lf 1080976073842098252) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 13423263798) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 8707529810309797806088) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 810727101253910544) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120901657) (lf 927853678659469356) (lf 8120901657) (lf 8120901657)) (node (lf 16577880279) (lf 9395896332) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728588) (lf 878301993364799516) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136281) (lf 98959536521240) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520908) (lf 1135020369217814606) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007711) (lf 945837291111841812) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107194376) (lf 138551552344108) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 118760746303624) (lf 8264952078723155656732) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 91264834273318) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3408225) (lf 14764703824) (lf 1335443)) (node (lf 125355399856260) (lf 1117010368419266646) (lf 125355399856260) (lf 125355399856260)) (node (lf 102158438020456222074355730) (lf 138550948364346) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175186156) (lf 1062924286098735112) (lf 16175186156) (lf 16175186156))) (node (node (lf 13624369291) (lf 810737552788455440) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 8264961079325340647440) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 1135039055815114796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 8707854071681992327180) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 1335340) (lf 14161207443) (lf 14161207443)) (node (lf 12550758555) (lf 1080963973643681816) (lf 12550758555) (lf 12550758555)) (node (lf 106390194929471084095537232) (lf 8855365009061525962828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 765702100364902436) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 927840490224205876) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 8855364982673246896156) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 778296) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 11409162282) (lf 3457327) (lf 3457327)))) (node (node (node (lf 738671712145571973) (lf 3178861) (lf 15838576744) (lf 738671712145571973)) (node (lf 32438747504683) (lf 1135043456478969976) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852498965) (lf 119860592590926) (lf 7852498965) (lf 7852498965)) (node (lf 8389566579) (lf 7969732107153134878732) (lf 8389566579) (lf 8389566579))) (node (node (lf 112709673787531) (lf 1008913528579162128) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 9150503874056812068880) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 9298077846437966217268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 8707628896098669903892) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 13691805772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138550948823196) (lf 1080977167783411736) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 909817289648832548) (lf 3326217) (lf 3326217))) (node (node (lf 14832345243) (lf 1008906383028650038) (lf 14832345243) (lf 14832345243)) (node (lf 51132727140365) (lf 12482723884) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930605) (lf 14967046232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277113) (lf 11946033202) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 134148204068944) (lf 7305658333200028598407)) (node (lf 1351104630041640972) (lf 8264843985735028801552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118211661586583) (lf 138553498501216) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 765688909446594572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 112163272884248) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508531) (lf 963856087935844376) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555702301) (lf 8855446061760190873654) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 108861583835156) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 107214463729708) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 113260167282716) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258149) (lf 9298276029010826690656) (lf 7047258149) (lf 7047258149)) (node (lf 3244315) (lf 8707755005684329529380) (lf 3244315) (lf 3244315))) (node (node (lf 516111) (lf 113263120769102) (lf 516111) (lf 516111)) (node (lf 61028331806795) (lf 119858445107246) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167116) (lf 134155384815696) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244363) (lf 16375513144) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 120959567364166) (lf 1106053)) (node (lf 1351843) (lf 981897981551394894) (lf 1351843) (lf 1351843)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 9002749773083725561864) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 10939293740) (lf 5033271307) (lf 5033271307)) (node (lf 1974447) (lf 981863889644126224) (lf 1974447) (lf 1974447)) (node (lf 136904298930391) (lf 1080976068271767596) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 9396092940) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 918841536836894748) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364184) (lf 123151745122328) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1135028616763637916) (lf 1135024767264325718) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 918841538044854318) (lf 3959660571) (lf 3959660571)) (node (lf 58829979639883) (lf 963880281889751068) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 11006631972) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 115459861659686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3514795) (lf 118761349382226) (lf 872488965)) (node (lf 56628540137479) (lf 1080983770423492698) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089988771729391762) (lf 14631370842) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 6567707499954620760076) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 878301992559493136) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273753084066) (lf 9297996761853464100880) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 900822192135553076) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905708437720) (lf 6272631656766815633428) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 123158724870168) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471083827036192) (lf 9150548943038434689100) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3260675) (lf 7969759141945038684196) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 981883685752750132) (lf 51129237020685) (lf 51129237020685)) (node (lf 8043708269824413548682) (lf 9298122869240100470812) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726059) (lf 122610042732600) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 134151828045866) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 1098987168514834502) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 810727101253746704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587207) (lf 138552290541646) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131109) (lf 6272640659568023879692) (lf 8121131109) (lf 8121131109))) (node (node (lf 112710479126669) (lf 89620666875928) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170917) (lf 8855364976076177129488) (lf 12148170917) (lf 12148170917)) (node (lf 68725987057755) (lf 8855364995867386429492) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 801722102901522452) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 14362894422) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 1135024762163740696) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 9298239990318203011150) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 90166933258276) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 918841538850160698) (lf 14832345229) (lf 14832345229)) (node (lf 130306960629963) (lf 14362001452) (lf 130306960629963) (lf 130306960629963)) (node (lf 110016824881924623630630956) (lf 1826920) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506491) (lf 9002902918560800620594) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 98965710602256) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 109963242799148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 801717704855011340) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892722831) (lf 119859854393368) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 12080021528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 9298239979323086733370) (lf 8389369885) (lf 8389369885)) (node (lf 16980599021) (lf 118757188632596) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 13423370284) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 131951865233436) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 9127583752) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1062939679261327396) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 119860190797914) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 138550143057966) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598604) (lf 1099000919121363032) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359055) (lf 1062958370958917688) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 115462277578826) (lf 1597573)) (node (lf 1351717) (lf 1080977173353726030) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502292496) (lf 13423296570) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856946281) (lf 1098953083654176776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 107212047581200) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 900818891184701456) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 1135020364117164076) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393785) (lf 9002902897670079692812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 918833285130780696) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1135026966287581274) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 9003001981259928535060) (lf 1958111) (lf 1958111))) (node (node (lf 85232590957988797898440714) (lf 1008913530592428078) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 99739700883462732043010058) (lf 1117002669220626460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361843598311524) (lf 14966636582) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195179) (lf 801734195918815274) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 134154512400466) (lf 2483134469)) (node (lf 100617059360903) (lf 1080987068958376032) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852466259) (lf 16913072252) (lf 7852466259) (lf 7852466259)) (node (lf 16443662515) (lf 8707529812508821061644) (lf 16443662515) (lf 16443662515))) (node (node (lf 42334217707533) (lf 918841536031588368) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 981894679593959440) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 981894682009878580) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 738671708118220820) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 2072763) (lf 927853678659469336) (lf 2072763) (lf 2072763)) (node (lf 843877) (lf 9150593979034708475980) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 9002776810074652622884) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 1135006073083625524) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1679437) (lf 8855446047466539712540) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 13556768842) (lf 16846250155) (lf 16846250155)) (node (lf 3375413) (lf 8707836073776157229098) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 1098989367538090058) (lf 10134560903)) (node (lf 1053944579064422562) (lf 1008885487810838544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038939215052822) (lf 136353804124246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389300) (lf 8117315066942334484492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 918813498284261508) (lf 10939105304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573461) (lf 9150593946049359642640) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241869853) (lf 8855419039062914973748) (lf 6241869853) (lf 6241869853)) (node (lf 70926889558125) (lf 891794094777892884) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966516703364) (lf 16107462768) (lf 98966516703364) (lf 98966516703364)) (node (lf 1630403) (lf 1135039055815114776) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9298140915524447191126) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 111061680865316) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 981891933633462330) (lf 270351) (lf 270351)) (node (lf 129757137707210) (lf 16643981356) (lf 129757137707210) (lf 129757137707210)) (node (lf 110016824881924623227781164) (lf 16375513183) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162439) (lf 13288128568) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 112159850332176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288983) (lf 1135006070465789996) (lf 6510288983) (lf 6510288983)) (node (lf 8121147479) (lf 909804095509299212) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 138551552344088) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 13690830872) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 1008918480139583564) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549853) (lf 134150351650836) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759285257) (lf 113262784528428) (lf 31337759285257) (lf 31337759285257)) (node (lf 7896134315035445444742) (lf 109961632120860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 9396019212) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 9002983975657512042532) (lf 3408159) (lf 3408159))) (node (node (lf 122056126677134) (lf 136352865214584) (lf 122056126677134) (lf 122056126677134)) (node (lf 1071978770998051014) (lf 112162266251316) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 630578718380752904) (lf 7584211047) (lf 7584211047)) (node (lf 3178833) (lf 118753162035256) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 1062968266563715128) (lf 286725)) (node (lf 6509830169) (lf 981896882039767116) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412365) (lf 131953475846196) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 6272559592575707807752) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 131951059927056) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 123158724870188) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 1062926485121597452) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 878297595318222876) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986125593821334) (lf 16107044888) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890863261) (lf 981897981886939214) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056863) (lf 909808493958610964) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 123158389325868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14497161414) (lf 7600869292068403839004) (lf 14497161414) (lf 14497161414)) (node (lf 16040911047) (lf 9932890132) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 9003074047650059616292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3539291) (lf 134153975529546) (lf 1204363)) (node (lf 125906229436549) (lf 1008923975214694486) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107619411) (lf 123157785346106) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323242064) (lf 134149546344456) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476787339) (lf 89619861700624) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 8264952072126085890064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 1080987063388209196) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305946681) (lf 1062926485121794060) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 12013707411) (lf 12013707411)) (node (lf 12550824107) (lf 1080962874132037656) (lf 12550824107) (lf 12550824107)) (node (lf 1827031) (lf 1135039060915486832) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 747687701855387684) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 109963243708468) (lf 12550627475) (lf 12550627475)) (node (lf 129206509478091) (lf 7896134290838605381660) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255283307) (lf 14966734898) (lf 8255283307) (lf 8255283307)) (node (lf 3506477) (lf 93465468141610) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 14764802140) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1117024657037197347) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852499033) (lf 131955086458956) (lf 7852499033) (lf 7852499033)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136196747268) (lf 981874338628845584) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 7600977371862391160848) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 8043699249423435006004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 6567806583544469602324) (lf 8255135803) (lf 8255135803))) (node (node (lf 3556974613) (lf 1638467) (lf 3556974613) (lf 3556974613)) (node (lf 2072757) (lf 1135019264605519896) (lf 2072757) (lf 2072757)) (node (lf 1892581) (lf 9298122896727891165262) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8707664933691781955620) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 927848737836482614) (lf 121506572230805) (lf 121506572230805)) (node (lf 51132458688525) (lf 11677319212) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478765) (lf 14093639762) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522871) (lf 97861904039986) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 118754235842640) (lf 11208417415)) (node (lf 59926403964965) (lf 900805697044971536) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441649815) (lf 138553095848026) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 765688907835981836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140973575) (lf 107214866432024) (lf 1140973575) (lf 1140973575)) (node (lf 1098977826827436180) (lf 85764859985944) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389402717) (lf 981894682144096310) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227553884) (lf 990873288056438804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (node (lf 12027736550504854511682) (lf 102265050841116) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876069) (lf 9298276025712291807322) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 11006705700) (lf 3408153) (lf 3408153))) (node (node (lf 778267) (lf 1135014320964337722) (lf 778267) (lf 778267)) (node (lf 129757137707148) (lf 112161863598126) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823949) (lf 1099000918181838922) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342663) (lf 14764703800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 111063962566726) (lf 155659)) (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 112162400469046) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 6272631650169745866760) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 109960826814480) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769369) (lf 963882476215304236) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880247) (lf 115458116829196) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728584) (lf 837759151358033948) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279119897) (lf 13422133272) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008927827197264028) (lf 981902379933450326) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974943) (lf 990873288056635412) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 878301994572759086) (lf 1269787) (lf 1269787)) (node (lf 14497161352) (lf 8855247889082935050268) (lf 14497161352) (lf 14497161352)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 91266444886054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3440993) (lf 852048) (lf 1597587)) (node (lf 1026919682161262724) (lf 1135024766928781398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410953375891) (lf 13691846732) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 9003074032256896827400) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 810727102260609040) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 9150404794865009737744) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 1135043453861691436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 9003001976861882023948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 548908) (lf 12013756563) (lf 12013756563)) (node (lf 16845856939) (lf 112163608428568) (lf 16845856939) (lf 16845856939)) (node (lf 106389051217826615441096736) (lf 9298086866831360507980) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3187075) (lf 93469494558756) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 927848737702264884) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 8043744272225569259548) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1826872) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 118758665027626) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3195245) (lf 16375513192) (lf 1105927)) (node (lf 58827026571307) (lf 1135043458626453624) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308438262711205908) (lf 123159127523406) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 68727329415221) (lf 8117306059743079727116) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112710479093899) (lf 1080971122617221136) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 9298077826646756917264) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 7896134304032744914996) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 801722101290909716) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 13825761358) (lf 99516339626131) (lf 99516339626131)) (node (lf 516155) (lf 1008923970718318616) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 9150593980134220103758) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 90165322645540) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 1008913531129298998) (lf 10537312397) (lf 10537312397)) (node (lf 59928820162573) (lf 1638444) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 14764728412) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359035) (lf 118759201898546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3449251) (lf 9003002015344788996178) (lf 1122313)) (node (lf 1351139264859291684) (lf 8855139796094808195088) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 9002776796880513089548) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956875) (lf 113262784528408) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508519) (lf 1008892084880637976) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 9150666024534118629430) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 111060607123476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 102265520603180) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 117658213859356) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 9002902910864219226148) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 113263121031246) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028197556295) (lf 123156980039726) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416036) (lf 1004421478253002834) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293515) (lf 909835981346619448) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 13288407110) (lf 1138821)) (node (lf 1368227) (lf 1008919577168183374) (lf 1368227) (lf 1368227)) (node (lf 62127843418129) (lf 131953610063926) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 8707628889501600137224) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 117660831105059) (lf 2885804043) (lf 2885804043)) (node (lf 16174669969) (lf 1008885487811002384) (lf 16174669969) (lf 16174669969)) (node (lf 136903762043081) (lf 981897974504865836) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150697582724241866934) (lf 129751768203276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 79724123619464) (lf 927831143905607708) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405189058262892568) (lf 131948911886360) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1135030266232406172) (lf 1008926176720978010) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056415) (lf 972858890352525332) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 927848737299611694) (lf 6107144219) (lf 6107144219)) (node (lf 50033081278475) (lf 981894680399265820) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860044900) (lf 14966620196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 118758396592166) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 120960372670546) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 1135026963804553306) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1089990970752647314) (lf 15034024032) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 666609714423037964) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 837759150552727568) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929043885775664726162) (lf 918844284810657808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 8264979113515059462196) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712122584) (lf 738671706507608084) (lf 16712122584) (lf 16712122584))) (node (node (lf 1220629) (lf 12080930868) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 131954818023448) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958095064) (lf 8265123241897275113548) (lf 123709958095064) (lf 123709958095064)) (node (lf 3285391) (lf 8117333094534983532580) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 981891933230809140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634004080183119200394) (lf 8265123215508996046876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 134155384815672) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8707755008982864412714) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 9002956972751445442630) (lf 4764917767)) (node (lf 102816082649227) (lf 819734300642705424) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426915254343) (lf 119861129461846) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131061) (lf 747674507715854348) (lf 8121131061) (lf 8121131061))) (node (node (lf 112710479093893) (lf 107212852920344) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170901) (lf 9150512881256066826256) (lf 12148170901) (lf 12148170901)) (node (lf 53332555816989) (lf 8265105214304626065460) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 8707664924895688933396) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703378) (lf 14631329882) (lf 98966516703378) (lf 98966516703378)) (node (lf 581699) (lf 1080987063388209176) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 8265123247394833252438) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 1062939679261130788) (lf 3375377) (lf 3375377))) (node (node (lf 990878240020267148) (lf 927843788759089210) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849485) (lf 14630469676) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016382146554406048989228) (lf 15838576735) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522875) (lf 9002920932959310135346) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049810471) (lf 100065222246416) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 918833285130780716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8117369110137863028748) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 123156241842200) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 12214255640) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 927853686846767180) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599005) (lf 120956211920916) (lf 16980599005) (lf 16980599005))) (node (node (lf 963870385950048390) (lf 112161125400620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 136349911810076) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 14966390792) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 1098968476817162276) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 123158725419104) (lf 1237135) (lf 1237135)) (node (lf 113813078204559) (lf 100067638165556) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399366860) (lf 5460866824533992112136) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3408207) (lf 111056043720760) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 118760812511306) (lf 1138823)) (node (lf 10773348927599370608674) (lf 1117005968225271886) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12396716465226540220432) (lf 112162668904506) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856946257) (lf 9127460872) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 7527082309176361648144) (lf 32439284441139) (lf 32439284441139)) (node (lf 136354006221000) (lf 1008923970718318636) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440295481) (lf 9002920912068589207564) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 5570207763) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 927840484519739416) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778327) (lf 1080987069293920352) (lf 778327) (lf 778327)) (node (lf 137455464202462) (lf 1062930883168501780) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 10537361555) (lf 10537361555)) (node (lf 99740291179273090748661770) (lf 1135017067730141212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361844068098150) (lf 11409285162) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309867) (lf 801734197529428010) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 120960775323736) (lf 2483200005)) (node (lf 127005875364007) (lf 1117015863829921888) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973368853) (lf 113263388508236) (lf 5973368853) (lf 5973368853)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217805837) (lf 927831143100301328) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 1008916277358231568) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 1008916279774150708) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 738671709728833556) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496389) (lf 12483584058) (lf 15944596496389) (lf 15944596496389)) (node (lf 12550840477) (lf 963882476215304216) (lf 12550840477) (lf 12550840477)) (node (lf 876645) (lf 9298167931624653324364) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 801730897383931940) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 1135014320561684532) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132727140427) (lf 9150593952646429409308) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 14966931530) (lf 15772246187) (lf 15772246187)) (node (lf 3522869) (lf 8707854088174666743850) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 9002956974950468698186) (lf 11208302727)) (node (lf 1053937981793255562) (lf 1080943082922508304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441748167) (lf 138552827412566) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 8707610877302113878028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095555379338) (lf 13086588952) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12148056213) (lf 9298167898639304491024) (lf 12148056213) (lf 12148056213)) (node (lf 68725718605901) (lf 9298140896832749518900) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 909808493555810324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 10469343260) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9150593984532266614870) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 11006509092) (lf 3522833) (lf 3522833))) (node (node (lf 778273) (lf 1008908582051905594) (lf 778273) (lf 778273)) (node (lf 120960038027404) (lf 16912449580) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091627) (lf 16376389748) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211591) (lf 13556596792) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110510650499205) (lf 3473789) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452199) (lf 113259361976336) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 1080963973643681836) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 76971183112204) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (node (lf 100617260679318) (lf 13825064984) (lf 100617260679318) (lf 100617260679318)) (node (lf 139103053766861) (lf 1080976074177642572) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980484317) (lf 891794095449096212) (lf 16980484317) (lf 16980484317))) (node (node (lf 48932092846101) (lf 117660831105068) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486430125394151096454) (lf 981870486713892892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 14966423564) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 8707854084876131860516) (lf 3440927) (lf 3440927))) (node (node (lf 2214830105) (lf 138551888207996) (lf 2214830105) (lf 2214830105)) (node (lf 999912930287337614) (lf 113261777895476) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 76974940848136) (lf 7584211023) (lf 7584211023)) (node (lf 3211601) (lf 6979977272) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p34133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad215cc21b0571098e10c826287070d741c1437f86ba0dfa1bdc35d06f50df61ae837c876f0d7c1db43b986be0ee221bc361086d11c6293847088e7149c23944cd8a4a1332264c5250991131e29284c68997149426545378a4614da29cc5230a71465e1ae9196a2d715dc87a515986c245628a3c219228d158e2b1916a845f15e411750b78a4e42da876c21b21d9467e0e98156a33b061c7cdc82f0ed321bc3b442458b1e09123bec77d03dd1f0e43787c29d8b3b147cd519b8502029c12f51998b1a1aca147c71f051e07f28cbc06b0b1e0e0a07dc0fb01ee00c28cad10d22e9464e00e854d045946462aa802522092b1e2098ac69f2b3e5421e844b1de53e5681a84451de910d61b084349d8b3e542228ec4a31f06540dd518d888a40da8c5c445207146260d680ef03f94616394851f22fa109c40f8821110e21ec4158817230a44a28c3c1950a3e45f4213881f1042221c43d876f102e06ec8c2c1db08b5460e394848909d245d48c0c20322ff20dc0dd87798fb61de28bec19b0d8e109c256517b9ec23ae42218f648a6b146c29a4b4f891a122423f8b4ea2f318243038564a2ef20bc436c86f10d945d628d820309d214c28b9c043010145c613f825ca2df3bf4822843f207910d63238133086945b60cb8427095545ae2aa8025048d45a6022805f0101459e0948436a2cb00740128080a2c7455c8ad5161808605548afc0210101457629385230939456e02f8246a2b314942938430a2af16342c4871e854b084c1524ca59942109c652515586c204a421a515386c210d28a8c5770459453e2bf80530b3a01dc8a6c8490e9720a43a5514b8086021a74fc30502e2021a74ece9d1d3e0fac7545019a032409c1f59032a29303a413e51478b7e02bc13051458e42194c37246158c2a18442b251438422024c12a5141956e2e4c05c8c80a27f121c2428d20878b3a4c74b83c51d1544f61e683c3204144ee38986b6a2731c8c3725137878e4122118c215046144d62bc866c8ec720a43b14229809208a2118c049046144ce2ba86fb0cd944c637e866ea25f15442a986d8a25b15242a586d88e87163c3a1512b829606ea894c4890a61100629180f50801449e300835301d209ea42dc87910f6216a892c6010b9a189a172c51b0e561064299422f842a0b9411750d78126435a891c5710b56084404990d104a61e6c3c35121a2121c7a88fc35d0a52149c1c1511d813a094a3d9c8730f6532ae65585cd0b9e34fa655cc930b9632aa117c04b045d446e07a8116a23340c42b79032a22f159432f85eca22b04cc21c42f386a20bca889c35d00ca03fc1c14245842e01ac1438244a22302941da4ac78832103456347a9910e1ea2887c51b0a6606e4886c82d221721ec3b851098d961b242b2510789ae3242071c5b70c31037e06f801701c5441610b8244a20702941db4743842e1d0a880d03121f6406a87fc1e3021943f60cb84aea1f70f2474650a98a5203fc85450f9814a0ee287bd03107a23a32419c835106543d6024822ca1e71b1c0cd8322a1e3181c38f50ef8a4a1b5c38f50ed8c8e04cc15b50eb8c6e15943438670a1a7151486985daa1d315b411150e78b0a01641b550e580ea1d1e3c488750e8d438e08a8080a1c3049c86e50df8366129436d8514a1bb011c0e78152a1b721443c550d98dbe0f442ed50d7806a0f3c08380c2a1ab1514869c84d10e620e2868c20d007a09ac11250cf8b52175a866c041022a0372865c5ab04d2175a864c32d03f921464338850a18f09d408190c58c360a6a861c54f0a92097a860c78f044142fe34a8175060542f60da80c68fd31fa44398786a17707440aa50b98ae60b4411250b78d2a05d423a50b5840607bc298877b110e20aa859c78d0ec3215c3b0474f8fd221cc3a750b18ed620d4438415d8d9a13220abc15d0032055a045c0a301b102260458015011114ee291853a80130f0400445dd86be42c22ecc5dd0a7e1762858c5bf015e0eda857c5410b3542b6051827f04bd42ae0a990a3824a048c0fe40078b02001c2ce8793a1461e4a854c6170801425e29486170809420610d82dd210100260048003212d1e6629484008e7f1cfc3cc47e590521f92853c7110c52221444388588fbb21cc3f4472f8e5e1f72003c0070002160411c50a58fba428e43988428f3721cc3cd50a18fbe1faa84fc007000616ac129509b842a426a405c7c906291cde39b880aa13b002400088458afe0da2398c7311089426e16f82288f6f1cdc3db5099806a3a323efc7310fbd425e2d4839ea12b176c3f488731099424e39186288f2b21d43ca5091842a08a23f7c12702b51cee39d87ee8f3b1e5443a879c845b0854116508f90e61e4a846c2150461422e418875b90be1d6a2fbc16f02e600c22f9c5f70a9217ca844c17102da00c2843c6cd034a13223a1c06b048d07b60f681e30d820c9437387418f9e221c43b46758c02104c395851d01d20824299882b10621d0c3a0881f0eb62174257810d0792189a337c6750a9619ba842c2170512096a841c48b091211f45a95081824e18f415b4b45968a34f42428d34a0ff3f7c1e48fea84430834110507d884e281283dccfd08322ada560cd1f082a2b0283cc4130812342283bc06300ce07f283ac04702b537de83a8df7006a00e47184df7a0ea381401e8df6a0eb00dc01d803f1bf1) (ReplayFast.packedGroup 6 0x20843fb52538a6a49467cd818ca48f1804074882b10621ea43ad885d224e491c086467583361b1c33a468d8d1a1c7a927c393249b18141f8524b8c821c7a924c60504f5491e1348626a48b012c84652438b3a49063988788a47f20cc29a523d81d218043af523b8402180c91b523981d2043291bc4ef0e4a14ca91ac1950d820c92919c5b504b948c61268324a45f1d543c1522d834a47ba8dfd1bf0c4d48ae29a92299f36062a913c731109d48962828538a4471ea43ab52218d8e0e4c257521fa1120c1290ec0ed07e5486e27790faa4331b5c26651cd8286061a0c8c191037543ee101841901720b948e6883103c61d6c08646818d0605ac22e46038d8206541a784ef0e4a080c28d882b105a1f3c8858865064a0c8c0dd81bd0dce1b9487d80930b5618cc08e80bb0bae21343cd87b30f0a094c15286810c0620ea90bc04701b548563b98769030d484e40f876ea423442c3be520f8dce48363bc88829ccf09ac733520b83361b1c1924e699cd209ac7de5209a35e0432903c19b095d0abe15782fea40b0dbc2b2520380be4412900c72509d6174c8d4d1a90a6543fe87f81bca3ff15dc11551fd834a132a8fdc5ff07e147e62229028a3ef163c1c051f583e6045a8f9c6bf095d47c63ec8880a3df0e9426551eda1b6176a8e6c203239947ae1d480b0a3d30e9485451db8e46476c17251e78d82223c300824d237b21643d487cf237a09ea0f6c6c10dce07b443b87a904f547962838538a3c706bc36b84caa3c30db41ff51df828606ea8eec2030a65476e416883110ca21748eb51d989fa14e28ebc6e70e16189a8eac60d0c59474e126827aa3a3142429c51cf808a42328e6c2e5239744340de51c9832a06f28e3c0a501c147160de910d0a65470e36684caa383442c3b351bfa36614d28dec1e3064946ee8c28084a373065c35f91b7884e12b28dac533236720cc43051b18c0a09f28d7c75b0ee946b635f84aca35714c48d4c6e7234f219441651a587ce0f841d28510a34720ec415518987060e2a8c3c0a7015e1e628c2c05b00ba07f28bec7390f0145c63d28272a2df07bc41f475f821a189c3af8862a2db182c2015163808203648a4c01f010144de305862ca25303ac0875125808a4242891c725223b13bc298511790ba189a3ebc7d7106d443e0998647057143f600a802102b543ee372856f0dcd43de26e9186a1e315d488b50b58a3642d233ac4d30ce943a633e9184a1b3085c8b150d78406443a85ccf9522dd42b628e916c91231ca4894488f8e464492446c56f21b1222e87b902c911314948c448878a3a45f243dc3c9226d1b2e36590f090f3085c8b8487586a64522439c26b224521be2d6911c90cf09a486b485f8a3a43f2422c357108920d601f90b8905308348744825878243ea3edc219215909ee1a9827a84a30844128425584220952129c21104a50e8e1ac83a28a67146c299436786ae0d9a1b5c35706d50bd61a882f48477083c11d4237841e08da11cc20f047109f61a9827c873f0d641cf4321869e0c8213cc35304f1088e1068222843f083410f4225841a0892153c213054d0da61ab8368885b0d6c21644ab8a3a12aa257c51d095d0fc629083f08ef71f6c3bd47d78fb61f5a3e3c7db0f8d1efe3ed87be8f631f6c3d8475f8fb61d7a0f7c83503dd1dde41a87768ff720d43fd47d9906a20923aec8350eb91dae41a876a80271f6400947918fb21e423aac7d90ea91d363ec874c8f771f643dd473990521ce240ec8291039200e41488028ea720a43a9485d90be21723fcc85f0ff11eb642f87ac8f4b217c3d2481190de204240cc86f1031219643d8878904321ec410480f90f6203a3f9c87b0fe51f4643d87d08f4721ec3d1483b910e20ea39ec8870e79207e443881e902b221c40a47f5910e1fd23e7c8870f9d1f0644387c090af215c43247cd90ae1f320cec8670339200643388008fdb219c3f6475190ce1d423ffc8750ffd1f2e43a87ca8f0b21cc3c2472d90e61cb2403c873100d1c464468710910b2244388484191121c4241fc88f0e2120f64458710907722143884545907a151241cc83b0a891e1641c85448f0721042a24781907e15120f7c78303dd1dfe3c081ee8ef71e140f7476d8efe07ba39ec77b03dd06763b6819c80271cf400947398e72004a39ac73500251cce39980128e5b1cb400947718406146c299882d10f61dc40ca81bb10f21b04372882b110e1f3c1648322a3430f9c1dc431f869e0c7a191c34f06450c961a78324895b1474256445b8a3e116a22cc51f08b1117628f845c87e714841f9439d86b20e721d0c35907410e6e1ac839a8a63146c298452d8a3614b2297c51b0a5d466e10c919a82bb14940ae515b842e456a8b3c36122cd08a610a822885cb0824172511186be444288ac647222943e61af90f8a1a315c486850f3869e43ca881c35f2205439e1ab90e6a10f140c843422b842a08aa202c5290809096e10c825a84bf086412f425d84320972262c52509890eee1af83ba876b0d7c1da43b386be0eca1ffc52907fd0ff629483fc880714a4201443186c210c2123c217048d090e10b82428493085c124426184320982842c0a721090ace10d82b2856f086c15b443986c210e2219c3610865090610b824087030d741c044798a4e11e223bc52708ed11d629384748577086c15d42b58436)) (q (ReplayFast.packedGroup 6 0x34f29e1c56d04414f062a98246a77f16cc1db53bd85a220a29ddc25f2773154488253b78ad242849dad24104414ece1e786210bad4ec628681a50a2d4ebe2868517275b069426653ab89461a2424d53a984fe097a9a0c5a90c424d029d3c58100a208e29d2c2c71da94e7e04a85a9273d4e8e2bf805306d1450e2d5826922854e862bf859ca73f0f241cf52db8d2a4b6a9cec37b070601841c75095812a16a41e49095073d37fe01e80391bfd4e6e01380e0a73312c48b353978ae618cc11182a50f661e1a9c9c6fb27253426684883ea72b15d433953938aea0f642d985f4a6630f5c9985391854e1eec3c1538f825205529c6c6fd270d4e2e2a493898ab219aa9c3c2e30cdd150e2a182a4a70b423c11c53838032009c06e53818b56175a9bfc04101064df600f80dca6f701440be8072a6f3152c2ac85f4a177011c85d53778b961d7a99cc3d926714dd61358220911b16ac44650dba1b6175a850c57f213b18842cd481b8ef6206c973400987d60024850909ca6e715fc2cd53718ad215fc310859b244e175a9b7d0a1073d4db631d9152a6d7073c07053698206036a9b3c2cd04454d963f28780a6c715442fa5361802a08b299dc25d2676096a9afc1210e594d762ba866b0ab217b29adc5470aa217c2969c16725a64d668588186a6af0e2c24f53558b66440a9a9c5750df219aa9a8c4b108614d3e0298076a69b1a9460452f5807e05f497a466d8ab219b29a5c015004205629a4c6fb0ce54d1e029817d00ed4d1604980c284c716fc0578262a68700e41638828a6830f042eb5267a482166a699c5ab0f092d165a28d3324ce2cfa91fc5ad073d2d162298b450906121c5a047c5a47e1f1299fc56d248620a2684c52101da07ba55ccab91a12102c55f533d8b1e01ac124533b8aa2007c12453398b6643e299bc061010d087e3c8821ea66b1e1c3c7878b0fba1d4c428839f018610442eb5333812a1e3c3a980c686cf15fc1b35331896243e2997c45f265b01841c0532b813a16b41d053298f1a215c32e53278c7619aa992c1330c8e0aea2eac8510ba91d463a880c2a64712c428a53218f62221298fc57904594c7612e825b0a92005c116531b8c7a0ad298cc57704614c5e04980c68ea31d443c5507583a241d298ac6f90ce54c4e051825aa62315fc029836aa61f117c8aa530d82520562985c2b505664c262a5930780324232982c0450af24232981c05f04814b9e24392e6a6030d3c360883aa497191492552ff8d821b9a97ecee120060b447a752fb817608040de52f983e21332926c0ed24994a9e26a86bf0e4a080c9539236a5ef02a404f83e0a563082407592b10a694bd603b874704454bce0d786d709914aa639292a8a5e303bc0788030a5df06543608322a5db1c9426a8532a0b7134c1c9840720b5496e104840f24b54bae1269234a5d313bc0de52e782ce19f422d52e58fa221028d3d1a70dd54b86844803105560c0a655d2e11956329a971c203032e135c8e5d1cb0a610bd618681650cfe0bd2970ccab1ad6174c69d513f966a44fc68852df89122ce25bfc4d509de2dfa96ec5cd0dd54b6e0ba8478a457081c91552d98d7e46a296bc20703154b5696a8d13091e2cc296ac483090a2ce2969c67d0d5949f61e2887b2041499e2478b44a27304c409681fc96372c6c2e58b1696bb173c5ae4d698d7e136c89c4d53834607f26a7c0fd0c16499a570c2c51d912b7612f860f24f92b5e56b8d6915c2103c6a94ad795ae10642088d4e95af2b742068ad6a5a3185c07f8402834306848f5c0f923d54a8e0b592a2a59f09349054d41814634f62da825e9573101c20a8ab8959b34f456e8ae108262b3269ecd3d082a10646a04d3d9ad2105c69e52cd832e1374895511789ee172c3918203082648dc88b91a8a1ff08043ae877721fd4b2e05d8201082a4b1a964c0eb0402103c963d2372117422c08647358e56082439a477f8efe0432962c04101b14ad695a81a905654b0e2ba866ca583014411d52bf83ee0c1a95ad0ed256a0ad295ec5bd04c14aee0a081ff03754ae635f86e6a42b48540e052b7a52a06ea95ac64509914ace0b682fea5630fc4955c7f9106143ce14f90f29107139c10392aa8f7f1efc44152af82ea11da956c4e723b54aae24592a98a624a9e8d386e483db09340f651a98e4a46a2952c36106be131a951c68305e54a861d581ad09953c7632d814b1e394a7e8e081b6a53b1c8c10085cd253702e43af529983e61e6294bd20d03794a563bb87d4a41f0654360920f03791db63b4876ca3b7173420c91daa22f20c43859116a52748343725291808e03623b8c4ef0ee14a3e1a787cf0e7a0c8c0af829d06054a360cb84aca51707cc265528984aa01443cfc7390f3d064609e8190a50f1fb43995285a1460562941c043230a00c2940d185010149fe8d38530a4fb16fc3cc527b8b160e028f7c6cd23dd49e61b883fea4a3080c245814324a245d293bd10b037949d630592738bd218b2938c04302b149be2a485590ce149b62bc822aa4d742441158017218549a640c882ea4cf0dc4201526586da0e1a931c143037149861ed8538a4bf422c91c525d904220b292dc0eb021949662bc86708e6b17fc075875e82c72054415853482c3058c0b082a50f6e1cd20cfc19f034200c292bc5cf0c4d49560fe82f705211dfe3ad877e8fef) (q (ReplayFast.packedGroup 6 0x15b4a12859c8f6f017ca12859b1b8a091c31085530a8b4d4c6ec4399a78200fc2b6820d1bd60d5ca1285270a4a14a46ce8ddf05a211146e48361222a10cc8ac8da70232009c01085530c5e15641dd8dbf073235dc8ad82e9220a0a943db854504fe16b46d043998ada08341ab805304461e1c397872d0f0a0e649d153c1a85607e4293871b0a4a36746e48361222a10cc8ac830300424f02a18d3f11b9150ae6f58445087e365c6ef8dcd28474faca10c3630a46149c1c5849aa68f00dc9a35401960a11f458053f5a4ce088a9f5c2e126094d2637d85eea62f09ac9a050e38146045486ac1cf252137ae29385292845379e022822c9b4715e416d91ce9b23011c0e7808a9b1f423c3a24d4ba876352c6cb4d8d8146097a6c2c5752691352e6a58d890a2635fc15e8d7b839e055a6a5cd890a2637546bd8d7f0d324fbc2929339281636fc6e48dd1094e352c29293391b7e50942b68dc507d636ec2ce884b0f22088c01c8d7727f210ec6e64d4b8a4614942948cd11a92199c2738d4a9af735ec6c48dd50ada4fbc0fc871b284a37246ce83051b5e42046d3863502420bac15287b50f6e1e543c6823b0002088a590cb2127ea2c92590c483091e2c826bdcd8927de37242948527232e144c6bf85250a524ce46df8daf1b7635ec1ed8dd11b8a129c1f58c4c9af736ec29293391b7e3754a158dd1094e35ec8ae8dcc9af7149c29286a908aa356a523c05f0082438a36fc5250a5202941dd422f9ace1b7c291852503a208bc1ed850e845f1b7c6b381d10a46149428786df1ace1c7431683d71baa35ec9f7871b1bb250946d78dc91b7e3714310835b0b5208bc3598ddf0d4a18c452387851086165a6bdc5691bb1359e2898d7e9a6708442b48d32846f0bac11b46dfa1361b7a648c2df04511b7e6c68c911b1e35ec6c886df0e2e1c046d184d11b22375438d85251b0a1acc3528d669b4736446ea85230e36361435986a51ad935ee2898d7b1b07012498f4c918a264f9c8b58d7a8a2714942948c910a26368c2d983bb002e50846c14de5804e005c0aa4d83a2a2360a6d1cd890a26365c6ea8dd91922368c6f293ef1b9218c4a1c8dde9bcb4fbc2b494091b4250946e4821104d216ac1ad90d51b89368ea048da11baa4fbca1885ab04d208442b48dc9284a37441ad83d10dbe18c48694b7f80964242289cde71bb23624a008c911bce2dfc2928529076a009c00b94091b46375428983cf1b89144e2d5803d0ada148c2928deb0f1e1e2c3a98851262e4ecc2ed81b30db6144c6f24deb8b5600f42b690d1057a37ac4298753262e06cc0a94deba76637125bfd401192250246f38da3007a37542b683bd16fe06cc6f54b7f877a500464894091bce368c01e8dd50ada2dfc6f5d3170ea61e3c9ba4b7f9922379c5bf94009bcb00f42b68deb286616ac27a85da96ff0ef42d580932812368c01e8dd50ada2dfc6f293ea96ff0ef42d594091b4615b4a1b93b30bb62dfc6f55437807a15b4a19c8550f224dd25bfc5230a4a138c5bf8ca2a8034f9464853eba1a20af40ab53e5a81236826d1c26b04ca368a6f3cc912812379c1328da09bcf37142928c910a5216cc1dd8027011a005c9f28dd51b12379c3a9878f28320af40ac4de7a84a0ef401e856d0186379c93382209bcf148c2948411083232626d8c3eb282132466488d8927d650dc6ec8db1079216a404a94331baa15a46f293752876365a6f2c5230a4a1e3c3c58753280136c6a1c93ef1bca379c6ea85270e3614946d886b30d4a3292a1dd09b1b11500642880c70bb606cca005437a7d650dc6ec543983a6148c2929402a86f36241358d972137012c84d54358cfe20eaa19c03d0066426c6cb53eb9b124fac648542f807a50ba9f5c5230a4a4faaa18c22f1bbd50be01991511b2d50b62da8260a857148c29286f90a1950a60228345212132466488d889b6f36dc35286a31b6936de6fa86a91b6d32466e88c9128514fe6293852927f150a69f794279bbe11046e454258a4e14a42c0857f284736748cb8dbaa8434f9c6cb541fa7de3722a0ec0431a6f017c0434c919b1237446df941d078e4fc429185251b92129c69b84e71a721bec6ec8c91045e09ac6cb541d81660f7aa0dc5b50bdd46ce8d98626a83315b401e822485bb18f409382dd0571505e1ea93e4a82b1aac436883ca8270f5c888541180b216141b4511f8a4e149421991590042154c88f53f38e364fcaa07d19d0a6150362a48260a6c7151c9b1540b8a46149437c83db0a192236134888ca81314942949407815e16fc1dd54058c7a0ae2a01c6fd0a21500636d8510a7ff007c06c42318af208c29fec5270a4a4fb29fdc63d0ce549260769248a7f30e149ef53f78e56106417292e5a36618a2879c6c725ca43ca9fac48719ad4fbe293852527dd4fce359915ca7e318ec8ac53ef825210ca9f6c36122294fae37f81d30a214fa60229150a7cf15dc922c2df24894f96292852927c716cc1d953e18a46149437f850ca7bf01841be53dd8be617bc2d983dea7b71c9437551f780d647da8bbc51b09ce194444891770d594f6689c9152a7af016411c4e1784ca385a99ac0950b524cd2860c75321814f561939146a7a74bcc1dd53d18e3218b29e7c26b276d435686a93b2a7931bfc9e453cd893214ea9e5c6cd09894f262da85f4a78f16d42f853c584fe) (ReplayFast.packedGroup 6 0x13bc24793dba4fe4f6aa67c16b08b5469e27791a7246d533637f8538a997050c0a38b8ea5a7050c32892d2a993050c0a38b7aa98f1c6435950f386a243ca8c0d1810a6553160b281671825530e1038205150953068868530a97f1ca46374b8382862e0a782cf051eee3af41648f448dbf443436f54bd8ca61c843b3876b10ca21c437187090d5952ee19c82bb05cd52e619e834705714f5ea3b93d6a96f1c942738530a96b109c22d4623840e188aa59c16f086d52c60b2922aa95f059417954ad84064722a55c4cb098a06a48a942f58e520bd294fc16502824a7a17ac20705e952a639585349da71cac2964ebb9da63aea94fc1ff253e061a3e2c4fb09950bd617a848f0f89529e0a081bea94b15fc99f54a3a14605da357c67f061a1aba311c72b0c4614d2a50c4f10dd5527e1b686188edb1db40c3549d825e07f2a4dc0f501420294a21948907fd41fe83f8e78a93306bc0d38436a163062c85886aca92f05d41825385a70a1e1a2eac5d50f15427e42688550f361e4484f8220a7af16149eb4c9f993e2c62a43c12f290d525689c84368c9b19343c25493881a2f62860c03d21824d12677c197252e4ae20edc407188d07063f483a0837f06fc0ec81c0831b00fc1104189831a076c0c44cd583c206ea659c425089d2d6e2779237221a0702557c41117a51dc6392877094c33354554840f19c1295e5308aaf14aa0c2c52b4aaf861a0c3c54c4a61955e30241848a60965b2cb46048cb3061a2c9a596cb5b061e0c2c5964b5b99de0c245ad5491950e29fc7b7c40d15093d0e03382469d773dbc75d82c91e8551a60509468a91f07541ee548d97f6518e57d814116d12b6e583848b18d12b56a318f688f2717342e78d0282c7109c0b1473389fe1c020f7c1af066d06760359104828b17342e78c4a823716049d387930b35026e56a8adb080e2b2a038c6530e4203ac29082050d5a21c4434876b0ff607bc980883b030e062c1f8811b01361afc0a0814500e20674399548b835e06941a6548980d2119c1c0548786520ae296fc48b25bd5216103848f0cfe05943948535105e1da43e1886d05e6061c16486aca90702fc71e54818e42194c356547f84be51f600b801f010d51ee3948207091e14d2a3cc1c927ff00549ff4b159eee0b0c7a24b13962a120c5894f25861e2f2264fc48f090e327a654c2c91e492c6658c8ca9090a3282a34c1c901b11e76023946884731e7411c54778f2e1f948735475814207240705473865a0982a38d19d0a6951be09382b6a8db2f2c5ee830d15e151ae0ea80dea3471b1c8d15469839e054ca33c02701b148560ff9214887344e421c40c997b22bc42428bd4818b032400180c4a8cb0f5c881462390622174311428b85161862a31c3cf1c8d518605180dc995f196c32b8caea8bf04ac15b545d80820372a2dcbdb188e174c638545980c20dfaa2bc633023a0a9aa23c11d07194f669f893d8a66b0f0499a52d3890e4b4a929c20724a546862db91a09b3b13446ce53178ae24c5a9e7c03d279d42762b4909ca72f0b1c9cb51778e4245da9d9c56927654b6626a92d8a563103c95852f585964bd296ec72325b91cd62088734a5d3080c97448838e4a220a78ec4f51e3943a624190e896b304bca2348f3840623ca5a7cb4f16b150f6104943ca143135c85052c5822a4b120b1c48302c54dd601e9374a2b300fc8ac53498aea4d229a0c5692681493e076924ea443066c91051b989ba46e2856c4dd2159224628d8890a8a309a4a2853c380724f0a91bc203246d47be27f91eea45b1404916486f842221ba41ac20d106908be09b822ea8ab03d48b650878a4a421aa29cc3f081e3112a28c0930b56094aa27c4b107710b7e02581d305be056aa26c3a901f20ffa957c061070a452a955c695255d45de244917685e719fc17943f38a664aac1f94e1585960b3c70a544b80d20df2a24c5b707754e962c3837e9fab01940fe4f059e0a0b141688fda9e0b4e947894ed39da60b1c1628f049da73b4c1688fd4a88f07d4a22d24b0571510e29480f503f9420e10b835d0b1e4422479c4d70a6123c647888f30ac9357e21384dd1e292d668418b59210612046af42d3853e0b4aa20c60f0ac950fe27c8538a87b03a420c908b05c950de2e687230c4d50ce07584110bfe0fcaa15c63d0cd5508e05684b9077148260518260a223035488d50a1832e1b7a6cec47d110e49742974d4b840606ea688c209081e4bb236fc2030379115690491c8871b18cc15241638e52081c0b192e680130e640048dcd1bd6144ca1d8d891afe365c9f78dc908aa15b46e68deb1b3a0d8c2918527148e35dc1c680391a22122c244914e801300246ec83991a9500266e294231b2e37ac29285292866144c6c48d7f1b5e42840048dbf28121b7c8888da10b460ef41339370a14315b4850884b0f224edc4148267057e3684a158da6a867508c6cb856d1bd642844258791007e45646d75423a84637aaa15c32705b950862bc82e104554f062ba85b526914e8e5b6840d16e545661658222a26715d489986fb0ab217ba88ac72925c51516193834c87334f041cc82cb1b5d0e661cc93f11bd615146e4843f284237323dbc409189d15161cc93f1278200fc2b6942503f21c6c6ce8dc90886374411187890e62445434c87b70606166c6e2863d0c42151288ac7890e62)))) (q (q (ReplayFast.packedGroup 6 0x2c661e783c11cf92c4e58c8c9f162544062c38564a04b44047decfbd2049578e7f58fe1079e39e2af0c2691f45577e1358f2cabbb1ca429855db87823f7aaecce7f1f4609947a7554783a2551a7ddc0190042021a7bace671f763a9c1328f74a38f0f5c8e34e639cc609ac1348f2e9cc7398c1338e469f073234649840d19293ac651584271469384e7c18e131d61409674b83c32049575e61c8c37082630baaeac01b0046021aae9d14707bd51662c383f528b1574602f95bcab9f02b425f81b09ef7524c5ed47b7888a3a3a0edc1db1ef6104c3db4eab814a0f640704e699cd23aaaae6c143049a3b327ddce671f7546ce39591b31da516262c48242a36b1cac8da86269f53120462c428b8b120a2a733cfa904ce399a7d4ce4b04d23cca79ac56d00a64392707cf571d0e09947d44df99c1e37e2734ce691e6a09a472641db98a2076c6344e0f84d209ac7075493a9262f4a7dec825079e3a2a7bdcc45081a30fa755cfbd1d5609947bd55cb82aa0b9aae4cc31186e103461c55c781e6045aa87d2d52a1d566eacd8cfea47f027491f55c589a22dc28bec05922f9570e1ae838aab8311f462055bf8ada15c482655bd8b124412addc589050e4412713c581267d38867f684451fc5382e7058e27088a38829cdc019273556e67b08eb9088a3daaadbc42702863c32adac4ed0dbf080c36f5079985e30e42048c309f8341e467e4e178c1e43e4aaf4d0b880e342a6fdc539094537e66fd82671bf1384e1328fc09c07380c70b8e12ab6701448724e6984ce39a2ad8c0510ae2439601c90e5044556be1fa80e2aaf7086cabd55ad84d647b2abcc6472af156ae2b88222ab531bf417355a79f42099c7a4556f840655baad2ce8707863feaad1d00b04d63d52acec72b2b3956863e987ad2491567e89c8432ab3b104c2e791beaab709349244d13aab612342408d12a0f341e468f52df828606126a5c19709ae352a860c56d2181348696f8d211669566e2068cf684f3093413c517fa2fe14c2accc72b237d565e0ff9262ab2b2174312559387b6045aac8c6670d65563e1d283feab1b03340699088a1830994860558b83ee045aac4c143161d0e261ae8388a9ef1b040ca86e6a93f1afc0cb84e3095949f638a81a72ada0cda373d4f70dcd1f5e91b87d7246947162c3949e864713ac29942f385e60784191487b841247121e8c6510912139c95443c5878a49f443d83d12049471605d84ed2389121e28283e6855b0ab485f4071861e121c33e816700e1561e88792daa45f016411d46798cf219ec91751df89ea477a88ec721091e4472ac2c30f091e5492ac1c5cb25fd5506aa09234a3fb13f48fe520f8e42483aac0c4d92a5535362058d4ca0d33ffc3519002a0cf3ff483486a520cd55fe2d785ecaafb2194370557baada00c2abcc133086d55de27d8700aaeb2ae455b55738082020aab8c72507e534862468d209707051c5c1556f832a1b7a93fc4ef24fd55b638e812b293955ae2e59072aad3117c1c555678b0e0e0aab2c36d0939558e76082c91e8d558631e82b6aabf03d41ff555d858e3b5aaadcb3108fe2ce2aacc58706f54b562a39558a27f4b5489f4ce582ce059467255598a921862aabc5b7076d555638e95538142027c0fe5453a8a6554c53f50c98e3a54fca8090c8aaa7101c53e5551825e0ca4159554f80ca0dfaaa6c5b904bd552e05581fc96b7080c5ad4aef95de052c5925549802a007c0704d2189163482aa3c04701c2009c0aa553b861a54eaaa2c4fb0a7133560a184f50e4a122c66a55438d82220aa97d52f0ec955063a092fea347037c75348f38a36468c47951458d7e138c0cb9144a16b135c0cb90b4a9830d849798a38a5d313bca6092e8aa7f16e412e550982ce19f4246830f2a1154ee390953aaa7b1234a84553b83fe12340a186512a5147360ff91cca0e319bc83855398092022aa9bc4ed21ad54d658681e12307050c8c1539da73a0e1aa8fc7252a3d54ce104840f0a6954c639086512a2d54be0cb873caa5b154c2ac8618aa57148491086c72a2145160dd920d228954a60b2867f26b1493e203924eaa4f0c0c180817122095496392814109de3352684c1650cfe3422a91c165161954860ca912aaa3f081c245814709ce503a8bbc20722ed54762d785eeaa37085c10d8300aa3316e46c64cd583fe14c4417882d0ed2442c66a8186aa2f4c04360951590ee1b92a89c51f23721afca88c8211081543e2d785f0a883184ca20550d8e421944356550b803a00ac0705509828e195c9ac5507808e0552a64c36106ba11c246ec8dd11be15924c3c985130e1592586c48b040e050c8ce917495cf5324586814b15cd541619c8bccaa0704040fe46df8dbe14baa59c477296611c2a80c0a704bd53fe8a984cc998734a432b8cc29a87350c32b8ccca9fb48843fb924ea9f7051c5fe54d5840e0594a6a54f9832a442c6a554f7a41a06eaa7ac65b181153ce975819529dd53c632d8f20a9df1f443be54ed8d820c8293fd27f25fd529e05f94a6a9431c8432894a0a9d702fc0a194e0a9d3059c0c254e7828606faa72c50323f94d669ac86aca9c70c9c12e54e18ba613dc0df920d0dd5537e3ae87d4a9bb1ca429a4b7d81762df2a6dd17f0a5d536601380210201535e249853aa9ab467429754d382ea0c1aa29c52b082a514aa68c1ff0e42) (ReplayFast.packedGroup 6 0x35f41328d9f278e0c9c31594448923365401c8ddd0ad6147c3c3878f0f121cbc3a5873106ce36e42488dcb0e6e371c22f8cf923ee366c2c080510b36105c03a47378f1e1d2c3c388070a3a147c318842d088211140068dcf1b0e01d408395471af912463c7881d1bba147c28d86a30922060c6d640059bba36540028dcb0896361c02186a30ad650746cd85810b3a210c3978367266e36e2002cddd000a371c39b8d87277a1e1c39783672cce36e239bc1292cce49c46dc82bd06ce1f9c3c88737007a35f408a937e8e6f15ac11140059bba15ac28e851f0c6211146c392af1b720d9c3f387e30f221cdc216800526cd599e030932f08be154c9ef843122a606a400c812d2886020ab32c045266d4ef601f93bcacc7148428d83c12c72106caa7c7ff0fd54da605290cca2cf00840aa50bb87ee553a2ecc5210a3618841e7826b083620143ff88030f22213c42490d10bae17642a086530b2d0b7e16f8dd29013361c02391c685bf37748b382df2cc6375c1e78d7d0a920f046de93311b8e0ef405290bb03aa20243ff85210a3618842bd842300924da2b31cdd30aee3654b318d7d077a152c2b386ff0be6597430d83c31b7a148428e851b0f0e1e3c397880306ce108c9cc8db9020e02f46e58d75070a2df464391d91909598e1de86ff28d60e7614c85f285bf459c6ee839d05bd323e290851f0a36323c6408c932c863232b30c1d305ae055a1cec6ff1ba6148428d839d1b7a0f542f9861b08361ff439783672c7636e21cec6ff0aee36542a485670a421474b30963507360e746be85ad011a0f6c6cf825f28d60a5c2f956618dfe148428d87f10fd61e443ff841b0c3617cc1ed8d7d2cbb00f49b3d3671b590b7e8b38ddd0a42146c6eb82df2cba1ff420d965f8c42374ab2ac1d501b61114b2a565d8a921f7440396391b7a4cc485d8dc685bf459c6ee854b1afa0b7c1f0857b2732372c6e985210a36375c310841b0ffa1cbc1b38db9100a1d5484785492cb635d44338d9f015e097c13a827f274e366ab2dc04500c20e14043562f8206041c6ba8045070a021216fcdd71bba146c290962f083a1ff43ee96391b7a20143aa88070e5e459c2a585490a3a147c6e9857b0c420d9c6dc93991b96596c6ba88671b3e02bca278dc70c6210b4222811905be361ab2dc38519fe51643165399889610f46c393991b8d58be6eb85210a36040c0838d751ba615ec310804508361ff439783672c5e36e2b2cc0170101459e8b38dd2acab011c6c351679b9e37742b39167077a0f2c1e683bf1bae35f46de8577014a3654b2a8dcb2cb236e41b387e70e5e1d3442190cd1aea00e40298075082e4dcab2cc54b2caf11042268dc7261e361ab18c0472c6159566e784471bb9459e6e79167088e372a8b3cdcf22ce11046e356538fbe0d9c6dc51678a96373cb268dd70a92148428e851b089a361c8b3930f1b720d9c3f088010fda107420d861b2ca636f48f19635073a35f404e92091b3d594e2a591670252153c2a68519097e594c1ec83ab1afa041c9418d74aca7040c09496531afa041c6ba804324e24e3c1a585f2aca7029402380dcaca30f64b27c0a501b95936290851b0c42110420d8dc70ffa1cbc1b38db9089a111c6c3930f1b95592e16895e4ac93117c218564780864e3ab22c6ff0be558d6290851d2c69590e1b68493070d590613a829aa17718c428e851f085a046408f90bb1b0d58fe0528030ac7b452c6c3409f813e02943cc563b8a42147c6178c3f06da3102b1cc5210a3a16a41cd56378e9a20121b3c5210a3e0d9ab1ac095073958ce0228086ac63073c755562f80c20202b16c635054958ae2d483a0ac531cac29951878c16461c69e5575883210446694ab9aaea2ae467e840f19ed098ea9f82630f31589e32f866528815896345871e8b1f01ac2c756238d121acab10c01b0052037283bd07704915866b0c82d1058e3b425bdc0bb017a2dea5bec0bd16f9587e100920e8b1f163c1bf561d96121944585561b8d2211da95ec32f2579586675c82c91e814bee92582b4a46b065491a929525f5330ea7a8cc2a56f065495b9234949f53d45278657137d53d632894f48c7f190c31f871e9ec311047b056178e820c92b0ac7410dc9584e31c86370e3d584610080b90379583e35f84db0dc14a6e100929aac1b053c0a880faa36303b48d84cd18a4e14942948ccf084e33426dacdb503f9582e34386850ac958262da9208ac0f17fc2088626ac0b03fc30b90b3215101ee395807aac070db4968407b8412106429a40798d1211da000c07b000201e2b00c5b3077557fe2c5871eabfb195cafc55fb8a920eeaafccc090cb631caafbc21705214c866608a9d1977104465d50b3a28e0a421bec06506f941be26d842720dd09f629083530c0a4c8413e5047807e088c859814ca073411c2219038a71315d49c485eeabeb0d7c2ad854d0bde0f72af9c63b086125ce4b98975006157c62a385510bdd02160308084abdf080405c8ceeabdb16ec1d955eb8b6217baaf4c7150c5900260048dd4a2030d748804bb989d213445dc55e798c231b42718b72ab8b13a4ae2537b806e4dea874c4d121d10a2e2dc828a8f8b1b343e254af861a52ba90ec6052439579601c8828a6eb15c49ba54e58d9a5392a4bc695292d06762c7819ca723084c9c8416182ca058264fc1750935)) (q (ReplayFast.packedGroup 6 0xdb429d8d169a8b14744f9481d86be15d440e4423800a146428d84230f32100c1af83ad06da0ddc68796130aca14ec4fb4d0f800a146c2ba862d1bae374c310853b1a3d108e002851b0c16343c6a28575084612c41fa8537070e367e68f8d9bacbe375a6a2c0051a1e18ec38c94c90c1e184c6a285648847366c6de84231ba5366e00285751bad35d600285751aaf1ff46eb4d0f8e32343c2384d458a76146c93289f6835306a40184d15a8820ff420183ad03ee586c2b24d0f8e2a0fd497c84749a0f27dc2b24cf783e60fdc266447188e611c40fb87190805323e1b7861308052b4668c8cfb082e2af2433c51b0a3a3182424c3fd07fe1c64404c1f708f1201e36684cc900b0ff41ff87152515200e26284c70e2a4a623ffc1af24311cdeaa287368ffb0f046de47e5849a4ada39bc51f1a29176636886d50ac9168e3058798892303d420144218a3a147c687439b8f224dd216fc51d0a36345a156c71907ea11e208cc01b005a0552041c2d5211900166e98ddd000a0ab41cd82df01060ef41e083cf1b7a35f4052841b0232371a20dc45f0962513c2ac843082330754222880881070b7c1cd82ad1bba001428e851f084235f42118dbd08361ff440380831b8e18c421681d5088a0464a838d868107117c041441b8c42148428d841a88471884b31442187360ab400286210a42146c2118dbd2c721fac3ee87ff109a108498b962f1b29108e1cd82ad1bba0014310856b0a42146c20d85d9100a200c6ca87551092596c6ba88671b3e16fc057909d0b024ea46cd43a384fe067216fcdcf1bba00141e584411b8e0e6c156862105be148428d964d0836154c3238805092236943c88d752686365422692451b0d0e6e00286210a42146c1cd8dcf1b720f2c1b387e908350e6e6dc80050c42598c6ee856b0a42146c1ab857f06ce1f8439787df1002210c20d84230b2e0ef41e781030736371c6de8d7d014a59521cdc56b1b7a35f425893312af2168c6d2864b042620e2156cddd000a18842b582ad1b7215fc1b387e51092165c3518dca855b37741568dcb087a371a156cddd000a18842b585210a36372c35196630736106c40188490b2e160422584471b7a373c6c38d9b273212c48cf81290e860ab4219439b800a18846e596631bba0f2c1e78dbd1b9e35f499885592731020e28e851f07ae12c469840059bae001439b83db0106373c1ec8dbd077a3774290851d0746168c2ac839b2cae594c3f543a3800a020c39b8ddd07b6373c2208dc7089a361c09483bd07b236f416f85210a36323c6cf83a30fd61f7c3ff8367083a106c6dc81030c36595c22f85ef0c8610cca7292a125211f8e02480d88e6f020c00283bd1bba2b446be8dbd2c6a1fac3ef87ff0e6e35d41b38db9070a01843f18dc7088a58f2568c083000a37741de83d51b9e11046e3844d1b0e04a46be85210a3e146c67b841d0ffa1cbc1b38db908be4c3c2198553074a1244568811700ca0e0a67bc56b020e35d49f48d95007a1f8c6dc83670fce1e449b347e3870a599a041c0051bba341c04183d519ed020e1de85210a360f7c6e58d7d1b7a58d43f587df0ffe0d9c39b841d089610f46dc8d750206361c6e3804300c24e3c04185010a0e1f8a683c3db19ef372c2238dce8e6f148428d8736991f148428e851f0a3648246c691e32152351468384931a91321e2d885b3098920762d985648fd320043f04737820e1072379c62b0e3d12461c2932e800b375c00284911afa0b7c6ee851d0a32147c3f487fd0e5e1f7440383671b720d7439b8d95042a20741e183cd1b7a373c2d985f10bea18ac379871f0b16321c2b2481dac6a36f42d985f527ce1bfc6c3844d1b9d1cde3f488050f221cda3f4c2df191e041c6ba93e91b2a1cdc3f4881c991f148428d8423083a186c1e185f10b6636f240ec2df1039321e317924b0c7e36946e381210859207640e8d9f074609946de8c8f0b660f342fa86ff1b9d2076290851b10391cde39b8ddc903b4f1c9e4861b1b9e0f3420d47378ad65972248c2df1bba146424887370be217d440e8c870c160a64b108cf706be4ce40529087219a18fc902838a99ef53943f183fc990f148428e851b220653946a4481d8c36148428d80df0206108c3fe88050fba1e4414b8d411b3e0e8c6de8eab008201240238d751b2a592c6c343a38a42147404e85ad07451cde290851d0a32168c2a885b10b5e16cc2da8dbd1b3e02741d187eb0fbe1ffc1b38db90e6e037caa4811502220e3c3cc871f08ca0e0a39bc7e31b7a539439b47e38a42147428f851b1aae0db46a447378a42146c2f9861b0836108c1df810328d6373a248c2df1bba148428e851f0922168c2a885b10b5e16cc2da8dbd1b3e02741d187eb0fbe0d9c6dc873723a247f4a6b93cd1aba19446ad473781be55242008503a9ae0e0a248c5210a3a147c2f885f523a2037c29d8539092613ec6a293390c161002002cdd7000a12448b58d7c89230b7c28e851b09221cdc68b8cfd078602fc1e68dbd1732373c2d985030be91cde290851d0e6e16c42d785b31b7a0f0c67b8cfb080247f48a04737892214742fa87372a8a33ea39bd1d10a3a02fc1e68b9709f6373a248c51d0a3632046428c8707860f346de8dcf0b6613ec2fa40059bae377416f85191b2a00146ba8491278657949a182bd05a236946c3812721ba) (q (ReplayFast.packedGroup 6 0x18bca15866f057a087c0c586490e1e1c3428e87070a3e1084a1f91d908460b7c2788b390c1655fc5d885cb0dc237c46d4887d024214ec436842d08f62bb4356880d061a1eecb164423800a07ac34c83670cd618dc31c85190e3e10bc10f8421287e182c1b3957f000a062c324870d03ce077c3838871084510be10f8421287e062c00286490e1a079c0ef87070a3e21c459f44218316147428f8c5686cf087c0c580050a3a147c2ba913706ce47948ec8d5d1ab2108469843678316147c5b780050aea44dc0c5851f06ce366c6b044238a3e2d44210c5cb1bad0d9e00286490e1a079c0ef87070a3e21c458042df8a3a147c5d7943f174107ae0f5821f8316147c28d8c5883d7062c00281eb0a76147428f84991ab650fc8ec8d352a8a147c5d98b530c921c1c6b194eb194107ae0c581eb23b20014324870d03ce077c383851f172a2cc4438873683d710840c5c18b10ce14ec249818b0a3a30d20c5c18b000a1924386851903ce077c38382df2c260d9c0f5853b23b2124c24a853909f64d4c33585670af218b421180050cde0af41fb84b125b6087c6818ce3165e2e4ca9d8d0083d70d9c0c58519000a0b7cb09851b085e11dc1fe835f03d6118423889f71a1e3452238c18b05be0d9c21781eb08c211dc1c341eb85be062c1b3842f08ee1a2434a87130a320014b0980f503e611c4264847b26a61b5400286490e1e077c0f587070a3618b41c58acd00de1f143fe841719d61b9c5a047fd955a1b9c52e47c599da1b9c5ab46d58a3618b467e8abf082e347a23bc71308d633da217c1f70a321c7c217835d06ee0fdc1b6851b13ee17646ba8cfc885f11e425e83fc87f721349c0436785be0e941fe836d287e0d9c69084a31b950d9e16f83a507fa0ddc1b6835d031607cc8f7943f0a320014b0981f70e1a079c0ef87070a361a24877871f0daa0d9c23a84b307ba15d4683436786ee0d74a1f83a50c92117c4018501173a28242b242df831603d40fb81f3000a192438681e703be1c1c28d87190e2a0fec1fc847708f20d8431d8367092e125416f8cfd166a48b48f78b9910e2348a1b3c719031607dc1fd8479085e001431d836107f2201423b80fd01f207cc9a98367287e47bc599803107c20104331c38b09450d9e38c818b03ee0fec23c80050c760d8423b83f901ea07cc324870d03ce077c383836723b2124c3e2866b084735d44f943678a36311416fc60b0a3635d4a208a3b082e232a0c5c51b03160b7c1b3842306da0ffc1d28c4488470d9c16f818b0a36108c33187988847108c16f84a303161c5421182df06ce1ff422f83f510064eb41ae80050a3621ac27f8b96973b290c47b887112412e5e28d870703be079c38680050c92348c59a887117312826334834c90d72824b1385168ffb146c1ff8663874a33f21b3c2df0316371c2118367092e1ff41ff866308050d9e1b382df0316108c43584a28ffb00140c583670846117c2328b9707ea1ff440186f91bad2e5e3668b398a321c7a435cdc7000a0db41ff840310d6153c2b083470ce121ae0028b39055a18ec258881d10d52ce6366800503e2118c37e84c886cf0ef416f8423000a0d9c24b836d22da4d741de851b1956375a599c54f0ac219aa435c86b1b9d1dae542841718d11b9e18690b086cf0ef416f818b1b8e108c0028b39075a0d9c35886630dce15d42fa4663875a0d7c00283bd0a36182c4fb90f11b3d0d9e16f84a308450b7e0c5842308f6001428c943f23b2124c24a82df0cc62ccc59c8367080611943b586e790d61b9a1b3c0050cde0af430583f526ba2e5c33585670af2087e6eb80050c921c1cb2f8db91ba636545cd8b371a4e0d9ca75821f0fcd2e5e1fa860b000a192438781df03d61c1c31d92db1bae597c5cd8b3719d2050c186935896731e643fe8d750c1655fc6eb4b3388460014331818b287e124c8ec86490e1a079c0ef870713e52b4616c90be93e7340c5c98b2f10e313d494991de8cc755140c542df83165514211818b287e124c24a866305bd21ae1e58dd68cc734042788d2885bf108c0c591d905be124c24a866308061194373476b8aea584c33546e78a321c7c25b8dce8cc71c340f381df0e0e2e7459c8d290286182c692965f0dcd0b7e002943f092612543cc95450c164d746ab8d008317108c28e818b0f320ffc305836d05be125468d849508f6001428e8d190cc62cca0c5c4230a3a146c6d2842308f6001428e851b0316117c201860b1a2e346424a8b331a36198e435876a831700143318dc7084611ec28e8dad1b7a27cc68d8b33103a062c1fa886b0ed618b468c486b9a8a0c3c16c8cbc8ed7147468d80050c921c3c38681df03d61c1c9ac86ad028621ac5cb886523a214e468e84cf2cbe1b820c5c51d084636f40028b331b5a346c23d86490e1e077c0f5870708064b6c307860b19ce0c349ac86ad028621c45cb876b23ca062c87c8ad100de045a6e3c61306ee100a6dec423094636b628e851b092a3182331c423000a1c3c386851d03be07ac383851b0cc636962498c608cc718f423d86491a2e12545998d1b1a8a4d64356953d028621ac65e8b9710ca198c8f28d1d19f613c43724d45861a42fc6734423800a147428d84231b5a351431d8da508e1351638c94c929660db430580050a3a3514a2085751bae597c68c4dad8846147428d84031b4b) (ReplayFast.packedGroup 6 0x51ec44e4b0d913a2c344504a4989d21344450929911910bbe1778b7a948341bc520872b149141be39387291479158e1af8a231472291482d8a0e85df4a64202855f005e15342ad8361052a0d2419d83450db219cc15c906f2516158c98b8baf1d8a25444af893912ce255c49e89410a4217fc39182ef21e54c5e017801d02b141be2af83490a9a0d14339833b25320d741b08a4f20de4b6c49c896712c624f41798940a0df0d844b3895720de25525bdc02b003a03645bd5311881e106450e530f921a4b6c48d52f981724b225bdc35f07be2dea972c35f06c24f2a94ec4150816286288ac5ff2b312dee5bd854d0ab60a542f84b7b86be0f941e2894c935726ac48589bb136e30245bd9114a3f703ac20885ff2539217e27a84e712451fde8fd87f710bd4ade24b92a98d125322952c689092a5322202c61706ba0d7c07f8404a54309349485299834a4a9294bc4f109b228e2949c60b07f94a4692d92232491425e07f9096a51b5014887812f02b94a2e3458303060207e40b895bb0e3d499634583012332549a92ec6bf23721c843289247903e5452922c651091a54a2916c4f5174548862ba85f0a4333dac7f682cb1df9481600c8017039a06c28fed5c52bcd47be38f84bd1a45472e1ea8798a2fb19a435c516da9160cc489751038dea57c287cc19509da02fc0c550f18406135c8c050ef89de080c8d450dd89361ada858c0ad07753df62c5868926593de6b0c88389d5716bc2d8871e9d2f139c6254e63aaa6540a72cc417081229fa6f8c65b0916375a535c41914d537762448c049baf139c29f4dd3896214426e7c72509de5502336c5490cd9372e628840f18d1371e38c86b6876303e41d84dbdab7e3da42b48f669b73197c332856499c3338420a8aa89b5b3de43528f7c9b5310643b84da598de0c3c6034d9fa9f62bf26cdcc4515fa123c6244d959fc610f47f64d879dfa111c77b4d7d815e0f826bac58b0d120e0a6b1c3cf1cb12ce659c8e949ac31a2423a4d5d9df2112c8274d5b87b24d526acc40b189d355e07a80ef076d0a9e31982a69a8f3d543518f5887630ec43cc4d458df2087a5a6c40f1699350e30595669a6b125429d4d3184125372152c63305860a92504c69529a520e65048f6a885312c4abc421180a615fc1ad80350ad2084404985ab10721e043ef873908524c425bec3cf1f992a3e5be8a8e9a5f16ec25b83b89a4b02bc2df825e9a4718fc21b4d1d896e57b268dc4b1086d346615e95fc99df138c6774d17ab0e42fa68ac0d9211a3dd2131c25b01f2098a687c5490ab219ca11ac7b3041e18cc08e87850e5a08d41c64d078012584a346c5270d19208e92582ba8ff31c8c9bb41dd87261b1c0cd9221095e208c0ee87f907e1341614291049a0711bc1c14d0186520aea67bc0a50802184ca4d853a99db09fc9dc87da99d70d440b2877a901f14c4228880f105912be299925d095d33a6267853890f7105443d4ce78e46560a671c0bf0ba609ca5d0c25b04ba009c5d04cab86da557a650d42110c74f4435947a18a8e154c339426d8166073c11480cf04da096c3d08f2d1d6a1f3c16083208e6b02cc39a47c78f8e218a62bc0ff0c7e5252626c25b014e552a5dac68b0d6d2ece300872b00f610649724bb18e5601ec20c9246975f388476d4ba78c264cb25d0c5510ab20ae4a934b9dac3a57e41878b998ca2302a59fcb3f1d312e5e5fe830f18912e56a7a8d4296ab55e496d48ed83a614e2475c8ed11d600c25a9c3bd0bda40925a8c3cd07963a5a5a4c1212c592cfe82883cf20652ce682683cf205d2cd638c95d106092cbe2d983b895db528c0fe4acd8aba153c2fa4aad9cf23f841e18fde94770f7cb0083e694130874b0c89f79fa60b1477e49f38ada3fa22f6c55b0a9a17b2435c2192bed219e955819d292d20360b6949d10131a2c18142ab85560bfa401ce631f663da41328e968ffb15c486d93748f8b16042cd45db8b56176a152c58105d61674421908f0f6608ec00682a48f830844049872c8f7b083c8be47bb88263262387c01f2cb1150620c8c4e8a7f1c949ed42398a8214fc29e823904a51506110870f0f0e15043cd82528e6f15b49e1924127411c3e9c282208e1b532c58342f38ca61b04390829f06160bcc43b86e50cfe21a43de82d308925202179c7c10f9e0bca382c4ef04064aa2373c4db110d1b5626e928c8c5f13749669213110d1466074877e88e31c14381842708b612b4217c821102d079ea9781868317080c8e540058a4200140c5851d18990016238943f000a14e423841df85c6055a002c70f08e2062c00286490e1a14840f381df0e0e147c27e84fb0c5e10bc24a8d04885f11c4290818b09fa2db423884fd09f6001438381df03ce148438686490316146436a86e70cd61564b0987370bea037c217473785260a64a96462f892618ba387c53b08e11b9e00285750a92062c6ba9465085d1b566978871167918be6a38b4910e22e9a217c42f1bad06a60d681a888ef0104b1f44718316148428d8c4e885f0f3c6be442d8df617d2211d2970dc90b7e251849d06da0b7a210d0bf2af242da1b3c3fd19ee1e6216fc8090805087e2ba85ec8317062c10f800503d71bf429c418b8a3e0b7c0c5821f0a3a35748ec8bb503d61a64002866f16aa050c1718d8685bf00140f5869906ce19ac31b863b0c72))))) (q (q (q (ReplayFast.packedGroup 6 0x156c2aa8405266226744669127049a261a108ca41042210ac99884ad0bfe3c32256ca41042210ac256840d0d8e14741a7896311f643a4268852d105620ec33f949a895b4cc41a7896311f643a44e3867f11e64d0c48c442b8d8e14741a7896306ba0d7c1b090e9118a22d433f842b107620ac5bd840d10922302215c5ff0c02230420288a88423066c363834f041210646ce896311f601ec415881f0832082428e83bd0db6134425784ad0856084444b86750cfe20ec2ff8601142210144cc467591f601ec418885d105610641aa88251076189c9fb867b0b5216548698bb105de263a108c8fb00f620dc415820906ba0d841088825107619dc23c815f0ef603a40758674904b17fc3008675938e10144c7421191f601ec415867f107617fc30082ef06ba0d7c1b08849132d0776520834f12c60d741b08ed303ba282c506937f140e22f4874851b09a21b1c1729435140907764b1835d06be0d840ee94d3042228f451a90e9109228aa108c1dd29a61014520834f12c6084428e86c70cea4c5c4ce89fd119a1c4442084d901d2105c3ad885d1042189c90383c9021a081447c46758d8e14742028a41069e258c47d835d06be134c209852d106619d4516883e8ceb19f433f898f0cea22d2108c34f12c623ec1ae835f06c228cc4cd94951192139428d84130a5a03a45d98601041250f44158831236a1ea441d875b079209ec361810f201e084480e41dd948223ec17793550bfe10240ee8a33133623242728209256250f48da80b310494d5651e8a35133e101c9aa4ed3a662534ca6e82ef1da6495e2ff8605133d3b4e52088fb03ba28cc51a84e5080e3b4c418885d24ae260aa4ac35d06c219f433f9494a9bb1484520834f12c623ec1ae8361141628349bf8a0721d2134420686c7140a3b4ca1ad2db105650d44e241dda9ba134c20381dca9bb0d3c4b193172b01534e520834f12c623ec50c8a1d142a280c28d90e90826134436389c70a5a19fc419883f1e1b180417789969ddb0fac7764f0986c240a2776c35d1dd93c061ae835f06c23c2478683eb1e0151c61039470a22b103488a54cb9176103c20c89ef1d4e27ea7cdcf9b2bb926461a783531321532644e933111dd52ce30085ff11c2101447748a183fe0814450549d86ba0d8433e949c976308245d854af92c60c3c46d48e58abe15342ad855506ba0d8433e867f11e24b6c472529d9d4e4a7298bc35d06c219f433f9316a947147c28e8a2493270d4c4c948e786be0d8447351fb877a15342ad835f0bea47ea4e3c35d06c2271c96d8a10916b0d741b088b4854f19fca5782a70d594d9e1ae836102ce05949b3549d8cfe4d9a4c7c35d06c2263c96d8998a9370d741b0895525b624f2987c35d06c219f433f930ea92b289496d89caa90355f4416547b85de2382a32c299119950aea5c82fea7b710fc81b53c988763bca954c35d06be1034aaf89ee945b17e41fe49fd8bfe180450c8405133923ee4fe942b13fa23ec24088e891f711fc9e688fa93fb28b423d92a927924f6c9c289f9091e27f29edc35d070e23a2516d3db1452157c2a6855b0aaa23c42468a2d279a27c29edc55f0a9a156c2aa93daa89f248c2858a0a91f7120447d542b88fa120447c53db891623c29e4c47b0a754ef63008a1ca7733d647d582651d114eb614c9502a75307d438f425f8056156c12f9193071239a408a9164a7331a2c18047f9803a0ef43fc501fa056407c1e18e90a71f1ffc28a50099f920b1c80449af91624cc44d74f9582b23e524b9c02b005e009400e8973270b0d741c352e98e4a4ba24c9c2ef13250e261c48948a6ff18042ff8995080a280a9bbc35f203d48be177829a8b0b16149174f9586c23e54822536793a64b6c517535992ce24d44af888f12614d5626994fca6874cdc015850b01aa28ea99bc4ff25c94cc61ae835f2abd201e1af8361100d4cbe104810ca11708248458532a62317d481251fbaa164092753c35d06be4a4a438c1ff137e293c43842ef85260bba27dc4fb25c934561af80d50a160f923fcc02b01b911562e6959885df0bbc22a87f893130d2446b485b8be240923fcc7f9069224023fcc967114a133c2028951120224c414a833b12be250420887230bfe216c837445585de11544528d15036600ac00e80d90a9a156c1af87f9017625e414a85ef07c11fe6202897d01d62634100854d0ab60d7c14a85ef131210442ff87f907c225e268ac2951a29239e47a87ff11cd34562a6855b0bde229405c81b30056007406c8201099e10141af83611a2a28740758ea7021a1d6488596112392065c4f187ff14693a9e1af840b07c2283268ac8a5080a25448fd896688ab0bbc14a8ea7114a10140d9802b003a0364267854d0ab60d7c19e86ff068e098422a9311265e13fc8128d1512f14cbe9978989146a287405c925b235f46bc850532fa1f624c222ac2010abe15342ad8555130e28644f08a3d017203ac2088454a62f273c96d8a28a4c74b6c4e24ea783662294202802b003a0a5428280db0a0a15342ad835f0be23a9c81289789d4f14141af8ea7204a2832753c0b909f6141410084cf005e0094015801d1d4e173c5038a03032e03ac208810d0eb2442c93188ea9d4f4c5c50184111d4d4c5e1af902490b7216ca1b4b5386be2d4a879c5c30c4d41be2e692fe916b22d496d88c496f7) (ReplayFast.packedGroup 6 0x157c2a6866b0bda1b1432885cb20a11b162af854d0cd607741de807b005600741ae835f06c2279c3ff851514722d4c0e886c51446557c06e46c586be0d841c9840920ba3c1c222905883bb0ef44b1855f0a9a077433585ed0cf61b1482485cf131919ee1de867b09e21c1c49441dd877a15342ad85f103ba0ef41af83c511230d0ca8541dda5ca01ec4ee84d903ba225c03d92e513ba136421389db1122173c4b8489186be224483041dd877a077244bc361206d22461ae835f06c20e4c42489d890e3139426c8a328d8b1944ab5450b867e293a1f6d051204e0f2474c407b92c601ec36283ed23f6157c27886510a9a19ac82583bd0a9a156c1af81d526210fb64a683ed23ca142c48043ed87da142c4b186c51246194442f87210d8221c41e886e503b2585a438c50b05de241c126890487db1b141f69299112228cc26d887091230fb44b186c50abe153403d866b0ca2139c82543ed87da1b144b18651141600bc012802b003a550c4754825861a45da1f6c4cf0a0220944b186c50ca221c41f6954311c90fb61778501099e22441f6899b0c0a180450a8ea71469224628d953087db0bbc1ae835f06c20fb44249257277a265a1f6c19b099e1b0475386510e4223ec1e886e50412220441987d90a5a47cc1f68299118121c636289630ca221c4360855f0a9a01ec335834f06ba4c5c51989cf0a3a066c44891f3112e28f47538a192a620fbc1f69054912f4c5c39088fb13fa20f4436950d061a23e2448c6510e421b04923482590e21b144b188fb104a28a498b8a33139e1b9e256842f0dcd209636289630ca2157c2a6855b0aaa2094aa188f090e30d741b092db2946258c36287210d82157c2a6807b0cd60d3c1af865110e228a498b8a330dce109c3ec905f20ae20fc1f789fd14323a9c51e48718d8a258c328835d06c24b6c17487210d822094512819b12fe1b9443b82ef0f9e48c44c74825a9461b144b190e90cfa194439086c107a21b94104887711920bbc98093311336181450a4707899e4a6494b46c580f6259a2c9c891040e23f2285c6c500f6258c2858a45032a460c47e450b92c60d3c03d85930d8a20940ca81b3063223ec017802b06ba0d8429188710a161c1c3938a4b05de3a9c29c89a1144613e407681b11472225c51792db13a623f4186936703fe050c3b6489791f60094015847102be4eb2438c35f06c21aec3638a39098b13e4262450b92c60d3c03d85930d8a2094a4e835d06be0d844388a23080a3a9ca1f89a114962124a518a390c02142c517487192c601ec2c986c5104a527429c84f9147221c417789a090e314840ca834f06ba0d8430280ed110a20fc3ec8887145e4b6c4e988fd03fe33aa412c4cf09d214e452246c589ea258c39086c10366157c2a6807b0cd600bc00e86510dca21dc3e792ef053a055436289630ca201ec39086c10dca22043bb887d10da065447d8825257652bc47286ac904b21c447146c5a3260b9a361c849144519d62498a2e8b2701ec33a86c10b26283a33ac07b0cea19ee27984f5141d19d603d89630b26283c39086510dca21dc3e782ef132a4bac4bc4593836647ec03dc59300f64cdc27d896311f625344ad872921f224c22c9c07b06c2421c480450baa22221a0c5c35f204101ee03d853900f648940c5819b0d8e164c2858a0d1d4e280c177899512f20934ad083248a1701ec91291d106be542c285459392c61c9c267807b244a47440c586c70a3a0d3c1ae835f06c2164c48a930f0cea20fca9587d91232221c424891a8ceb0d741af85f90bfe0ff448c45938c3601ec91291d10316258c2a6855b06be0bbca85885b0e4e133c912819b0d8e14741a7802f004a00ac00e835d06be0d849bf89950b261f644438a0525b6212447589c5140607fc68445938e4e0d741b0937f107e19f433f92631409142e37f9024831701ec015801d06be47449128a0703160384812418b831601ec91281dd8a9a156c2f8418b80f6258c4c18ea7142a0d741af91d1123e062c503950b017e409437d8e9d0cae0d1c4db418b86be17a428283dc80f7258c03d81dd1466260c39488fb06be142c50385e91d4e28542c988c907c234541ee80b3123e133c0ca818a8b2723eca99882b0f520bbcaad899a8a1723ec108c299119210ac177899a83bb01ec14c821103ba13444b188fb0abe15341a483470a1e19c48258657135622c2215c415041234c405e925e8423077403d8a0b09b20bbc4ce8ea7143253f494e946483bb01ec1af85e907ba142c1f0802b003a0a6406c407b92c60d741af83611482077403d8a3d146a43a4515821105de267c3028849143908461ae836121d228ac96d89d10cfe1b1c28d84d1069e23ec1af88f3107624944158891041221249a188ce80f707741de8a410db60d3c4b188fb06aa084444c8a33292a146c2158a15080a4cc44cd88c90c02082420c807b17622ecc41595990b26165441d86c30d8a434a215c42b0f5217fc177899b01da474c4c1442b881a17fc47d882b10b245d403d891f119243cc68a421194820d3c4b1835d06c214743638211262e27f441d883f0e2221643ec87ad085619d44e792db1452109c33d46758a3a29044fe8963262e20ec42c876511f619d447c830d02ca473233dc6d50ceb0ef4a27892314320d7c9a183dd119a170cb0344ad884e533a215c55f0a9a)) (q (ReplayFast.packedGroup 6 0x5a64b1872903ba14840c5807b11f60d741af83610ca2195c32a864b149e279ca4e87ff14721344284882f10662064108839502d2274c1a882a9095240441f7883e8553062c784416986c20d7c4f387ff147223ec1aa835d25b60aa4517842720a6116c7ec836502d24e421a1c0db00f60d7c1b089d50ffe281a153c42708b607848d641dd8316157c2a6866b206607740c5807b12c623ec1ae835f06c2194432a821113ce288c52287ff080a4cc475383fd147226844698a4b0bf213445d8943d041242548da41dd81b6258c1ae835f06c20774424859323ca280a0eec18b01b601ec4b1802f003a0d7c1b081dd0ca2279c5078a2f11fa1ffc8f28a3902aa56dc49441dd8316157c2a6866b2065062e06d807b06be0d8415384a703ba129c153818b01b6258c1ae83610a1619445078a390a0e29141a1901307d6288c9988ea711a6106452543438ca2133c2228427068628ba285c4a7054e157c2a6866b01b60d741af8361203240f42b184270a16280c4248a048a17157c2a6866b06c240f415384a706be0d7480c8563084e258c283850b1d4e19ea285c9630a1619ee51189c7143204ec477450b86ba0d7c1b09331109223142858a288ac7036c1ae835f06c2281c50a850726623a9c4248a331192142e20c8eb0894f0a9c0c5855f0a9a19ac06d835d06be0d8494c867b0a16412c80c903d094e281c50a8ea72be90a9e0c5855f0a9a19ac4b1835d06be0d842b182a70cf61ab432889292982137481b9015084e0fac3618a2e8d5b0d84825903d094e247c27a94c08cf7157c2a6866b00f6258c4f389dd0ca2136c82542a78abe1534335807b12c60d741af83610ffe2014153456381b601ec1af83610ac64e3c4ea45638abe15343358963005e00741b08563207a1944494815511fa050c77945638abe1534335807b06ba0d7c1b08563203219ec28887ff13b227849988ea7117210644f1467b8abe1534335856306be0d7480c807b12c600bc00e84f90b2619ec213891f02aa19d4473467b8abe00bc2a6855b0aaa007448d815511e219d60a18efc8b270d741af836108a621244e38a23123254ec4774563831601ec4b1802f003a0d741af83610ca211144f387ff1472109c517884914460554776418b8abe153433580db00f6258c017801d06be0d8480e90270ca2110422289e7141e062c77787ff1472109c517815506870d741b092db13a623ec2838a4511fa164c1039367061a46720eec5010ffe275209dc67f1049036e03d89630abe15341ae835f06c2036c75381dd0cd604ec3ff82a793ce276432890188277157c2a681dd0cd60a9c4b1853b02760d7c1b0901d204e194451c84270cea280209dc1dd077a036c09d855f0a9a19ac75389630ab60f0435686510bea4142153c1dd0cf6157c2a6866b01b604ec75383bd00f6258c1af83610d5e1ffc28685630ca2412a0eec0db02763a9c1de807b06be0d840ee82a70d5e1ffc1a1850e8d5f278420389d8854f04ec8e883bd005600741af82a701c23ef2153c35f054e0d8480e91d103ba157c017801d26a6409c22281551ddd0a9e09d91d103ba157c017801d06be0d841e186c51f7a3a3c9a98e99088a055471c41dd8a7204ec1af913d054e036c75383bd00f6077420389d911223a4a0eec0db1d4e4b9415381dd03151426394852c827704ec108c35f203504ee03d89630abe15341af8361027614243ff84fb0421142606d8ea712c6157c2a685090cd6058c356ca390726288a284c13b0a72142436286af0726247c35689828d8b14241de950a8d5f036c7538509123225f4356c0bf1d190a9e03d84cf09b213cc33d92e513ba0d0c48f413b8276133c43892e50cf504ee03d835f06c204ec3ff89e1054e0d841af87ff00f6421c4888203100e063c4b1872911f614b4416910b06c20d7c3ff891112e202fc0de42a792c601ec1b0835f02761ffc2af854d042319ac4f381638ca240ca09dc0db00f63a9c09d88ef0726239a09dc96301b63a9c0ee813b04220e4c0b189c68423258c06d88fb06ba0d844e592db093a08444b941dd94660e4c50c413b92c60c3433f80db0c3601ec47d835d06c21ca4296948529aa20bc09d87c310da0a9c35786ad0f6a15ac222873126e6404a06dc07b06be0d840ee89e30ffe28d43628a3d01b63ac41ae835f06c2212450e84070726406a06dc96303ba01ec4f1836106be1ffc51a84d901b61b1438383bd206e4074814903d0a1a1be41e0903a8e0f19441a18a4a8d8b036c1b0835f00f607744f187ff12c6157c2a686c51d6247443358a4b0ca240f2362c1dd0d8a1fe450e46c583ba0d841af807b13c61ffc51a88fb07261b14758870726ed1b161b0835f2039036e1de802b003a03840ee836106be01ec4f187ff146a036c50e83930d8a28f4492885b017e25cc3838eb12039216e0ee836106be01ec4f187ff146a036c50e83931d15036e0ee836106be01ec4f187ff266224941de802b003a0d8406d88cf01761fe47588e8e8ff30d741af836110911c1e24989fa8d8b07741b0835f00f6278c3ff8a35124a13641de896311f600ac00e852b0e5245d4287882b0fea1b144cf924f143a4cc406d88cf01763a4a362c36106be1ffc51a840520b628720eec1dd077a15342ad835f10b507761de802b003a03840ee86c50ff204541c4835d0a12198a362c3bd12c6) (q (ReplayFast.packedGroup 6 0xe241af81150951129e1b2861b0a9a156c2f7825f85de23ec12f435d9ea2401c1338fa480570d741b288fb09b212b447c872b0056080c46b84a70a5a133c94c84d111e9129e26c84ad11f200ac10184a706ba0d9417788e110622174447898911f900ae256836509b223e447d84a706ba0bbc4708bb1113a1caca59802f004a00ac00e94a9237e5674415882d0b86173447587a9221623f49988d15266e23bc46b88f5249209a485044ad86ba0af4017801d02b212b227dc36501b601ec47d872b296248ac0af81670422272226cc07b279a007401782bd02b20d7425688e886bb0d7429d840506ba4e12202c3650a3a27e21aec36501b601ec47d835d06be136420292a5093227c44c988e91176059c2088417040a27bc4f5943f07fe47944fa80e50316244a202c51f09b20d9430d84fb0ac62864202829a8a3f13641b2851d0832116c28f859289f70d9444e841911f113661b284fb09b210342b188f889b313ec1ae835f2abe27bc50c845b0b26133c26884d91429158e15e80db005e00741ae8159028e19fc1f58edc89f70d741af955f057a01ec017801d254a126429c89f111d227bc0ac84fb028e158c4fa44ad828e17b2253c4a7003a12b401782bd02b20d8406d81470bda2ebc1b280db0abe153433986f91dd2188477545ed81b63b8227dc49b057a0d9430d855f005e153400e84fb09f205644748a010ce617b44f581470b9653c2311c4271dc5164e1b2840d083253242c985f994224cc4462459386ca1cac06d88fb040e059c0a3940e8a3b4aa4a6544ad8a3a1364256451d91f625cc1b280db00f60d741af836125b6125c9528849138627bc4fc88e902ca1cac206851c89b30d841af853925ca4a641ae88050ffe0af41b2855f005e153400e815b0ce613642c9840d12323c7451145938abe0af42a68673003a00bc0ad8a451e3a248a26cc55f057a1534339801d005e056c15c908d1e0912b64b982bd00f6157c017854d0ab6155400e86ad095a136424c81590bf2164c51488f1144a13440a38f0e8bf30d942fc8a0b083222f22fcc365082e104c466459392e601ec24c836501b623ec7848427146623d4395865489b30d941b089f113ea27ac45d8427082e136483144ad8d5a25d44b9807b0abe15342ad85550932261c1af83dd0b860f7c059859312fa1014311835d07fa17e400e802f057a056498c8361095a45ea311c3650e5622744708209083248f2256c36506c2051c2568419118a232452484271e2912b61b2807b0d3223ec1ae84ad0c461cdc77f4593803a00bc15e897300f6056424c867b145228cc2c988f88cf719ec1b246ad86ca157c2a6855b0aaa0d741af955f0a72261c4be867b881a19ea33fc0db06be3b7a33dc3650e56036c47d897f11be19560b3851d828e51c2256c3650e56036c47d814724a50d964a4851d0caa257c49e836506a2036c03d88fb06ba515414b8951126a1484076894908b64f344aa88db12b6059c34192d7040e1d943b488150e7a20bc256818f296e255c40389668cab01bcae189488c9701bcae14593828e158e2138f008a3f133c524451d80f60bbc345855f005e15342aa952729721acc16c86728a131a0c25644a78abe15342ad855511b90e56274952086cb0d748b2838a85531be42fa40db91b601ec15480db00f6157c0178555072a0ae41b2868b05de549a1cac8fb072a129c284861b12b6081c95494a910622174177850b868e4d62284c3950532257a253d5c3004a00740438395022a01ec9e682992326036c015855b04c20d741ca835f2abe153425385f10bde12a637f83de894f0d7c81283e112f2282c5068a03081a3dd21cad1650729116e95b807a872b0e2406d839500f61a2c2af802f0aaa0bbca9382b907df0b64359439586ca0bbc1a280db129201ec24c84971142264447d8941114a25544ad893d126a240428f816701d20654274814319d61cf441b87650ede14bc0c2810703710d9649c830912790d566fc8e0286871f2c3c442a9a79a2522108c68b0609036e19d80da83cf1cf43b781b683bb1c94298416381d24844b0840db86720cf41b0835f0ffe0d7406d92db02c6051c017801d02aa157c2a6867312ce05a632d8efc82c726fc48589b7136607fc0cb91b9104e1de48ef40db8abe0cf42a68673005e00740aa82ef004a15541b082b704923b1406d830905d6242c0a18ed081b7157c01782b7067a1534339801d02aa274c48689a30cb6050c76c82bf211a3b0a03dc07b12020d240b1407b80f6258c0b4872911b6036c1ae925100de198c1c4407b91b601ec4b1830f03b9062e28e818a82d3036c0b1807b067a278206dc16929ae036a0c5c14303cd036e0b180db244a27aa0b4c16301b648948e881690316280c06d8915005e0094015801d11d605540a18f008317058c912834301b6474448a819702d2281427d94a312c600bc012802b003a0d741af84052abe0ffc4ca88bd01ca0d4c10088eb02ce206a0b4c0db20fa0d0a0b1c16302d224a40c5802f003a23f40aa81431de105a60b48163148a036c8f28a0e82c7258c2af854d0cd6062c0b1416982d201ec0eec941067224e20b4c8fb12c6062c4b384e70a1220bc436816900f60d7c1b081dd042227043ff89cb254e0cec48642118cfe0c2ca8641dd857a14ac1ae836125b6157c2a6866b11f600bc00e849d1f29) (ReplayFast.packedGroup 6 0xce446888ad246e1c9496c86bf2ae24a9c41584af21e217442e3883b0293193c4368397029204f42c187bc806b01c40ad829703b206644a78035130a2484105c24d2b424baa01ac3190db60d3415e8297041600d41268903112a48ea01ac2970fae492401a87ae83b301c40ad8297113e22fc46588a70406065412692490f5e1eac41987d124621c0c2748532833301c40ad82970332285c4c28921049a080405c9249244648e20ccc07103320a5c1a3894f124e0fb44c5419980e20c6414b894f033224242f6896901724a420ccc92d052e086c10a821904f901c614b821b042a086419d8349068a01c44c589e504fa26f2038c3450676056c14b83530436082c10b81d90332285c44d898513be26e4302824d24921eac3e894ed053e2734504852d144e23dc0388a3e83330d1419d81b3127e0a5c10d8215043206644bd89ad04fb09344694199852e00d43d79249049a24b201ac2970c0a1b0439282090a3603a41a988330eba1fec68895330a66496c894924d243a13ac01a8053033209f422b88850f62115213ed0e706d6160c13e419986b2025414b820b0fce1f843aa80130fda031c0cc932b2b4248c20ecc29706a6086c10b88bf1196229c45b88ad0a42181439286c1049a49243d787ab0f5a20cc3fd87d10e224874a769231053e07644598535141212a222ad24d243a49248d8932b0fe21fac3a687df269e121487343ed81724a820adc3ed02b60a5c45180e911fe253c4968201017204343ab87a92492093419e893e82b7228c1f6815b06720a5c4b288ff125a24fc10080b92472537c975415b926e15842a78673043608540ad8f0487db47942ae8029076e58841a48345159a115422d8977131625a432d83ec91c301a47ea48df89c657ba46ed11b11ba557c1c2853a91bb03d488d8401174e0ffa46dc72b23b9235e05d90fe91a73e7c467cf33057e3e8a0cfc19f03ad233607e8030919308241e844af832e080c25748c588223dba1b4d36506d1230e68b858f292d168606681168b3f51dc2c2453d8b4214f42cf45098b0e57fa217c42f0a11007600e8db888ef007423b45d9803a17620d4c01d0351067e00e819e91830074b0548bd803a583245dc01d243d22e600e9626916b0074abd48b1803a5632454c01d2881229600e92f0914300749704615803a185244ec01d2505226600e9178912f00748904891803a43aa447c01d2211221e00e90888bef00742fb4031803a00c22b2c01d0ac921c65908c0890db086c10a821705a232a22cbd2270b2d21ae1d2856290bf371c316485b84ce09ac72a48499c7e09a4791483f9f12099472f4827868a0d1c2b0821b005a08542a7801b0cd6572a2fcc5f907c1209634484970d6d1ba610186e8888f080c974439584060e5203dc44700f5206e07a91ca8d5b0a0c356467b84ce19ea403c2e3233d20162c58d028ff304bc68047f78ada4562155c16d05551f0e1ed946a8ecb028c95e43b18c1e0ec239bc0051b851cd60028db28e0f00146c040fb803a09d414b80fa8dd7080c8c046e98e4a49fa373c309253d1b1605f94e082c3084c0b046c39c2e1242357c1ff23bd1ab62dc90c88d071ca4a9a467f8e4a469a33dc571213d195631d93d88c9707fc88e44878bd2121a2fcc3e70a020eea2f6c297134a09344b445939fa22df4739456381ea1e622afc21b042e05940b3893b1412254a0adc02d0036056a2add641052d15562ad84ef0aa9156e48e84d5124115562718a308a9b138c95d452d8436085c9cc451f849a24fa28ec29704ea431227dca09093912b676082c11e8d12a622b88c2852f24cc25684fb052e147420788a2852f12a414b894f081a257227dc93309f60a4c45144fb895a24cc254894f01d60a544ae872b0bfe13ec1a4892d0206085401482190036036447f8e67253513ee4ae892d129e153c2ae85ef12ca13ec2e687348a3b12a44a744ad895a2562285cf451e9e0b0475e44ad92660a4c4998945095a14ec01184a90aae124c8c444fb842a0864496895d129e10447ba44d989f20eea256c02300360202254c0ff0c2e21aa217c42f110d129e34186e687270e4c3fb445b842a08647ba44558ac2153c339443d88ca0e0221dc7230b9a1b8a202c72320dd00960d780248713184414843658dd61c0c3744361849a18048de8624864b066c363832504e21e943e9435f8d621c7a177c1d1014a485a12fc5810ada167206dc6870b2101ee21e9036805f111c21d903c8057137427a84e91ac9009610d82190dae0cda00ec949004a25cc03d84990abe15342ad8555130e009446f807b004a036c017801d06c200ac1a28155175e199c4828cd5131900ae012802b12d9009612f864b0049097e1af825f040e23ec1b2852b080a52a4418885d05de186c015850b1271009606d8025003a0e240438e1887130bbc8c8835f04be081c1b2872b0a56036c47d845b09f6103420c85f902ce4b5c3b4882f0a620e241a2885f161a4cc41a38a22871300ac4d7425f84be01ec4a4849906ca00ac4dd861b01b615342ad83890cce17bc52285cd1fd50e2612f807b1292126401589bb01b600bc00e8361175e0d140aa435f84be01ec1af88f9093223a21afc02b11c60d94a5988fb06be53242068345068e235c47e820308a90d7e1b288fb176251ea12fc3650c3648bc2a683650c36156c12f85f1094e)))) (q (q (ReplayFast.packedGroup 6 0x15bc1e085a907d61c742948dd50c5a50943108a1b0f020da439d800b073d144e6e281f50ba237349fc87b10012377c2a681df1ba25024a0b87491b4237646bf82690b563754a128d33109a4eca1fdd0d1007a1d42117cdd5045e37140048ddf0ad650940fa85d11b9a4fe46dd87b10a9a077c6e883eb1b7e5024a0b87491b4237646bf8269079e188469983fa845f37542e880091bbe07d4037839903be148c293852919a6333c11786a5163e081c0b392292bb908be1cc8dd5284a07d4293852519a237249f784311b12152c8e786591b2d00261178d7f0e9236fc0fa81df1ba217446e6940b22ba4fe46ec86991b7637540048569284a37142ce90a51b6108be1178dcd0a46149c5a7871b0d6d08be2ad8513007608ba2adc0950126193a117d3f11b92047c0fa93f91b76002402c8daf1baa083c119835b0e5a1ce43c387970fee16146cb82eb0eb2369a0facd77045e07d49f9422f9b9a1c6c3ae81f5845e07d46ea855b1b8907d62e3822f03ea36240be8760845f08bc6cb474983be374429285292825156e2b694250732077c6e885230a5235dc2ad95e50f121cc484e859b1bb21064208841707b634aa2adc22f073235dc6cb855b21c907ee3c4873126e507e601c933e83eb08bc6c98d7303f607e4291852703ea17446da874909391d861cc8dd500121eb4af247498d3200e41cc8dd5284a4cfa2e8c5230a4e1c6c23d86b7169d08be3a485230a4e1d84117849d169e362c2e88df51af200dc6ea856b1b6e453c6f08445223e37ba3b0c7490e361aca3a4cdaf1aee4fc46e4874928751d6616d87588e93047c0be855b006e0e640ef8dd10a46149403b87490ec205340d994028f7b154c33847b186ae36ea3d7c66d26911eb63a3803900a201da1ccc3991b5d1cce00a910487331ccc6ea943b07321ccca1d82cf1bbe1ccca1d82c1057a08cc6d387598af21c6c0fc83050c7a4c1c15b47338e6636241658d968e671c6c3ac86b322ba1c6c3ac87330ebb1ad42918527169d1d660ef94391ba11cce6fa82cd1b311c5e16b90e086d70dac27784d51715176e13385da8e230bac5a445d183f607e40fa85d087370e6c3f3464fa7ca36fa2e8cdb51af205f46c541df8c9e1c4422185d103be3622388d4310c9f1c4426787170a4e149429487010c9e58040138433284d1c462e885230a4a00ac38884d109b62f02388c5250a4600ac5dd84e7176d193e2e8864f1b7e1c44399474d89a2136c26e8bc10bd22ef2399c73309ba148c2928529175213a46a4471187d61c442208dde8e231d34a0f87108e9b37cc88f8de28e67148c2928529175613445d4464f8c9e37a49f78ded0e2311346c4464f888237b22e8c64f0ba24fc42218dc88e0f03ac2ff85cd0ebd17462e88d888cb300fc99f464f8ba236242268dde8ba3073c26785d08c63005c01381588bdb53bc91845d183ea075c2e3cd7f026e144a2cfc4e709a234e22c1c5590a9617c22afc6fb0be5156e02880531bd5155600a937c8a9b18c43198dc927fa369a29ac48922e9147e30b852918ad147632d84f50dc90a9e44087d910fa20641534503aac60b44aae44af9d6609947e144a98bc2179c2b2445b8bc617ac460445780824a0222ac6690cc215921f6c3ed0912122c58443ed960a1234635439787ae51aa1b5cb8d09c6336a0c4c10703110d663c395aa80e309ec385923080534bac94a91c8804b02e4963401b804a006c4b24025804a0d1c49b401b91b2009449b801b068a23fa00dc8a3040a157c496829701d2009449b83530052006c0d980b901b21c1c19c94f3127d0096012821b042e2364187830912c24e6449d402586b2009414b833b125a147c03843598052006c06c802504360854451892d11fe02e413ece451d120b1c738419985a23b3a0adc6cd0e6505261348f8680e3086c10a82191f3a3cb41638faa805b065c2a640258ab60af401285611b0a44da012c29704ea008c0148101004a228c038814902b600b44f6840b13d100b615e8561043600b410a854f003614ec24c81590ce23de20add1e502b60664100820511a9056e011855706fe148c15e8561043608542a780290aba006c4f68539244a13e4942867313fe0eec75d865b07d6056a0ccc53923ca00b400d82bd02a6158410d8023042a153c014855d0aae141427c867307764f340cc815b04fa0fac2818eba84fb245c5108a13143e052c8a241998cb6195c526415b843608547858fd7058a3dc20a4c959081e253a038c8a3004a01c44a788a3004a103c4ac8945279a209a038c9ad081e102c4dc89a9134e14e491291e5279a535c26784f9137a242460489b124ba26d2012c51d004900d60b281670b3d00960cc803500e2056c14b8149130a277c49080b9004a0cf410092391462290c3ac81970aaa07668859610829300a4038801b01b2066401a8215043208240a48903121e009419e891d124e399c96c414984120a5c0a481d9017248e43ac875b221620c491b827d13ae279494883470bda13a40a581be84fb009419e8a3683b325bc01289808293082428d829701d20d4c0cb84d703b225bc4bd8895067a0ce4302898b12d248dc39292d90d7e55c4953882b095e43c42d4883b0cb205220ecc209052e02e48d79238833300d4038815b052e0d4c44f88bf1126232c45b82030a4203b43028025118e065c26b88a7067a) (ReplayFast.packedGroup 6 0x2762d6809d07d64dbc6d849fda04a30ba4fdcfeb1cf209a47d049f99f4639fc134900093eb15944a686cb2a4d107e1f5939f2a9e107a4f8cb192b4927be6fe8e1104d6386a4f6cc09163a123c66449eb84d63faa4f4cf4f1cfe09ac80049e79ca209a479c49e584b624dc3c049e3986e2bec2428c3293c3151c9b049df845642442a48017076d27767d2900704d23a024edcc0b16160c3c63949d99c1e276413495de93b339141338e6093af0b5418149d58dea16c42fa49098d1205da477c90911de0b3478949d3840a29b24e8c9d105860b3c76a49d19e260b047ed49cf9bca43524e6c30d14ed272e4a68302939316c436c40ab815651ca4e3c3e709f2501a4e2c0ab04c1270e61386c118d9270639487211ad526fe0a08ee6913f173444f49bd813e03822e0c7130b8124a6494878093773f84352903293730cc425d9204826b118409a49b78b6602c24dac6fb136715d44d8c7df0bdd26be8cc86b30d1609224cdc5bd133517062e0894c83df1b5c0f749ad8116028c19d825a93570104a34845693531cec07049a78bd6178c4a641a7834e07f40958336934b1cb496149a38aba153c2f749a194ee0c245294937803e24da4cfc0090705267685f91f693370cbc12e49998c7e454a4cbc3a90f3126561a585e901bd11be23783f703f9264e05c8b8e932300241c0498f912a09024c6d4ab0861262e2ef85e50dea26264a68438930f1c4c1958302930b1154359498395fa2dac4c0c14117f925fe7ac8f3f05923ada4bed0910456005ca06497b922e07f24bcc979071524f67ab893d1dd525e61c784972acd243e848822b002a243a4bbc529048d25d61018201150924ee21c8529129a091a369c93b20e51a462d886d30ac91a3634686910ac925ce592830d196125c639088de92df41147f28fcf20820a947cb496d8946588c24d4969840e37c203bcd8f00ed060e27391a8803b0074a63417f830638340bf8e2a92cf18fc4b2c5d122a5258e0ea808a92bf174c5ae495b8a2e374c1f049579fce11347f64955978a139c5df49538896112482549518a120dfa4a6c6930d1e1592265c1a9099525262329196927f2b1c49f49418b7610e249fc415013524f61628fca9277113482449398b6a159249bc02702ed24d6726817f1c6124ce3f88134926314e424e4929865a07f2493c46902ed249637a84389247191436c48f191e207f2490c3472a3911be034846e923f029c08046c98bea1b242b2491d88aa246e46086b2923302fc05e8a66854b1a942b582a4922f0e2c233838e922b02b49df491381420362488c5772835243e2a382468307060c0be8f18921b05f4705490b8e261aca484c8ef1d791fa63f4841e920f05dc0fe42a98aea0aa2292c8c10a49241639d80dc92071adc35c857511812406093803091fb04440fe4423832e1afc21148fb91f629540a58a5091f7050c0a38a6491f3223c38048f78c0a4ac247ac0ad03f923ce0d484c891e304ac0bb48ef85960b3c7bb48eb865206c2474c5b529c50fee13583fa838316a40e048e78d960ada472c4c311c522de45b88e51d3609947db48e584ce09ac73248e38b760eea260c4c12751238653d840f186123562ec84ca91a71b340d843ab83520eac05848d191a20b2c15f8ed491a33b841628fc6919739147a981b51d6d231e1d584c6917f0b141658fc8916f39247b682691e6122ce79b8e4f04d23dfa0d5c1ab034e00c2456c7310a7911be237927a914f3f840bf8ef09147229408b42798c0209e244fc1970e46138c95c91f12359227632884f506c9226e07d8290912f09fc692471185861c4244ac06700c607f2449c40d14b92216a4b84348f7710243dd486d8592511a422c0430a4520ee77b8ef308823bf2413c0ab03f9208e34586b28e0b1b0438247938f26322464085cb19151e4e3c98cff0ba6349a31bc575272a343c31b86390de617ba406c33d196d002600488e08ff7002494044578012115a284c0090a111bce00486f286bf00241af47f180124bea3f6c0091cc51f7e0048eaa8fb300248f747b18012348a3d6c00915d91e5e00492848f03002462647618012208a3aec00910191d66004959e8e930024a22473b8012554a31fc0090c7d1cb600496128e3f002483b471d801246ea38dc0092c491b2e004924a8c9f00246a945d1801244e22e3c0091139167600492548ab700248c2428f80120a3a2a6c0090d9514a600491568a4f002486c45258012225a291c0092155144e00490a28873002438f41fd801207f21ccc1950d82108a117c0090c7e10e20efd40109163ea2063c03d00763ada02bcd2523c5015631090ca8013077c6e8800900ae0f6c6bf855b077a08bc1cc8dd51ace00ec0638d9700aa040c0fa82651b4216d4149854c83eb1d44a0c40559b8a01540fa85d11b9a4fe46dd85131b7e0fac291852918a2150453f40c780124fa40fa40578012077c9f08dd080ab00240ef8dd127c207d42e88dcd27f236ec6e280091baa4fa46cb85271afe50bc2898dbf0786156c1f58d710732148c29285290bd2167464c9419192e32743c3878f0e4a1cbc3a98845018e015c02a90b48b3b00242f0852703ea4fa46cb8d7f045e09946d082950a9b0ce412e45278012077c6e883db03ea0f06020811506d3452406e400983ea17446e693f91b7637142898dbf0f6200246ef854d1bb2)) (q (ReplayFast.packedGroup 6 0x383e141954c9c07400c1638f4e9bf337e46908d9d1fc937d66fa8bfa9bf337e47f286b70d12278a6fccbfb15f60c245da8c0c9b3b367461d4df595f60c246064c138612304a6f9cbc915e20c245e54df1825e0ae20a2c14528b50f361e68fe09bdf16dc1db84bf07f207f26f6c41708262a9a6f5c8a907f937a65bc8b7315ca04ec5b24de398d610645444de18776156a45fcef5117e3d8a6e8cdd108924f226e8d3db1ded37368a390a8913f109c44f4b5187ce0f8425c8b509acf12d425f83de91c70f9c1f084b711c535962ac8d649aab37441c04d518bf2359a4e3c9c707c124862ba85b5283624846e64b5187c216dc858488b96a2222a6a6c4171a992d465a89049079e3a4a53fc62d226e555a1e3c56d0b024fd21dfc3bf078e29fa56fc499070d2b666aa8ad915be10446a84ad9881a106456c4ddf892e4aaa6ecc48d160101e624b8078871315448ad83889bab052c0a38aea8cb33bd47cb86592081374e69d8dd30f0e1e3c3d9875301863a3c5a48e7295ab2b547af4dd39a7608926e8d12f0a11373637689889b97185cab34dc9817e09c26e2c5e7142d370e2f086d90de536fe85491969b7707340fe4db987fe124430794229b6f06a42664b4d912610645a64119839e04621b4c04106d136d60e481fc9b6704bc95945c18e3217025fbcc0917ee0c3457a4daf857254b43a44d6b8a2a14e26aacae31ad6103c6aa4c9b880e326a6d3c12f006132262fb8475070a11e2236c46d08c60e1a626d0b7070a4b6a41dcc4d107611346444da1972e2bf26cecbfb061e2bea6ccc5750fbe1bb42f74c518ada490c11043b38b6e0eca3d8cc5125b5130626087b09b2f5584097c12f025607f26c9c5b7077130661848c1892832f747928af08b6f16dc4a04d2b94ea301c20c8c04958f2b1c6954d8faba212426c5c8a9092134b62588432878f3a341e3901a958f2b1c565840f1a591dae3b5841508262a1a550cc3f188e104453e4a6194c255d4550840d154d36263b494e89b0f097c2b693b49b0b30145ff840d180d297e9ef932d0c26158a52dc71b12ed224e52f889314b53606ae08c4499971a2c3ef4cc999962a7c20c8cc88bbb17746924d7f8d1a12726bcd5571a5e10e26bbc4b5086d35ce24e90bf08524b6a6b8cc3d183a30dc3828b688bbb4b442ee4d3b807a00fc71c4d2b959234ac2088d3a9acf256c1f34cfdab3633f226cc4d907cd35962a585ee9aa72f7c5788bdd179654ec5af4bbd977a2d7a6a4c24d17e52ef65ec8bdf0dd22f325d6c81d07bd29be5d68a6f081e2ef2462cb7518e231a43748c288a8352446e59491118a150269cc8a9080512f66238a7d08323112259c4bd09660f7a69bc1ff028613d4a7b4d318aea1f7c2f84d2389f2345689785289a23253445d4d098032457a02ac56900a90a9e26d82a699d71c846754921853224822edc5710bb5168607785a09a0713dc91a49c18e4e2702463c203224506b60d688c6855f05b415745358e5214d2254cd0309510bbe1eb82ee94971914525480580d22012681c299003534062f285df0532006c2b2426d863209b20b1c20102c5062e0ff818a99d70c349224cd589ba49723fec26b0ff92286a8d88a099a742a40ce4cd1a8a6311232cc5810cb1333e44c8590978313c45e04cb7a5ee04024a9ccb712a6361a65bd03f208a113477a43cb87963f9a26cc4d907c123be47792fc87770eec1f04cb18ff20b9a654cbfd15fa0c246074c9f832a4aea645c3032a36221a4e5c9cb042e0bfa1dfc3bf14fd3226221903c87973f841e58fea98af007c8824c518c8e526488748bbaa3622ea1e6cfe7079a39e2626d04b231a20ea5d2c4e517491ec62e887b0974b139c2748ba48a671c94a408532978b1a2435b468d8d1a10e25dfd56d05652eee023936a93c3090c4f08240976f18342c44bb3842e1c4c4a68526876b02b41da4bb1912a44125d4c0cb01a200c20a7c14f02a200c25d3c0d5022d2df637987df0aea1bb42fa4b7b85b2327c4044b5d8bc2179c51741f5807a07d25a9c38f179d17562ea82249643181c3048455298d2c7e29482429633072447e49918a122642586d3630c592bb625b850c885f30746068c35085e30ca566c45f175d29fe816913d1d2529de61e8c3709de2da23a6c1a9098d00ae015874d09ce319a533c1f10162221a183c0cb01a20c1a52ec2110939293e04f8382942713ac5094a4d886a42e2525c335025e0aea524c5e50bbe230448d86ed0de519ae2ba866a948b1b5ca7f4307910e00c40fe812f060d27b655689ec94870e1406d4a418aea285a51fc4b70db128f657d8c3d181a2fec61b8a3982ca547a51bc725235528d60ce838a94670354518d1f503ad28be31b891a945b47d488d899e9457317c585848518d90efe1e683bf1d1523c63fc88f09453144c0aa4a279d1a09947d64a25a2a642e2483c55b120d288e27484e716f100ae3a6802b176d28867dc82651ee5287e27484e516d52876458958a9437461c69e8a19803e0e0a50bc72d0cd5285648b849c942713dc5b94a119f4239e41328f48941f144451d483f907e3ca2506c2d52249282e10a857908aa08aa504c015003e430c11642a18b0a0a844144a0784ce09ac7364a058a26541a501c2d702b1280669b8e9e8e6708ac84885470e6527fe2a385530cd50eee1dd84b907cd1fa66d883eb0fd1) (q (ReplayFast.packedGroup 6 0x283e00b8a0e8acf265406c862b0b863bfc1a283470672159c50bcc4518962dac3748c1e8acf0d1c1a2838f093a179c2f0838b0532006c1b9868d0ace285c254864505cd28ee0fb8a66941f283c1c74a1b96ee0c345b24995871e265424e4a1594e629e45428a63049a373a4cac0d900560e2ca4b836d22d60a644ca862b28da0d1419c8a591b8a3562348c6911cf11b464cd850914351a460838e188acf17a46f286d0805700ac06c838b071e0a6430d8691077a2ab41e68fe90b661bfc15485f50ace15dc7a48dff0fda20a415e919f11de559447b47ed8f121cc42cd85811f151a4606c838f0c560a6400d8a1501b218ac3f689a523fe00ac7f08299052a1a445fe8c4b17a2312447b8653230e4ee2348c0d90c561fb44d2802b071e17842f38691093a0e2c1c782990036245c1b6837308be1a342ec8baf03a607141ef8a3b015207f2348c38f0532006c1c585e10bce0d34348849c959b103c5e9469186e61a4434647ed81b20e3c315829900361fb450ac6f50bbe17946bf47ed87160e3c3f6942121362b3424e4971985629e461689711849283e24e86d18bc20e2c14c801b06da0dcc3468a0f0da212a23f6c02b01b23bfc0e4c5c3052a0d1419c923314222ef2015c0d9052a0e2c1c78eff00560724ab2838b00120a541c78299142a1fb2015c2990f86350430d80df0bd20f64646834d23c600ac7f34c8d8532186c15e83391fce180c7d08c8d17ea09346164c8d93d213bc71f8bee93d32d841268b6681b327a406c83b297c70d1c19c8f00977f2d1c5fb497b868e145a1d9c3bd27a2222c8129137076635e425c897a94b330fc53e8c4516d64be462549e9852a036414c93d1226e2d045e889e9177e33446d08345068e29645cb82d506023b3a5dfc62d0c0e02ac35689170e5127a689b829913d223dc4fc49e9a26e0a5414c8ed31a4a27a2548cc93191a103c5484b47a92e12724bdc729015225ea5a0c62d0c0e0f8459e80ad07752cf61c582990e52002448b8cb703f92bae4e68a8881b3380c06c849c8e5318b41c580091a8503660598eff0532525c06c8bf7052a0d149ff9137122e0d1c19c87ed031e51b47808ea71d66111c6f48b7681b3525c77f8299052a2bac1a3833d0692055c11480df27fe49cc89b8917196e55543f68bbf01b200640d884ff07ba0e443948f491db60b147e24aeb95d6380c77f82990c3618b489b838b122e0dd422f95550fda43540e48ef5175e19bc15e83391e0a180a575d5190c5910ae18689cd181e30542158be294a32bf45858af915ca2bcc6818a5290d308241018a508d5721a43554a5995d62d1c52c8b4125f22cf26acc9cf1d2533467ba88f79ab23342394cc0917fe2f846028a750e5223da782d5a71fd502767a58f2d1e9e3c9c04e8f4c9e032fd46168a8b18aa4a846364eff88f6380a77ac73b0fc53bce997925b01d22fa26cacd951fc938762b890db0449382670e82d11c11306631f843097ef30645fb4d59a8a635645424eef9fd6576c7f04a4f8e8608fc0ba8a4f110d3a760108e9c9ddb2f6c5ef85cb17a13bae100862e86870c5c1a182229dd329ec05c8b689dcf16f436c4ed3852a3b4c9354ee398723b662e68c3c9d2354ec61d4e638a522ec2711d5a31d09380e29d817e86f7163c1bd4dd787b6037a6bece031f8d23864708c3696a71bf428b49f1933610e2185cc3b181a0c2c5fd406d86ea01b24f4c9e913e2334253bcd7d0061096612c829093bb185c84b80ff2165180e4958bd9125e29c45af8bdf179a180c463417f82fe2d4a260c4c103f90d7676d844b1fd905fe6fc8e6302fe3b6435c86670c92170c1c78afb186e30f41038dd682ff398c6fc8e231d563b648be835d0d72199c53b82e3071e2bec61c8c3d0b9a05fa1aec9dd21ea0d72711ced91cc637e435c8e2305c23a42711ce631db237e47f2917d21ea388c15e8f6320863e5c2b8826700a256c47d792f50206028c86a8ef49dc32534182437ba92e0deca25858b06093b7e05f80bd14c53b667318fe51bf2398c53b8345068e0e3c76c4edd8602201417f4ed998722bec61b8c3b187a192c5b44e919ec6410c1358e909d77185c75d4ed5985e29ec20a8c369da70a5419c931c9d633ac457d4ecf9d4e3b0e624830d181d3af60838a7a94ef29dc1c78e631bf20d1414c8a7b16d202e47484ebb81fe0a42759cc15061a31aa53bcdf91cc60e3c14c834501660d1c53b860b16d229ec61b8c3d259230c253bc2990c5a1f0c53b4eb1981a0c3461d4a7794ee40fa74fd49703ee444c34983049d273a7c3658e929a0709346814eab84fe0ce47394ea7960a294c5728b0b25f22bfa74fce6d05cd3a7600f81b111293a6e00a91669d270b9c65882bb0032009c09588fd01b13a3e4a683008293394c0a48f3c9d174b4414d4b43968617345a34b3b86561b62442c88526492cde59b85cd16753a060f982909ce7266c99d953f210a10e417e89289ce304bc15d4e6d839e273e02389cf02aa04442894e6781a60132669ccd3232d398e73183ec9ccb173439188de9cc72f140ef4e5f852a067272ac33d17f1192e2e682070e5213bc32594d1146e20c4352870b2b293946310900698333064584830b15ed30661878c189bbb37746044e4da01a3d5c16882c71dd651bc7e54e498e2e276271fc24d184d37e61c78df89c5735949ca4e178146) (ReplayFast.packedGroup 6 0xce4155899906c6133c701847b039208c45788a7117ba2d7c5ef8bcd040a02ec9074231899e29cc11883b3026e598417f830102be19dc21189e916f22ddc3288e6e884706fc3b9877510321e9422e8dc917d6093461143b3921a38e20e4cbd118822dac53e8afd2c762f9c60f81670391093e2e18bf728da0d1419c8a73085608c450d8143037e1dd43bb87a5110237241278d491855093e18694a1183508c65848a5315ca2c2cb0f8af882ff00ac06c85e10bce17a48f28e03013a0a6400d82950a7218ac26784f9046205fc2498eb0846325344fa89890602154c59d417f9c0611ec2e18bf728da0ce40bf8aeb143602e40a18971037e1dd43d28271049a2fac5f98bf519aa2fb20b6c23101b305b401580d9013a380c24c824f0532006c8ea862d226e181c59094c71bea49b49cc94e3179e29ec6188c2f08163dd2127c02b013a05b47018499092a11ec06c829900364794243862d07ce2c84a6384cf09f237d4324821102be30cc5e78a7b15f62da461e8c35040a02e40cb8471084505b6127809d00560a648ea93d107660c140f884a7179e36741a28339068e05b21d9c24f01b2027421583b31d6110ae7618afc849f380c06c809d23aa44dc9e88b51167a046e24f94971d610366316860927a244dc06c93d1005644dc8ea82990a72133ca3581d509f22f3c6188a7b15f62f945b48c350a420d4c0cb816302be05941828c0c81b30274015838f0932124c1c58383002a007c45d829917ee0d149ff409d8856186c06c8fe9013a0f341de8aad0b660aa47f6856b0fda159c14c8bcf14f6250c4a380bd1bfa395c08d858104ea166c69288431cc21bfc127864d1879159e04e80d91fd200ac1c78499079a1bfc1e683bd155a16cc1548fed0bea34642bb8f491bfe20a21d8c3b1143103662b3842b01b1159e215809d00560a648f285e90ace380c5318a7b14a62a2c0ff849909262a24540872125a510ae04e823180560a643e18538813b10ac04e802b0532006c8f291d50c5a44dc3038dc7298e2c8424a849902ae08c41f084d9138e3f841f38017003e009c97b83ab0d2234b455e88fb0c462aea118d51904623fac5b48bfb1f422f3c0a582671d6d1a5e48c8a8e894f0e3c2498728813b0274215c42b00560a6429c946b0d2d10ae01582990a7251ac1d980d8813b10ac34b842b1c0600ac8ea849f292e14e4912862d0c0e44dc8f283bd05324ffc6c689cf072e4e9404e8d831dea118c5d7409d813a354c7f582671f4110ae015862d0c0e44dc8f28299071e0e2c2498d43003e4ffc26c41f988c21f620e4c34f032a058a0bfcb0b15ee2be458184a7160105b65f28c1d14f630f46178d0316d1036e24d895108f100ae06d817f02da00aa0bfc17f01b600ac77f829900360a540e485c30c5629244d08df3077618dc35986850d0e12a465480bd07a613ac60581f916150f4e20a82090a5e20b441887f30eb60f4c779932f072203943cc43bb982a30141848b0483f30c2460d41c981b605fc14a802b053218b489b81c90c0e1824a63801f141655346f981f91eea334447083bb167907e600f8015226e0a64a3480dd167a37d20e4c62d226e25e46fa417f81b600ac0bf816da7320844345949702e205b435b86b3280a0cac38d860b12f2126a0bfc0db02fe47fc0158ca102ff036c0bf81c9005637e41de86030c561a6414c829503f210ac5568d25142107e61de879d01be4e0c19d87491fd238647c58f791e9216040fc46038d622df20e4c299003600ac5248b5d0c0505fe015817f03910fbe378835e8393072406d829507de41fc69289d917b22f2c5788bc914722f7a1f7c3bd053251ac1e541c981b6180c0e483ee8c072ff46078afd188a28e462543ef852a44dc5a0869683930a5414c81c917a22f9c06f833b183e4c4c1268fa083930a5401582990c5a44dc51e8b3d28f225e20bfc62d0532006c30386090039036e06d802b27321a2c1f740db839200ac14c82bd1dfe186c14a8345068e0ce40bf8a670b86036cb1186b30d0a1a1c25480df0c06285c4b68a730d0a170c1c58517077e1f941b883f711e2220c7528ea91cb60a9473a488391062a2c20a8c6c9107285450984151cee39741758c148fcb35d400f93be81b705fc19c8347068a0a6400d8b21057a186c324866906be1aec2d88603123a036c4418ea70fca283c05c8b7916ce550c5b9488386de0ddc24d47e586720d1c7538be32986220c5f78b73184e050c27a87e4839300ac14c8eff068a0d1c53381c90d661a1434384a901be145c56641c986720a549198347068a0a64a1081c90f8632325dfc7991bd603f41c04b478e4a52040ee433386663b9a566c3cd01b129ce76f8b6b017229f2533c02b14b30a6400d8a51964218b2507ca8b11062a124d0c9a114e927565668bd892af255c76d499581520ee234bc29914f6159e3488fe0805700ac251817e8857186c7f48f490ada1fb46ff822081b30a647f0869114f900ae2b3802b01b20e3c14a8bbf071e170c77f8299068a0d1c19c8bbd168e3b7c19c8347077a29447598aeb143610ac20a84ed2ade30aa2b3c02b01b2159c3158299003636845fb85e10bce0a544a6898913ea0c041828553065607dc6f845678ace265416a80d90aee0e2c1c7862b068a0d1c8a88015141e4d8c9bc89d50bea1bcc2d9846507061a5c3cc81f705fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1434384a883cb19f435f842725ce205c40c8821107a07948d64ca380fa328a69fc3a507bd34562d992209a1b0a646368cd11615342e685872b297d342e634872718d5061e24782071f36061a681c1d1139d33fe47183e101c610e267ec9eb1e911eb628981530f5927ae4f58e7899cb3e4c6b18f9899c3366c7f24b51a57a2d4266ace331c7a099c7184cd1840e06143b4882f0a6207743958c7086b3423c1ac45ed869e03a42f64cc98112380a660c03d04410b261649456996f09fc755926a9687119c5a1410180b60402657c201034105160a28eec80eb01d48a693a0994f03544e74add81462b72651d27d006132861bf84930705326e37a85e30d191ab64cd86ad0871324e2c395ae968701a40bb405780ae07ba4afc29912be0a645a14b3189da281a595c49d2ad2128a231c46312c90cce3658333087105ae6728b3102d62caa11dc581047505b60b685c0991b56bc21c4c41949a0b9a619c5110756145a612c9c50521303e2b895ad26e90e0628483809733195c5cc44c3815a130c9d44be783e62f9a5f6c6a502911b3e6e686ce96ab2d5485f4beba9ea32bc63e4be78ba22e8a5f1c20322292ee67e89051209a3e641528fea97571f7c30c44c389860ee230cc6f5124a0a1c30c4ba392ca54b44cc47bd8a8e1ef23d8c7b1217d11e639484788adf2e8c827856f20992e8e2b4856b20a10bce1798bc891a33b8c5e7450b91a2142a5c7c2cf26990ed625c83b4970347dc1488ebb2ab12df63898d98967b15b42b585691f0d281e6518b3d1925279e7098a0713cd2d762e98dc8940f281c70947bb9f061eec64d8ca696af2f7c2778bd894cf099c73741e98b160e0a085c1e90215041e0838a6694df0f7c2c14a3d94ea2ffc2078c0482a707140a94a279a121d8250dca271ebd27062138c6485e72f345ef8bcb05e62f724c2c4431fc50ece51183b318d9247e29482488dc31c84370415985ee07f2091c159261a048a144c289123d1c1e24c86b686df0dbc69c45fd87160674015421fa6ba087c35887de8a5b14b438341a18e4617f202ac3cf00a903f607e9278819f033c0d042598a56270207bc0f704b10a362dc828c91cb02b447249018436240249cc2191271257600d829912b91e166fa8a3c846b0b2411a416386a6058a383c68b130917f620887068bf717ec2fe878483170d440c549a194362b924a1c1f103ee250a3ceca6f0f3a106453789a10f3929ae5dc84e909a229aa5a8ce0f0871048e0918478969742fc24e4b4198d630541868b04967b13845c04b3b81762f42597ca73084521a6103886895d702e463b4ad3817a2992146c28d2a012b361c3838f00c245ca564d06720d21a9c354906c958f026c47749bb937640ba562c12f05652b065608c5d09022c22560c47f1bb11d7e100841701761d7a55fd113232e0a4255ec36f0c260ff24a8c95119812856854819d1429203e273880e957707142ad488391063dac2b58f668983118c23084c08a4306a42904997806223344cb4a8f8b0e4cb2536c8cd08ee0ffa534ce9d2209299e00096370839292e36592bf0f3129165c68a6508322e3a4aac95509d213d46b64a0f941e2b0420b8413157d189e3938626947336fc1c541c7838e3a6a50ccfc119fa104c6854a1587fe0ff407e95bc927f117c8cb409b958e24fc04d40a981524efa509ca7b1872106461b489391262d2c2088b5681373534569840901351dae56c865315ad12f63b584bc93832704392872b1add186630c8438919b03e44664a0fa0f633fa4fac40301f22cba4d0c40d14d125c630085ff17d1254654e8419197d071e0e381fc928f330454e8417197118662948618928702c42fb491d8ae64ca411249198d46389a486c743048a2622478c35b20510cd60fe83351be1234e22f8c18910715cc2b6904e904f2b1469384111a191fce68a91048d2f1a5c7b247ed8c7e455203dcc0d187a2da47488afa805f00bc03d46979ec23daa017c02f0d2e00bc822407ba07e01ec82547e58486263c5258528826304c4ae7451986a614623dbc2b52a5a1fc23ceca6f14da10445d547298e261c6434646d1825e0ada367d2d10e863aea34bc44120691a46664864d9bda3382311c1750d2a130496d4603848614a436782430482263c294801f0042234a2cdd04f23163be22b3c019004e503411645218bb21332253cd1917323022243ce971889108e71c87b71d310ece27a8b72864b49a434042af959202e45d1402584120092127cba5245a34fa118ca7317a105fe7748bce82db0eb44a6411b814e209a06cc01928cd02760938748805700ac08d817f02da036404e82310a760d1430188231be908c606c811b053205fc015823102da027414a853b0c06208c6fa8c2f0672307461e8b69179e29ec6818be484630a6400d8a4883931a5c8a0417f8056046c06c82990036179c2f088c1123617a429c86f30c6e13e431c83391b8505b624c838e823705b4701811b013905b60bf80d9005614e437f9379052a380c2e1809d0532124c9a9816d23b20d1419d81d3086236844a089db0392382ca7a817d1df907265798a5315f22c0c05e824d064905b614c802b013a03640bf82950c5614e437f84cf1c06124c1c5824f0da24de49b1816d003614540e491ff233e0d34a45804d055e29140048031075e0e0a0e4c6ff099e093c9bc93530b86) (ReplayFast.packedGroup 6 0x6540c284830ecd0c7e0d38279104a01fc03e93cd022a0a4c089831f068e077c1b084e9099e23fc5b1830909a22d945b888230d9a1954479443b8286051c5b14361840e1cac412806f0a6220bc3b48361104653140c28b8302860c245b143618e56081c298882f0ed2449419e806f0cbe1bc437d86fd1be24a2c4f294c51eea061420983e713050c7e0d38279104a4f34037831f14562de462f81671446050c686431f944617340d382070e5609e4412829300de0a6418f836116de2d840b3848503da14fc6688b67059e0ce45b14361834e09e4412806f053255041b08143087611ec2428bb51826300221dc2070a7e3344324882329890d860d38279104a4f34037829908750c7e2e681a704f22094149806f05320c7c1b0443b8672077c611814302ce33421b0c20716de27a40b384850672334429f82cf16c50c7e0d3820704f220949e6806f063e0ce40ef88c70dd220bc611876902ce4b7a18fc1a704f22094037829912d230040b3848504df050c66841a784f2209403f807d279a0454149811305322bcc46c8b0715e22c14300872b08762bd418f81ab067a0cec5858ae50b9a13bc88b8203236a2bf42068aff06c21894137824b23d600c465181a708060e1489d4625960a080c27782cd03be14fa1b0c4ef0f4e1e94419887f118e4b7423d883c863f09e41498af3022a2bc414c8b0700fe4f34582872b0876044c57c8361063d10ee14c8b07068e192c585431f95f22b940ca8af115e609348928af5063e148c1a684830f56492457f82631e723ccc75a8e410c420b3c0da8f3b1e7a1be479b436185322c1c582872b06922c2c27381ec863f2bd45788af315f2093416682bf063e0d2458586c129da1d0421d431f95ea0afc5788af315f209345728195063e1f543bb839484f30454149811300fa01fc14c862f06c20d1c1a4912512822fdc291833d11b22bcc5838af515ca2be40ca824d09061eac13c924904662bfc6d9826307522bf405f8e3305963902241c7a30fa20c7c14e82bf0582142c13786211d7d0d86317829305322bcc5848b0715e22c2c393864b17ee120c57c8005a3ce00141b0448396162c241498af305322c1c57887270c962bd432985cd0c020d4c46c811300fa01fc0d5833b03fa2b942918175160219f42418b050cde052ca898f21160650fc2f94483840613bc241853e86c3173439386010d82189434f83608c9717341a2833915ca2be412681ed1b9e133c29c8b048c5f0a4c03782990c5e0c3c59a887712c219d41a2833916ce30a45e68c2d03fe192c2e68c270a76124c0a1889d1846362443e46758c5e0c3c43b8bf9067618bc187887712c2276c089807f16c6148c328866f0ce925861a38e5490ef18bc187887712c20d1c1a48b62966b11ec29d8b3492c321dc317830f05260a6467986c10e4225844a08da517c2173430091e706c2001473049618e421b041498299068a2dd45af8b610b9a258430083610a36398634f862499e7276c1a28b7892c30a4c14c89610a72133c1a28b7503da2d824b0c34516e521de3178293053206cc0ca8877068e2584685918307662f646348bef03da31b259ac47b169e123c4338b4092c301bc14c853b0a7211ec24984cf028606540ff81bb0ee61da40c2816718b6317c5ea87270b9a53da43bc19503660c64317830f10ee14ec23d8493069a050c60095450cfa43dc60148778c5e0c3c8c18c048c5f0a6443b81b303fe258418c8b35181233cc4ed862f18d6342c2459195072918be29d9545092631943178c5c99e71b6c1a64b3592c221dc14c834718de2f7463985cd0e4634da4b0c29912c233cc6d2496190ee06cc089807d00fe265c4a08c0917ee148c4b08c2b035607f40af8175166a0cf44ed4b358282045414c86db0b9a2cd462485f329052cd60a081ff00de2b040c287670ed2442c41788c718d650fc9668c64932f0ce461543a984c600c44cb83a914762cd2679c33919e521de43b8c2b06762dda43bc1150526044c03e807f053225846378bf317ba2ddc1a48c730e4607b4267819f068a1e5a0f6c6010b9a07b242cc8892af1189636087272602216443b86250d4a1b8a72ec2d92809396e10391149c9f1e84a02952694871c54521913a9c7f0a6453a80bd179138f649b811a9c731b0439284d52c2a482a709c06f2b1537fe89d8dc714b516be1ed82a98df20aa49bc93630b5e4d4c6fec5750d920d7a4fac9f527c51b262d886c89bf3049c10d88a28b8328ec2e083048e8f0f8462340018fee05f43a3800083f715b40fd818c8f871f0c1cec3db0dfe0e726f9c11303f91c7602094690e3937b63468380912310e41af926f1121345ea4b819d1a2d108623d8421169d37a61c28fe1276e3f726eccb4f093a3f926e6c465132123e62a8854924de23e26e4d2091b9124ce60c89329b9302ac0eb4dc588c607f26e1c90b0e0136fe1bd92da9b3700f49998cc09b334af414684388ae715cc1669329044535fe7418eaf059a393a6bcc3390361351e1328fa68d4f351c35486a71f0935be8a9802e984b07cc0d18c249adb3b9478d8f170d724d326b1c6f91481356687692f32569355689b8c469a9b1264383917d118111c60b384709a93065c8db4d43a7d6380a484c71b121107460e88a04907b192435c48218e364f342008539092212dc8fb8d5506564e6240bc6b30c5a)) (q (ReplayFast.packedGroup 6 0x3e847f48055018e214c3a980c30076426c76d40ad81263e8201ac15901920454089807d00fe040c01a8385015a02c4158811b027b3f84091cfeb0c423fa208dc0c71b4639e47f08feb1f423fa47c58fe50ade3fb402a85810d46165a063d5e3034e39e2058c115006a032405695e3070a056403e807f07c2046c058856311ba371c5a28ffd03f63552058c21b022604bc0188115018e0e0c0f8855101620c9c12e411b80fe086c03e8113019200d408a838502b2525c1b680c7128611b419381131ce218f46ca40c7843607f40d580c7292e07a418240c79ce24c942a9864108ea0e0a056c0ad006a056403e807f018e0a4c47440c78226045410d812f0062031c14c80b10526046caf88d650be61fe41d494970705046ea5c86ff14dd031e10d81ab064e02c2056d3e9006a0e1410d80c9022a044c03e807f053216cc158812f006202b40fe80c707560f548f58537100a4d2435c811b06560a64149833d2be2323208dc299269204bc137834705ae3594a5d84211fc9031e06480c7006a0e1414c8d150a761ae467040c78192030608a8299077a59141e6403581920454089807d00fe031c1588aad018e05640648115022601f403f8103023600d40918e7e806b044c15880351ffe3e3c7f9900b1ff228346d8839b1ea900d608982b12abe045408182771fea40047c88ffb06ae28341078059012a36c41f582330fce1f843978aff187e00f43aa879100262004421803507c60304414813d083a097c267818684ef044c158810304ee3fdc04a8a0d1e9e00f4135875126e909de08982b1022a040c50682768563086c0578da684ef15a4119803d04d64dd49e793351fdd048e10d8e851cf63a1c72b8621025e1fa401880af1cf9046e1c380c7019201fc10d807d022604bc018811b0532048c9e385830be615d40898463175e0d1c9384123870e031c03f821b00fa044c0978031015e045414c83df0246125c71e88230c7a15d4490931484bb0a4c12e4239857a1512091c0c700fe086c03e8113025e00c4057955f070e048c03f821b00fa044c0978031015e04541ef811b0b6a0a6491284f9092617bc71e82fb06660a0c96a4123870e031c0648159093a114c7ee8f8b0b6a4f5c13a94e2818f03240638123022a4fa473c8103034f3fa47a490c11f41048e08a80c91cf2045406480c727d2284406381150192056414e85c327d2048c11c81a71f163d2401e8d86847303247f441a781923fa406481591f1603247ee93e9034e1f9c3c880c903ea16546608f4883eb0a645ed41a7853250442048bda82473d3c7c68ff11cfe3ffc7d1856d007a01640498265044208e43c3878904ee1cbc847873121ce161412f937325461f1c31340c781920454af18a0d0192045408180c71e9e39fc7ff90c11f45031e03f807d022604540648159018e0af410d812f0062069c0fa86d11b2e43b4483864102462eba0fac0c9022a27640fa8bd083f7394480241f583ea031c03f821b00fa044c0978031289a0af40fd82b104df0a641498dae83f70af408a83e7233e0564a4b821b022601fc03e80c9025e00c41d593ed297219cc5d741f58226032403f8115018e0af403e821b025e00c42a58df10af607d41d583e722621bf49e6833b0a2107d64ec8bd0834f086caa880ad290e152c2e040c78206045406489d900fe086c03e8113025e00c404681a71406031a0d3d00b1d0e07d47ab40c7818e3a141fd8f54818f188406381a71cf5031e06381f501863cb43aa885500a9069e72281fb1c6d05660d380c9022601fc0ac879704de0a4c90185530f7a077a137c07f022605643cb81a700fa032413790bf048e154c3de8baf0ba2085c03e807f006210dc236888884df085c089807d00fe04bc018826f048e154c368426f82ea21646264159834e01f403f815883bf25945d74159842e044c149834706720d1498192030fe628a42a389ff035208b40ac82e6834f045403e95bb042e0324089807f0532040c9e681df04de0a4c9819203033a0ba4345875d0a8e0dbc6ef8031011a08b44f88279034e208c4ec834517460d1c16c82e316be30ccaf18dbd1ba6232a13cc58d0aa21864af8426f8aa60a4c90142339eae39147a58f4d0c42107a0efc2bd034f01f4add82330526480c4d78dff1a0e151c1f78672833f1a2c5d0832f064e4a2a064c279104a01fc03e93cd022a044c03781a7063e077c4968bd917aa0324395816717b20a640cf8347068a2d7c511826e833f081c5e48147030a1e5c3b4882f0a6245d4267819f16bd0c7e0d38279104a4f34037829918b631a40b38485040e0c7c1a38349067a301c5ba843b185213a40c291c12a410c7e63884e719a2050c0a38b75068a301a0efc279279a0a4c089831f06920d1419d836103be0eea1b0c8230d161d7472741df8e5601fc03e8279279a209418f81df022a0d14892833b0692069c149811300de0a643d68ac513ca53141b083850906531c20185031346067c2678cd1028e302c5fc81ed17c1140e4f38f750c4210346c2850318aa550c61044838c6e200a1b0c6b90c6e39a218fc1a704f220949e6806f063e0d8463687230b9a31640b38b7303fe077c1d981431a6e0614613876706722194602865b25b90d860d3807f04f24f34412831f18b2059c5b981ff05262fbc089806f068e0cf48928523180a309c0ef843b049a) (q (ReplayFast.packedGroup 6 0x20f4ab2442d802e007c040802a878315d4216408581762d7a033c29900360f04033865f0bbe1bb43514067878215d414c801b00ce1adc4818dc70d0a1a1c34485b30bc2021404f8523219a0e3a042c53b273a1d544f1902a80cf0a6400d83c10d621f7c43d86a30aea17d40338041148e12a414c801b0356290c04240678532006c43d8295078215d42d7802b0bfa19cc120806300ce36d49ff46738a722dec339487b87821ac431c86f2878318ac40b82990aaa18ac4858a5b078200aa43bc01b055121be5be8859aa3a0d7c9c448558df20d7c335485389fa06940eb4843896a371241ec29926720f648ec80de905347442f943358e260cd41814813868a2fda402d5e90e012006352859a8ffb330c77e47e98e2a34bc3cc47e7a3a219ba3f0c0031ccd1f462e691b48f8f15c48f682208f7b3354134826b1d691eee132886e833325fc4fb82c70331079e9dc82d11d92099471b417b82f605f40f347b78086458455d80808f5b1bec52047ab83e21fea34dd2250cdd146e311849c89ab0a1cae843d1a106135212ccc37187a30e461d825914f6284c10484e72c5220c45e7885d1dc650dc38586510a65096661d8c39187a30dc12c851b1a422bec1e88b69118e56144158bfb05262f943008339187a30746b8869b26010f4661b833b183a30f43608afb040e0f4461d47a785823f4a3cbc2cd1df91de66418d5f19091d9e02187ee8b3f0a640ed408f8b3e023c630475594320a6455c47518366055c3a78b950cde3bf23a7c1b31302375458e407fa5a2349403f427784ee49049ba474784ce4e02146c3eb05191d0613f899b00aa398a085c201037e1dcc3ba87690eb6042c0c2473f96ea02e45ed44e18006562a1c9c4e107251a9e3538dad1ea11cd63bc88128e5f2b940a58af48e531a9477e414d823a053236ec6ef0a511a8e2ba890311320d7a22fc45f26d91a3e0ce8d8e8ceb017ca0e800322e5195614c8b068837117c6968027083504b622f90f50a9610c48a98501096a04b447e80d88ca7011403096650c97000c040407580a601d21abc3570afe34ca320c55b2c6518d602480e08c5f0ecc816462792e256622cfc4e50b3d082e61e8c1d1862082c5b44625aa7e27c20e1c0cb0386184644388fc8bbb0a6415995510f6e04aca2140918f760a6404845c185d209221adc3bd12be0a6458d418786b6061a0e0c571038101560f980548b4f13746a445a580060e3a2d0c00314bd10fe273843e8b2f018c682428980c60a222b7c0030b4115b62da919a81ef184407b43ab85320eaa06dd3ab01b515a638c8dee8acf13646a84545842e293a291c8a9177d140e15e8e4c89c71a3c52544df808229b226ac217121907e60fc8998866b191419a44d383e636e2241c5051a4511d6366957688db078c43d443f840e122c0ee430d861a31d2210ca7316be2cec538441fab72074434b441da87e30d2203c7270e4634a21d5c29307550ffeb0495d287570ffc2f98d251a820f7c1ff85f3075616d4001947e87ff0cf491943fb8e52230425043ab8b6a466cac943a98006021a0f6c72303d90e6e14c89b50d650df66a38f5486df0d146bc43618532000cae443418006379c9f4963328fa15246f0433394423a8a197cf5f0ada40ba18fc2671f550c3654e80b917090bc62ba85ee8563010408a965085430e2c149819c851b48fc3a7801083830f2404a9375038216a41e4826b1b36138c60742778ada18841e790af0ff909be08a808884bf0104b27425d857e3f4a119cb5f140e2cc488342138d7e135451b420f8c76118a0fdd1f71d760df45c041ab8bce333c25441a7852a1fca0c3c21326bd05668cb830082a7151c88241259fda3f9c2208fe282372c2c60d830d18e5032638987191121031e36d85da818704a483a40c185322cdc58740b1857e3b42056c0a71b3102465488091152e101c54940918816105464c408f811e31b426f8c44811f134c2cf407f87fa0a341ff407da91e0f8202cd03b20a2111477d405583e224a201ac12502a5000e06480031fd1004601e82652689000e06481151cf20154008800327d200d40648115053201f41de8f49155a0f3401e8fc500fe16cc6a280591fd901f600193e901923d2401a80c9020600f48608fc50022032403e807f9fca0e147ee407d80aa000c06482991f4201649e08fec80b30b1c48c405582b203247c54011819205640088f8a80272be41268af28023004406481151cf1004601a80c91f8a0d8c00193e90192044c03e807f002201547a48fe1007a016410783571fd23f7c04a8db10fce1cfc3c882a1002501562da8219015e34948a385dd00624b441ea85d127a5004600881030192000c9f481a6802303240608003822a032473c81150192000c4fd80c9027a03240018115022601f403f82992bc627ac7a493eb21361d1c10c80af006217445d7400382b200d403f807d022604540648055043202b404680312566023c0488011001e000c39a8feb1fd23e2c09e85130ba23b6c7f180b11e9237a421f8fe481633f1408985d11fc618d47f485810ad236ac14c8567162e44949f58c7f06320d0419f82bd1fda05941789391195a2d7c2d385a50dba07fc8b740adabc60a640818fe11fd63fa409e80ad01861d5442a93411fbe0a4c69240ad8432578c01d8edb0a2629dc64a4055abc6040c0568fe11fd6) (ReplayFast.packedGroup 6 0x30846088141069e06540b283090ed904d64ac895d11fe2f8c4a740a9868e47fc19e8349299a0a4c04d8135015215742a785f0826b0d2401182932a1e24942c18e03067a1bec37f94cd2736356c08894b9026a49940ac8662826b249c0fe873b03624f2c2308be68153543c4928e030dfe47d408b958b0152470c0e485dd02ae04d402688a4826b055c09a89328393525c52e4023802a008c01095491145026e10b809b05260d2437a8bab0c0614a446c8e63134e480caa491f48137085c14d82870392017c04d85e30bd624ec30c888e8137072414d93e9050a0a1c13f935b22b60d2450486fb068e1bfc49282fd03fa245406f8539013619d45638bc9077e3684aec41c98c320f343ef85e31c06252437d834723fe07221e6c5250be215d42bb81c900d61d0c4da815883930a6c2c18285050e0d1c37f892513d60e2c1a480df299a026c61781c9079a392c12e8bfa8a4b0a6c14382170bd60f4429292250cc6380a30cc58d0aa2186251fc6ed08711c165328aab153653d438240bb817602f45af4a37832e08ccacb4a2b82ae523476d4a2380060db41c54a2196d62b4c5af4a1995ce055c76d493781c224dc4d44a098d1634c441149858cde53d477e4893969a224a34bc9851fcd0496092825d0d2d221e0e281fc8f7b1ef466a8ec104ca3b3222bc11508ad032e06588871b69281e21c832b0e91280e47b92930979102620489f798aa30840f68be889e32f4c5ed840917a1121e24384e589ca13c46364905963224123bec0eb0ef90976166825c93d70be436849e981b2022c44d4543a11e1ecc2a192c093cb0cac51f49e39d3a091a42dc85b107d27765a7901e937f0f848128b6a878715c41358d9a851b0f0c1464081808a282404049b58dea25dc46c82f9050e24924d7c5e90c6d260e15e863693031bec4bfd3890f5b18ac3d64979864e48240518559119637c24b0c2bd0cde34644afc1571df9250e121898f22da2c7a496c92d0c2a3822496ce111c2a3812494c4a91a0207e2490c439096e44b20acd0bf0706162c0ac45ed893a380a0cdc19b0bd924660b394b48c23072c06880cb0c211bbe3778438921b0db407f86170c4501c60ca824d00e11cf693b873c9203127c29d48f9886a525c87648f39a12022424b936c91bb2d8c5e48a75180e302c7328c0288df285425b84b91cc507ee85481fb015e2d448a3832d08dd230eb01829a8dbb1b743d041c780b601740e3479797fa2f242e78c068ef310ec39747679a021c02370c4390bb2364a30ac2cb0f2d0f9617e81fc804f1cdc3a48027119604ba1e2c9dd053505768e88c0b1792174c29c853b099e13f46018bfb279a05746044233a2161cf20aec47b0d7e1b6c2498c01173219f415386e081c70574071863d05b2521c2d28233297200643fd423381c60e3c0aec15d0466038c5da423382ba0d2437e86fb01c618f416c94872102517c98d82b721da35646b0832700324c7c11983c511ba39a43bc43c58ef223f473442338dfa0b64119415d85b205744794233a1da42046e8415d81c618f416c94870dfa1bec11983c507a60bec4748579086a05741f28e03069223743b38d13086a152430a877996be31d40a587788c2b39a4193919b1be10f966f98e02878b08cc30a86fb11ba0d2431e82d9290e1bf421a815d067a18f415c802723420f941e28cf1156e33e45c98cb91dd633ea448c2d90c7a496230ac63d05b21bc430a833d0e320ae4010812b11b20c1230ac2d90c7a03cc19e8df08467038c31e90b7026652e2071c6fd0a7223e4251863d04661bf429c88f91122086c48086f109361a541e98615115205d414c82d9042236fc46185290266038c21b48f98466000c37e85390532240431e82d904360cf415c8021121a0e2c14986fd0df6127447c8695238a0f4a486c6f10e3622e44bc40e381c6478a448c665094516e646c802a851f0be4147423384660b64936423392020cf411986fd05b21bec31e82b90256237444583e7290e1bc46d0868b04be0842119c6fd05b21bec1a4833d0c7a0ae4013928d05ba2374378821b046609842a485b9112108ce29c83e7111627645af8b1118ee08cc4df490185b223ce19e931a91d318f416c867091bb0cf431e82d90692036415c48d98a524412465c28104b5226617c858d048e00843b048898532006c44c429784ea0a5c30a4737850654fa0bdc73702f5079639b81e48bdb1cdc2f645198e6e14620b1c73702c51db639b876c90f71cdc85348418e6e50523bfc7372a2d1df639b877e8ef71cdc947473d8e6e1df2351c7370e79171e39b877a8a1b1cdc42043d38de210e21e0c90119150ebe21993090861097e1478e628463225412341f98b660a641e093790d1208c40fc838704be0db46848d6e84bf16cc14c83b70e1e1a220fcc6890b660a640fc870f076d07e63158689070a27d42d9829904620f041d7840303e6006c68485c703f220ea118c3d305321a2428685b304be0f0435184931a124584696808590f6108c042823090f72cbc53846a387a6145a042ca7301090f4e31586890a1a0e144fa91d903a616cc26785f50aee4de423d85b30782170c14c870f1a124efc968834506760ae47bc8bfd180a29d471f83d28a1b16cc1e086a303a614ec28684b121711a8e29d85168d130e2c339ce5f0055177e4858a5a8a470e2c1c780671ab6)))) (q (q (ReplayFast.packedGroup 6 0x185cb21896723b231744e0906482c7033c07e8bf3052a0ef42f98293151231bc20b8bdd017a31cc2e681b32345033e0388c6b2a8a01c46359225189203f45f9829518de0a4c544841723a2037c5ee85cf16ee02fc632816318a6147cb2180cf1d41058e20b85ff01d60e4c381875e81fb2f740388c6b06a6058c54485390006535c58484cf18ba2b040b3819b18e64744912954516ee312463280bf03fe065c21380fd2b2e03940768773022e314c40c86c306c611620cdc07118d6058c54494d718ba0a646378bdd033631248f2943f16ee227c632419b97ba01c46358163151214e4267829918de07b461587230db62c241de819b09fa2ddc0a186c5067253d20cdc33b1ad5058e1a98bdd00e231ac07490c718de535c39a8c5d1612312429c8167040a02f426780fd18e6058c5bb91d918ca1afc19d819b1855058e5ee8b090366050c0b18961032a265c60440fd80e231ac29c84cf23a255145bb8a3718c9035e27c8c64819f109c62e407197ba033c29580d712aa31cc5bb80fd18de0a645448071004b009491b81e303b220b2038c0d7019e2ddc07e8c6f05322a245ee80b90a56255414a8bf301d2069461594ad00e21dba0d2c26301fa31bc06b8c73019e2ddc14c8a8917ba02e49648c53052a069407e8c6f01ae31cc0678b7705322a245ee80b92592314c39281ef18ca233c46f426381fa31bc06b8c73019e2ddc14c8a8917ba02e49648c53082a312461d860b0e4a1b2c89b85c30952237c55e83a518c906968c3913681fb035c63980cf16ee2f74392852b12aa080c3e885cd222e378c2068c491876314c2b78293000603d488d8add17e602cc06981ed19de30ac632886b074a07bc07e88b481af0cf429580d71a16033c5bb8203185606542748b0907da050c8bf40d785322a240678b77040614ac5ee80b901ae312420a84ed07da14bc418875b052a48e45f940d785322a240678b7717ba02e493a8c5324b61d5c075833d185601c44a740cf819e31245ee833b069230ac63986c10e4a174c27592ff110220cc06b8a8912ba2c24103832281af082420a9200819f2f7429580d712ba2a246f1840f18de314c1a4829506760d146398bf31856098c60486c1049a257c0678d3f0799033e067824d068a0a5405990d504da069419087d30f4a09c4467c5c3226d069615f8ae081af2f744a48c6f05322a241a4829506760d141048c7317e630ac604824d034a02cc06b89ad045248e43ab87cf119e53b20d2c94918de0d2419d8c2b068a302414a8bf317ba09344af82991512082463981a50d82075c84d866f1a32139c0c18d7f04d63e024afcc730a020f366328d191c7106963608bdd031e06949188c65079a1f524a4c94912be2fcc1498a89255a2f724afcbdd23ce0cec615495d853231bc20684131876314c624800322210c8e3928322929f0a545f94949869231ca39ad1e519d22ddc4a48197287e3192227c1bd0e6a113a4a4cb7716120a64544829517e62f740b181671876535c62e455b8ab604d23e8c20309de17343e8870b21dd16465b581570b211e0612d8781002e007c09a958a926756f458691048e9f3dd45e846c986aa27640be87bc8b231d3c76d45338c561bcc2c886c8811f29f46228c4b011e310c10486bf0a65249e0228e02924b3e4c2c2c5852021246e2798bc0922b3ab41328fbe91ff07bc1dc48f5933a4e62466d1e502ad22ee2a38551047e3a3a456c2c31c850276389898706060b5c04e48a5a33e14e21aec35d1fc920f612e8d7c900f3d7c01e8e8c8fd701ac3254687915a1faa31dc3df07c21bfc288460d919a00c447a87988ad31a1c35b45238c762632216c49106c10fe669d8e4700763ae219ac29928420cd4316860b2aae10b430686090c16315caab433585320cd424c8807011215a219ac6fd14b21e841fc8b532762074c19a95e90a464eba2b4c29900362944af486fd0f4200ac35883f906be18345db95270c7a521c19ac299003600ac02688951762091c306827f050a1c6c51d83348a470a6447943f9853251aa038c7a90f9e01c21fbc7c3272658c44a983f7107a0ac4291806709450fde15883f907160fe4b1893931ab60fdc1fa836d0f8610f64b3883a87f358c49c987c312a60f642f986f50b064d6c6ad93390f8610f445283f90ad207c46e284c88ad3356c99c83d9014a55142b482ad09352296248834901bd10f66ad83d9217652241fa8db5124a552421e476d8d6226c2368c7c327fe198e01595bd0c59192e1bf84970705186634588ba8be3283c9498ab88bbb183430594d88b13005408a94690ab51576252932a8a530a5419d8d168a4b2b9c4af43cd90664bb21d4c4a31fc90d460ce858908050c2e2bf8c5084771e740a18892801b1ecc84782eb071a003411d41c9859a1a94a5241358c96021a054c04522d2017c1d4409ba99a0d1c1a486fb23fe026c001811306c221144778bfa81370d1c8ff833d0df60d2437f94cd0526026c2e18e0308f602a42f185eb026a246c1a8952d220207246bd80cd01a604441c58d110da20c2c14fc19917f50726701847b0756170c08b958b01ca07242ee829e86a317ac64d8930853f0a7c1a88ae516e6396c5b64351879a301460a8b05184e0eec1a88165028207fc0ca876c853f19546038bf11852305c5ed824d053e0c247ce43cd8406189c88a8d8515fe) (ReplayFast.packedGroup 6 0x14bc2458af08763050c578439f81462d4205ec65b017a174c74494a10c2a45c443f4393867200160028c1c86d715441d843698d52033a191c8b3122a099c1358e6a8643219428642fb8532006c0338a5085f308a41a2829927fe0a5487a81530553075c015429f8db210e2146c25d20110036161800c84f30f241e1409b8532026a136c481123105ce2b8874680db05cc036420f8e2637320f2c27f1ce507662db84c283af04548b141c78aae22ea053c0a7119506ae14c85dc80d301a42a241a589b607920ccc909087102ae2608966811f04544d5407183ee083a01ac08f00e2022414c8293006a208c24f94970d1e09e4901403580e20224149811305323eec04780ab0736588ca6386851efa241c248809b0ff2022414c8fbb27d2023c23d85c30332010c8a58109157600d429c833906c2231461b8afb040e189a0ccd4bb17f637d40cc40ab80e2022414c8fbb27d2023c05581a50356128a0d2d4bb17ee0adc14f40ab80e204246fd4071815601c4981852722b60a548814071851a023c0d280ab09aa09b40018d09104642fc4cc808f00e1069605584d500be000c4d5828d1a120e149f4808f136a1b2c08083392976226441182f70fbe10e436c81a5093a14e427c81c7052a17ca0d2c4d50006006c31181d9050a0a6a080c8e705f2281a055c28d04da000c684808f015604040d281d705660ae44119497035612720ebc003110a34249f483471aca52ec411807180e220045d741a58156040444280031a1206944d5828d0036023c31586cb0ec252e44119497093a14e41918084820302ac00189ab051a09b4684870f070a023c19c83290656075c14a862b06d61bcc47383fd05f604040fe41d7867223e41958329067a069414d8d650be64b4415b81d71046525ca7f8d1911b906961a4834506761d2415c862b0a965472055c0030e1e02ac19d942d06920a3404793e9135609b468481a48523531c40b41a585ce06940cc8a11179106961738b9d0d3220941fc94c71332166cadc82911d8902ae146808f27d2000c4d5826d0e1e0694a168d3d0b6a466c055833d052a1fec0fe8d650066118c5d7859b2b723b1435282918c2a389a0d2c08f27d20b9c0018d0905220aa45fb88250d66531c4858999010a006c40b845b053606941a642a985ce284450c429180360bfc18081f103ee1c4c38c833705220d344c5829a84db09b4146c0030f6d075eb0083d525e6075c1a6426d811e3bf40018d090e1e006c9f48883070a11ec146861b052a18ac69e826d0552353c949840309be07cc0fb832106d620e41b48539299a0f540fc436b8d960adc503869312510da62e18a751792301457a8205277210545fe88170bd20f541d289db03ae0dac29f43218b66353c31582e7068e0ce40fc87610bce0e940d38ee08553023c9f4838511063bf4146861b04da18ac14a80031a121c3c080832111ee205c1548a3d05ce0ce428d87608643000c3878101011e4fa41c288831dfa186c1368d0929ae4f3429c94cd135601c4154832084db41b48018f7720aa15fc13643219332006c19082e7068a0ce41b486cb06461d821b4c4211d310c8e2f085e709f21b644c44321899e2ffc53a8c0b18022f8457a8baf0c0a102c39081e5172e13e460142a9857a20e43659487056e281c17d81fc851b000c68493e9011e220c1c2829b04ea4b44819854129ae06ac29c94cd1356454cb22850709f20f54adc828d057a20e430a82b90a4a0c9c9dc428d9356342438788dd06720dbca1687fb0066088c3c390271d323ed43cd87ba84c70e9450a41d9852a017c46c82412406397c2d889870a8e4d8c89784b308f1071e02f88d90482480c4c3848326c506ae2c192251ac9069674083368213071c8a5408f811e04240d285752baa022413782992a3a087c0ec41a58df214e2084c08f09322602047c575011e1bec437408f834a0a6400d81090aea02241b4838510ee14cc35886fb0aea19242e185f5264e16cc64383bf1406023a0d2c299003604242ba85e90bc2022431583850e5a06ac25488c113fd042637d8109148e085c2ba81d905320694479932683b335942f995f117590696131810900be04d401984d50cea085c14c808903b206940fc857d135e0af45208699267e09f681c8ef884db499c3fb41d98212291c26a81d884c7042452384d503b2042402f81350032135433a80a90aea16cc5d987d922f507661ef81d88213017c09a8017278a00cc52384d50152085c2ba847b0b861be4154863707aa0af450a821f05321784044893b1ac611546a683850d761a642be81091ece170c23d85750152291c02f81350066005c9e286f9042e0aa41de83d50c6e0af450a84d5043e186c14c80891ac617846a6838512761aec34c84550afa04247238f2f1ebe3d6c7ae80930b5a0fac343839e82134cfc2678649205e3a548118fb1202e0a341328108843f1be46b28b7d10a904261f5810919322d1c64e41d9843e0a6400d857526c617d46fe938a834b1cb440e419b84fa09744568e5282c7180c4a140fd81722b2c2e68ace81af2bac54f40bb944202ec05f8a8c819f30ec038cbdd00e231ac07e8bf3052a31bc1498a89019e31cc0b18c4923ca2ddc29c8e6501ad058e5ee807118d603f45f9829518de033c63985cd05262a241de80bd082e17cc0b18b77161208140d08c5301fe)) (q (ReplayFast.packedGroup 6 0x311c0a280b71f7d0dd619d8c2917b60a4c5f8824d066a1e041ba85f3028a3eca1bac33b066a30a41a28c0718e219548f28c690683196caa143358caa0cd46348207068e301c5ed8adb06922dd4274833d1852548412781950ede1c0c3e7923105262fc219ac347180e2f6c32a91d1244a14e45ba8c47052655142678bf118c6529c3b7833d0f9e4b3c61442f38a9215642d98dea85bf222c1da902483570acc0d58ac484f74584701426f808604d455d90fc80bb05241358a6680b7016c02e40879d764e7202ed04f0d723fb406786a92089016e02d83850006011414d92d1026a01742aa8b3f2066000c550405d80b6000c387838505364b446f385492852075c26c91611dfa08ec819405ba0a20114043805b00ba0184010801f224a022413783471be61e4c1a0958f06dd098ea4b8b40835b1ae40674151a23641e20a7c335053257c413d80030b860fc438a95eb0716053c1ea83db10360f340a885010dae0a4c2678e0308f6014c46289f712e20f0c20691b282a344b419d863a829f0a6419a83f10e261c540018e0307364e2413d853916560b7c0a783f304c5053e001827b05320cd41f8838b1c060e6c29c849d06ea2cac38a871305be064c9c489a32be20eac2e186d7035a0fdc1ec88e502a20ec40018a33029e0f04179415180060e2c7018539093a119c59587150e260b7c3f083b102a20274179c4a717ee4ee417943b18006380c24e847b05320a4c1d894971aa60ecc462902d1fce27dc2068b4087ef0f7c069874c87e3000c701839b05320cd44d18d652be209ec1c583f107ee103c1ec80d329560dd4265440f80060e2c8fa83cd165613221fbc3f1000609ec1c58e03066a0a641cd93891aca57c4b24826307b20f3424e836d07e715bcb0043f1800609ec1c58e03066a0a641cd93892be20f541ed84e123ea0f3424e8b2b08ca1334288829317620d1418284a707d72fdc7f643cd8006535c516426387be0354131439b866a000c14c8e03073615d43b643c993ee10341e1cc2718da07b45f7439b8006380c24b8299066a57c413d838b07360f6c516439b800609ec1c594c71c06125c14c83352be228b40888ca708790cd61e1839b0e320cd21e1c6ff04f6000c04d8e03223624c41ec8caa84f709ec14c855e87630a4c5d8427b8006380c14c85f304f6531c19ac0030136158c1fb911a84f70a642f986ff0a721274511809a84c7273c41d424f840e14c48868c9e81af13dc46b40bb944202ec06b420b9afa20f458a41f583ea0e1a0fdc973181107d601a838a83cf2e9448d824e832715dc4d8416382c61a94716817d1e3d058e77e817d1c5d02f60fd92d0810b14ec05e8295021e0d1417c942121360a640b193e91bce0224684870f226e15242a594d722a613640424163852a02f408782d5284200ac4f09265217e17f424f40bd8a7602f414a8299006a44dc387808f0c5a181caa684d914fe40944018bd0817b058c29c81d323ca0a64a35834523a2064c9e687e7019e129c77e8d9f02ba051c5788a53017a2c2a0c9c1630a7247941a291d11c06079c0c98c2e83cf44c431b83348327058c1a2815d0a72074c8f2829928d60cec477892d179e064c01381f503ce3d220fac6151d7a38c41678e5283270a6475e819a82c714e414a81632a8a0cf437b81930055069e3bc87bc83273a7446c41639c06058c14a8193034e0d34015846f0532006c2fe8933112a12ec25a8b1f1b7e127c590871a834f0a5436b81af1cc600aa0c9c51502c7380c23d82950532489429c84cf0da213e40158e5f0e82064c19c816302ae2d540fa81a704162b945298b0315ea2c0439782010172065c32d8427089d082e21d86c90c6e17f414887fc83eb2d7c5e48af117be2f5c5ea802d242646e20d3cb0b15162de45fa8c5f18ce07fc0b380b906a603a40cb873c83273a740d3419184162f92087d1250e6600aa05bc0b7069233a4272410d861e033a05bc4f3016e33a45b940b7877a287a029c4cf17b20f3402980b717a213fc08680b3021e29c414c8f7b074a557c43580f5179e47842d085871459043e5ef8bd9016e2f445af8203083227545e78bdb074a098c55e92930c160d8c1b68bd508fa077441788190d022f2c27184a9226d04365ef8bd916be2bc40a1843f105a442c0df40b7882a104c0fa8a7080a70f345af8bd90406133c1e48a7100a613fc5e88421076202dc08681e301d254dc5e3872b052a2f6a05bc2030eb620c41e14053879229c41e684a516be2f64101892b125e133c5ef8725246e20ac41688310f521fd488588650eb60fac5e487710322102c5e8851d0cb6052c895870b0d7a19fc5ad81e3032602dc087827b178e014c8f48bd280a70fc41f9962b00a64a1a13dc875251209ea205c72508da4b2a1f5cbd915e22d7c5ef9237105a442c10184cf08150f265af8bd90406133c14c8af117b6236c416910b07922f7c1f58bc90817050c8c7950487d72f6414c8bdb0e562bc45af82030282122c32d880e87932f64267829917b6236c416910b15e20d1c5e48c9f07910f365af8bd7079a29c45788bd905322f6c3958143091645d4416910b1a950f365af8bd7032e2f6426783cd17b610641f543fd8b4e1c2413643eb8e560ec437543cd8a1e14442f483cd226e27521e6cb5f07622f5c0cb8bd90406133c578848b29b50f2619e8bcc8787) (q (ReplayFast.packedGroup 6 0x2cc816888b217900460088fcd01523bc401b8f5f007a099c2b88fe1059a08943c58851111a5984816404f8d3a1a84352887a8023024c01b8f5f007a16ac1338571041a0b1c319822510e61e1c3c882750f663f8400888f120521e0c0c38711169215f402785c11f25004601b8f5f058e02a4778803d04ce15c4112878b10a2223481681d301f604a43c7875310e609d418d829d01660c642e18fe1023a06ec1008011077a409425881311a3634b42878553217e14ec38f964708360d6208ec03d04ce15c416382250f162144446878f0ea61e1c4398633016616ac2e1876f0eea1ddc3d4885d1102047436d811f0bae0ef49919024823f18046739093268a003443a411d8ae208943c68857089e197435283fc81f700dc7af826716bd02a601b8f5f0ae2099c2d5803d01260b4443991f904ea20d43c58851111a40b43c387dd0166170c0548fcd085255e480d90250ab902a601b8f5f106a1e443c7878705a204dc324829d01520b9c4b540a9806e3d7c16887b3023a0e341748633041a1ce43c18235009e15f41248f9280770d145e44037837e047c7e680fb02063f84a109033006e3e4c175886d0f721ed43a5879526f6387c3298924806f00dc746803b01f600dc054958b1c3e5084819811f020640bc4dd856b019e01d440487432021047e07d82d5023e0a4c399411f85aa40bc01b80fb141a091477881b51c3e4264ac581031d1a3f847c9805126f61d1410890ed261623c48148327023e1f047d64245809637e207dc0fb037f426c77841b585aa3f845c7889120650666049879f28a103ee7f0942120660b3c260829b04ea00dc746803b026e40bc4dd856b01f6387c20780cf229e0c5c41190110f921d0c1e640fba84240cc260829b006e3a349f48de72852449402290310a92152c19c87ab1a1203ec0fe89c51f5a09a45af81b5205a11146bb9028806f360c01b8229068a1f8c9ff80d90e7626ec067890b298e066201bc2290222045470f902f1fc2360c8198c911de2111481485d1137600dc2b5840f229e40441678049042a0b547e6811d089606fc8158f9300d643d40a9824500d2183449f44c1a8421304315915127d226ec00a802b0bbe033a260d0331fc20be430d90312232130480d902509920a5486784c3021d132617c90311d1a0a641348fad196e00ac14a808089830a5488c903120663f8417c8e8d0c3634940878fad010a0d1413485ab0982175c261c84d0f66426c16a8ef11f9a21b417482eb13c23e4a260c2f9077a25ec445430ba0220c2c8174181830205ea1adc35b15f912d65be857510b112b62568f56894b0b2c15f8ed689031bec31b447d85ce0ce49924479828e05a2105c6b91592082c60444778b6a240a237cd0f120504d60218e9b026911b67f286b517ed0ed60ab83b488c7007c00b813488b73bbc05295e288b32bbc0a181471719113e2b885d4887b2b5c530879d112605041878eda887702943f144158d2e3b6a207ce1f02fa3bc21acc35920610ff630087270c510d6670f8f5f1f263f3401c82eb057e0d6449243f79ade00bc094895287e703d40e88a290086446a147c28f292d0fc6ac48b5e87b74ffcab943cda11e0f068178f93274e387a1dac4a70ef23bf21d8c191179d0e6e030838087330a648f28828872b3b5414c95d686eb1b6c4c2436592ea21a44e94351986229ec2088c388483090403183508683383c316433589ba336a18fc47707b90c163a08e6885b70c3c7f2424f97d6149210ec2d92261078618f900c837f0bac2a1880a835715e416d93fa830b525c29c849a82cb2f645788bc917be0d045e6415d869218da056c1ab0fe100b60ae8bfc805306fc583802d182e05940f08c070612547c6348029150e08140a38ceb030a033a016c21d030a08740168b75037e0784603865b160e051c36d8029150e08140678da50cde1c84a848efd18b605d434a81cf110e2f6c5bf80ad277108766348bdb160e06fc0f08c07087e20b48858029150e0d040ee8c2906762dd20f0c1bf00522a1c1a2833916ea1cfc614802d032a31a456d844683bb13d405c94e6837f31c41a48b75005a31a42748adb160e050c0148a87040a0cf41a38c290e7e301c0ca824f072a55bc08586e70e06342c3b78105182e1a2c3bd402589de0092016c185019e06cc0148a870e7e08040df8c710e4213d4328839918522c1c0c28339005906fe0c281b300522a1c39f9225188e02dc29d847b1872124c5838c5b0286059c90a83471b4906169e68c38805b301c0a081b312c100a65ed837516ea0cd46388029005a133c277853918d100b61ba821d06721c34603833516ea195401687730ede442c40c881f105a0614634943f0a762584631849507fa316a0c2c65506ea2dd40ff833518e2077423d85a5187100b61ba83390e1a301c149865516ea07fc19a8c71257600b40df81e1031e318c059943f0dae31a4ac28e63019e0d944639525105e0c243b48c17030a1a2c709830486cb50fc56d421d85262fc419a8c7106ea2dd432a8c29032a4bac3ea87770d5d00a65ed829317e219541ba8b7503fe0cd46388c470be6051405b80bf043a0ce40148c28843b02dc19a8c7106ea2dd432a8c070e1a529c3ba87770f4a22045ae8ce306ca092c10e82c7059a3f2c7248eda86eb0cec6148bdb066a0a4c5f8824d06ea03540ea85f32626) (ReplayFast.packedGroup 6 0x23b419d834903a6221c5a188230d16343c727815d0c62098414a888b07ce12f43a7400b91da221c233849c800f001c81880371ebe0034746880704d64dd43c387dd0022002c7d69147064e3f340078fe08023406c1f090250b52070404a827907421f1c86f902c801f001c81880371ebe003474693750f0e423c817800b1f5a349444b82751f26160411b400d80163eb401b8f5f001a0af44bc8fcd057e3f82006c00b1f5a385c81780371ebe003c70f95e50f0e423c006803b00721bf40084039801e00ec01c8d031de100e609b80371ebe387c01c832f1fc226ec20783428077002c7d6800f006e3d7c8178e1f2bca1e1c847800d0b7e028c003902d07ba2eec778803b089a40ca01dc00b1f5a028c00780371ebe40bc70f95e50f0e423c00685bf000e0f745dd8ef1205a16f470b8011088611241e990292056118429140118b7a4e2c1af8e02801b002c7d68d8d0fb60032007c00b1f5a04546c88ef1014651740208007043216244b18031205a0f74692828108861744814400d84ea0f02003d02f1fc2001c354902b006a001c4dd800b1f5a16d4006887900564f02006c00f1fc2002c7d6800d00221e1c847803b04ea09fc1e0403b875634f414d801f0b71001e00380ce802300dc7af8fe100163eb41d5832f22b2088c7788d91100d00360058fad006e3d7c15f800c801f001c00887150e26001c51f8a40800f40bc01b8f5f00163eb41978699001e001c48586ed16fa18e42ba861b00ce24e4403857d0b32212c3c889830445003e38c8e0f0c56385ca638d31015e15d41ef86f92a39001e81780371ebe3f840058fad0ada16d410c80071a8234f46928439100e007c3cc88c11aea15d480881c92065001e0058fad0432001c819835f08ed001e7f080371ebe0b340058fad04fe3e4c34c902f1c4e002c7d6827f1f2609d401b832f000e40ba006c3271f99002e00590311fc200dc7af902f00761a6401e90330d720b340078ef10fee1e343e68073009e3f8481780371ebe003c77887f70f0e1ecc01d8699007a40cc2229029007e43b47e68633001a0b242b98f930632113436d834d205a46640e6823080e70ba418a8035081d013e01b803b007a40cc0078ef1088a40a417386470266588c8a9400f807600f403990290076002c818803d011a00dc7af8699049640cc220902d0f86286c185804f05d2467c00787431f25023601b8e6d100d013e01d803d20661a6401b8f5f009e0b5c7e680732052003c0908f93272e00e44038a471c3d01cea6396230fd9013e01d803d298e1a647f080371ebe01cc7e6804f2c461fb48144073807600f4a63812711ce00f4411803a807b002c81886fb007a0b8c31b404f857e2d243da87cb062500f6778800b20623f8481780371ebe1fdc3c48731059600fc37d857500761a64197803d16fa54741af902b114e0d0a01ec61b0a7900ee00590311fc200dc7af80110aea23a47e682bf0df640bc9939029270e3bc43fb87870f1e1ecc3a58b4913fe4e2414a811c802326ec067400fa05e3f8401b8f5f059a111477882d71f9a003417587c90625002e0058e1f001e004401b8f5f00763a348a1879b0f0e434415e826e807739b4007400b801e00442d580371ebe099c2b88dc1007200ec7468fe104421e1c3c7879b0e960954005808d012e02640e790d516be040c0c08072807700dc7af801104ce450c3cd8787278640ba007c0110b5600dc7af82670ae23bc401f800f1c3e3f8416582250f0e1e6c12a800b25e9003e01b8f5f1de200fc00885ab04ce15c47f082cb044a1e1c3c7879b211e1d8c8a1825504a23a34007808d0132045401d92c5007a06cc5469047040a05e428c403d9fc200dc7af8ef1059600fc16c92c51f9a06cc027814c8077045400d8041006e3d7c778803f1fc20b2c11287870f6640cc06382c920523f3409985890061004601b8f5f04ce0c640088e8d0076024c01e80c720524c9417480371ebe40cc77888350f1a1f343c3908f1fc20b344dd8315114e103c054902b022a1c741c28924818f40cc2228ef081273f8401b8f5f007600447468267012502a6523840e81270c6416e8ef1205e00dc7af87f70f1a1f34165863d1cba0b640718019025631f415a834d1632241436082e9151a479418988c918f500ee0088e8d006e3d7c13385711f9a00f4778803f058a08943c3878f211e1d8c01d8649205e3f84027814d0366024c1de84f301be40b437e835a8127099c2b882250f1621443c687cd0b5638742ed87230c3a13d407d877e809f3f84453840f20560454523871d1f260e141758584807700dc7af8fcd007a3bc401f8267058a0044746831d063216ac6e090330c66113481681d51fc20b9c01d834c807b00447368e8c807715c41128787041a1b6c1a3844f123a25ac2fd804e80230c642d580371ebe099c2e180b3007a024c00890331fc24dd43c3878d0f161e6c3e6885104a609d401d82e305ba3f3415f80a90d324e3444580c70cdd047617482eb1f264cf49019011268e387a054c0371ebe0c4c18582e905d64cf47c9403b806e3d7c1338319002240cc8178fe126ea1e3c3a98ef10596170c04980a90dfa00ec2d587870f36094c13a878d0f9a0d345af82d91f9a047417482eb05463e4c99e8357202104767788fe1006e3d7c1658143062103ee34f82ed062502a601b8f5f007a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5417082990aee026ca8e95f127ce053c001839d2b1647d41498e03045a2ec44d8801905fe03ec5e78115175d026e2bb809a833f11940f441919aea1aca08ac00322360a4c6fa8345068e0ce40c84113808e144c0e181548213000c1a39421212208a48ff822b002e446c1f0815b2bf5026e001809b21ea446a04ac003143a0bfa046c003033a4d5a002caed06bd000e0028003012a3df435981130212001400180951efa3eec04683492b22197c2c88ca9297223d2046c1b10226067c04a808d00060a6424d84671be64ec4aeb8145090e41aa089c19f000a000c04a8f7d0226045404683e107ce51640d8822506be1bbc24d84b70c7216ec23385110c9e1b62112c005000602547be86b28363000c04a80051efa1ada0cfc005000602547be80350d6d042604683bd00060a64aeb8006812b023404a842d000d025600195d5011a00146e394c709aa126ca4b800706c2183c45c861308aa1e12046c08d000a479429c853b0006045401a8109012a4494a468edb1bea0a4c0cf87bd179d025608980050a7614e40018109006a57547dd8463022a4894a1f91e51a6a089411a80950d161c6c50088e3002a208204ac907012a06c211ac463022a379c329854909221362112cd35298e2a3c330866907c234e4a24409586520b9c198835e811b000c0468115046a025411242358a72000c08a808d0ca6190426982df185d0256002808d00060a6429c8109012a118c08a8d350d320fe411a8c2f000e2ce48128ce515aa41e46978581267e0e6c165807f0f7908d62318115000614e402f84d514b634bc4fe409580062f3a002c005000d023614c94cd0be50016002808d022a025411a8537006a0f9a11ac003011a047c23181150a0e04d476d83f1046a0eac9f48a10846b13644e385491bce276208fceb10a7650fc1bd811e812b00140018094800b000c08a8235046e0014112d5e3185d001600182991b3a089414983390052033c5e78c3d000a2f9211bc235022a023400183e70a0e0fcc11b8eb1052614ec3479497093d08de0018edb07e227ec67e865300fd08d604680350a7502360468003046902360468003044b0d1c6ce408d800e118c0018fbb2baa023411b836105261a3ca4b811505323ac45e78259044908de1b08003224a011432986410bee10b4aaf82ad097e0dba046c0030532023461c80031b3a0a4c0678bcf17ca0e4c61e42358752000c69042259d0a0df41d58e2281a3578480040cb81a2032a111c11507b5088619d80ac841b3de4102c35f0cd907e6030885e83e701840038085053244dc316870f011e181c2fc88f6839b2c4c7f241c980c23fac4fd82f92b4d07067f289d9162506fe03093d083770c9c01341b580c218b20c3c08502f10606030880282f3018400391370ea905760309136829b01848ea413780c217ca090c0610aee4f72033c5ef00c3019c03081f480cf04840338299000e018409b83d9029904de0338035005605741ef8137010a05e209bc5e10bd2179c03082990036182c968840304820e940fb813682f3001c14c88e082bb0a64003806100ce0f540a6d293010a2382033c08500c2001c3aa814d26c6182c20181f325a22ec4033414d800e01843aa860b053217c44fa801b05e6179436683fb087104de4c489cb0c8a261c4e4411f96aa127a07cc00b02ad018603080350ce5019e01a802a80c3053414c806102f23322030c2991992019c35c8e0327d2053414c811f0a764de414a8061159a342404780f910ce057415b8bf708da3de44f640f99c060a646848a2480c3380c14a814d023e4d8c9bc806700c24fa414c80f9026e0e0c433815d959a3424a5d4137823e0a6407c834501be0ce40a6853b00ce1ae42e1836d13ba2d1450b40f99c06053408f93630a76019c35c829902ba0db42d180f9219a04dc4ee8da082bb380c030838308d605720bcc11f03f1019e0a6829900361eb40338903178a17842d9853b08de170c19c83450a2e0efc6c08a16829b1bd428486fb0dfe1d9c315863f005d04de5568b451fc9047e0fa8e5f026e18ac0fa811f0d9612a42c5802b05323424503411f83ea00ac1c285e10bce0a6400d8137023e18ac2f489a5029a0dcc34685650c86057656690b8829b07d401583850a7617842f38299003604dc08f862b0bd22694115814d1ef221c44b7414d853207d40158385159904de0fa862b0bce0a6409b802b070a379c0a686cb0e5a2b34173414d8532179c2f0862b026e00ac00d81f5070a240c0a68de70bd212a4284866b159a0b9c1958a26829b07d41c2801b129a0c04a4b8acd11d2293209bce5f03e904ce56b848d112504ae554899317b504a60a7829a82430a64664411f949228ba08ed39909f503ee2308998818f357482040a9a92e10d49cc4099828a0d1c3cb40978ca235a204ac29920f1024e0ab84591db5023689f84a11fc901ce12b8b5080cb2bf40a18b6a809f2f642e68c6c807b37940d8403b9c7a2d4201cc37b02ea1ec40fe4037908610da008c83f10b62122006c9e706aa22dc79a8bed00e9002e00688ed05260674005806501ea0d141a48011093a19bc253949707d500466ba864b0f421aca007d623094500360e792af0ce6002c0328349003623b414d828501fe22f41408e9f16fe150419d81652bb23dd45fb95f10c95002e0e7851300160d1484d92af022e) (ReplayFast.packedGroup 6 0x14e469a80130532154c10b93cd23ee151c6c591990dba001c19c848320f1004e009800300ea562c29c82ff0436571c88d8033029e4f3404a80070532033c10e9661011a0aac19c88a30f021f8427880a9821e279a046c0cf000625040dd805d0d92195c57a40758066053c9e68095002604446de808d015201d4064854f0436158459985392b5219c2064c0030026525c01993cd012a04440a78dbd011a02a403a8ac10716380c08987e10a724f340898015019202a407284cf053200a49e680cf0e4e0d8c324814f292e19dc3898719033e158c14981eb1ad60874692814509720cdc17f815f02322bc45af8bdf1a6e2f3208cc11b02322bf46258d37183d046e5bc8b6103da2d9a08cc11916162fd4ae68c2c82334b74362887d0286206422e8b008227032429c91c702261c64200821d1db9044e29c80e5843a0c02064c6110a7102a6088811902250236a4b8965086a15642a585611d1d01d60018103083e382c76286152b6500ce0018013011a562c0b881f703e2525c00382990206380c014849f030a1a649cc868b073a340c10d83071b7a22c483c8cf70fd22f3c57d8b69185e18644c881430b9e00cc7818e0d00ea3c7a04ac013000e000c14c813d011a562c04a8e03005206144a285af02450256001808d2b1607dca4b816b093e06140548152811b525c03dc2111201004e04a80030026571c08b911b011a0a6401480cf0a720394064814f0dfe0e6403d40c98006380c077958b000e040c4ec89ef1c4608648cd825b0d5a18842ca85490ab20ce40648f571f22140cad940e5800e0a6427892250a0e354a04ac0030026571c88d808d000e0a645fb802928da14e41a38339099e1024215811f029e000c88d89c71005004e04680b301ca0a6401480cf28da2fdc29c8293068a0d1c19c84cf1342046c32885cd25ba220443f87770f4a0254009827082d714dc0e8835c82a7340c5d740e581ca04f614c8029022b053c09e40e581ca0e7429c403786ba255c5d785d1006d03960468eb1053204f4014408d8a7611ec69a93cd0006054c08b808d01ca4794a1f8bcf15f6303408a816b186a062c5b4415382a650fc29c80d5099e14ec23d8d35279a340c0bb8339085d05de3bc8df51db5054e29c8d35279a001c14c907901ea33dc3f4815309fa072c4c886c282a7000c011939b02ee0e0426988fc829324f425284ac8113000c04440ad80c257a200ec0ad28420072090c9410399007614a80ad010a026c0308299068e0cf407186f1003a4a2c68b81210e1e096c0a481c1021225020a4c0850939048614a80ad01c600741a3833d1a2e1bc494580850bd9007603093d106920a5405686f1067a0d1c04d8299003601842a684390c4a182400e8120821f1a9402ec14900ba12ba084c9d91cd203ee1b489e6815b0d1c056808501f61274030886281f70a54087834900c20cf404d82992c46345c5fb860300561c3c1a08108815b0a5407d8061067a026c14c83491c0602140878cc91a121c3c12d80ad1ef2054a056c061226e1d24056860909aa525c9ce41538d7237746b68e6915cd0546030880482432fdc084c9d9143103ee1a3834902ad036e0eb8e02813701848ea8061053257a41a493ff11b20aa204cce3b1d0605f4700409589ea539a046c00700060a640a8406d811a01b41a38228811b000c08b808d00da026c0038347069208ac08485491aae3ef46548590811b01b40018293068e08a411590910e66562c2a58019285501b604d80991b060444648822921ea0b541a283390a96036c0368edb05323fac0468ee307e10236a6b81de80db000c87a85471c060124149821500da208c85f952709421c641c5808d1dba02544de406d800643d42a585491c060124149821513c203ec0668feb00da3764a6380ab175d01b60018e0308f602cc14982990bee23f40c78121071601b48e2846503520a7a090c29902423b645e741219a3e2e6c2238d2681f726a4070893708b6245c61740db8132000c87a8229068a0b5470180490526001c06d80fb13520384aa4939b014a054c08e89371686245caaf875481f7036c04c809b04520ce41a28c911b06000c701829301f625b41d9812110d60e9465594c7093903ee0018e030526000c288896d07660f741c5812107ea234c41d40db8132026c87a854704520ce41a282d51b060a4c14c82150a72036c27c8a69012a03ec9e6811b28da00a42e68bb881f7026410a8d83000608a487a853901b613e4149854706720d1453482d5012a133c701847b085e588c75840db8132012411483450a72471c87a854b0a8e0b546c182932a9251d49cd815301b6525ca93871329fe35aa06dc9372c46535c75840998136000c84d94210526380c06d82bd05aa0d1419c80fb2b1647d40e1809905fe045c078911b053207a4112806508563bec0c88adf0f2508966728b39167e0a942c941e98006045c07780f11c06446c26c855119420e2c08a8bce8133000c08b80ef01e2380c88d8293053207a4650855109b202647f541e980060e2c1d841c393c22ec434989d681f7000c88d829301f60f9c0d8c4cf0243001c14c8f7b079200a207dc0032236167c00340db8006045c07780f12236562c1498007053208ac2a3854901b6136465083b7071627f206dc1db19fe238c2b3819f0716036a04dd1ff013603ec8b5812081f7)) (q (ReplayFast.packedGroup 6 0x14ec9f480610902021c10d820a856f14ec9f4831b09021ae40438061041642a47bd8d85029e3de43538d7b04ba0f7c9dc86ff04ad0ace7b188bf0cb106ee0308d64810f021c0dd82b70566018419e8d648377085c701408780c20cc408f8337292e021c2a986cb0c2e4e72043ce03042e0ae419e80612be20cdca4b81bb010d0cde701821709aa0402198ce03065f00d415043258712047a18fc061023d02ee05d8e8c863b0aa4746431b826e0c6c030831d042a3a3218ec34905510c6e1a480de863301842af431780c259141ea8cd303e90c5603084b483c7435c0f1908a86274b141ef43118c2a48641678eb8861b47fc7bc430b870a4b42183c157060307341ba42ffa5a2077a179c7291db503a61a980e90b8d0bbe812935111150bb679582691c850bae854811e80030004990412b800204aa11dc001047504ce00081328103000404042e9800210f2170c00114d50b76000843a85b300041b242d18002230a006c00d063d0b36000835085930004186427b800209ea07ec00101f90b1e00087048177000405d42b5800227a2157c0011d150ab600083c48557003437042a980021082151c00d1bd90a860008cc882db00340b6429f800228f214ec00d1b6d0a26000828885370004522429980022542149c00d0a4109e6000882684e300044a3426b80021a4212dc00111250966000864c84af00043b542558002284a06cc00101b105fe000817e84a70004434425180020aba126c0010aa9092e00088e0849300346f54245800223da121c0011bad090600093fe846f0004550423580022b62112c00d1a7108760068c8884370004695421980021e7210bc0011a11085600084bc842300044ba41ed801a23520f5c0010fc507a6000953883c300044e641df800215020e8c0011225073600088fa8387003422a41c1800251820d8c001072d06a600082ee8323000472c418f801a17620c5c00d03510616006881c82f700049c14177801a23020b8c00d115105ae00094c282bf0004a3441538002295a0a7c00115ad04f6006888e811700040454123801a17da06ec00101b9037e00080de823f000414d411b800222ba08cc0011155045e0008a9a822b0004555411380022a72088c0011531043e0008aa28207000455340f580022952079c00114e103c60008a8081df000453e40ed800229d2072c00114c503860008a8c81ab000455a40d3800229e2066c0011565032e0008a7a8193000454240c18002294a04fc001152902560008ac280eb000454f406d80022992032c0011515018e0008ae2808f0004558403380022b3a011c0011549006e0008a82801b000400d400383c23d62000c00300020a6400680070046446cae44023800e0a6400680030002562c8fa944303b607f407780f10526053c701838b07c2238c0cf8c93087100060008afb001a000461b82990052008c0008b69016601d2000c033019a034c0598023053200a40018e0308f60034149800107160d8c1b6819d093a186408a804700ca1cac103806316de2d943408309102a2d8c4158347076614c2032c29300460a64014800d17b20eec1a3833907660f0a023cb0515ca2c0457b872b064a45d2000c00d00ca001c14c8f7b022200a401193a3052600cc06680b3140a011c0a18095189e2fbc076809f009e01b4000409f801a000c1498bef06a607fc19e825b184e09340ca817b1c0d02560068065000e0a640148023274601d60018e0308f6018e39584e900c5019614c8029000e2bfc2068b04808f050c5028eda80670034003839500060e2c14c81db06da02cc0118029008e005c052809f126e285438c83010e2e01b40194047800e0a640068395004602cc014863501c2011c019c115001a001c1ca8023053200a40018e0308f600cc5b58afd188a1cac50f8063a32a539a019c29900520034003841317b2173c00040238046000c701800d000e0a6407a95c90066002c1c54033800e0a6400680f503b60d2400180d501e628c419d81b080470a6401480031c0600340038ba7022e0e540ed814f07160dc400580331752008c097806d00c6104c08a83451951018e5ec8c450b9e02dc5ec8149180a0cfc1a586cf078500ce4ac8413129500c6665852c801b01b400640238222032a009d1970b1e0dcc650400d8026000c14c80330046446c08b95c72b1647d403180ef0b2e06744c785392b7a4eec46c85470aa2154c4e5821d013a1bdc4c389230bde27946fb848310a60d3403282bd001a001c14c89e709e1003600380030532040c59e800d09e1008e009803300ea00c401180c9057a033406a80d3244a000c7018299093e329c4bf89ff01ca01ac0148ad11d623b6c04a83f1018217340a18b9e81cb091c34a88a08047000c0728293068e0d1401189ff220900c601980750062039629c81d51b3a28aa018c0310006004c29c829306720d1c1a28d0305ce1f9401182f70fe6236425d88fc8063044406a80cd0192281401840c9a44a01d40018e030066004c149849f287e250c0ce8b548063034c009821705ce04bc0188895287e0dba04ac0030206402c70d8f571e6a3fd2046c3d70a7101d603a80128003053c0018103209a3bec71280011ed101d600182a080cb41fc0328eda806714e40098217000600cc2cb81170526090c8828bb10d161844a93875d003e008ca1f88ea8067) (q (ReplayFast.packedGroup 6 0x1c8433e826d010e0a9cb0788150c3a1aaa05ac4ef05ca20b4432910b10561f3c41b84190e4a0d3c97f92ef032a472436087d7016a1b94319816101d21a8c0738198810703841a380bb08f6007414c833d0692003c0068cb502260b245c28cbf032a56d40418cb902b632f2070c3471791020e05c808281770d1c24b847b001e00341a4801d067a02ec135829b02b600c4082815101c104160e68103021e045c0118d4b0d8e109c90986d481c30a6c10880b901c2116466b8b25101a042c0b3834f032a041439e40e1817210640f18b2719b2065c23892e2806331ec01880e08177003c0b880bb179105c60068dc28177133c0068349003a0cf424b800f10461acc33b817101da02e45c48ae901762e320b8c11f1d1a1b3c0eb8241033e0e2a05dc47b04a614bc4178819001a09b405d815b1716078c63c4151801e0034267870102a21b3414d82e1066900360068e0303f60fba006c17707de199c1a481570dfa199432f817111120a5c0bb86b101121c1c00080e3067a4c14a9f800d01be076c44588030a1631da006c3e701b2090400641778cca197c37e8bc50cce1adc345856922b644ec98280e306921a640bb81571ba20aca0bbc177131a4db4af98fbb075a4e720fdc65f0cca0a5c444811e83c72c8c0118cdd0286069620c80b90e56078a0c9c061043d0626030819280d70d24687401380d6004a0c2c719113105bea66800e82ab0184af84133a9ae003a094c00f2349048e11c8f7881fb003c4ad406980d2067205fc0bf01f9027638a809c81f3275407940878e42069203cc085023d00be29d800f805e018400782d10251003e0998079062a003c0174079866203e406d813300c23594017807902ea05bc0fb808702aa048c0c2941b0bde0c947014185924e15d41c780432975055609980611aca00bc03c817502de03e40438de502aa15d42bb94ba82ab07dc0f88061283626dc2f7413d9d323dac1328fb480f303e413d802f0266018403c8d61271242e203cce03005e01e4235813300c2359407c808706364fa408f81d7042e10dc6b384b3027a11f414782e6827b01844d9407982660184198802f01f2021c03c847325564e2470193e92c8e11f207cc345010f0c6c01780870bc617ac000818506ee04f41bc80f900c20554151418580024b4418f40f980020184168408780020184168812a805f0184099802f030a5474af580f9010e01841af913281f300bc09980f8830b00bc099857501f100be0178061026624442bb951d2be217bc2d98185023e42a455f418583ea00bc9f4849b1c0500c620c8bda805f04cc0308d65026600c4218802f068a14440c489cf0309062618a883a830b04cc0178315093a242c018834523fa1444a638e9b1bca0184099834508f6170c08f8a5b067250b45de8ebb03be0cca017c185006210c40174185826601840c495f100620c6c1788185068a1444701838706d60c4a0c4c03108620cbc0c48e0302660c520c4c49b005f04cc01883450a2200ba099c133063617ac2f186ff00c20cf41ff811f25a20f4475d4153965a054c20c81fa82ab185c08f4083832e135c36f40318636018408f803123d204ca018c061023e0c6c0188082829f01846b295eb029e17ba018c061063600c408f91e9068a077c317414f8b6652aa041d1e9000100c6018801922a2020c18d84ff00c23594018814f22aa10d40aa83151c05055617380f88107085c018c31b09fe0184af8803101060cbc08f91e92739020e701803182aa0c6c27f850100c235948a995f107aa127424d8315298e242c1b3800103ea00c41c187eb0aee0054041859b175e3b14003823b1dfa0a947684155863613fc0308d6522a657c428083d502aa3a6c0218189093a126c18a838b1216531c1b3838283130c6c280827a8063053c18d83d50ffe13fc0308d6505ce0aec62080612be200c424e414f86360f5427f80612be200640108293053a15d42bb890b029e0c6c27f80f9093a31020a7c31b09fe0184af883d5004200641498575053a242c280849d04f503e6095800100c217cc15780f906da359408f91e9029e42a207cc0870002018407c82ae82d302ac96d414f88620f5441d412b800e0004030812b0a7204dc1ea82ea8257018412a4001800e018409590792b9204cc8f288cd1c560004a46816904f104ae099800700c23594095814f272a06249e6823504b6055c23c4189810e04cc03095f1000e053c0ab82e91aca0624a4381f500130024650418980c204cc6b29395029e055c186812a829f04cc0308d65272a04acaf88007010e053c9e6823504b611e49a5864b03e9053e0998061025617cc00385c3029e479411a825b12d203220a7c061026635949ca812b0be6001c043847b0b86479411a825704b6053c23c8147061e35eca5e81891d1104ae09980610be6001c6c291e500c2001c6c28133010e12643d784931aca17cc0ab824f0a72090c27c843102560c0408a412b884604ac05c8411170d04cea668129800e01840ef4121850e040205dc0df0175021e198808700c204a2043c3311c0614ec24086b9010e01849f4820b0242053c6c286a702660a32090c53b0902048418d960321520f548a38061067a35941fb41218a764fa424086b9010e0184105825d17b6524cb01812084bb0adc9f48481010e0ac4508833704ba3d041618f6a866f) (ReplayFast.packedGroup 6 0x254042810f0006008408a8699006211ec07a94f5010e50fc0114075812a021408780030042045403a81370b9602a434c94f508fe41c2054c021022a1a6423d80f529ea021c01191d9060d021604a80030062124c08940318a76000e04a80c300060d2408a40038006025408180a900461344244829f029a1a64a7a8085010e10fc09d810f105e04441b6881119664b6a001c0c303660254054802302061224082800f02360464393869900060d2433781150d7e53d482886210c3e17342e485c51bb63a6442086790189000e01880c3012a040c054802309a2047c007869907ae000c1a4866f022a1734369403180620a7a061c095020602a401184d1023e003c393869902a214d40cb8203105620b440f910b01860e441f080b3039a06e2061c1970206134414f814d215a12ac087842506da4b6c04281532a460442054c0950206122414f811f001e1a641d283e107ba140427f8115058e1ffc0618300812b038404a8021082e1a640548ccd198a14ec29c847b15fa2e543a8808716d613f466340a9a87e025429d91e508f6055c01086990152031c66f8b8b02860dd2063c02118161a641ba94f50286021c5c440a980421a645918ae9165239945738374812b1a6404a94d71975025601084172c8632e461e91e502ae52341ba4077a79a00e469a80bd02ba001a028d3a700a201da02dc05b01110086912853b000e0d1c8e88157015200840b780c708ea037c02cc059167e124c0148095024d031e37e91d1004205bc06f888a81530d1c8e8815702de003423a84950042037c02cd02500b20bbc3ac8559132901662118007079e0162010cc2f09320d1c8e8802080df00fc01a80a900de1aa4063406f818e1a94822403f80de00fa02dd3eb015200d4017806f00b650a409a803f0d4a031a054c0350359023e4ec82cb0f7901e600783d50a7100d6003808f030202442318499019e00d403c838507ce271c26c85050a924e2c0748de701522762074c029007203cc9688aae80f3001c04d802901d20644185807881d3001c0748181861600e2010cda10b21007e007802f02de055429c813709f2060400081f500133284004801f00420dba0c0c00f0a7205bc09b83d5006105e61208dcb0569027e0ac809f0822325a0bbcc3d0b9a00a2042cb2501ea1064042413382660c5a018d0a90071000e001803082a7000c0a9417380060bfa0b0c00311a1057600182cc8053000c014405b8006016a0acc00317b502fe00180be828b000c0a2415180060a6a0a6c0030531049e0018270823f000c135410b8006096a082c00304b103e6001825481d3000c11b40e7800608d2070c003043502b600182188137000c10a40918006077a045c003051502160018b2680c7000c031406180062f0a022c00319e900e6001811e80570bf47a1401d967e3bc416795e28007007401c82950bfa0a54015803900c2000c1f08d2507ce06d404880850c0e18240ae84630ace026c1c28045093a0a4450581810116014a022c463007206fc001882525b60874a3680450301026e14a802b0072018400183e11a4a06d4304815d070e4e740fc8653216e200ca364091807e00e414a806f0bf9022e01c81f30d1100e6042815d0496001a015c15d000e02141224003800607cc0eb4003810a380c001814d015a06d40ae82fb0c1200ac2fe8597163e00e424d400381160be404d8061052a02141a2833b039e4c4c04885ed0a5208843378f79179230246058651000502461a280851c06204c294849c8117090403082950cc50206144889507ca247a020c1590e8500fe70c8081000e00fc057804100be022c070808502ba0242070c0af000e010402f808b1fd63fa43108bda8083001c7f480af1fd6188401f8f4913e63e2c3e282771096211c73c879110a201040e08fa11e0a05cc0c68eef079606a476d403f807e02be01a802e811733f46768f04807f001c7f48feb0c420ef47a489f304ee39e402080af1e0a438c0458edb00fa4f543a0803f1f8a3e2c16283c6815f001c31080af1db606343c5878910a21cc485785d6815f001c13b8e790c42438c7d081730b5619ec427937104ea1cc47ee87c5033a3e2a040ce190102001c057808502ba072407c40af800e4fa47f58fe90c4202045ed808f13f5020600380e71cf24fa47f580811bce44942a48fe90c420a545ed80e1015e0d1ca1483e1017e26fa073ccb703d2011487a80811c2e1524612855a81c327ec19c8260813b14e4007407b80f60384aeb809d0692037c18e409d80f6038404e80892bae003c3c98f11200238a40be8afa81c305e403dc07b068a0ce4070808501ce0ab407440e780f20384a4b80bd06f501ee070949701ce07dc03d40e781c202246d994971c06127c042811f01c21a2c9cc8a070c2e1acc074833b28090386042810b01ce03841948b59050e047a070c08501ce0bdc07040e7820a0274073810b069204ac150849f06920214411926d028a05240164105810a047c0738104821701e41a280e7010a041605e80e981be41e418e40e78d2a05d403c82a1050a0a1c0b481fd06f60764854409d81ce1a540ba90bf292e049c04e82d704be04841948d1681cf061c07480e705c6208a073c8a501cd03a624f82a081cf039c34590dc81cf575c89f84a1205503860fe8285023d02ee00686b8812b105c32b8094810f)))) (q (q (ReplayFast.packedGroup 6 0x19bc0cd4041808e00cc011804100ce1d0402e807185c6008403b866e80cf00cc010804100ce04ac1a2817e80cf00cc0108023000a1d040338071026d019e023803300460174171806704de0e3a038c13307bd01060388041006614ec02a8047006600840118315100501c6020804700aa01a6011813c80ab0c9c0f240418066011c02f802100aa0af431b804080cf008424c866e8083015402380230e8201043de82c113b10156023805f00060d141548023000a015405783e080ab00e41438023000a380c02a819307c10156011800507bd011e019802100720a14023813723fe45442bb818902aa0b5400a80170032091c85f82fd03fa0dbc27c814e808f00dc019805b0046001481283e1142a30bc009838a8083023c1768148806f016c70140338066008c002800f07c100ce01b83a3000a00ca01bc005008200ce0198a15048900ce0078023000a3dd4746805b2842426c06880391c06409423d803713a2000c1a38345067226fc12880b9017e00cc3748046808309fc03f899b00aa022c04089f08047008c03380710142079403c804101be00ac782404180ce01e40508071000a01a403e86fd01b20904062834d1cba01ec01c828721521cb402080d7071619a4251407b8142019c03c800500fa01a437e834d00e2031412080770906091c568849f147228d203cc00f24c20c62038ca471c0501a604e83dc80cf008c01c87411cda0284143828500be061421c812f02421d8417b859d047e1cec033836f031e02742bd40679372057a02fc2e71ef2000a011c05b1c0643d42a3916b0072360c1148049000a008c02f81cb03a1017e142828703fa08c4034817510464d5a011c3dd068a037a002c02301c2001201bc28505aa04bc0904005804600dc01c828700b6380c002926d121e4244411801902022d2a002c023068a001402f83e70672019c44a84b91d39019e011834705aa0d1402d8e03000a017c1f3803700720a1c2888129096e01044bb8a5b1ae500de011805f00720a14143805b000a0ef429580772136023401b822b045a249c00a801728420ce429c84f909064814055824703fa0bf42db84d907d22ebc2cd84231c16001c01480cf020e18840b14037800a4794011805f000a0f9c01185790a8e00e414382852136019c848833900f60b5402d8e030a9601dc2958005077a13e44f190bf093e0e2c00983e900e2033c17980370846382c003817d020d01c62bc859a80cf008c113807480bf003c01085b30aee019a011c00500f203a45238023112e3c12011c0071c0600e414280e9014200141eb85390046017c07c817301220364647836d074a0e9c29c849d018600340e1834c80bf380c015c3450161008e7368897100601e4002c00500720a1c01580ed0e5a008c0bd80df01420d141a48e5d028a0222011c02b2842017c00280ed112e008c0389387271a008419180b7188a0d2450f4071a84203b4364808480bf001401580ed112e350c7019369060a03ec4ec4005800a380c02f8dfe800b026403b802b001a00e4142828701da225c358800503b207f403880dd064601dc006848681bb037c73683450162105204cd421005703d40528039050a0a1c082802b212208b42a3854921360d1c19c807b1076508c0fe823105fa248203dc5d102621f640fe82fd0461012e08680028057005401c82870bbe03d402d8039050e02940828017002a0a1407688970096008404c82d5044e00ac06e81c700f642fc155816d2311037601c8017002a0a143a182470aa2154c11283b68057006400b836f1b2607f42c6802a8133006400b8039112e08ac090834d0a9223fa025c08500b6380c02580a5093a128c06e834703ce145c154809881bb243c48689de814b029402480dc820b03d402d8e030072426c1a2822b121e42444ef8549104601ec00b890d0772214c24e40f581ea037c081c345018d03d607480ed801e008409b40e9912e200a070c2dd068a08a206bc1b1071609241258177206102160428afc8163031c11483491cda028400180d7221e03840588eb901c30b041658f4081af0754001917b0596075418a8efb04fa01ac9048ecb04ce05643108006818f08a40ea80031cda02847bc910f10750286050833b139d028605083390451030e219883a81430284059833b067a036412080c3018e035c01c8bcf01c24b445b48029186230f465780ca81c30ce419e80e11d761e841bf40e1865a083c1cf40d780720ce419e812b0006035c0b0814881af0ce409040c781420cec06280c301be0ce406c833d018e038406b80770d3503861c5845f0ffe0f5c97940d7a3fa144477b40c786760ce43bc40c5806a088a061c339000600e419d833d024603647bc81211d76000406183111e09030e19d8b5f0672000c19e814b1dfa196c5ef40a18186068c05092c51c05030e22b8e02816b19bc1274085810a00a2054c4170e4613dc06b88611102475a04ac345000502260019135270e0522042c0c1082e001a016d6030071000e042800323ca00b2042c00300eb008403b866f076901b603681390dd501b6172882d2216082405a813f231d000e5e480ed180a00a400184e921f5000e014800316c60d246054003980a4ab40018075180a1734036833b022e1b040c14075980a081c10480f4806300340ad4023806a0222001c0e1000601dc604400380ea) (ReplayFast.packedGroup 6 0x14025848f000600147f28009002e518c0008b5e801f00840078170803f0084011869900a6007c00080ba80471de40ab800500963b6a002c005160a0304014802315e20d249568b0a804703040028ae5003a2bc2002c52b15e20054002853a803b00540008e03003a00341008029005631b200ec01d083200a200ec0b90366075c746400d801a005405c81b3003a01bc1a3800300b639b402187ef0335007600a80011c05003600a80011a8600540008e03007e02e400e800f01c61bf4006833d068e008c8a380a707c6000c0d98845010a050449a82bf1c69008e0008108803b005400081b301b50066245865b08a1005e0018141061e0022005c34505b6000a004cfe51db6055c19d8157069200240008039000e0592004c0090d32007a004c4a3004219bc0958e6d0a72055c283801119022fac59f4007800e006424c849308f60084a1f815917aa033c5ef8bd7002e2bc2003c00901fe14e496886172152008c0fe80210032126409b8007001602d428a8339096e451c367843905fa3aea005c00b23b20d1400187e717a2016400e4023804207c425c8dbb0a29002629c80210032124c09b8007006a2f441c5902505be3474284899e800f126401a8021000e19bc4ff834501be0234a1f838b21520022003c4990926006408181590166008406f8b5f011a50fc01385392152133c003809f032e06f43b78777103e22045ef949f012e329200cc001005d005e328808680270654391841909de36a4036400180320014295849d002e0284002852b00320044009833d0672055c0118001064e06ac0d34001802e0cf419c80110032001429580a100461ac40098001023a00ec0f7851123fa49b4191402382ae000c01886b31216531c34280230a2206bc07e802c804720ec4ab89651832008c14080568063055c001843506520cac41d802d8a2e144426683a5000e039c23c810a802f001429580190022004c00b8029006600b4041834702e200dc1a38157002600f421a8f7912fa0ebc0118031096241fc2c8403d868e2ebc30a95b912fa208c9858022806f1cac23d8253099e14c441687a302ae14ac04180130166037c06c80310866001c5d784190c2a073413986211df100ce00b80050a560064006849c805b0014295802c802f0014008847b04a600e40248017296e139c4168865005217342029115019a486c5c840178a56039c019801716f100ce0308063008a13a405c956e802f1cac274917521f6005c41680d5028653e2013c20103fe0302002c029004e001401c801901923164108802b017231b45828167067a01246138091189e0d3c0ca877c805b006424e402b8b9a00e406480b9015239940d08c4518c247a4627400580220014015802d0052173403a8033113a48340ee40338e4234dc19c80d2805b00ac0ff80210032004403a8c5f0286059c0108065017200e419c8049185a31541a78195036e03ac119402b8042021429c84f9161600a40608e651605009e0138077003200440678b6f002200845bc80390cfa1c84328802900ea173419c8b6700920d3c3608b6d0dc617fc190402780222dca00cc011092600645b9847b0022125c249801915ca00b416c80ad007200a45b694a910561fd413a84530002033c072943327ae0bd4a4b8b648033124c00c80171609006624b8019004e033c0a184e9005206940f08682804f0004a4b401989260064008801301260d1c0198fea8033124c24b800104c5005e27480408023004400ac02f007100461a2833b002225f439b802700060d2400a85bd041a00440008039002a03dc5a885490aa20d1419d897d014e1cdc01391470006074c0e2888703da11a4117806b0249005619d8345002225f41308631004e000c0008f791b9244c424b86b1273200ea008c34500060cec0158013002200e40178049006a00dc84d822b2122151c2a4854b002a005c00c82b9004600f41c585f91942091201bc02b0026200a011c01300463bf41618e351d8e09a476b401180720cec1a2802b002609d40178049006a49b44f3801100e202447ba40118026000400883551bee1b24028402b8692004c0508039006e0d1401580c71e0a0a0c0518765040a0982024c0012c09011e2e68968808300a487d80c0807b004c4fc4037809200dc0f5802f00b60e2c01e89170e7500de01b802b008e01041eb80a48083012401b8047005e013402a802f092600f4283804080ab00bc01b8047009a42a4003824519223b6c6c1812d1c41013602d838a808f32446c18956808300040bd81c1049a372c44d403d800205e2019c04f005100be003800102ba03e475d90a925a214ec8a380bd08ca01ca011c2cf0f4d007e00280f9000d004e0078021003e04ac1a280130d3200a42038c3d026e170c0658b6911be1072009c00f000b01dc067400180660104324802100aa05540dd8047000a00e414290a900020d140098247046200545148cb0802700cc02a8005004204dc01c90a900020d1419c80410c9200bc00980af050a0a1c3a081bb008e008c0b4804d0a260b5c8aa805d0e260bf40fe84c5007901760108303087207c44e484f9098d013611e805f030a167421c89c9009a062a02ac74100cd010602e804100aa019e02380231005017602e802f0066008418a405d80820154023806880ab011c01980210046015403b8eab0006)) (q (ReplayFast.packedGroup 3 0x440068005002603940798095008e00a2009c011001a001c004801316be0cec1a281648027476c0144011801200345bc8005068a2f7c00180111c0600fc0258309176a306a006c009001a001c032801d17bd00360028007001e003400980c902d600a407987d10b9a00e4048960323d203c400d84850425004e0038009000a00a400e8bd916ae24ac497801300520b944178811179a0ce4001814100310036003809b001a3114077802517a10036003809b001a00742058bd8801b00a406487d101e5001e0078039000e14ea004c3470692008400480c916e600345ec400986920022007c015179d002600f800f019e) (q (ReplayFast.packedGroup 1 0xfb40054003801e001c0098bd9000200a4004804f001a2dcc0088723000a0d140018bb50cb6051c60a83bb0676309c4e182d30f7e1b8a009c01109ce) (ReplayFast.packedGroup 0 0xd000e003c002801317b22dcc0008003019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34133 : (runProg 6 (evenMask 217) (s34133,get4 s34133 0) p34133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h36 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R (R Z7671 u92 92) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4588 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),(R (R Z5229 u20 20) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6727,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3878,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z4778 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2246 42),(R (R Z5373 u36 36) u86 86),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3036 63),(R Z6977 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z349,(R (R Z4124 u20 20) u84 84),Z349,Z349⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2383,(R Z5759 u36 36),Z2383,Z2383⟩,⟨(R Z3224 u128 128),Z7139,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z582,(R Z4294 u86 86),Z582,Z582⟩,⟨Z1815,(R Z5084 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2598 49),(R Z6075 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,Z7289,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7744 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4646,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2054,(R (R Z5250 u20 20) u84 84),Z2054,Z2054⟩,⟨Z2871,(R (R Z6842 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z3980,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,Z4818,Z1238,Z1238⟩,⟨(R Z2293 u76 76),(R Z5406 u86 86),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3084,(R Z7016 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1469 u30 30),(R Z4973 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5784 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z7172,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4368,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1896,Z5159,Z1896,Z1896⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6312 u34 34) u98 98),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3527,(R (R (R Z7424 u34 34) u92 92) u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R (R (R Z7760 u34 34) u98 98) u116 116),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z4716,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2142 42),(R (R Z5279 u20 20) u84 84),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2953 113),Z6902,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z269,Z4020,Z269,Z269⟩,⟨Z1291,(R Z4865 u36 36),Z1291,Z1291⟩,⟨Z2340,(R Z5548 u36 36),Z2340,Z2340⟩,⟨(R u63 Z3128 63),Z7051,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z471,(R (R Z4208 u20 20) u84 84),Z471,Z471⟩,⟨(R u94 Z1533 94),(R Z5025 u76 76),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2514 49),Z5814,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3335,(R (R Z7217 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z697 u30 30),Z4424,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1927,Z5189,Z1927,Z1927⟩,⟨Z2750,(R (R (R Z6541 u34 34) u98 98) u104 104),Z2750,Z2750⟩,⟨Z3572,(R Z7486 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,Z7813,(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R Z4749 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2218,(R (R Z5303 u20 20) u84 84),Z2218,Z2218⟩,⟨Z2995,(R Z6934 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z298 u86 86),(R Z4064 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 Z1332 94),Z4901,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2357,Z5581,Z2357,Z2357⟩,⟨Z3198,(R (R Z7111 u92 92) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4246 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5058 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z5861,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7251 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),Z4500,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5208 u20 20) u84 84),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2782,Z6584,Z2782,Z2782⟩,⟨Z3645,(R (R (R (R Z7645 u34 34) u92 92) u98 98) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3699,(R Z7681 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z767 15),Z4606,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2033,(R (R Z5233 u20 20) u84 84),Z2033,Z2033⟩,⟨(R u127 Z2837 127),(R Z6736 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3882,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1167,(R (R Z4782 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u42 Z2254 42),(R (R Z5379 u36 36) u86 86),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3050 127),(R Z6981 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z368,Z4134,Z368,Z368⟩,⟨Z1397,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1397,Z1397⟩,⟨Z2390,(R Z5764 u36 36),Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z589,(R Z4304 u86 86),Z589,Z589⟩,⟨(R (R Z1866 u98 98) u104 104),Z5109,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2633 113),(R (R Z6132 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7305,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R (R Z7748 u34 34) u98 98) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4680,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u42 Z2087 42),(R (R Z5255 u20 20) u84 84),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z2884 u24 24),(R Z6867 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,Z4823,Z1262,Z1262⟩,⟨Z2312,(R Z5413 u86 86),Z2312,Z2312⟩,⟨Z3091,(R Z7021 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1479 94),(R Z4978 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5788 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7186,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4386,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1901,Z5167,Z1901,Z1901⟩,⟨(R u49 Z2706 49),Z6443,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7432 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R (R Z7764 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z969,Z4724,Z969,Z969⟩,⟨(R u42 Z2149 42),(R (R Z5283 u20 20) u84 84),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2965,Z6908,Z2965,Z2965⟩⟩,⟨⟨Z273,Z4032,Z273,Z273⟩,⟨Z1298,Z4872,Z1298,Z1298⟩,⟨Z2344,Z5555,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z7070 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z476,(R (R (R Z4216 u20 20) u36 36) u84 84),Z476,Z476⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5030 u76 76),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2526 113),Z5828,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R (R (R Z7228 u34 34) u92 92) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u94 Z705 94),Z4448,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1934,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1934,Z1934⟩,⟨Z2764,(R (R Z6548 u34 34) u98 98),Z2764,Z2764⟩,⟨Z3581,(R Z7573 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R Z7826 u104 104),(R u65 Z129 65)⟩,⟨Z1086,Z4760,Z1086,Z1086⟩,⟨Z2225,(R (R Z5307 u20 20) u84 84),Z2225,Z2225⟩,⟨Z3006,Z6941,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4084 u36 36) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z4907 u76 76),Z1341,Z1341⟩,⟨(R u42 Z2361 42),(R Z5614 u36 36),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3202 u30 30),(R (R Z7115 u92 92) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4258 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5063 u20 20) u36 36) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2542 49),Z5869,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R Z7255 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),(R Z4554 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R (R Z5214 u20 20) u84 84),Z1977,Z1977⟩,⟨Z2793,(R Z6632 u104 104),Z2793,Z2793⟩,⟨Z3661,(R (R (R (R Z7649 u34 34) u92 92) u98 98) u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R (R (R Z7734 u34 34) u98 98) u104 104),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R (R Z5239 u20 20) u84 84),Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R Z6752 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3886,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1181 u95 95),(R Z4790 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2267 u36 36),(R Z5385 u86 86),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3061 127),(R (R Z6996 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4144,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z4943 u76 76) u86 86),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2397 u106 106),(R Z5775 u36 36),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7156 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4324,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1871,Z5130,Z1871,Z1871⟩,⟨(R Z2645 u116 116),Z6168,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3496,(R Z7341 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R (R Z7752 u34 34) u98 98) u104 104),(R u65 Z34 65)⟩,⟨(R Z915 u86 86),Z4694,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2130 u106 106),(R (R (R Z5269 u20 20) u36 36) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),Z6884,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z3996,Z244,Z244⟩,⟨Z1274,Z4840,Z1274,Z1274⟩,⟨Z2326,Z5517,Z2326,Z2326⟩,⟨Z3100,(R Z7034 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1483 94),(R (R Z5015 u36 36) u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2477,Z5802,Z2477,Z2477⟩,⟨Z3320,Z7193,Z3320,Z3320⟩⟩,⟨⟨Z669,Z4398,Z669,Z669⟩,⟨Z1913,Z5180,Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R Z6464 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R (R (R Z7450 u34 34) u98 98) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R Z7768 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z1045,(R Z4733 u76 76),Z1045,Z1045⟩,⟨(R u42 (R Z2162 u34 34) 42),(R (R Z5289 u20 20) u84 84),(R u42 (R Z2162 u34 34) 42),(R u42 (R Z2162 u34 34) 42)⟩,⟨(R u42 Z2977 42),(R Z6914 u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z284,Z4046,Z284,Z284⟩,⟨Z1308,Z4877,Z1308,Z1308⟩,⟨(R u42 Z2349 42),Z5561,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3162 127),(R (R Z7097 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z502,(R (R Z4224 u20 20) u84 84),Z502,Z502⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5044 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z5834,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7233 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z715,Z4460,Z715,Z715⟩,⟨Z1944,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1944,Z1944⟩,⟨Z2771,(R (R Z6556 u34 34) u98 98),Z2771,Z2771⟩,⟨Z3591,(R (R Z7595 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3863,Z7848,Z146⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z4768 u20 20) u84 84) u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2236,(R (R Z5311 u20 20) u84 84),Z2236,Z2236⟩,⟨(R Z3015 u106 106),(R Z6959 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4098 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z1356,Z1356⟩,⟨(R u42 Z2365 42),(R Z5663 u36 36),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u94 Z3210 94),(R (R (R Z7130 u34 34) u98 98) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4268 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,(R (R Z5068 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u49 Z2548 49),(R (R Z5914 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7271,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),(R Z4568 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,(R (R Z5219 u20 20) u84 84),Z2001,Z2001⟩,⟨(R Z2802 u86 86),Z6667,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3670,(R (R Z7653 u92 92) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z7740 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4636,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2050,(R (R Z5245 u20 20) u84 84),Z2050,Z2050⟩,⟨Z2855,(R (R (R Z6819 u34 34) u92 92) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4813,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2285,(R Z5393 u86 86),Z2285,Z2285⟩,⟨Z3071,(R (R Z7000 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨Z1447,(R (R Z4950 u76 76) u86 86),Z1447,Z1447⟩,⟨Z2401,(R Z5780 u36 36),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7165,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4348,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1887,(R Z5153 u36 36),Z1887,Z1887⟩,⟨(R Z2669 u20 20),Z6216,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3506,(R (R Z7360 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R (R (R Z7756 u34 34) u98 98) u116 116),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z4708,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,(R (R (R Z5274 u20 20) u36 36) u84 84),Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R Z6891 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z4004,Z261,Z261⟩,⟨Z1286,(R Z4860 u36 36),Z1286,Z1286⟩,⟨Z2330,(R Z5542 u36 36),Z2330,Z2330⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R Z7043 u34 34) u98 98),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z460,(R (R Z4200 u20 20) u84 84),Z460,Z460⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5019 u36 36) u76 76),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5810,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3325,(R Z7199 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4406,Z693,Z693⟩,⟨Z1922,Z5184,Z1922,Z1922⟩,⟨(R u113 Z2739 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R Z7470 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7797 u104 104),(R u1 Z104 1)⟩,⟨Z1065,(R Z4742 u76 76),Z1065,Z1065⟩,⟨Z2211,(R (R Z5299 u20 20) u84 84),Z2211,Z2211⟩,⟨Z2983,(R (R Z6922 u34 34) u98 98),Z2983,Z2983⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1321 94),Z4882,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u42 Z2353 42),Z5574,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3175,Z7106,Z3175,Z3175⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4238 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z5854,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R Z7237 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),Z4484,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1960,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1960,Z1960⟩,⟨Z2777,(R (R Z6564 u34 34) u98 98),Z2777,Z2777⟩,⟨Z3613,(R Z7612 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3874,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R (R Z4772 u20 20) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,(R Z5335 u86 86),Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R (R (R Z6972 u34 34) u92 92) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4108 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1382,Z1382⟩,⟨Z2376,(R Z5755 u36 36),Z2376,Z2376⟩,⟨Z3220,(R (R (R Z7134 u34 34) u98 98) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z568,(R Z4280 u86 86),Z568,Z568⟩,⟨Z1809,(R (R Z5072 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u113 Z2576 113),Z6012,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R Z7284 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),(R Z4576 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2019,(R (R Z5223 u20 20) u84 84),Z2019,Z2019⟩,⟨Z2806,Z6714,Z2806,Z2806⟩,⟨Z3684,(R (R Z7664 u92 92) u116 116),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R (R Z7672 u92 92) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4592,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2028 u104 104),(R (R Z5230 u20 20) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2824 63),Z6729,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3879,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1159 88),(R (R Z4779 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2248,(R (R Z5376 u36 36) u86 86),Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R Z6978 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R Z4126 u86 86),Z353,Z353⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2384,(R Z5760 u36 36),Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z7143,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,(R Z4296 u86 86),Z585,Z585⟩,⟨Z1817,Z5102,Z1817,Z1817⟩,⟨(R u49 Z2608 49),Z6104,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z7290 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R (R (R Z7745 u34 34) u98 98) u116 116),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),Z4648,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2055 u36 36),(R (R Z5252 u20 20) u84 84),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2880,(R (R Z6843 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3982 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,Z4820,Z1248,Z1248⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5408 u86 86),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3085,(R Z7018 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u30 30),(R Z4974 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5785 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z7173,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4372,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1897,Z5161,Z1897,Z1897⟩,⟨Z2700,Z6344,Z2700,Z2700⟩,⟨Z3528,(R (R Z7427 u92 92) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R Z7761 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),Z4718,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2143 42),(R (R Z5280 u20 20) u84 84),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2955 113),Z6904,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z270,Z4026,Z270,Z270⟩,⟨Z1292,(R Z4866 u36 36),Z1292,Z1292⟩,⟨Z2341,(R Z5550 u36 36),Z2341,Z2341⟩,⟨(R u63 Z3137 63),Z7052,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z4213 u20 20) u36 36) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u94 Z1536 94),(R Z5026 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2515 49),Z5816,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3341,Z7218,Z3341,Z3341⟩⟩,⟨⟨Z702,(R Z4432 u36 36),Z702,Z702⟩,⟨Z1928,Z5191,Z1928,Z1928⟩,⟨Z2753,(R (R (R Z6543 u34 34) u98 98) u104 104),Z2753,Z2753⟩,⟨Z3575,Z7488,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R Z7819 u104 104),(R u65 Z126 65)⟩,⟨Z1075,(R (R Z4751 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2219,(R (R Z5304 u20 20) u84 84),Z2219,Z2219⟩,⟨Z2998,(R (R Z6936 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z299 u86 86),(R Z4068 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u94 Z1333 94),Z4902,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2358,(R Z5608 u36 36),Z2358,Z2358⟩,⟨(R Z3199 u30 30),(R Z7112 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4248 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,(R (R Z5059 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2539 113),Z5862,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,(R (R Z7252 u34 34) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1974 u104 104),(R (R Z5209 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z6600,Z2787,Z2787⟩,⟨Z3647,(R (R (R Z7646 u34 34) u92 92) u98 98),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R (R Z7685 u92 92) u116 116),(R u1 Z8 1)⟩,⟨Z811,Z4608,Z811,Z811⟩,⟨Z2034,(R (R Z5234 u20 20) u84 84),Z2034,Z2034⟩,⟨(R u127 Z2840 127),(R (R Z6738 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3883,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1168,(R (R Z4783 u20 20) u84 84),Z1168,Z1168⟩,⟨(R u42 Z2255 42),(R (R Z5381 u36 36) u86 86),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3051 127),(R (R Z6993 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4136,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1398,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1398,Z1398⟩,⟨Z2394,(R Z5765 u36 36),Z2394,Z2394⟩,⟨(R u63 Z3238 63),Z7151,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,(R Z4310 u86 86),Z590,Z590⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5110,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z6152,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R (R (R Z7333 u34 34) u92 92) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R (R Z7749 u34 34) u98 98) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4684,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u42 Z2089 42),(R (R Z5256 u20 20) u84 84),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u88 Z2889 88),Z6876,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3993,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,Z4825,Z1264,Z1264⟩,⟨Z2317,(R Z5414 u86 86),Z2317,Z2317⟩,⟨Z3092,Z7029,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4189 u20 20) u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1480 94),(R (R Z4981 u36 36) u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2454,Z5792,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7189,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4388,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1906,Z5168,Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R (R (R Z6453 u34 34) u92 92) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7433 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R (R Z7765 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z1023,Z4728,Z1023,Z1023⟩,⟨(R u42 Z2152 42),(R (R Z5284 u20 20) u84 84),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u42 Z2968 42),(R Z6910 u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z275,Z4034,Z275,Z275⟩,⟨Z1302,Z4873,Z1302,Z1302⟩,⟨Z2345,Z5556,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R (R Z7072 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4218 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u94 Z1545 94),(R Z5032 u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2527 113),Z5831,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7229 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z706,Z4452,Z706,Z706⟩,⟨Z1938,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1938,Z1938⟩,⟨Z2767,(R (R Z6551 u34 34) u98 98),Z2767,Z2767⟩,⟨Z3582,(R Z7576 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7828 u104 104),(R u65 Z130 65)⟩,⟨Z1095,Z4763,Z1095,Z1095⟩,⟨Z2229,(R (R Z5308 u20 20) u84 84),Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z6942,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4086 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z4912 u76 76),Z1343,Z1343⟩,⟨Z2362,Z5621,Z2362,Z2362⟩,⟨(R Z3203 u30 30),(R Z7116 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4259 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1789 u36 36),(R (R Z5064 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2543 49),Z5870,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R (R Z7256 u34 34) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z737 15),(R Z4556 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1978,(R (R Z5216 u20 20) u84 84),Z1978,Z1978⟩,⟨Z2796,(R Z6640 u104 104),Z2796,Z2796⟩,⟨Z3663,(R (R (R Z7650 u34 34) u92 92) u98 98),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R (R Z7735 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4630,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2044,(R (R Z5241 u20 20) u84 84),Z2044,Z2044⟩,⟨(R u127 Z2849 127),Z6762,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3895,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4791 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2273,(R Z5386 u86 86),Z2273,Z2273⟩,⟨(R u127 Z3062 127),(R (R Z6997 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4152 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z4946 u76 76) u86 86),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2398,(R Z5777 u36 36),Z2398,Z2398⟩,⟨(R u127 Z3253 127),(R Z7157 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4332 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1873,(R Z5148 u36 36),Z1873,Z1873⟩,⟨Z2652,(R Z6188 u92 92),Z2652,Z2652⟩,⟨Z3498,(R (R (R Z7355 u34 34) u98 98) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R (R Z7753 u34 34) u98 98) u104 104),Z35⟩,⟨Z917,Z4696,Z917,Z917⟩,⟨(R Z2131 u106 106),(R (R (R Z5271 u20 20) u36 36) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z6886,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3998,Z247,Z247⟩,⟨Z1282,Z4841,Z1282,Z1282⟩,⟨Z2327,Z5518,Z2327,Z2327⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7036,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4194 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R (R Z5016 u36 36) u76 76),Z1491,Z1491⟩,⟨Z2478,Z5803,Z2478,Z2478⟩,⟨Z3321,(R Z7195 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z671,Z4400,Z671,Z671⟩,⟨Z1918,Z5181,Z1918,Z1918⟩,⟨(R u113 Z2732 113),(R (R Z6467 u92 92) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R (R Z7451 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R Z7776 u104 104),(R u1 Z92 1)⟩,⟨Z1046,(R (R (R Z4734 u20 20) u76 76) u84 84),Z1046,Z1046⟩,⟨Z2189,(R (R Z5290 u20 20) u84 84),Z2189,Z2189⟩,⟨Z2978,Z6916,Z2978,Z2978⟩⟩,⟨⟨Z286,Z4048,Z286,Z286⟩,⟨(R Z1311 u30 30),Z4879,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2350,Z5562,Z2350,Z2350⟩,⟨(R u127 Z3163 127),Z7098,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4230 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5045 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z5835,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7234 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z716 94),Z4468,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1948,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1948,Z1948⟩,⟨Z2773,(R (R (R Z6559 u34 34) u98 98) u116 116),Z2773,Z2773⟩,⟨Z3594,(R (R Z7596 u34 34) u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,Z7851,(R Z162 u20 20)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4769 u20 20) u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2237,(R (R Z5312 u20 20) u84 84),Z2237,Z2237⟩,⟨(R Z3016 u106 106),(R (R Z6961 u34 34) u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1364,Z1364⟩,⟨(R u42 Z2366 42),Z5705,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3211,(R (R Z7131 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4274 u36 36) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,(R (R Z5069 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2550 49),(R Z5984 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,(R Z7274 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z748 79),(R Z4570 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,(R (R Z5220 u20 20) u84 84),Z2002,Z2002⟩,⟨(R Z2803 u86 86),Z6672,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3672,(R (R Z7657 u92 92) u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R (R (R Z7741 u34 34) u98 98) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4637,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2051 u36 36),(R (R Z5246 u20 20) u84 84),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2859,(R Z6827 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z212 1),Z3959,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4814,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5394 u86 86),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3073,Z7007,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1464,(R (R Z4951 u76 76) u86 86),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5781 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7166,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4352,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1892,(R Z5154 u36 36),Z1892,Z1892⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6255 u34 34) u98 98),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3517,(R (R Z7361 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R (R Z7757 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),Z4710,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2137 42),(R (R (R Z5275 u20 20) u36 36) u84 84),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2946 113),Z6897,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,(R Z4012 u36 36),Z262,Z262⟩,⟨Z1287,(R Z4862 u36 36),Z1287,Z1287⟩,⟨Z2331,(R Z5543 u36 36),Z2331,Z2331⟩,⟨Z3124,Z7044,Z3124,Z3124⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4202 u20 20) u84 84),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5020 u36 36) u76 76),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5811,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),Z4408,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1923,Z5186,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R Z7472 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R Z7799 u104 104),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z4743 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2212,(R (R Z5300 u20 20) u84 84),Z2212,Z2212⟩,⟨(R u42 Z2984 42),(R Z6925 u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z295,(R (R (R Z4056 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨Z1323,Z4898,Z1323,Z1323⟩,⟨(R u42 Z2354 42),Z5577,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3177,(R (R (R Z7108 u34 34) u92 92) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4240 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z5855,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7248 u34 34) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4492,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1970,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1970,Z1970⟩,⟨Z2778,(R (R Z6565 u34 34) u98 98),Z2778,Z2778⟩,⟨Z3620,(R Z7617 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3875,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R (R Z4774 u20 20) u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R Z5336 u86 86),Z2242,Z2242⟩,⟨(R u63 Z3023 63),(R Z6973 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4116 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1383,(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),Z1383,Z1383⟩,⟨Z2377,(R Z5756 u36 36),Z2377,Z2377⟩,⟨(R u94 Z3221 94),(R (R Z7135 u34 34) u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z573,(R Z4282 u86 86),Z573,Z573⟩,⟨Z1812,(R Z5074 u86 86),Z1812,Z1812⟩,⟨(R (R Z2593 u98 98) u116 116),Z6032,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3460,Z7285,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R Z4580 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2022,(R (R (R Z5225 u20 20) u36 36) u84 84),Z2022,Z2022⟩,⟨(R u63 Z2808 63),Z6716,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3686,(R Z7665 u92 92),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R (R Z7679 u92 92) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4600,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R (R Z5231 u20 20) u84 84),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6731,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z4780 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2249,(R (R Z5377 u36 36) u86 86),Z2249,Z2249⟩,⟨(R u127 Z3045 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z360,(R Z4128 u86 86),Z360,Z360⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2388,(R Z5762 u36 36),Z2388,Z2388⟩,⟨(R u63 Z3233 63),Z7144,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z587,(R Z4298 u86 86),Z587,Z587⟩,⟨Z1853,(R Z5105 u36 36),Z1853,Z1853⟩,⟨(R u49 Z2610 49),(R Z6124 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7291 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7746 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z889,Z4676,Z889,Z889⟩,⟨Z2083,(R (R Z5253 u20 20) u84 84),Z2083,Z2083⟩,⟨(R Z2881 u24 24),(R (R Z6846 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3984 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,Z4821,Z1259,Z1259⟩,⟨Z2295,(R Z5410 u86 86),Z2295,Z2295⟩,⟨Z3086,(R (R Z7019 u104 104) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4180,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1471 u30 30),(R Z4975 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5786 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7175,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4374,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1899,Z5164,Z1899,Z1899⟩,⟨(R u49 Z2701 49),(R (R Z6411 u34 34) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3531,(R Z7429 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R (R Z7762 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4720,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2146 42),(R (R Z5281 u20 20) u84 84),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2956 113),(R Z6905 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z271,Z4028,Z271,Z271⟩,⟨Z1296,(R Z4867 u36 36),Z1296,Z1296⟩,⟨Z2342,Z5553,Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R (R Z7058 u34 34) u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z473,(R (R (R Z4214 u20 20) u36 36) u84 84),Z473,Z473⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5027 u76 76),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2524 49),Z5823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7220 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z703 94),Z4436,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1932,Z5192,Z1932,Z1932⟩,⟨Z2755,(R (R (R Z6544 u34 34) u98 98) u104 104),Z2755,Z2755⟩,⟨Z3578,(R (R (R Z7568 u34 34) u92 92) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7821 u104 104),(R u65 Z127 65)⟩,⟨Z1082,Z4754,Z1082,Z1082⟩,⟨Z2223,(R (R Z5305 u20 20) u84 84),Z2223,Z2223⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩,⟨⟨Z300,(R Z4072 u76 76),Z300,Z300⟩,⟨Z1334,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1334,Z1334⟩,⟨(R u42 Z2359 42),(R Z5611 u36 36),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3200 u30 30),(R Z7113 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4250 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1782,(R (R Z5060 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2540 113),Z5865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R Z7253 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z733 15),Z4510,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1975 u98 98),(R (R (R Z5212 u20 20) u36 36) u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2790,Z6608,Z2790,Z2790⟩,⟨Z3649,(R (R (R Z7647 u34 34) u92 92) u98 98),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R Z7687 u92 92),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4612,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,(R (R (R Z5237 u20 20) u36 36) u84 84),Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z6746,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1171,(R Z4785 u86 86),Z1171,Z1171⟩,⟨(R u42 Z2258 42),(R Z5382 u86 86),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3056 127),(R (R (R Z6994 u34 34) u98 98) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4140,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1404,(R (R Z4938 u76 76) u86 86),Z1404,Z1404⟩,⟨(R Z2395 u106 106),(R Z5767 u36 36),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3239 63),(R Z7152 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z591,(R Z4312 u86 86),Z591,Z591⟩,⟨(R (R Z1868 u98 98) u116 116),Z5111,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R Z7336 u92 92) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R (R Z7750 u34 34) u98 98) u104 104),(R u65 Z31 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4688,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2109,(R (R Z5257 u20 20) u84 84),Z2109,Z2109⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z6881 u116 116),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,Z4834,Z1265,Z1265⟩,⟨Z2318,(R Z5416 u86 86),Z2318,Z2318⟩,⟨Z3094,Z7032,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1481 94),(R Z4988 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2475,Z5793,Z2475,Z2475⟩,⟨Z3317,(R Z7190 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4390,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z5169,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R (R Z6455 u34 34) u92 92) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R (R (R Z7446 u34 34) u98 98) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3810,(R (R (R Z7766 u34 34) u98 98) u116 116),(R Z87 u98 98)⟩,⟨Z1025,Z4730,Z1025,Z1025⟩,⟨(R u42 Z2155 42),(R (R Z5287 u20 20) u84 84),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u42 Z2971 42),Z6912,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z277,Z4036,Z277,Z277⟩,⟨Z1303,Z4874,Z1303,Z1303⟩,⟨Z2347,Z5558,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z7080,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z480,(R (R Z4220 u20 20) u84 84),Z480,Z480⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5033 u76 76),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2528 113),Z5832,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7230 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z707 94),Z4454,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1939,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1939,Z1939⟩,⟨Z2768,(R (R Z6552 u34 34) u98 98),Z2768,Z2768⟩,⟨Z3585,(R (R (R Z7590 u34 34) u98 98) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3860,(R (R Z7831 u104 104) u116 116),Z139⟩,⟨(R (R Z1097 u24 24) u30 30),Z4764,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2230,(R (R Z5309 u20 20) u84 84),Z2230,Z2230⟩,⟨Z3013,(R Z6943 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),(R Z4088 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1345,(R Z4915 u76 76),Z1345,Z1345⟩,⟨Z2363,Z5647,Z2363,Z2363⟩,⟨Z3208,(R (R Z7128 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4260 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,(R (R Z5065 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u49 Z2545 49),Z5871,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3445,Z7263,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z738 15),(R Z4558 u36 36),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1980,(R (R Z5217 u20 20) u84 84),Z1980,Z1980⟩,⟨Z2800,(R Z6652 u104 104),Z2800,Z2800⟩,⟨Z3665,(R (R (R Z7651 u34 34) u92 92) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R Z7737 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4632,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2045,(R (R Z5243 u20 20) u84 84),Z2045,Z2045⟩,⟨(R u127 Z2850 127),Z6763,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3911 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4794 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2274,(R Z5387 u86 86),Z2274,Z2274⟩,⟨(R u127 Z3063 127),(R (R (R Z6998 u34 34) u98 98) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4156,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1418 u20 20),(R (R Z4948 u76 76) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2399 u106 106),(R Z5778 u36 36),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4336,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1885,(R Z5151 u36 36),Z1885,Z1885⟩,⟨Z2658,(R (R Z6195 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3500,(R (R Z7356 u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7754 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z937,Z4700,Z937,Z937⟩,⟨(R Z2133 u106 106),(R (R (R Z5272 u20 20) u36 36) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6888,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4000,Z249,Z249⟩,⟨Z1283,Z4848,Z1283,Z1283⟩,⟨Z2328,(R Z5522 u36 36),Z2328,Z2328⟩,⟨(R (R Z3120 u92 92) u128 128),Z7038,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4196 u20 20) u84 84),Z455,Z455⟩,⟨Z1492,(R (R Z5017 u36 36) u76 76),Z1492,Z1492⟩,⟨Z2479,Z5805,Z2479,Z2479⟩,⟨Z3323,Z7197,Z3323,Z3323⟩⟩,⟨⟨Z689,Z4402,Z689,Z689⟩,⟨Z1919,Z5182,Z1919,Z1919⟩,⟨(R u113 Z2733 113),(R Z6476 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,(R (R Z7452 u34 34) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R Z7781 u104 104),(R u1 Z101 1)⟩,⟨Z1048,(R Z4737 u76 76),Z1048,Z1048⟩,⟨Z2191,(R (R Z5291 u20 20) u84 84),Z2191,Z2191⟩,⟨(R u42 Z2979 42),Z6917,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z288,(R Z4050 u76 76),Z288,Z288⟩,⟨(R u94 Z1319 94),Z4880,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2351,Z5563,Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z7100 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4232 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1659,(R Z5046 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2532 113),Z5836,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z7235 u92 92) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z717 94),Z4480,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1958,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1958,Z1958⟩,⟨Z2775,(R (R (R Z6560 u34 34) u98 98) u116 116),Z2775,Z2775⟩,⟨Z3595,Z7604,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3868,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,(R (R Z4770 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2238,(R (R Z5330 u36 36) u86 86),Z2238,Z2238⟩,⟨(R Z3017 u106 106),(R Z6964 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4104 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1366,Z1366⟩,⟨(R u42 Z2367 42),Z5706,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u94 Z3212 94),(R (R Z7132 u34 34) u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4276 u36 36) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,(R (R Z5070 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2572 113),(R (R Z5991 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R Z7276 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),(R Z4572 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,(R (R Z5221 u20 20) u84 84),Z2015,Z2015⟩,⟨(R Z2804 u86 86),Z6688,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3680,(R Z7658 u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R (R Z7742 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z864,Z4640,Z864,Z864⟩,⟨(R Z2052 u36 36),(R (R (R Z5248 u20 20) u36 36) u84 84),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2860,(R Z6828 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),(R Z3976 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z4816 u36 36),Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5396 u86 86),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3075,Z7008,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z4970 u76 76),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5782 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7169,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z643,Z4356,Z643,Z643⟩,⟨Z1893,(R Z5155 u36 36),Z1893,Z1893⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6256 u34 34) u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3519,(R Z7411 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R (R Z7758 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z960,Z4712,Z960,Z960⟩,⟨(R u42 Z2139 42),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2947 113),Z6899,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z263,Z4016,Z263,Z263⟩,⟨Z1288,(R Z4863 u36 36),Z1288,Z1288⟩,⟨Z2338,(R Z5546 u36 36),Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R Z7046 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z465,(R (R Z4204 u20 20) u84 84),Z465,Z465⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5021 u76 76),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2509 49),Z5812,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7201,Z3327,Z3327⟩⟩,⟨⟨(R Z695 u30 30),Z4418,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1924,Z5187,Z1924,Z1924⟩,⟨(R u113 Z2744 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3563,Z7481,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z7802 u104 104),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R Z4747 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2214,(R (R Z5301 u20 20) u84 84),Z2214,Z2214⟩,⟨Z2987,Z6928,Z2987,Z2987⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4058 u76 76) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1324,Z4899,Z1324,Z1324⟩,⟨(R u42 Z2355 42),Z5578,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3188,(R Z7109 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4242 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z5856,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7249 u34 34) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),Z4496,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R (R Z5206 u20 20) u84 84) u86 86),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2779,(R (R Z6567 u34 34) u98 98),Z2779,Z2779⟩,⟨Z3642,(R (R (R Z7643 u34 34) u92 92) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z174,Z3876,Z174,Z174⟩,⟨(R Z1154 u24 24),(R (R Z4775 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2243 42),(R Z5339 u86 86),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3024 63),(R Z6974 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4120 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,(R (R (R Z4928 u20 20) u76 76) u84 84),Z1387,Z1387⟩,⟨Z2378,(R Z5757 u36 36),Z2378,Z2378⟩,⟨(R u94 Z3222 94),(R (R Z7136 u34 34) u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z579,(R Z4284 u86 86),Z579,Z579⟩,⟨Z1813,(R (R Z5078 u36 36) u86 86),Z1813,Z1813⟩,⟨Z2594,(R (R Z6063 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3462,Z7286,Z3462,Z3462⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4584 u36 36),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z2024 u104 104),(R (R Z5226 u20 20) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6719 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3689,(R (R Z7668 u92 92) u104 104),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R Z7680 u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2032,(R (R Z5232 u20 20) u84 84),Z2032,Z2032⟩,⟨(R u127 Z2834 127),Z6733,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3881,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z4781 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2252,(R (R Z5378 u36 36) u86 86),Z2252,Z2252⟩,⟨(R u127 Z3049 127),(R Z6980 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z366,Z4132,Z366,Z366⟩,⟨(R Z1393 u95 95),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2389,(R Z5763 u36 36),Z2389,Z2389⟩,⟨(R u63 Z3235 63),(R Z7145 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,(R Z4300 u86 86),Z588,Z588⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5107,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R (R Z6131 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7292,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R (R Z7747 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z910,Z4678,Z910,Z910⟩,⟨(R u42 Z2084 42),(R (R Z5254 u20 20) u84 84),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2883 u24 24),(R (R Z6847 u34 34) u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3986 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,Z4822,Z1260,Z1260⟩,⟨Z2300,(R Z5412 u86 86),Z2300,Z2300⟩,⟨Z3087,(R Z7020 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1478 94),(R Z4976 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5787 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7176 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4382 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1900,Z5166,Z1900,Z1900⟩,⟨(R u49 Z2705 49),(R (R Z6412 u34 34) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3533,(R (R Z7431 u92 92) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R (R (R Z7763 u34 34) u98 98) u116 116),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z4721,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2148 42),(R (R Z5282 u20 20) u84 84),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2958 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z272,Z4030,Z272,Z272⟩,⟨Z1297,Z4868,Z1297,Z1297⟩,⟨Z2343,Z5554,Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z7069,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z475 42),(R (R (R Z4215 u20 20) u36 36) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5028 u76 76),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2525 113),Z5827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7225,Z3352,Z3352⟩⟩,⟨⟨Z704,Z4440,Z704,Z704⟩,⟨Z1933,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1933,Z1933⟩,⟨Z2762,(R (R Z6547 u34 34) u98 98),Z2762,Z2762⟩,⟨Z3579,(R (R Z7571 u92 92) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7824 u104 104) u116 116),(R u65 Z128 65)⟩,⟨Z1083,(R Z4758 u36 36),Z1083,Z1083⟩,⟨Z2224,(R (R Z5306 u20 20) u84 84),Z2224,Z2224⟩,⟨Z3004,(R Z6939 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z305 15),(R Z4076 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1338 u92 92),(R (R Z4905 u76 76) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u42 Z2360 42),(R Z5612 u36 36),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3201 u30 30),(R Z7114 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4252 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1786 u36 36),(R (R Z5061 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2541,Z5868,Z2541,Z2541⟩,⟨Z3433,(R (R (R Z7254 u34 34) u98 98) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z734 15),Z4512,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5213 u20 20) u84 84),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2791,Z6628,Z2791,Z2791⟩,⟨Z3651,(R (R (R Z7648 u34 34) u92 92) u98 98),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R (R Z7733 u34 34) u98 98),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4620,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R (R Z5238 u20 20) u84 84),Z2039,Z2039⟩,⟨(R u127 Z2846 127),Z6749,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1174,(R (R Z4789 u36 36) u86 86),Z1174,Z1174⟩,⟨Z2261,(R Z5384 u86 86),Z2261,Z2261⟩,⟨(R u127 Z3057 127),(R (R Z6995 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4142,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1410,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1410,Z1410⟩,⟨(R Z2396 u106 106),(R Z5774 u36 36),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3242 63),(R Z7154 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5112,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7340 u92 92) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R (R (R Z7751 u34 34) u98 98) u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R Z914 u84 84),Z4692,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2122,(R (R (R Z5268 u20 20) u36 36) u84 84),Z2122,Z2122⟩,⟨Z2912,Z6883,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3995,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,Z4836,Z1273,Z1273⟩,⟨Z2319,(R Z5417 u86 86),Z2319,Z2319⟩,⟨Z3096,Z7033,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1482 94),(R (R Z5012 u36 36) u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2476,Z5795,Z2476,Z2476⟩,⟨Z3318,(R (R Z7192 u34 34) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4392,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,Z5178,Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R (R (R Z6456 u34 34) u92 92) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R (R Z7448 u34 34) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R (R (R Z7767 u34 34) u98 98) u116 116),Z88⟩,⟨Z1027,Z4732,Z1027,Z1027⟩,⟨(R u42 Z2159 42),(R (R Z5288 u20 20) u84 84),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2972,Z6913,Z2972,Z2972⟩⟩,⟨⟨Z282,Z4040,Z282,Z282⟩,⟨Z1304,Z4875,Z1304,Z1304⟩,⟨Z2348,Z5560,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z7095 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,(R (R Z4222 u20 20) u84 84),Z491,Z491⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5043 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z5833,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R Z7231 u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z714 94),Z4456,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1940,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1940,Z1940⟩,⟨Z2769,(R (R Z6555 u34 34) u98 98),Z2769,Z2769⟩,⟨Z3589,(R (R Z7592 u34 34) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7839,Z141⟩,⟨(R (R Z1098 u24 24) u30 30),Z4765,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2235,(R (R Z5310 u20 20) u84 84),Z2235,Z2235⟩,⟨(R Z3014 u106 106),Z6945,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4092 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1350,(R Z4917 u76 76),Z1350,Z1350⟩,⟨Z2364,Z5650,Z2364,Z2364⟩,⟨Z3209,(R (R Z7129 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4266 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,(R (R Z5067 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u49 Z2546 49),Z5872,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7264,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),(R Z4560 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1989,(R (R Z5218 u20 20) u84 84),Z1989,Z1989⟩,⟨(R Z2801 u86 86),Z6656,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3668,(R Z7652 u92 92),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R (R (R Z7738 u34 34) u98 98) u116 116),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4634,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2046,(R (R Z5244 u20 20) u84 84),Z2046,Z2046⟩,⟨(R u127 Z2852 127),Z6791,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R Z4795 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2276,(R Z5392 u86 86),Z2276,Z2276⟩,⟨Z3068,(R (R Z6999 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4158,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z4949 u76 76) u86 86),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R Z2400 u106 106),(R Z5779 u36 36),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3255 127),(R Z7164 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4340,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1886,(R Z5152 u36 36),Z1886,Z1886⟩,⟨(R Z2668 u36 36),(R (R Z6196 u34 34) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3505,(R (R Z7357 u34 34) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R Z7755 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R Z939 u20 20),Z4706,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2134 u106 106),(R (R (R Z5273 u20 20) u36 36) u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6889 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,Z4002,Z258,Z258⟩,⟨Z1285,(R Z4859 u36 36),Z1285,Z1285⟩,⟨Z2329,Z5528,Z2329,Z2329⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),(R Z7041 u92 92),(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4198 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1499 u95 95),(R (R Z5018 u36 36) u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5807,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3324,Z7198,Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),Z4404,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1920,Z5183,Z1920,Z1920⟩,⟨(R u113 Z2738 113),(R Z6492 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7459,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,Z7786,(R u1 Z103 1)⟩,⟨Z1063,(R Z4738 u76 76),Z1063,Z1063⟩,⟨Z2197,(R (R Z5298 u20 20) u84 84),Z2197,Z2197⟩,⟨(R u42 Z2981 42),(R Z6920 u92 92),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z291,(R Z4052 u76 76),Z291,Z291⟩,⟨(R u94 Z1320 94),Z4881,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2352,Z5573,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z7105,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4236 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z5853,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R Z7236 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R Z719 u80 80),Z4482,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1959,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1959,Z1959⟩,⟨Z2776,(R (R Z6563 u34 34) u98 98),Z2776,Z2776⟩,⟨Z3596,Z7611,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3873,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1142,(R (R Z4771 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2240,(R Z5331 u86 86),Z2240,Z2240⟩,⟨Z3018,Z6967,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4106 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1381,Z1381⟩,⟨Z2368,(R Z5753 u36 36),Z2368,Z2368⟩,⟨(R u94 Z3213 94),(R (R Z7133 u34 34) u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4278 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,(R (R Z5071 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2574 113),(R (R Z5992 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,(R Z7277 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R Z4574 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2016,(R (R Z5222 u20 20) u84 84),Z2016,Z2016⟩,⟨(R Z2805 u86 86),Z6713,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3682,(R (R Z7660 u92 92) u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7743 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R Z886 u20 20),Z4642,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2053 u36 36),(R (R Z5249 u20 20) u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2862,(R (R (R Z6841 u34 34) u98 98) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,Z4817,Z1236,Z1236⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5404 u86 86),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3080,Z7015,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1468 u30 30),(R Z4971 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5783 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7170 u116 116),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4360,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1894,(R Z5156 u36 36),Z1894,Z1894⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6311 u34 34) u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3524,(R Z7416 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R (R Z7759 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z961,Z4714,Z961,Z961⟩,⟨(R u42 Z2140 42),(R (R Z5277 u20 20) u84 84),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2952 113),Z6901,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z267,Z4018,Z267,Z267⟩,⟨Z1290,(R Z4864 u36 36),Z1290,Z1290⟩,⟨Z2339,(R Z5547 u36 36),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z7050 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z470,(R (R Z4206 u20 20) u84 84),Z470,Z470⟩,⟨(R u94 Z1532 94),(R Z5023 u76 76),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2510 49),Z5813,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7215 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z696 u30 30),Z4420,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1926,Z5188,Z1926,Z1926⟩,⟨(R u113 Z2745 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3570,Z7484,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z7807,(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z4748 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2217,(R (R Z5302 u20 20) u84 84),Z2217,Z2217⟩,⟨Z2992,Z6930,Z2992,Z2992⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4060 u76 76) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1331 94),Z4900,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2356,Z5580,Z2356,Z2356⟩,⟨Z3194,(R Z7110 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z512,(R (R Z4244 u20 20) u84 84),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z5858,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R (R Z7250 u34 34) u98 98) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z730 15),Z4498,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5207 u20 20) u84 84) u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2781,(R (R Z6568 u34 34) u98 98),Z2781,Z2781⟩,⟨Z3644,(R (R (R Z7644 u34 34) u92 92) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z180,Z3877,Z180,Z180⟩,⟨(R u88 Z1156 88),(R (R Z4776 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2245 42),(R Z5349 u86 86),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3025 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4122 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2382,(R Z5758 u36 36),Z2382,Z2382⟩,⟨(R u94 Z3223 94),(R Z7138 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z581,(R Z4292 u86 86),Z581,Z581⟩,⟨Z1814,(R Z5083 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2597 49),(R (R Z6064 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,Z7288,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z759 15),(R Z4586 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2025 u104 104),(R (R Z5227 u20 20) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6721 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3690,(R (R (R Z7670 u92 92) u104 104) u116 116),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34133 ok34133)
