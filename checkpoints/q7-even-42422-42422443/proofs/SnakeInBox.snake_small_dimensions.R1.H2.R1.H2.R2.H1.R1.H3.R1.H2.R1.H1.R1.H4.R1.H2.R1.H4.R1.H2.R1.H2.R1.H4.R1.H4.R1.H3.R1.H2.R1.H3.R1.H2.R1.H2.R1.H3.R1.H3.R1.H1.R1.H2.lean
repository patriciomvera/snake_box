import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s13333 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9003001981259928535060) (lf 155659) (lf 155659)) (lf 614467) (lf 136905641238745) (lf 119854284357648)) (node (node (lf 3422724115) (lf 9002902918560800620594) (lf 3422724115) (lf 3422724115)) (lf 51133264076821) (lf 3457297) (lf 864790092018352180)) (node (node (lf 221207) (lf 9002983994349209714758) (lf 221207) (lf 221207)) (lf 1925349) (lf 3178861) (lf 138546787287112)) (node (lf 92487031301390908245950482) (lf 1657395039200723052) (lf 981891934036115520) (lf 9003001974662858768392))) (node (node (node (lf 1409359877) (lf 120952453529636) (lf 1409359877) (lf 1409359877)) (lf 126457193447558) (lf 16846315707) (lf 9150395794262824747036)) (node (node (lf 10537312403) (lf 972886377069330488) (lf 10537312403) (lf 10537312403)) (lf 972895731106496662) (lf 3260709) (lf 981883680853753908)) (node (node (lf 1400995) (lf 9003074076237361938520) (lf 1400995) (lf 1400995)) (lf 6778560549) (lf 3473785) (lf 127556167467044)) (node (lf 64324987412517) (lf 68727597867109) (lf 136352529055822) (lf 127552744914956))) (node (node (node (lf 13355786375) (lf 1098987168514752548) (lf 13355786375) (lf 13355786375)) (lf 1663173) (lf 1153060609204256988) (lf 810742496564248620)) (node (node (lf 12282159239) (lf 108864805060676) (lf 12282159239) (lf 12282159239)) (lf 104576584825608357357961242) (lf 3506497) (lf 1116992771199664182)) (node (lf 7046750217) (lf 15503777959) (lf 107215269134352) (lf 91268592222216)) (node (lf 1107989974220161174) (lf 1135043461982863588) (lf 774704900767711248) (lf 91269397528596))) (node (node (node (lf 7453250302387237781643) (lf 8560235097389424853030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102158438020455122562727954) (lf 8658067577) (lf 981879284283686956)) (node (node (lf 12550643867) (lf 8117459212916736180292) (lf 12550643867) (lf 12550643867)) (lf 14832853149) (lf 3162451) (lf 105560633147456)) (node (lf 24741897609229) (lf 16846266603) (lf 107213927022636) (lf 134149546344456)) (node (lf 1126004372998078634) (lf 16577781943) (lf 864791188308672528) (lf 7305793440084505690132)))) (node (node (node (node (lf 1204357) (lf 882796790993436708) (lf 1204357) (lf 1204357)) (lf 1663171) (lf 1153058410315284696) (lf 774704902646890524)) (node (node (lf 10403094675) (lf 14093533240) (lf 10403094675) (lf 10403094675)) (lf 64327672045637) (lf 3277077) (lf 98961684234292)) (node (node (lf 1269903) (lf 9002983996548232970314) (lf 1269903) (lf 1269903)) (lf 1925351) (lf 3375473) (lf 136347495825480)) (node (lf 102816619585683) (lf 7852679219) (lf 13086916680) (lf 747674506507878412))) (node (node (node (lf 4630618117) (lf 13153894436) (lf 4630618117) (lf 4630618117)) (lf 40136939708425) (lf 2072701) (lf 864776897878818844)) (node (node (lf 12147925125) (lf 990902974870536248) (lf 12147925125) (lf 12147925125)) (lf 1777753) (lf 3162411) (lf 963869283820683316)) (node (lf 100617059360903) (lf 16443613413) (lf 3219847) (lf 1098999263142838335)) (node (lf 64325255864341) (lf 68727329300565) (lf 13087146068) (lf 7969885229540465754124))) (node (node (node (lf 13355901063) (lf 1099005860212703268) (lf 13355901063) (lf 13355901063)) (lf 1941701) (lf 974959) (lf 837764096207568940)) (node (node (lf 14563860629) (lf 134153572876356) (lf 14563860629) (lf 14563860629)) (lf 138003542139035) (lf 3260741) (lf 9298276005921082507318)) (node (lf 7046897673) (lf 8121098345) (lf 138551552344080) (lf 9127264264)) (node (lf 66524279136309) (lf 1135041812513980596) (lf 85769423388688) (lf 7969795161945964691476))) (node (node (node (lf 24740957921293) (lf 127554758180906) (lf 24740957921293) (lf 24740957921293)) (lf 1089988771729391762) (lf 8658034753) (lf 7084369478396991160372)) (node (node (lf 8043618171440365453450) (lf 9002956971651933814852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1810589) (lf 3473751) (lf 9150548936441364922432)) (node (lf 15906218155) (lf 13429788191944845590572) (lf 107214598209590) (lf 8117450172732132589576)) (node (lf 516155) (lf 66528306077753) (lf 105558753935376) (lf 8560172037099036901396)))) (node (node (node (node (lf 1204359) (lf 882803388063301668) (lf 1204359) (lf 1204359)) (lf 11953940559313576148996) (lf 2056315) (lf 8043555121041219354652)) (node (node (lf 14161207443) (lf 15838576696) (lf 14161207443) (lf 14161207443)) (lf 48934106587207) (lf 3490077) (lf 1116991671688036404)) (node (node (lf 2214830097) (lf 8560262143176444936274) (lf 2214830097) (lf 2214830097)) (lf 1990891) (lf 3506545) (lf 136347495825486)) (node (lf 8929043885775664726162) (lf 16443662547) (lf 7516782659) (lf 1044912086343516172))) (node (node (node (lf 9463472261) (lf 15838576676) (lf 9463472261) (lf 9463472261)) (lf 57730333745221) (lf 14020102025499227619420) (lf 85767544750108)) (node (node (lf 3691175943) (lf 1062964968028782648) (lf 3691175943) (lf 3691175943)) (lf 66526426865737) (lf 3359035) (lf 1116991671688364084)) (node (lf 1035927981531652258) (lf 16040927463) (lf 3506557) (lf 666607514057605128)) (node (lf 12148162708) (lf 112434676543674628493180980) (lf 117660831318102) (lf 8560280119092047478796))) (node (node (node (lf 4899086345) (lf 945847186716295206) (lf 4899086345) (lf 4899086345)) (lf 1941645) (lf 2105583) (lf 94565516771372)) (node (node (lf 118757323341960) (lf 134154512400466) (lf 118757323341960) (lf 118757323341960)) (lf 1126020317460381850) (lf 3162443) (lf 963875879145504832)) (node (lf 96218878664843) (lf 15638249700) (lf 107212853329948) (lf 990866690986672136)) (node (lf 4362543157) (lf 8121147447) (lf 819754091852234768) (lf 1044916484390191124))) (node (node (node (lf 774704907278172292) (lf 108863597101106) (lf 774704907278172292) (lf 774704907278172292)) (lf 48933972369429) (lf 17249050817) (lf 7896026217641687826484)) (node (node (lf 10478164982626875818004) (lf 8560280149878373056580) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 778319) (lf 3391835) (lf 9298276011418640646208)) (node (lf 11745452175) (lf 15906676909) (lf 1135014320695902262) (lf 8560181037701221892104)) (node (lf 1564855) (lf 113643749955258445950943288) (lf 1116998268757737488) (lf 8560181044298291658772)))) (node (node (node (node (lf 1597579) (lf 107756703383588) (lf 1597579) (lf 1597579)) (lf 1630279) (lf 16980599027) (lf 7084360458003596869660)) (node (node (lf 1220629) (lf 972885277557686328) (lf 1220629) (lf 1220629)) (lf 119311441748167) (lf 3490079) (lf 98963563331636)) (node (node (lf 319523) (lf 9003056058540317540434) (lf 319523) (lf 319523)) (lf 7852630117) (lf 3252619) (lf 1135043453861691504)) (node (lf 31339638579237) (lf 16846315731) (lf 13086916686) (lf 945832893065134092))) (node (node (node (lf 13221666949) (lf 1044942872669356068) (lf 13221666949) (lf 13221666949)) (lf 12101532535098123534344) (lf 9445872513900345131228) (lf 1116978477548830748)) (node (node (lf 1499287) (lf 1062970465587003448) (lf 1499287) (lf 1499287)) (lf 16711885015) (lf 3375425) (lf 864791191529979958)) (node (lf 2617548809) (lf 16040911047) (lf 3408255) (lf 7969660047360073564168)) (node (lf 16376045716) (lf 139104664576181) (lf 1117012567442522202) (lf 891794094777729044))) (node (node (node (lf 9597722763) (lf 107763280150566) (lf 9597722763) (lf 9597722763)) (lf 12322920488879339913230) (lf 2023663) (lf 94565516869676)) (node (node (lf 3959660571) (lf 134155183489116) (lf 3959660571) (lf 3959660571)) (lf 68725718605853) (lf 3440975) (lf 1135012667535720512)) (node (lf 102816082649227) (lf 1925227) (lf 107212853608476) (lf 108860778528776)) (node (lf 11585104751532957909018) (lf 16712130775) (lf 98961684070416) (lf 115458653700116))) (node (node (node (lf 1224988445433233416) (lf 7748515314347014651954) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 64327135158341) (lf 3227907) (lf 864790089736650804)) (node (node (lf 990878240020267148) (lf 7969939304621831503942) (lf 990878240020267148) (lf 990878240020267148)) (lf 942181) (lf 3514795) (lf 138546787237960)) (node (lf 1425580) (lf 7584211023) (lf 963877535123947578) (lf 9002956938666584981512)) (node (lf 11806492703664705568800) (lf 136905775554777) (lf 136347495497744) (lf 9002956945263654748180))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9003056024455457079316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 680003) (lf 141303956185305) (lf 136347495825424)) (node (node (lf 5570207763) (lf 9002983983354093436978) (lf 5570207763) (lf 5570207763)) (lf 64327403610181) (lf 3490065) (lf 9150449850652492824628)) (node (node (lf 188431) (lf 8560280150977884684358) (lf 188431) (lf 188431)) (lf 1990885) (lf 3244397) (lf 117655261069384)) (node (lf 102816619602099) (lf 1657395039200723048) (lf 107215269527616) (lf 666609713080860684))) (node (node (node (lf 2483101701) (lf 127550328602660) (lf 2483101701) (lf 2483101701)) (lf 1035945575395639430) (lf 16846250171) (lf 9297969746852769595420)) (node (node (lf 12147925139) (lf 990900775847247928) (lf 12147925139) (lf 12147925139)) (lf 1108004270019068054) (lf 3309861) (lf 98963563380788)) (node (node (lf 1466531) (lf 9003056064037875679324) (lf 1466531) (lf 1466531)) (lf 15906709733) (lf 3506553) (lf 12819152934)) (node (lf 64324987412501) (lf 68727597867093) (lf 138551552344142) (lf 7305793435686459179020))) (node (node (node (lf 11208351879) (lf 1044953867785797668) (lf 11208351879) (lf 11208351879)) (lf 1810635) (lf 1056879) (lf 7896017206044386557996)) (node (node (lf 14429642887) (lf 115461874925636) (lf 14429642887) (lf 14429642887)) (lf 104576584825608357357895706) (lf 3522881) (lf 1135007169977581622)) (node (lf 3825508361) (lf 9076870068535266164902) (lf 13086818320) (lf 7231925392399170682888)) (node (lf 1107989974220062870) (lf 9298276040563618513076) (lf 810733698323546128) (lf 8560036929110215540756))) (node (node (node (lf 1155085) (lf 8560280133385698639910) (lf 1155085) (lf 1155085)) (lf 133605361344659) (lf 8658067569) (lf 1116987273641852972)) (node (node (lf 14698127515) (lf 8560181070686570725444) (lf 14698127515) (lf 14698127515)) (lf 16980353243) (lf 3277139) (lf 1116998268757901376)) (node (lf 59926403964965) (lf 15772246187) (lf 963877534184423468) (lf 7305793433487435923464)) (node (lf 1126004372998078618) (lf 16577650871) (lf 864793387331960848) (lf 7748515297854340235284)))) (node (node (node (node (lf 1335429) (lf 990883183660941348) (lf 1335429) (lf 1335429)) (lf 1728707) (lf 1121531563521933528) (lf 774704903049543708)) (node (node (lf 12013707411) (lf 14496235576) (lf 12013707411) (lf 12013707411)) (lf 51132995510293) (lf 3293461) (lf 963869282075738164)) (node (node (lf 1564827) (lf 9003002010946742485066) (lf 1564827) (lf 1564827)) (lf 1990887) (lf 3441009) (lf 138546787516488)) (node (lf 133603213631667) (lf 7718199347) (lf 117660831105096) (lf 76969572335628))) (node (node (node (lf 2483200005) (lf 13288128548) (lf 2483200005) (lf 2483200005)) (lf 57730333745223) (lf 68727732019293) (lf 85767544700956)) (node (node (lf 810733704834072708) (lf 1044946171204288568) (lf 810733704834072708) (lf 810733704834072708)) (lf 48934106603593) (lf 3309875) (lf 9150548929844295155764)) (node (lf 127005875364007) (lf 15906676933) (lf 3375485) (lf 1099005860212703295)) (node (lf 64324987297813) (lf 68727329169461) (lf 136352529055828) (lf 8560181039900245147660))) (node (node (node (lf 13356032135) (lf 11140530214) (lf 13356032135) (lf 13356032135)) (lf 1613965) (lf 115457138689183988937637950) (lf 864785693971841068)) (node (node (lf 14563860617) (lf 120959567364166) (lf 14563860617) (lf 14563860617)) (lf 1126020867820241098) (lf 3293509) (lf 102262098264122)) (node (lf 1333122668064702472) (lf 7584161865) (lf 878304192388087836) (lf 882780298319167496)) (node (lf 4362543159) (lf 1135043461982748852) (lf 810742494416699408) (lf 9932570644))) (node (node (node (lf 9887652997285959254020) (lf 8560172049193664806954) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1089990970752647314) (lf 8657969217) (lf 819754093060210740)) (node (node (lf 1286173) (lf 8117540277710028996676) (lf 1286173) (lf 1286173)) (lf 16980353181) (lf 3490135) (lf 981890279399964736)) (node (lf 129753983303820) (lf 16980484331) (lf 963877534855512118) (lf 8560172030501967134728)) (node (lf 516151) (lf 66528305946681) (lf 963875879145439248) (lf 9002893894868871446548)))) (node (node (node (node (lf 1335431) (lf 891810587452260388) (lf 1335431) (lf 1335431)) (lf 97926681115941660810297348) (lf 8389615707) (lf 774704905331245084)) (node (node (lf 12013756563) (lf 16375513144) (lf 12013756563) (lf 12013756563)) (lf 65426915254355) (lf 3522845) (lf 1135006070465953844)) (node (node (lf 4362346525) (lf 9002984000946279481426) (lf 4362346525) (lf 4362346525)) (lf 1990851) (lf 3539313) (lf 136347495825492)) (node (lf 8929061900174174208146) (lf 16443662515) (lf 13087146056) (lf 747674507715854348))) (node (node (node (lf 10000343173) (lf 16375513124) (lf 10000343173) (lf 10000343173)) (lf 48933166948361) (lf 14020102025499227553884) (lf 85769423847452)) (node (node (lf 5838921751) (lf 1098993765584617528) (lf 5838921751) (lf 5838921751)) (lf 1549304248486494280) (lf 3391803) (lf 1135006070466281524)) (node (lf 1035923583015338118) (lf 16577798375) (lf 3539325) (lf 81372987424776)) (node (lf 16376045746) (lf 112434676557187076642734132) (lf 1117010368419266646) (lf 81367618846740))) (node (node (node (lf 9195012228) (lf 990883183661088806) (lf 9195012228) (lf 9195012228)) (lf 1062970471896088716) (lf 2056439) (lf 1116987273641525292)) (node (node (lf 14496743572) (lf 127557845188696) (lf 14496743572) (lf 14496743572)) (lf 1810525) (lf 3244363) (lf 981890277923422272)) (node (lf 129204361732267) (lf 136355080093924) (lf 107212853379100) (lf 1044909887320424456)) (node (lf 66524816023605) (lf 7986667575) (lf 864790088797028368) (lf 1098959680723943444))) (node (node (node (lf 5301739535) (lf 115460666966066) (lf 5301739535) (lf 5301739535)) (lf 51132995625029) (lf 2105593) (lf 819754095744565300)) (node (node (lf 10478164982626875817996) (lf 9003002007648207601732) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1810649) (lf 3490139) (lf 5637783624)) (node (lf 11745419407) (lf 16980484269) (lf 107214866546746) (lf 7969939270536971042824)) (node (lf 1564847) (lf 113643749955258445950812216) (lf 1135012667535654928) (lf 9002902902068126203924)))) (node (node (node (node (lf 1597587) (lf 111055640920100) (lf 1597587) (lf 1597587)) (lf 47834058006599) (lf 16980599019) (lf 810733699665920028)) (node (node (lf 46732801187861) (lf 990899676335603768) (lf 46732801187861) (lf 46732801187861)) (lf 119311441649815) (lf 3522847) (lf 1116991671688085556)) (node (node (lf 352291) (lf 8560280160873489334360) (lf 352291) (lf 352291)) (lf 7315693637) (lf 3408249) (lf 105012487553032)) (node (lf 31339638579221) (lf 16846315699) (lf 117660831105102) (lf 1044912086343680012))) (node (node (node (lf 9597689991) (lf 1098986069003108388) (lf 9597689991) (lf 9597689991)) (lf 12175328513094792527882) (lf 1153060609606975724) (lf 7084360466799689891884)) (node (node (lf 1761431) (lf 1098999263142838328) (lf 1761431) (lf 1761431)) (lf 2040025) (lf 3408193) (lf 9150449851752004452406)) (node (lf 7046750245) (lf 16040911015) (lf 3441023) (lf 9127100424)) (node (lf 93696104730989123407757334) (lf 139104933028069) (lf 1135026965952036954) (lf 972858889278357524))) (node (node (node (lf 10403029131) (lf 127554489745446) (lf 10403029131) (lf 10403029131)) (lf 1728595) (lf 1958079) (lf 1116987273641623596)) (node (node (lf 6107144219) (lf 129757942218856) (lf 6107144219) (lf 6107144219)) (lf 68725718556701) (lf 3457359) (lf 105558754050112)) (node (lf 8633913990596238000266) (lf 7315742795) (lf 1116999920441557020) (lf 115457848393736)) (node (lf 102816351084699) (lf 16712130743) (lf 98963563118608) (lf 120956211920916))) (node (node (node (lf 1224996691971784716) (lf 7969876243231931924530) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 46734814781461) (lf 3285391) (lf 864790090139303988)) (node (node (lf 120956816408716) (lf 8117513257211776352326) (lf 120956816408716) (lf 120956816408716)) (lf 942187) (lf 3228003) (lf 117653516222536)) (node (lf 1573038) (lf 16040943791) (lf 1135014320964337722) (lf 8560262102494514708488)) (node (lf 1441222253865320480) (lf 136905775456473) (lf 138546787188752) (lf 8560262109091584475156))))) (node (node (node (node (node (lf 1106053) (lf 91263223513124) (lf 1106053) (lf 1106053)) (lf 1614019) (lf 9445854497302812360920) (lf 6715389547731715719196)) (node (node (lf 5570453523) (lf 13153894456) (lf 5570453523) (lf 5570453523)) (lf 48933972254741) (lf 3522833) (lf 9298023803242437673012)) (node (node (lf 86441664369572614215221262) (lf 9003002008747719229510) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1876163) (lf 3260781) (lf 1135024762163740744)) (node (lf 100617462112403) (lf 1657395039200706664) (lf 1135014321366990912) (lf 7231790286609372577804))) (node (node (node (lf 1409392645) (lf 129749620293668) (lf 1409392645) (lf 1409392645)) (lf 48933166964805) (lf 16846119099) (lf 864776895194464284)) (node (node (lf 10537312389) (lf 1044943972181000248) (lf 10537312389) (lf 10537312389)) (lf 1108004270018969750) (lf 3326245) (lf 1135006070466052148)) (node (node (lf 88255274414894044026257412) (lf 9003074078436385194076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16443580645) (lf 3539321) (lf 15570821224)) (node (lf 31339638464533) (lf 68727597867061) (lf 117660831105108) (lf 7969876222341210996748))) (node (node (node (lf 13355835527) (lf 1098997064119549988) (lf 13355835527) (lf 13355835527)) (lf 1941707) (lf 1007735) (lf 810742498443296812)) (node (node (lf 14429905047) (lf 120959433146436) (lf 14429905047) (lf 14429905047)) (lf 138003542139091) (lf 3547567) (lf 100063075008566)) (node (lf 7046897701) (lf 1908841) (lf 13086916624) (lf 7305712368694143107080)) (node (lf 35737953558581) (lf 1135043461982863540) (lf 864776894657298448) (lf 7231925398996240449556))) (node (node (node (lf 15944059559947) (lf 9003056034351061729318) (lf 15944059559947) (lf 15944059559947)) (lf 1089990970954113218) (lf 8658067521) (lf 1135001672419770412)) (node (node (lf 12550627467) (lf 7969939303522319876164) (lf 12550627467) (lf 12550627467)) (lf 14832853149) (lf 3408215) (lf 1135012667535818816)) (node (lf 59926403915789) (lf 1941613) (lf 107214463991860) (lf 7748515291257270468616)) (node (lf 1126004372998013082) (lf 2039929) (lf 105557948629008) (lf 7969876226739257507860)))) (node (node (node (node (lf 1597573) (lf 1098969576328445988) (lf 1597573) (lf 1597573)) (lf 1613893) (lf 1153058410315186392) (lf 774704903452196892)) (node (node (lf 14161191059) (lf 14764703800) (lf 14161191059) (lf 14161191059)) (lf 64327672045589) (lf 3375389) (lf 981883680853655604)) (node (node (lf 1237135) (lf 9003056054142271029322) (lf 1237135) (lf 1237135)) (lf 1892547) (lf 3457393) (lf 1135043453861691464)) (node (lf 6863008549520194945170) (lf 16577896691) (lf 119859854393416) (lf 882782497342259212))) (node (node (node (lf 4630683653) (lf 14496235556) (lf 4630683653) (lf 4630683653)) (lf 48933166964745) (lf 68727329366109) (lf 85769423749148)) (node (node (lf 1237015) (lf 1062960569982206008) (lf 1237015) (lf 1237015)) (lf 66526426882133) (lf 3424565) (lf 9298122882434240004148)) (node (lf 127005338427527) (lf 16443547845) (lf 3391869) (lf 5460866824533992112136)) (node (lf 11363716797751741530132) (lf 112434676557187077582258228) (lf 138551552344148) (lf 8117513225325939146764))) (node (node (node (lf 7305658333200028598407) (lf 882796790993584166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1941725) (lf 2105595) (lf 94563637723180)) (node (node (lf 14563844233) (lf 127556637229126) (lf 14563844233) (lf 14563844233)) (lf 990912328639266970) (lf 3342661) (lf 105558351347776)) (node (lf 90068884478223274941366282) (lf 8121032777) (lf 878307490923020316) (lf 891787497708126216)) (node (lf 66524816023607) (lf 2023543) (lf 864785690750451728) (lf 882786895388934164))) (node (node (node (lf 11610988677) (lf 11945836594) (lf 11610988677) (lf 11610988677)) (lf 48933972369477) (lf 17249050873) (lf 819754093462863924)) (node (node (lf 18143888187405) (lf 8560262135479863541828) (lf 18143888187405) (lf 18143888187405)) (lf 778331) (lf 3211609) (lf 1116998268758130752)) (node (lf 1433647) (lf 15906726061) (lf 981891933365026870) (lf 9002893888271801679880)) (node (lf 1581247) (lf 66527500640313) (lf 981890277923356688) (lf 7969885233938512265236)))) (node (node (node (node (lf 1597575) (lf 972875381952888868) (lf 1597575) (lf 1597575)) (lf 11953940565910645915652) (lf 8389615675) (lf 9150359765465805717532)) (node (node (lf 14161240211) (lf 891820483057057848) (lf 14161240211) (lf 14161240211)) (lf 103367511432038939215151126) (lf 3359007) (lf 98961684283444)) (node (node (lf 4362346513) (lf 8560280157574954451026) (lf 4362346513) (lf 4362346513)) (lf 8929278100447367282850) (lf 3277173) (lf 138546787516500)) (node (lf 8929061901273685835922) (lf 16577880275) (lf 136352529055816) (lf 8560036924712169029644))) (node (node (node (lf 13221568645) (lf 891820483057057828) (lf 13221568645) (lf 13221568645)) (lf 57729259970569) (lf 139105067245805) (lf 1116978477548601372)) (node (node (lf 1237139) (lf 1044953867785797688) (lf 1237139) (lf 1237139)) (lf 16711885015) (lf 3522875) (lf 9298276004821570879540)) (node (lf 1035927981061849222) (lf 15638257863) (lf 3359103) (lf 7231790284410349322248)) (node (lf 134152566751380) (lf 139104933028083) (lf 1135024766928781398) (lf 9932406804))) (node (node (node (lf 2885787659) (lf 1062940778772758566) (lf 2885787659) (lf 2885787659)) (lf 61028197556295) (lf 2056431) (lf 94565516820524)) (node (node (lf 14496743560) (lf 134154915053656) (lf 14496743560) (lf 14496743560)) (lf 68725718605909) (lf 3342667) (lf 105560633049152)) (node (lf 102815948431499) (lf 16644907238) (lf 963877533110681628) (lf 1098953083654176776)) (node (lf 8120639541) (lf 16712130803) (lf 98960878764048) (lf 107762072190996))) (node (node (node (lf 11745222795) (lf 134152364916786) (lf 11745222795) (lf 11745222795)) (lf 64327672045651) (lf 17249018049) (lf 9297978767246163886132)) (node (node (lf 121506572230805) (lf 8707908145663846449220) (lf 121506572230805) (lf 121506572230805)) (lf 2105561) (lf 3539291) (lf 7516831816)) (node (lf 16040452263) (lf 1135037413930598572) (lf 107214866595898) (lf 8117513223126915891208)) (node (lf 1581121) (lf 113643749955258445145505848) (lf 5637734416) (lf 7969939277134040809492)))) (node (node (node (node (lf 7158066364012550996100) (lf 115454224302116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 126458200121538) (lf 16980599003) (lf 810733700068573212)) (node (node (lf 10182981059645083369476) (lf 1044942872669356088) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 135804116164807) (lf 3178789) (lf 1135006070466002996)) (node (node (lf 417827) (lf 9003002018643323879512) (lf 417827) (lf 417827)) (lf 7315693605) (lf 3424633) (lf 12818907144)) (node (lf 64325255864371) (lf 16309182643) (lf 119859854393422) (lf 108861046964236))) (node (node (node (lf 10134560903) (lf 972886377069330468) (lf 10134560903) (lf 10134560903)) (lf 12175328519691862294538) (lf 1153060609606910172) (lf 810742495758942252)) (node (node (lf 12282159251) (lf 1062977062656868408) (lf 12282159251) (lf 12282159251)) (lf 1794139) (lf 3440961) (lf 9298023804341949300790)) (node (lf 3825524745) (lf 16577781959) (lf 3506559) (lf 972852292208590856)) (node (lf 135801968418983) (lf 139104933028021) (lf 138551552344176) (lf 1044916484390027284))) (node (node (node (lf 11476787339) (lf 129753513033766) (lf 11476787339) (lf 11476787339)) (lf 50033618231379) (lf 1153058960071049406) (lf 963864885774172204)) (node (node (lf 6107389979) (lf 134155988795496) (lf 6107389979) (lf 6107389979)) (lf 1810651) (lf 3490127) (lf 105560633098304)) (node (lf 8633913991695749628042) (lf 7315742763) (lf 1135014318951071772) (lf 120955406614536)) (node (lf 138001260109979) (lf 16577880279) (lf 1116991671687872528) (lf 127553281785876))) (node (node (node (lf 1224996691971784712) (lf 9002893911361545863218) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 64327135158293) (lf 3293453) (lf 7896071253637961613364)) (node (node (lf 120956816359564) (lf 8560235114981610897478) (lf 120956816359564) (lf 120956816359564)) (lf 106994141370981130044981282) (lf 3260771) (lf 7516880968)) (node (lf 1573036) (lf 131407344877742) (lf 107215269199936) (lf 9002983960264349253640)) (node (lf 17181450430) (lf 141303956283625) (lf 7516880912) (lf 9002983966861419020308))))) (node (node (node (node (node (lf 1138821) (lf 11140382756) (lf 1138821) (lf 1138821)) (lf 1630403) (lf 1153058410315284712) (lf 7084324429206577840156)) (node (node (lf 10134659219) (lf 13288128568) (lf 10134659219) (lf 10134659219)) (lf 64327403610133) (lf 3178773) (lf 98961281581108)) (node (node (lf 1269911) (lf 8560262138778398425162) (lf 1269911) (lf 1269911)) (lf 1876131) (lf 3285391) (lf 119854284357704)) (node (lf 102816485367955) (lf 7852679251) (lf 13086867528) (lf 7969660049559096819724))) (node (node (node (lf 2483134469) (lf 134148203675684) (lf 2483134469) (lf 2483134469)) (lf 57729259987013) (lf 9298289549712696230074) (lf 864776895999770652)) (node (node (lf 12147990677) (lf 1098987168514752568) (lf 12147990677) (lf 12147990677)) (lf 1108003719927611542) (lf 3424553) (lf 8043744285419708792884)) (node (lf 1368103) (lf 15638241477) (lf 3187075) (lf 1098997064119550015)) (node (lf 64325255864357) (lf 66528305913909) (lf 119859854393428) (lf 8560172032700990390284))) (node (node (node (lf 11208417415) (lf 1044956066809085988) (lf 11208417415) (lf 11208417415)) (lf 1810629) (lf 1007727) (lf 819749697698054188)) (node (node (lf 10134659209) (lf 127556503011396) (lf 10134659209) (lf 10134659209)) (lf 121510733439131) (lf 3195205) (lf 1116992771199991862)) (node (lf 7046733833) (lf 66528037642313) (lf 117660831105040) (lf 7969795155348894924808)) (node (lf 3825655861) (lf 1117027414004498612) (lf 85767544340496) (lf 7305712375291212873748))) (node (node (node (lf 15944059559941) (lf 11408965674) (lf 15944059559941) (lf 15944059559941)) (lf 981902380672499858) (lf 8658034801) (lf 1116988373153153070)) (node (node (lf 14698373275) (lf 8117513256112264724548) (lf 14698373275) (lf 14698373275)) (lf 2072797) (lf 3424599) (lf 963875880890449984)) (node (lf 11611234445) (lf 13429734148749317144620) (lf 107214598111286) (lf 7969876220142187741192)) (node (lf 532543) (lf 66528306077785) (lf 105558351282192) (lf 8117450179329202356244)))) (node (node (node (node (lf 1138823) (lf 11945787428) (lf 1138823) (lf 1138823)) (lf 11953868501719538221060) (lf 1153058410180968664) (lf 7895981168451274506268)) (node (node (lf 12013723795) (lf 15570108472) (lf 12013723795) (lf 12013723795)) (lf 64327135043605) (lf 3473693) (lf 98963563282484)) (node (node (lf 104463940632718) (lf 8117540285406610391122) (lf 104463940632718) (lf 104463940632718)) (lf 1892515) (lf 3482023) (lf 7516880974)) (node (lf 8929061901273753084066) (lf 16846332147) (lf 7516782627) (lf 972854491231846412))) (node (node (node (lf 4630814725) (lf 15570108452) (lf 4630814725) (lf 4630814725)) (lf 57729259986953) (lf 114852675792889672658419804) (lf 1134992876326420508)) (node (node (lf 3691175955) (lf 990907372917112888) (lf 3691175955) (lf 3691175955)) (lf 66526426882121) (lf 3424567) (lf 981883682330198068)) (node (lf 819750800901554310) (lf 7047274535) (lf 3416479) (lf 630578717038575624)) (node (lf 134702322573461) (lf 112434528969722038816768052) (lf 981902379597906006) (lf 8560262104693537964044))) (node (node (node (lf 1122313) (lf 909818389160460326) (lf 1122313) (lf 1122313)) (lf 1810573) (lf 2105591) (lf 963864884029227052)) (node (node (lf 10067542152) (lf 134153707094086) (lf 10067542152) (lf 10067542152)) (lf 1126020867820175514) (lf 3424585) (lf 105558754000960)) (node (lf 102816082665643) (lf 136355080093924) (lf 107212853280796) (lf 972852292208754696)) (node (lf 8120639543) (lf 8121147479) (lf 94565516541968) (lf 990873288056438804))) (node (node (node (lf 11611119757) (lf 107764085456946) (lf 11611119757) (lf 11611119757)) (lf 64327403610195) (lf 2105597) (lf 819754093865517108)) (node (node (lf 51129237020685) (lf 9002983993249698086980) (lf 51129237020685) (lf 51129237020685)) (lf 778327) (lf 3359067) (lf 1135012667536048192)) (node (lf 11745452199) (lf 16980484325) (lf 107214598438966) (lf 7969885227341442498568)) (node (lf 1564859) (lf 113643749955258445950943320) (lf 105560632983568) (lf 8117459186528457113620)))) (node (node (node (node (lf 1204363) (lf 458788) (lf 1204363) (lf 1204363)) (lf 125357547602052) (lf 8255135803) (lf 9297933718055750565916)) (node (node (lf 14161436819) (lf 945863679390810168) (lf 14161436819) (lf 14161436819)) (lf 103367511432038939215052822) (lf 3408159) (lf 981883680853704756)) (node (node (lf 303139) (lf 9003002015344788996178) (lf 303139) (lf 303139)) (lf 7315726437) (lf 3309941) (lf 981902374027870294)) (node (lf 1482805) (lf 16577880243) (lf 138551552344136) (lf 9395699724))) (node (node (node (lf 10000375941) (lf 972885277557686308) (lf 10000375941) (lf 10000375941)) (lf 57730333745161) (lf 139105067245789) (lf 1134992876326518812)) (node (node (lf 1237127) (lf 1044956066809086008) (lf 1237127) (lf 1237127)) (lf 1777879) (lf 3350935) (lf 864791188845625398)) (node (lf 3825524773) (lf 15638257831) (lf 3383707) (lf 7748299118475156291592)) (node (lf 134152566751380) (lf 136905641320629) (lf 119859854573658) (lf 882786895388770324))) (node (node (node (lf 5033271307) (lf 1098969576328593446) (lf 5033271307) (lf 5033271307)) (lf 12322920488879339945998) (lf 2056383) (lf 963864884029325356)) (node (node (lf 14496727176) (lf 127558113624156) (lf 14496727176) (lf 14496727176)) (lf 51133398294557) (lf 3359055) (lf 1116998268757803072)) (node (lf 129205167038635) (lf 16644907236) (lf 981891931620196380) (lf 107761266884616)) (node (lf 8120705081) (lf 16712130791) (lf 98961281417232) (lf 108861583835156))) (node (node (node (lf 11745222791) (lf 7305793456577180106802) (lf 11745222791) (lf 11745222791)) (lf 51132995624981) (lf 2105537) (lf 864790089333997620)) (node (node (lf 121506572181645) (lf 9003056050843736145988) (lf 121506572181645) (lf 121506572181645)) (lf 17181671640) (lf 3318163) (lf 136347495546952)) (node (lf 8781505959233624260750) (lf 1957999) (lf 107214866645050) (lf 8560235080896750436360)) (node (lf 1441187619047669792) (lf 136905775554793) (lf 7516782608) (lf 8117513229723985657876)))) (node (node (node (node (lf 872488965) (lf 118753161838628) (lf 872488965) (lf 872488965)) (lf 117661100425350) (lf 16980598971) (lf 810733702350274588)) (node (node (lf 83418980840616371454885892) (lf 1098986069003108408) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1108004270019068102) (lf 3227941) (lf 963869282075836468)) (node (node (lf 1368227) (lf 9003056061838852423768) (lf 1368227) (lf 1368227)) (lf 7852564517) (lf 3449251) (lf 12818251812)) (node (lf 29140480991253) (lf 2007157) (lf 13087146062) (lf 115458116829196))) (node (node (node (lf 11208302727) (lf 1044943972181000228) (lf 11208302727) (lf 11208302727)) (lf 1053962173196812426) (lf 1139548161054703836) (lf 810742496161595436)) (node (node (lf 14429642899) (lf 1099005860212703288) (lf 14429642899) (lf 14429642899)) (lf 51133398278219) (lf 3473729) (lf 100063074910262)) (node (lf 7046897703) (lf 16577781927) (lf 3539327) (lf 1098953083654012936)) (node (lf 1107989974220161190) (lf 136905641205941) (lf 1135043458626453624) (lf 747678905762365460))) (node (node (node (lf 13624500363) (lf 8560172046994641551398) (lf 13624500363) (lf 13624500363)) (lf 102158438002440724053245970) (lf 2105473) (lf 9150548925446248644652)) (node (node (lf 10537361547) (lf 7969885260326791331908) (lf 10537361547) (lf 10537361547)) (lf 16980353243) (lf 3539279) (lf 963875879145603136)) (node (lf 1417261) (lf 16040960235) (lf 94568939323436) (lf 127552476479496)) (node (lf 138001260044443) (lf 16577880247) (lf 1135006070465789968) (lf 134150351650836))) (node (node (node (lf 1224996691971768328) (lf 7969885250431186681906) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 64327672078421) (lf 3375377) (lf 8043645206227906461748)) (node (node (lf 270351) (lf 8560262136579375169606) (lf 270351) (lf 270351)) (lf 1892581) (lf 3342691) (lf 136347495596104)) (node (lf 1466419) (lf 1657386792662171752) (lf 107215269249088) (lf 8560280116893024223240)) (node (lf 565315) (lf 141303956283609) (lf 136347495596048) (lf 8560280123490093989908))))))
set_option maxRecDepth 524288 in
private def p13333 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14a403e442183de108201ec033007a0072355c0b901a50b8607182e101f51a6e19283c68d2314341bf4683892213022eec07300f506260948189003914ee1c88470870b1ac41c2846b029a1a0a1c2c6b10d360de4348838505d217744a081150d0611dc17b82b706961aac1c185090a7525062ee869b00e61ac41bc86910d6b0d2c028848e8c43113c229843c82bb106c0ae816a884310840f18397872e117228ac23f04a5108e21181e485bf107416f843c870b177431085150d621a44341834b00a211dc4a0838508fe118c26b86b50a760b9c35582b705ed1456358811108d6145449a496786e6107c237896585ce10f2219c46502e210cc28384ba92c70294050801c92b7139c14b4931856e24c228ac4bf0a1a130426e848312b6145249dc46b1275258625284cc92bf043406742d1884a0b424aec0b90381256e348869b06f225660398259045e0e0a4abc1710a7e01ea49dc93b0a260e024aac4930a650f2e07983cb00f5254e19b813292a311940b8494f86f2095a4a6c05100f90d061a082228587036c16c84130585127e18e816504ca127c1b449418bba04440288514870b044428a869b09060de42888382859f039c21282ce86ff0e14221837e9277044c49ac46b02e114fe24184c08a7b14341c1453b8d361ac4039853986f2086c12c45138986144a29bc03d00a514d606d841304ba0b02297c34b0a5b0de41c1452989ae11fa28cc3370259123e03e851907050f2e1e5848e8993138c264452788260b0228fc10d01a900f601d803d021d146624285128a2b1a6c287c07300f913e604b839d032513de0028011015513ce0f88934898b047c49d431b8fea250206ec2ed01b9046e0f3811a83ff07fc18d405582ca015218fc02b063d097e0188052837707ac0dd423b840208ea092c117024907e60f381f883ef079c0fb421183fe084210ac1ff0429080e101825e85870bb4161425785e2095a23cc4c508f1130e26284c2896b131425a4485898a1212082c4f90209124627c849089bb13e426e44b789f213ca241c4f90905129625b84a488fb13dc23e450d8a1e143226dc50f09b512b628f84ac89cf147c27344cf8a3e133a283c52f0a5913c629784f0896714bc259449b8a6e126a19fc537067d13be29b84ee89af14dc26b44b18a6e12c2281c5070a29134e28c84d289db14a427644e18a4e1382225c53f089513fe29c844a89fb14f422544fb8a76112a24dc53508950bf627e82fc893313ec17e449589fe0bf2082c499020911e624d8104867f1254082400388f2000a0ecc1e903b10b0617682c0852b0bbc14a429785de0a5a12cc2f104b108f6100823c84c3080c1304217840a085a0fec1ed03f904b608f833e811b082c046407780ee04b2132c31d0a0505de0f98176847f082411f41bf83e206fa0e1c1f103850786105826482b707bc0f04135823e04d2090c12102b50176090805c831b048c0c6419182460642133c20b04cd04be08f812e8447081c11141c183e207020cac1230329063e091818e8327048c0c9415d82420572110c20704410876103821c843f081c10f426b841609aa497c1f1125d125e24b8104894f147c25344eb89f213aa257c51f095d145e245851680eb01dc03a801c842707fc10948e583e20f6c05c81c08feb1fd4137828705061f8a3fac7f504fa09e43f247f58fea0a3c4724269841609a24a5c11312930364078494784fa239a4a2c32306a5124e262849281bb037420b825d0581085e01a82168a3b147c28e49438dc21b9c12e86ea92831fac477827111d124fe40088f304f6245a21cc44f08a610e2134c39d04d124f63ef88d104f62322134c09704d1078e0f781e2811b0234135493b83020cfa072c0e503c90cfe01f813483030cfc19d845c823b04740c0493984e209ec3b344718416023413441fd88e207f249bc20b04d124d605c81c29267081c19a82208263047c19b813083cb07bc0f248ff81c203ea107c1ff041d23b647f88ed045e237a47fc235045223fa3c0c453089a10323bac0bb05450c6e18d8214899713dc26544a9820e0352245c4f7091512763ba878104f21da21aec3090616109a096c45708aa04b40bb414d83da11dc0fe411b88ca07e202ac31d06ba046c02a8503029a12a424e484d883211b422e4809909a050c09e8808909b213409c8818926302ec06a45098a12135a20cc41b08320c52099c11f0265103e0f681fc8817103c227840a893f11ec24f4503822e009c0b2812486cf0d6c1b3447b8a32140a1d8c47b0a2a0ec2497c3e3018a0702496c00f000e014a063c0c7021d0c7e18f81ab0249122604f84a10a0e1222495c3f707fa1172220c3fb08061172044c35b06d1021e0448087021d10fe21f844d088121d609181af10e924a622583830a6a142629b850889a3149c26844a98a4e12a2493c0bb021d138e23d84e29167081410b46bb86d2140626885270a01120623183828797143c24040c1818202f400e41fb816e02d400e417183ce07ea02ec05d02e205721e2c3cb06060f120e3c1d103aa071c35d487581160e4c0c8476f81720352398c10901f51cbe144827311651cb6113823504621dba011c0230e5a20cc0ccc19910e91cb60ce81a7101d008e40b886d0342224a010c0370155007e010872d003e008c3c1472d80421cc4013872c80430084012802b0e5d) (ReplayFast.packedGroup 6 0x180616a88d882371bac38b860102361aba48cc3a3074a1a7e3518695052e1a7a486c90d12460afc48c44e788ce26d214bc37908ce0d1c1c1850b0a22139c14b49d18daa1c0c2fb868f02361c2a14bc4dd052d273e1c881e0902b205428849cd86160d3a061c30f018519fe15585aa87030de41c04561870a1a0433f86e9068e241a2afc55f0ac20072379c6f30dfe17d437e86cf06921c924e5c3930329272617f830906e9271e33b834903ae1c92037c06f138b05340be49c386f213624e0c04100a526fe1b9843e937b1a8c33d85d90e4a1a520aac33506a103960aa80e48d831b040e781d70d6d1b0636081cb0dad202e09f81451015215e42b813b104d258642988b70276208242ec5b10b6e09742d4483190ba20c409d88da926b0c6c3fa828504da1fe242cc82f0f420584434432b8656085a19dc03f067520a642c88290276231a1c0c38112691c6e1a6834b0e250e062898380850309c4140891684231c6c4b0821086770cec09949bb93761d7c39d813b0e8126ee4dd882f0282201a4ddc139028e216a4dcc32306a11de60fd80d4873b09b41418778812f0e7404b445588aa114421e49b78f42059441749b5868e0e0a3fbc7f704f21f9a4d9c46b03f10e0623583809363144c49a49af8826036c16c82c087870ca41e1411b874a118408a81d302360256282809492430adc069471d8e3a24824b2c37312c91af634281c90d7926b63e5886d033e205a04bc09704d51d563aa8229113d259622a845112c91e1e3dd80270f0d26ae45088b5044e22624d4c339043923ce234846b0e111ba637489a9055e0ab4367464f8646193a338c3cf0ce123b64798923044e241202dc3470efe240c11488f080b3016c02c810e852f0f3c10d88ed052d00162288459056e266c00282f693531b5c15586e28dd31ba436882b10dbd001619c8004934f036c08249a586620d42061c013044100860458020800b001406143f38226046c28283f28ff70b6c3fd49a386be0dd24bcc11f024606fa32bc979082a14ac218465385de14d420984ff89e213fa327c331069d0fce23083a307e5193632b864f0ca60ab432649a18416081c14f481589ba14e232fc45108b202ec15c840507220a8a32dc1a31029195e32b82af0556196a32bc6570562197a26cc07309b1030e244821d0442034400880c301ea02aa4aac0e301f11c061d18430817f0a9405f829e874f1c3438083a70d25136605984d8925f104c06d87fb8862255407847ed87560e1226cc21b07a613623f2c183125d136626c8258817f02fc13547c78fca1fb411387fa800b001411047b98f8e1ee2476c10304b11cb6476872c933f0ad4206499d8226046a420c4f10975204e0d5828f04291ee642087b90346204a1fac1f90a0a0fd24c4c3a513111cb63bd872d0ecd200e3f487f31005266e15b89408e7f1cfc11488409333086c14b493381160642262c04112651226020822080d7027c000806a8643009c2444081835202020c4c123031104be09784c48217024c08542158642085218fc117063d14d616b853484230c841084975856e25d24a8c11312a1265e190828b0429265604380aa93270cc4199845c8e3f0cdc38f4911829e0e22483c90712360afc4884991861a0c141a7445b86720882061c45b08b2030c1528881808a043a3f9c289051e1ffa3e3c7c70342067c3f947c78f8e06ac440410b82160e5c0c9495986f201cc26084bf09061374286895900f9263e039837904b126361c983c0842b00bc10a4085852202121e1c3930785262e0188721807e014a02bc2bf0e42015a108c02f042126261d38714930f00cc02945ff8c6a01a42ff49858116064a4c1c393011606bc0c9471b86421c6a27dc3ef0a3a13ea1b1c32d007222ca02fc05f06c608fa4c0c393032524961c983c889db094421e44c789da131a392c46b06f2045429ec1f90a7a12fa391c041043d0bae23782eb05ed0e2621280e703c90d06025834080af015c1c4431f82ca0c7a390c2fb04c1122624482648e3f05bc099423b80ae0d6c11d471d85e624921f1c0bb054103161f180c48e3700bc09246bb80ae0d6c35d823a867f254419f84b88a4b0ca41e44215842a0492282c4c30a49140e28185048d0711a41f98525098607e2265c46903f10d4e185830306a5085625184cb0429145e0f981ed02f50e2615f823c82631c8c0978131071204c43908723025e1c6c0a4871e89570e4449b43af811606521c5c31107850e2639281470e3904c639181f103e604c208ec68301e103de0208222813b015c03540818712020408e81cd013a145c1d7402181ee0082101c335044502161c580850405047608e84ab091602724bfc32d042d25f6193821692f70e44046412f83e207cc01f812e92f307a420a849a92ef11ac4abc11512ad0e5e1cd839692eb02ec17b844f054925ce1e782af07dd034605d80d092e311cc204496f88e60bda24ac53f03f1076606c841503b106ee1e980b30375084e2528494836f0e7c0db41858642084a060c0c1003a06140e0496d86f20e02296c3490a59031606282a6812b0f3c1f94091812a024408740e183de0384087495b832e256c01144b3896612ea1abc2eb11fd0d561aa82ff06ad25ae0a781e492d301bc47f495b811606324a0c0bb05490b361058209059913664ad84d88d63033c027807c8a53)) (q (ReplayFast.packedGroup 6 0x444039847885230aa410982910b1616c417385b50a8e166c149c463022209c603983790d6903ae2c180eb04e20a46174855484e303ac17480f18aa60aac2a740ed8b4e0aac2c640eb8b0603b42d280eb00360814006820b04e213c4461886f0faa09bc05581af119103b614980eb092e13c4169801b001a0b9c16e85ad0b4e104c07680f10aca02ac20e40f181d6125c27881b900fa0264078848d0b12135c2cc85450b5208944c740ed81d6125c27885ad06260c141e4829101da161411285888b0b065c103882b042a0594219807c8523081c1058585052221c40d787d68b0b21cc0d787d889e3006c006820b04e209b414188730fb223440d780aa84e308141058271050a230a24bc205040e082c461829111810a4e103820b0f3a0a443cf411d823a1aba082c2ed020a125c27e84f10525160e1548212883b065c15483130036081c35581910b12107411287b88b0315e416885ae81e3044c06d80f08967104c2328430883b0814103820b10f20a4443b4213840e082c1f1412589660762040c0250101045e08b831d06b6084c092430d883a16043a7830d0ef6051439e430d860a0c341a845818b020c14186881f028e0d4445a4581860a0c340a1814906a2210a2bfc58b090a09742c4457d88a611342044571840a082c3fa88ef0a9b1ff413d89128877114c21d45418ae203142da42c1855224d2149c29305810a8605d82a0891f119c03983790692123a03ec14d00f9137e103820b05de0bc42cd82b707c50a86103820b056e0a82242c209041615cc168858c87570814103820b1206238c13988fc85c7026c1d587fa80fb15fc2c183790a8201cc03e858508c6153435a857c80fb0824105807d05c6160203ec41d0a8201f4028857c80fb160c2bf80730eee253c26f848500fa1536088804b0a991dde2c18305061a082c173857d06a20d2c3bf82bf0eed107600a800d00a50b96104820b05c7107417182ca81c70b9407147c5840a082c3e247e7840a082c3e488e704fa1f9a3e4c20704161f2411388fb04f61fba3e4c91504f61ffa3e2c90f11d609e448e40e381c60b323b4c205040e23c43b4822f11c11d761028207118a232c114875c8f770de42cc47af80e616623d4c569018a16923d2c0bb0572034a299c33d07b203da0d1c1a30a650d861af836108b906863fe87bb03421f223aac1a711a91d1e1b8836d06290e2e180838a8e8b0e4413543bb88b2114420643b5876a0eec18a474390860fa4422447588ea1a9a050c0a101a50a8e1ec82a28e6326340d8466990460f9c413453f81760f6415c82a2839f073c33445338a6620ea280c39504d50da646c828f1189095e039811303ce0bc44d987250982269c12b431787b613ca12bc4bf0a1a130426e848308d604544b6837900e60c5c12b807b06b601a403283690a0208f203cc53f00f11c5e08d81338306239207fc397032901fe0b9813280f301e407f807e89db01cc4bb4357883e11bc27683568de70454294c0730a52263a35dc9c912891a9e1ed840c8a67068c43e819f0fd503d629988de818f00cc4ca80f5018d1a4e1de86928a67240413c88f884c30e1c130429f87b20a7a212c3350439039e073842503c5141629984c302e10fc628283f08d2711b420442d181ce0b42346c3d90809158635d83ab04c914560088936847b0d6c11e4495857203e2227c1f107b611720d1c1a3035606843e243a78f4a1ea411387ae83471edc0d18810874b0e9c1cc8689074a1bfa217c7470e8a08943a1439987461fb21cac399072a11721c6c33702690bae1c7838d08b9025608a8469012a07e2170c41305aa10ba11fc115129907ce1eb83d50629048623a840e81f7045407d411b81720f6c47280d3130625c2085c11500e611ac1bc848e81f7125403e40f987b20a92070c21d1352037e19e845c81871d5445340a7855e0a5a052c47305760bda050c0a5014207cc03a810f01be258a037c34b0e49012e0a6817d00961a7c03782e912d2029c06189bf01fa0cb405288b281871a9c15d82b701fa0f1410282a903e6028406480a511660c0c183819300ea043c07180e0814f012c17a82b705761a7c03782e9018603ec07c80c9014d03ee08380fd014f0aa406680a681870ba41b982e101f610f412980df083608fa053c6a712d207cc1e280c308b2029c0b9810f01c6042c070c023078a0e14349811b0ac217544e3868681870d5406181751375030e35383c5014225a40f980a702e6043c071810b04ce07044ad83850d26046c360868b0de61a3412e8888814f03ec08480e301be1452025c69f03e601bc17482f7089e114407e80a1014a029c4d080bb13361dd40618075124e038407180df011a258c1888303009608fc459817704a605a409040a785d201bc05382ea8ac31c2437e8703055a2742175c4a901f5029e174806f0d3e0bac17b844f08a211cc07e80a5014e028447f80fb0e62037c029803f09e60b841aa83c504ce2464120895b070a1584360868f0692223a2b0c38506aa1c5c0eb8560923305f4029803f0a2b05dc0b481530a290116022821e8e2f0f141c2891912b21acc2ef86850e2e1a724acc2b10746235248cc6a3068e26f238bc3470e491abe08a81708d4f029c07e469f829a05ea349c69d0d261ab414b86b28c030454235895902e1046e48c869f0c02046c34b82970d4d) (q (ReplayFast.packedGroup 6 0x6260068188807b003401e4291801a2132140c00d083107ee00681fa803b003400e4255801a0c5211fc34712e508be3c9813b0f35046e15d811a80eb0034005807484270b64497420f88de0b7a001c47b0005082e0b6817a81b3036417142098176125207dc07301f5081e42a88bd02762092005c00b060e0c3c1a8811f1375081608a89b281c71a44290401383ae0d24071400b8026002c02941e9822a0e020f3c2d90965060e1bd8176820b0fe41ff845c81eb0a2c13d88ae81e70f5c1a140eb8fea0c6c160854c806b00d402940e388d614f206ec0dd0eae08bc46340dd8452089c3af405b8576016a062c22f112902063a682270ea501f61148235114901c615d8716801b003407582bb0619016e173896e8037079c06d833e80330f6c0e1401580e608fa006c2a1001a005406282e50522082c2c382e70b32117c2ce859f13220b5c1a38914802b003406282e50b320bbc2ce400d818a0b9414880eb001a0b9c42e8991002a012c00c82970b49006614883470102081410383ab04360abc2a3855500fa0b5c085804f00b50056040857e801b037406280810036005400c800d04160b9c2c484850a8615cc025896700e2153c2af82d700d21eb206ec0c501020a4400c800d01ba086c2d282af0af2259c17385630a8e0d5c4c885b10aaa01c41a382d700d21ec206ec20b040e03ac47c82f311f6031417282910096264447e83470b5216dc16b8558818b020414882070412082c0f4820f018a15ec16885bb054216d412e85bd1322165c1a3821b11f903160f4808101ea0b6c07180c501ea07a416d804b0aad0316148820f05e2118420980eb06260c141e081e907460b540c1810505c214ac07980dd04aa126c1e88281123a03141094281852203ac1898305078207a41d182d5020a093438e410581ea07a416a842b05b60a441d18461041e0bc41898305078202040758991090a038c08285b706f20d1c39584fa81c7082410582d101c6152a109c2910412082c17989910502243207ac0eb06260c141e081e905220e8c0c180dd041e03cc12a846105e20a841598413086203d4295849b079e084a159c20f01020abc10d8484855f0824105858081eb03ac1898305078207a414883a30306037410780f304aa118417884310a5603d424d41838e4e0bcc39440f5854207a418983050782020414880eb00360814006820b079a0f3c4ae85790306012c05582af0ae103ce0758205040e082c07a82f3120903160f482910746081c10580c505e607a418983050782020410282070416245c4c888ed01e50abe179893e854f097414ac2950202149a107c58703d20c4c18283c101020a4407582090416167c4c885a30aea0d1c1d182d1123e1674179890c83d316642d6820b041202042bb82d10b4e104c148846103d2082c10480810aee0b442d382ed055e0a442d484790b1107a60f3807c81e7162c12e848481bb03ac104890b05e62422040c04b01ba081407982910102154c1d18313060a0f04105893d01e60a44040855307460c4c18280dd078203ac102820711aa233c46480cd0ec208a42a740f381ba0204025855c81030a4406e808103d203cc23385bc83d308241058411082e16ec16e82ca81e7037404085a301ba02042de80dd01021524178829101ba020410781e906f213f426e8073054216d429c8596810307a414882070412082c20a846101020b4c16c82db0b4e0abc2a285a9059a0b2c08384530b321ebc3dd82a705e213f42d284dd0a721622040c081022601f2040c4df05661664157829100fa02041bc82b30b510206230841501b207a422586570926130c25a83a101e625244ce808103b10ace189830501ba0f0414883a3040a082c49e8415052211841d184310a62124404c894b00f9037617281e905220acc1768417083a03741578589091a16a206ec2b3083a0a4424b82e708de0b5c15080dd093a0bda06ec41705da07a42c9858b08ce0de41e784ff01b91276159849705ce0a8416b8991093a1f24066875c893b0a44102820b11ce23c41a3885c892f107414882e713220a8402585530ab2153c2aa834704360eaa246c46708f30de41a38928883b107422fc04b0aa11076159829101d6081410382090416166416b82e70b3e26442c3834700b6241c47880cd0f910bbe12e859a855f0a44103820b055d0ace14885b70b4e0b9c4c8858d0b3a0d1c1d5821b054216ba157c3cf07a21ea2082c20704160f3c1e88104852316ac18983050b2a264415783c10b7e0a442dc80e30ab60b6c16e80eb040a081c10588ed0f8a1f9c066849d0ed208d411483aa85230a442ca42af8b2a0b942dc82918b4216ac075820704160a842d9821b04ba23e417988fb05ae012c2ad420f840e082c1e7820e8503159c1a3856e84270f442b5420f87a21502082c5af018a15b2075c2a904260aa4075896f020a1694025855501d60aa418983050412082c17b807d014a117c226846f022616cc16585b5078216bc16d83a3050224ba082c1050b2a0ab42c44105855e19fa075c24f01d503c608380d281db0acc263820e81d70a4407582e702fe0bbc15582af05a616ac2d682e905ba239407880ed0ad2036c20981eb016615142d485990222118c039837902090bbe17782e705d20b742cb858901e203b429a82ad01b613d42ca88e50ace07ac05985430b0e) (ReplayFast.packedGroup 6 0x139c28884dd0b82182c053898f0c1e08644cd44378c120ddc30982bb0b82182c039805b0c2e118c1dd834507820e0c40a860e884308243074001865e000217cc21b0d5100a60138028824b04944a84011801200440294233846608943b84089885a0be42818088816b0d2c38c40a3816a028a1a9c2c1086e24aa137c26f0ec909a61a9869a836b09a40da427b8f86218413d885e88031c6c21043f7913603d43e7427388020d520edc27303b603fa1e5c1c503a61b1a187c30f0ce50d061a089a902ed0dd6229844d06e90cfe45b87d101de1e6a15fc2bf12c1088e19f8222857f211c09b886283df07bc15f427784ee225a1c9c731037107961fb80bc80fb11cc03e4019872600620acc1110795049e0ac81e4800309d400041238246049a170c32505c1112e05e8933004510ee1d1861681270644049818e86271cbc44f40bd8626108c05e87b4884706940d387de859f0b3c27c4035807e00d21c4c28d071107be0f7818c88431bf41a486fe845310bc43d822910fd0f461e88670872b1df413c877283bb0e540ee438985121f5218dc7df05162322162c233045a21da14ec3730789077604682c5053a0c6a0c9c10f03ba064a1b4c6330c4e171c0f4863086370e54238431582ee05ea0abc157136508d61b487da812f08d404b428f81fa23fc4c24235871213e20c3c24d05ed055e289837e8143093405240498d7a1bc2007c0a1001e004402440818842055c040415b846a13ca040c421084501f61ec899e809b013403e808081cb1d3c0728898820f1ce4147877c81cb08a445040c586361f3418a87d2809b2274062874a803b03940ad818703ca00740838109009910d644e874b028e20621efc39503c1055e0ab8254875f06cc1d781b887930f241ef874a85db0bb4209846306f207ac494435d86ba222a11bc2370ec50ace03982b2885704840be41c3846a070a211c42304a906fe11a81be859f0b3c04b43b3821205da024c0e900910eb6349846d077a10ea17cc3b305f20eb220bc1fd02f90fde4c2802285230ff41fb8290871f0e3c21b82c0879308cc112874c85230a4417582c08127024c0f2435d8eaa20b2189c313102d064e139819286731e5c40b816511210c46188841684471b5c1a486d481430284111433388a205da050c35d014109ce04783c883430684139828d0671089e1998226883b11cc35343b7876e067a017c02f13550dd61948361086a0dd2203c385069a0d2434743ff88da101a184c80306120ffa20cc74505450eae2278180805f00bc44e8225114900be11582311129009e0178026867f0d341a586ec8613200c3f9828b124507c60f8833e81830f6c060430186120c041a8402980520eaa013c02700561e12020c04108b51016229844d0809105e181837488230d2c1a6863887ff23dc14688f087f3119407d43e98f0e00943c7401b8226006a11fc467047d0f9e235852e830b00bc0c241958736065208ec1110239006e176801a87c3119c29640c192f2030219cc277067223a21efc22d11290f5644d88a304521d421e4c093021d028e05180d2834324fc0d0894704e50f0610480bb0572131406a43b78f7208940d143b583a2075c1c2413d876a050c09e8806876b1cec09b8740840308040a4c149105e050c3af4149828a052439d4201911e205c0a3874883c7078c40b8807027e20ba0f1c3b5028a04dc42d41898152028c00e41178402045a0acc1e302b206221dac84b0276223a09cc1391095015e13b8056832b0774049819482c31e5c40b816110cd0eae0168782845f04dc43241cf845e1e2a0e3c1c7039d058e417816310d10bfe17f830b07810e860eb86f68537012414d810e839f0e140eb81ce872f08d44ae429d853a11721c0c32307010e2e22c845108110e061b0837486f70ca41c5837486b701a430f43578092088a19fc23508b906060c0813486730a2c13941a184e60a3c49f419f8342067c32d884485970b2c3d1822b0f4d0b2e11882ca86670ccc41a822b10710cce1188225107d0246048893686370c6c145828d113d0c6e44d828f11750c5614487ce846b0f841ef8254844f210c41b82271079033e08682f1019d04c6098823511ba0fac469423587d20fb446a41f383e6101a0dec0c9021d037606e8235118104c6449888f07ce222a093c12702620e5c0de836104a908d646682350eb10c4e44981ab0f950a6e14d821e817b06a441940199302063c05e8018861f07341c2430d894601ae012848b08fa01aa00cc01903860ccc1a742fd915e03bc3cc42bf872e064204fc0a506a9015e04180ef004a015c243809e80030c641ad8201057e0e1c24c82fd09a6138c000419f834206ac0cf8882860f1e2c41080ef0f650c1620483d503210bc605180a900e90bbe14e82c5058e1174024845a85cb11bc17382f685bf0b6c16f42e381762482023c0470086043a139c2e304e61fe414487e284e709cc13a87ea85c71fdc40042e1939a0f0216fc4610e010b5e23982b50d190b4e185830306a109860b7816a847b00cc055405789a2138402b417982de059c0bc4001847a000413042d1877e0edc12a42cd87b21022165c2250f550b0619283c88093012444042b380d2255a06cc41501b1037e19b835081430ce406f400d801a0282157c00d07690a86006874683e700340f94297801a1de2060c00d0181)))) (q (q (ReplayFast.packedGroup 6 0x9c1df89a501be0c5c014810d029a05ec0be81770362053c07f402985a6004400f802700160c0416883bd026a24b401e8189024200a403b817a8053077c21382c90149009e00f82bb125a0044005857d0716113c28c8027007a06cc08481db02420c52013c1b9003f002c1698301014a08ec15d892d002215f41c58409059a113c1e68533003e042401e810c803f0044169819100160c04052823b12fa0d141f280c701d6007c17382dd004e1a54351866f0d420bb43524027833e068c1db80ec804b03340dc401f803e0aec013401f8052009400f897d055200a401282b5003d009e3c3802b07d10096013878d004a1eda0c2c96b029e0eca0b0c16105de0ce20b2c46908ce192a0a1c4650a0a12ca09cc393078903ce1dd80f2823f25f401a81e282330f044d681a50336203a08bc13d0286080408c8117064a037a08bc2bf0eae1d840d38813042a0f0413c82d306aa045c3ad411982be271208bc1c108e103d609e81390e910216112808509920612077c121064d039623983aa813b004411e406b80d60392041c3f701ea09da035c2030791018e19b811f052209a202bc1a7033100061258001006a25f40e74001806a25f4195897f1126091c0008241040e1f2c0d5802502ca0c7c251847d00ae01ac04e828d1151015e3e580ef04b90006123832b104a25fc449806312fa1f2c4118821060e0a342168217060600044bf806312fa0cac02b86370c5610e41ff834d0c69015e4aa8254800325fc02b803512fa224c12382410f960004457828d046d00063e5802500c6020c1c3827d000205940d58321086e03bc19f832f022e22a2000c8211046201440d8119000108de03182fd103a059411b40578f9625fc449832b1162091c12088b9115a015c0d58824861b0cdc191812281cf05fc07342fb90ae22fa09fc13f10190bbe0b489c4858b11bc17b42c1858224e43b282850ee50b0639a873904da1cda14fc03f130d03ae04880ea817f0a7c1c880be818304a406042b592fe102a114c42f058a08a211ac4a105f60ec209ac32507ea0d42023c047026906be11a8389063500860d78020845b0f6411642af809613da11dc3fd05820e3c1fa82ae846f0c7c0d5830c846708ec26a84a5063205942b041c1856a11cc166407f88a601fc0e0422d856e1dd44a0847305de02920a8c73f1075043e1d284410df501d6005807502a2043a115c7e104561fa20fdc22d0e59043e0fd810e845b08b41188232845b08dc116822b0ed508de11b88e286871a4c1d6832d87ae26e214dc1150729064e1bc893a8303011c0c0415d8d462624389405d85ce11bc17b843b04e6092c1a189c506e60b9c237843d0836083c4b2843b0772259c196800b009605ac02e88b3000e0024074815d02de064c14d82f68687016c21d832d08de113417583c6832718841a18192889b0b9c4e2837308a9110636785f5012a1bfa21dc2e7049210fa21bc8510f261efc427805710a50c4e18985d50cee1a3c2768686884b175434386770e4a1a3a196c36f05ce0cb421f41cf839e109409b81450f2910963c8813f0f110d8628b83608327145c0c9434f8a2e0d3a14ac51705290eae28b83aa83b7145c0ed43538a2e0d4a0eec51703b9003e28b800e8523145c14843758a2e0dd2048c51701210a6e28b829a86af145c1ab41bd8a2e06f20c0c51703010bbe28b82ee808f145c02341058a2e0412210c5170a010fee28b844081ff145c07f40c78a2e031a02cc51700b10bae28b82ea81c3145c07043f58a2e264a01ec51700790fb628b892a810f145c043410f8a2e043a19dc1750675062e1c2863d0c8a18fc053864282371944034862c80e323941ed847300e20aec08d8409083a062c16041b782fe06da006c0b900190fae28b853685070a0c14287de87831ed41f683f50e660fec1f5898b007e1c7c0b583c087f71ed43e081370f950fd63da81430f950fb61f687dc87d70fac3ee87b507db05143e543eb86461f2c3da80df026e1f021e0c42b06a90e760ba8952872b0d341e0423984721d0c40f436193261032140c8d701de1e82044c319011109ae08984ca84ab0044135419384aa0a041b0843c80ff115c0c94043808601fa014c20d00510076005801c85230c941484019864a0062040c00b01010df61ce839483270e6c0c9435f85ce26fa1a0c35f06f90c4e2ea80690c350116022834084eb09d418988ba84eb09d44578279113509d63978275112d0e061c28675039a1a121a7c32313920e041a743df826e051413d430590ea0c121c0c40307f60e020f0c26b03c2023400880d081c7038c1f743c188d2075c1fa43ab8f020eec1d5410d821a034a1c1c29908490dde19b89b880f301e4102432782ce0c5215fc32701bd0a56018853684bb258440582be847319a41f683eb1091042e085861283db148c27584b70529042e08586070c1209740f6861508ce0d1c11c425d86f2182a11cc60d0216181c30484370b820e0c285851109ba07b430a82b10c1601cc29c860f056e08e4172843a8473133c28e823907de08641e6899a83db182c306860908ee07b41bb82bb014a0b7430884210782109430783df0436097415588f88843183415d85c108ea01f4302860f05561362085c4370b821824305810b0de60d1c10c821b0842185221bc5c100a218221bbc613086e1854304837708b2) (ReplayFast.packedGroup 6 0x1a2409285d90d2a180433d400b804e0bd40238365081e002c09285d90d2a07a433d400b808e009c126824905ea103c031836d06e60c8c1a2802705520d9406f800b05760adc1c2804900560e8c23083d101c5018e1a28027137a09d421280c5070603341ea80c30512018a023c0230232009c0668067004f011c013808f065a25c2047c355008f009c02380230135009e0a6817d06e60f1400c83bb08e6009a023c0b9013a023c0c8830b008d02e604e808f03220e6c0c6814d02fa05ec0b4896b02120ccc0c34047825a12a4023408f8116023c069409d8ede02e404e80d2816305f40588117825605ea089c0f301b5002e00581be81ff002c0ad40fd80160e5a075c00b03e5036e00582d08163002c15040af80160a5a01ec00b007902661b18000812b1f1c115822504621fc2038c0ff0e91019e139820080cb0064100401b8096045a001c01b0096029409280650e160b74001406580b6006e0a6801b001a05ea00dc04b0c5a053436a81130e1211a4092801b0132019417382dd0e161c1c1d1821280cb012c316812500ca1c2c16d888c80cb1c24025862d029a1b5413584c1090617dc08982e505520adc37a870300e6025403d839f06be046a00dc04b0c5a053436a81130e1204941718703079e0ab434183f3073e1c2c173805d0189000e383862d05b2104c06d86f50852163c2c880710bee1afc088807302b201940348067029a1b540cc8143003610cc1d480b1015e000c1b3402d911e04f407580fd0292231c09e83c1005a0554469828503fe1334252882f04ca085409887a082ab055407e8149118e04f41e0882f136e06944cb82f311ad055612788d7027a0f0441781a501fa05244638131132d03ae075882e8157045405540fd91b6093409e83c104a20a0407e8149118e235c145814d06d1052608f8148827b05240198154826304f40b1409b836604c404d41558e42078a09ec17903c5020e06284ab010504a620a82de801b00341aa8200801b002c360804f02aa04a44c5813d001a0576012826102f904f609e86d70bca1b543668117091d04f609e88f3022a05c426084830a1e0e820aac35503c504f60eb85f8822f044408a8624820f176c1ad804081df091c05240bf817e1db439a82870ecd02fe1418106815726c41bf408787b202fa01cc0390155018e012874b10120ddc21a405380220fac49680e8803309cc00c805301ae03c414a405380320c9401b80df06aa018c02989a5085600ec0774063864a037c1aa801900c60d42042c24f0149018e139851f066203bc4e24019864a0554139801902e6035a00cc08702e60d8c1398325134a0d541a1820907da14ec031841f00320212043c173064a037c13980d705c2147c2548325138a2694169814d02f605dc0528117010e02a403a4085827a222c444886d110a221c04288168107020c3e54133822a044c2e4412582660484389812502ca05741e281250d460754449416583fa04ce09286a30bfa012c31981110dc207440fb84c1090604ca092c14d024a1c5402586330dc2254426084830bfa04ce37e80150e1d04960fe86e1024a05940998401111d04ce0b28354824b012c31981d703961c4c362813311ca1b2c0bf81250e2a05961de8164821717a437086cf0db6067c37282e500b60adc08586e2833f012c1498626833701cc1bc84630d6902b614c80ac831f01a42ee4165821a0b9c21f407f80fe113a08ec2b701a103de07b84a906ad042e05386de820712ac0da41018a320eaa04ec04b0139039e1d7818e81b3065c0f240ad843a087c18585148157022c02580aa8137102c1c240418082012c08540418b9e010432e809b0cca053402d864b0ca2198c32683cf0535026e328842b0cc61964020865d0556026c2e783cf0caa2664039821b09ca13a428384db05be111c12c409b8cb2173c08180ad020210ac331809b029a192a04dc46105b604444a8811d0982026424186b08083010432c4005800a0772020c14d0136198c052853f08e608243d289310082077204dc64b0b9e012c0858111033e199416d8951074612f426084b90976050c25684910962141c33080d902ca191404d81d301ce06b20b2c64b033e012c085866512a2130424884b9096212ec28380d902ca07340cd41658c9605940cf804b021619944a884bb0a0e173c08882db074610c42228683056219420cfc2b705c9066e3f2864681b3042c33282db0c9611940898649082a252406c81d9086202640db86448027075c1a4801303f211241f8419992a22104161418984b614fa05ac0b50e1901de1be807682e7007c1aa4049870201240e281d30d9102161368084827f0f5c1b04139864e05f209ac00b0311045e1a9869a8197065c2254025819600940be409185f602440a2813e819703340128117017a06e409081fd0d76101c195824d04a20bbc18488590c8100960a682bb004a033406587cb022e02f4195815f06aa101c411889d102622fa065c371019600940e3836d05ea002c0e1817b02e60cec03f81f0804b009408bc2bb019a0ca409c810d86e6105a048c22f1091002617189cf0956098c163809100120fac4af40ff822e1cea076c88b050a1f2a075c1a50781031e16583a680ef1d9c137876c805700ac35c868103921bb2015c3cb061d00a608981150b85009e1758524803f11cc00f82bb0022)) (q (ReplayFast.packedGroup 6 0x4c123896e808f01840388013009a01cc3b5834b0bca006c4b786cf05ba1b34023805a80e701c40308013003202fc085406180260184169896f00e60b74046407380c201c4009896f048e006403b810a80c300840268071002625bc123876b06961adc020806708c6179400d82470096189416e86cf0d9a1b4c03083790a521db402e8219010e1b42038c01300aa11cc077802100e21e04097882880e30294127801e80ab088c02f401380e2009406682bb00020d54111801311ea20a441c87e9131606943d3817b02de05b401cc05510d5004e1aa897f0072004a037c04b0c49013603786eb0dba0b742f7800300a20104377804b014a18a41aa8223009a0adc373812504360b6c48187230efd013603786eb05ba029411186ed009618a400180410dde049416d82b1009901be09285ef0006014402086ef009618a4088806f0dba143c23f84ef0a6a26bc0c486e680df010437782d5057a17bc00180510dda088c23083a3056201bc373894312e60f3c0f6406f86aa010415b877b123e0bfc244806880db0de44c78509090101ae0bd89110bc501a615b80bb054a25d41f183dd05ba0782030c39f081500e62118038809306cc0118004805706c408c8004805302f4009c1b90009001e1e782ad054d0016002814d009100160098115000a0ed40e5800708d6001c01080130cd609c43364007804219ca002c01300c2001c002800300a200a2002c01308d608141a584bd0d0e12bc07d804f02820014010868b037619aa014c01300821acc1fc8698800f004c0fa842500a2018408a80410096029400382dd08ca00ac0fc80fb097a12ec34c861d0d2e129c283807902ae079c0cc82330295004e0a680490bb601042ef804b0b86004c4ce84bf0a1a17541f385d68027004c01085d1029a072c0244013829a01241c280410bbe012c01485d9073201242ed80410bbe118c00940638f0200642be4061880e017e1aa802c80bb07ac1e9865280b70b0405f8087139d014e090835480830b9c4e2805d06e6083c02082c512ce0d7c025816b00da09cc02982008083017c0b3825280731ef40d488488063013c018401780ce0d3405a400982a6060a002c2bb0176001408e4007857611cc0108067000e002449880d500b602dc01c4009802e012c008823d08e60aec008806300b6005c07780a50042012c03380d301e202dc14a8101003e102c0178227018e025400481a50bbe188c034882907be085200bc067000e03bc15d84730042065c051806300b6005c01e80d301e202dc14a8101003e03cc2058227018e036c1ac80a1093e20c201ec2bb000e005c05180a5009604d401e824f05ba00fc074801f029a1e041dd817d030a05ea00bc0d7015202ba003c0a50576001c00b892d0a3e12a44e2824f04860184090807502f500e607781fb01ae04d401c80410bbe1ab435286b30cea1a7415589c280c70aec11680bb00c5019e0a686d900ce01ac01081cb0d8501ae0a686d900ce075c3864067829a1b642fd800300ce1c9437c4067868a053436c804b0c5e17ec00180670e1a008403e86c30e0a1be4059825680cf0d2400140638832070202bc0ed000100ee0388147005900d60af817c806301c401889c1006a093c4ba807104be00ec052898b00220004106814d0272114417b80cd01061004016403580e2009e0b9824f013d0006442807100020334038805712fa00041258247111600d404c840b0482012c0088091039e0974216827f00c608f40cb8027047217fc0444063909e206c09d88aa80af01c4195897d006a20c2002c0a508e603e400282a280830104114801900ae06740a8405b81ee0cd419e840c809b02941aa891a809319dc33c8681009a0b9c02d8385058a0adc024404d8cee174c025861902221a0433c819b0d090126053867c808f08642944021814a0aec355876f083a007c472847307b60084204404180d607ea01cc08b0609009e18e8265046a127a005c00b004e00e4086825106220104126814d051e0d3c0238049017a033405889ba8093009c1a78249049a27240314047821a00e4013834f062209340058251051e053412480411392032c031404186ea0ca401389a3020a0f0a01cc00b007209340a6824504920dc41b98925017a00ac16781a08073093400580270072022c15482f5029a0dc41b9836d124a0abc06682ef012e0aec15b821f008207bc32781c704ea0134087404181fe045c09181750681002e023825100ce012400581610c7a01042e5863f00de18ea005c00b053a0aec0134067804e0bd42074049804e0aec0058329053a0dec1b580728017009c17a800b00920dc41b6840f01d6019c039c0fd038d019e005804906e2009c17a836d01d6103c124824d008e019c03980ad04ea04942ec869500de19ea039c0470492012401382f5081e002c1b8836d01d6019c126804d019a03140154067870a000c1a48424809305340058249004e093402380491392012c031c02b035e0334157822105760adc06e83130315012601382f506ca0dac1b7804b01d60e140318049068e0c4c31e40638082187c34085db0d3211a4159400b808e0d941a2800b029a012c02480030d02041c2ed8699026601cc03d895708fe110c23484d7070a09640e082f8809301242e185d30326175a024c37f0a22120c05586190cf218ec088818e8057) (q (ReplayFast.packedGroup 5 0x12005c03d0009000e00680028003000440b400783a2001a000c00b00020194024400b802a0d5400d8015024205f434f800f001609840b7800500320004008802900c600dc169809301b212a4093401b800203d2007c0150d3e000400789c50952007400c801b06a90076000876f001f005400c81b90d3e000406780a9019206f4029835505a6003c0be82b901ce06540a7804507f605d400e400f80a60d540be8403062e05d40b780c1061a003a00dc06305a625ac0734015800200ea008c2a904e60052007c05902d500260dc8473057600841df80f10146018c1dd800f027e0202000c01b02e605340be817b00360004005801e8003013c0088001029a05f40bd8035032e002402780110002053401a802300ae0852004c00900260842011c025029a05f40bd801b003f09840f14011802205340be817b000e00d408f801b028a04dc0e88005002e002401180250572007c0818061003605340bd815d004705340bd817d000e074400280170012004403180f112d6008c01f80e480470c5c007400980660334178829f1382102c0048112803f05b4414816f11ea00e43d3401b80620514013802c802f05ec009800c802b001400a835c800705ec0298002802b0054014400382f60484009866700060d2401640158192012c00a801b066e005c1aa401b819a080200bc043080613dc1c6839d00fd005600b801506aa0b4c18b8932802f001400a80190045005606689ba80270534003801300960d5401680410696005c208860312a2130424180150e21004e1a6805e801f00a44e5802a800f00d4020804d001e013c025801300a217cc2f485c50b9a0b6c00d85f1074624c42f5823f0a46146c27584b70a0e001c094806b0bd9006e0268041001e004c02885f308c6012c2e285e9009e029401085e105ba179c2f6837900ba24c42f54013801e013c02686cf0026008435b80a50082019c231804b0c4a0b7436686d306f2017449886d08027010403386cf0dae0e8c111804d08c61794366806d07c2086428580690a3a1b4437483cf07dd003e02a80a502fa0ba416e804d00360d2c02a801308e6010415d8021010a011c008801f00b601bc29f803502f6003c017406f802200f411e402f841a089c04a802f0f0203c409b81a50302018613d821480b70784133865f0841011e02a82bb05d20b7400d8013041a11cc020817b00b6011c0fd800f0a7e25ec068405b85a6006408581e106f9003e0078044808f0834023400f829e003a023c2d708e60bcc0fd840501c1006e037804d00aa010403384630bca006c36780a500420b7435b86cd0da60de4294805d043208243684013808e) (ReplayFast.packedGroup 1 0x29a05f40a68003000e0002001c0050016000a002c14d002e0002001c14d041600a400c80050026000c00040058012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13333 : (runProg 6 (evenMask 217) (s13333,get4 s13333 0) p13333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s13333 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z7169,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u49 (R u1 Z1678 1) 49),Z3111,(R (R Z4895 u72 72) u120 120)⟩,⟨⟨(R u1 Z414 1),Z7604,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2149,Z3395,(R Z5539 u120 120)⟩,⟨⟨(R u15 Z731 15),Z7790,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u113 Z2526 113),Z3810,(R (R Z5773 u100 100) u106 106)⟩,⟨Z1259,(R (R Z2883 u24 24) u40 40),Z4536,Z6880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7234 u82 82) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1814 u100 100) u103 103),(R u127 Z3163 127),Z5113⟩,⟨⟨(R u76 Z486 76),(R Z7655 u92 92),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z2237 u111 111),Z3493,(R Z5567 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7848,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2551 49),Z3862,(R Z6222 u82 82)⟩,⟨Z1297,Z2976,(R Z4644 u103 103),(R (R Z6989 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7264 u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u104 (R u102 Z1951 102) 104),(R Z3229 u94 94),(R Z5333 u106 106)⟩,⟨⟨(R u79 Z555 79),(R (R Z7688 u30 30) u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2318,Z3618,(R Z5615 u100 100)⟩,⟨(R u20 Z980 20),(R u113 Z2636 113),(R Z4008 u72 72),(R (R Z6768 u30 30) u94 94)⟩,⟨(R Z1390 u92 92),(R Z3012 u106 106),(R Z4752 u72 72),(R (R Z7057 u30 30) u94 94)⟩⟩,⟨⟨⟨Z244,Z7385,Z244,Z244⟩,Z2108,(R u63 Z3265 63),(R Z5409 u120 120)⟩,⟨⟨(R u79 Z647 79),Z7737,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u112 Z2378 112),Z3697,(R (R Z5735 u106 106) u120 120)⟩,⟨Z1082,(R u113 Z2731 113),(R Z4276 u100 100),(R (R Z6838 u30 30) u94 94)⟩,⟨(R Z1495 u94 94),(R u127 Z3062 127),(R Z4827 u72 72),Z7128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7178 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3120 u92 92),(R Z5078 u100 100)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z7637 u30 30) u92 92) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2153,Z3417,(R (R Z5544 u100 100) u106 106)⟩,⟨⟨(R u79 Z748 79),Z7811,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u113 Z2530 113),Z3826,(R (R Z5786 u100 100) u120 120)⟩,⟨Z1273,(R u49 Z2921 49),(R (R Z4564 u100 100) u106 106),(R Z6901 u82 82)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z7238 u30 30) u82 82) u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1822,Z3177,(R Z5145 u120 120)⟩,⟨⟨(R u76 Z499 76),(R Z7663 u92 92),(R u76 Z499 76),(R u76 Z499 76)⟩,Z2242,Z3517,(R Z5574 u120 120)⟩,⟨Z960,(R u113 Z2572 113),Z3868,Z6697⟩,⟨Z1304,Z2982,(R (R Z4664 u106 106) u120 120),Z7004⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7291 u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u104 (R u102 Z1962 102) 104),(R u63 Z3241 63),(R Z5360 u120 120)⟩,⟨⟨(R u76 Z595 76),(R (R Z7696 u30 30) u94 94),(R u76 Z595 76),(R u76 Z595 76)⟩,Z2331,Z3637,Z5652⟩,⟨(R u20 Z990 20),(R u20 Z2665 20),(R Z4048 u72 72),(R (R (R Z6818 u30 30) u92 92) u94 94)⟩,⟨Z1398,(R Z3016 u106 106),(R (R Z4765 u72 72) u120 120),Z7102⟩⟩,⟨⟨⟨Z261,(R (R Z7441 u30 30) u94 94),Z261,Z261⟩,(R Z2133 u106 106),(R u63 Z3271 63),Z5510⟩,⟨⟨Z669,Z7758,Z669,Z669⟩,(R u112 (R u102 Z2389 102) 112),Z3721,Z5741⟩,⟨(R u88 Z1106 88),(R Z2778 u38 38),(R Z4444 u106 106),Z6844⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3086,(R (R Z4852 u72 72) u106 106),Z7134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7217 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1735 u38 38),Z3124,Z5083⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7641 u30 30) u92 92) u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2191,Z3456,(R Z5549 u100 100)⟩,⟨⟨(R u15 Z760 15),Z7834,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2534 113),Z3831,(R (R Z5835 u103 103) u120 120)⟩,⟨Z1285,(R u113 Z2946 113),(R (R Z4579 u100 100) u120 120),(R Z6914 u82 82)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7246 u30 30) u82 82) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1832,(R Z3200 u30 30),(R (R Z5165 u103 103) u106 106)⟩,⟨⟨(R u15 Z529 15),(R Z7676 u92 92),(R u15 Z529 15),(R u15 Z529 15)⟩,Z2256,Z3589,(R Z5584 u120 120)⟩,⟨(R Z965 u84 84),(R u113 Z2621 113),Z3878,(R Z6731 u82 82)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z2990,(R Z4684 u120 120),Z7031⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z7337 u92 92),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u104 (R u102 Z1966 102) 104),(R u127 Z3250 127),(R (R Z5379 u100 100) u120 120)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z7722 u30 30) u94 94),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R Z2347 u111 111),Z3661,(R Z5711 u100 100)⟩,⟨Z1052,(R (R (R Z2696 u84 84) u100 100) u120 120),(R Z4160 u103 103),(R Z6825 u92 92)⟩,⟨(R u20 Z1405 20),(R u63 Z3025 63),(R Z4813 u72 72),(R Z7115 u92 92)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z7579 u30 30) u94 94),(R Z294 u72 72),(R Z294 u72 72)⟩,Z2140,(R u127 Z3294 127),Z5515⟩,⟨⟨(R Z694 u30 30),Z7763,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u63 (R u15 Z2421 15) 63),Z3735,Z5752⟩,⟨(R u88 Z1158 88),(R u102 Z2798 102),Z4468,Z6853⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3093,(R Z4857 u72 72),Z7142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7228 u82 82) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1765,(R u127 Z3151 127),Z5104⟩,⟨⟨Z459,(R Z7647 u92 92),Z459,Z459⟩,Z2217,Z3465,(R (R Z5563 u103 103) u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7841,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2546 49),Z3854,(R Z5872 u120 120)⟩,⟨Z1290,(R u113 Z2955 113),(R (R Z4624 u103 103) u106 106),(R Z6976 u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7254 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1843 u40 40),Z3224,(R Z5190 u120 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7683 u92 92),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u76 Z2278 76),Z3614,(R Z5605 u120 120)⟩,⟨(R u20 Z973 20),(R u113 Z2632 113),Z3882,Z6743⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z2998,Z4704,(R Z7044 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7343 u30 30) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z2002 u40 40),(R u127 Z3257 127),(R (R Z5400 u106 106) u120 120)⟩,⟨⟨(R u15 Z621 15),(R (R Z7729 u30 30) u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2358,Z3683,(R Z5716 u100 100)⟩,⟨Z1063,Z2700,(R Z4180 u120 120),(R (R Z6830 u30 30) u94 94)⟩,⟨(R Z1470 u30 30),(R u127 Z3050 127),(R (R Z4819 u72 72) u106 106),(R (R Z7122 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z7591,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2144,Z3321,(R Z5534 u103 103)⟩,⟨⟨(R Z719 u80 80),Z7782,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u49 Z2511 49),Z3763,(R (R Z5767 u100 100) u103 103)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R u63 Z2814 63),Z4492,Z6873⟩,⟨(R Z1629 u30 30),Z3100,(R (R Z4866 u72 72) u100 100),Z7162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7171,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3114,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u1 Z415 1),Z7626,(R u1 Z415 1),(R u1 Z415 1)⟩,Z2150,Z3397,Z5540⟩,⟨⟨(R u15 Z735 15),Z7791,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u113 Z2527 113),Z3813,(R (R Z5776 u100 100) u120 120)⟩,⟨Z1262,(R (R Z2884 u24 24) u40 40),(R Z4544 u120 120),(R Z6884 u82 82)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7235 u82 82) u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1815 u100 100),(R u127 Z3165 127),Z5114⟩,⟨⟨(R u76 Z488 76),(R Z7656 u92 92),(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z2238 u111 111),Z3495,(R (R Z5569 u106 106) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7850,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2568 113),Z3863,(R (R Z6250 u30 30) u94 94)⟩,⟨Z1298,Z2977,(R Z4648 u103 103),Z6992⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7284 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u104 (R u102 Z1952 102) 104),(R u63 Z3234 63),Z5334⟩,⟨⟨(R u79 Z556 79),(R (R Z7691 u30 30) u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2319,Z3619,(R Z5616 u100 100)⟩,⟨(R u20 Z984 20),Z2645,(R (R Z4012 u72 72) u100 100),Z6808⟩,⟨(R Z1392 u92 92),Z3013,(R Z4754 u72 72),Z7065⟩⟩,⟨⟨⟨Z247,Z7392,Z247,Z247⟩,Z2128,(R u63 Z3266 63),(R Z5415 u120 120)⟩,⟨⟨(R u79 Z648 79),Z7738,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u102 Z2382 102),Z3703,(R Z5736 u106 106)⟩,⟨Z1083,(R u113 Z2745 113),Z4292,Z6839⟩,⟨(R Z1496 u94 94),(R u127 Z3063 127),(R Z4838 u72 72),Z7131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7184 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u113 (R u65 Z1705 65) 113),(R Z3121 u92 92),(R Z5080 u103 103)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7638 u30 30) u92 92) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2154,Z3418,(R Z5545 u100 100)⟩,⟨⟨(R u79 Z749 79),Z7814,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u113 Z2531 113),Z3828,(R (R Z5787 u100 100) u120 120)⟩,⟨Z1274,(R u49 Z2932 49),(R Z4568 u100 100),(R (R Z6905 u82 82) u92 92)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7239 u30 30) u82 82) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1826,Z3185,(R (R Z5150 u100 100) u106 106)⟩,⟨⟨(R Z510 u106 106),(R Z7664 u92 92),(R Z510 u106 106),(R Z510 u106 106)⟩,Z2244,Z3560,Z5575⟩,⟨Z961,(R u113 Z2573 113),Z3873,Z6705⟩,⟨Z1308,Z2984,(R Z4668 u106 106),Z7006⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7332 u30 30) u92 92) u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u104 (R u102 Z1963 102) 104),(R u63 Z3247 63),(R Z5370 u120 120)⟩,⟨⟨(R u76 Z600 76),(R (R Z7701 u30 30) u94 94),(R u76 Z600 76),(R u76 Z600 76)⟩,(R Z2342 u111 111),Z3639,(R (R Z5690 u106 106) u120 120)⟩,⟨(R (R u20 Z996 20) u24 24),(R u20 Z2666 20),Z4144,(R Z6819 u92 92)⟩,⟨(R u20 Z1399 20),(R Z3017 u106 106),(R Z4785 u72 72),(R (R (R Z7107 u30 30) u92 92) u94 94)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z7450,(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z2134 u106 106),(R u63 Z3273 63),(R Z5511 u100 100)⟩,⟨⟨Z671,Z7759,Z671,Z671⟩,(R u112 Z2390 112),Z3722,(R Z5744 u120 120)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u102 Z2787 102),Z4448,Z6845⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3087,(R Z4853 u72 72),Z7136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7218 u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1736,(R u63 Z3127 63),(R Z5085 u120 120)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z7642 u30 30) u92 92) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2192,Z3458,(R Z5550 u100 100)⟩,⟨⟨(R u15 Z761 15),Z7836,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2537 113),Z3832,(R (R Z5850 u106 106) u120 120)⟩,⟨Z1286,(R u113 Z2947 113),(R (R Z4580 u100 100) u120 120),(R Z6920 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7247 u30 30) u82 82) u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1833,(R Z3201 u30 30),(R (R Z5175 u106 106) u120 120)⟩,⟨⟨(R u15 Z531 15),(R Z7677 u92 92),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z2268 u12 12) u48 48),Z3591,(R Z5585 u120 120)⟩,⟨(R Z966 u84 84),(R u113 Z2622 113),Z3879,(R (R Z6737 u30 30) u94 94)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z2991,Z4688,(R (R Z7041 u82 82) u92 92)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z7339 u92 92),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,(R u102 Z1975 102),(R u127 Z3253 127),(R Z5380 u100 100)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R (R Z7724 u30 30) u94 94),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z2348,Z3665,(R Z5712 u100 100)⟩,⟨Z1053,(R (R Z2697 u84 84) u100 100),(R Z4164 u106 106),(R Z6826 u92 92)⟩,⟨Z1407,(R u63 Z3037 63),(R Z4815 u72 72),(R Z7117 u92 92)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z7582 u30 30) u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,Z2141,(R u127 (R u112 Z3296 112) 127),(R Z5518 u120 120)⟩,⟨⟨(R Z695 u30 30),Z7765,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u112 (R u104 Z2491 104) 112),Z3739,(R (R (R Z5761 u100 100) u103 103) u106 106)⟩,⟨(R u88 Z1161 88),(R u102 Z2799 102),(R Z4476 u100 100),Z6869⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3094,(R Z4858 u72 72),Z7144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7230 u82 82) u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1770,(R u127 Z3152 127),(R Z5105 u100 100)⟩,⟨⟨Z478,(R Z7648 u92 92),Z478,Z478⟩,Z2224,Z3467,(R Z5564 u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7843,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2547 49),Z3859,(R Z5962 u82 82)⟩,⟨Z1291,(R u113 Z2956 113),(R Z4628 u103 103),(R Z6979 u92 92)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7256 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1894 u38 38),(R Z3225 u94 94),Z5329⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7684 u92 92),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u112 (R u76 Z2287 76) 112),Z3615,Z5606⟩,⟨(R u20 Z974 20),(R u113 Z2633 113),Z3883,(R (R (R Z6753 u30 30) u82 82) u94 94)⟩,⟨Z1366,Z3002,Z4708,(R Z7048 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7350 u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,Z2083,(R u127 Z3261 127),(R Z5401 u106 106)⟩,⟨⟨(R u15 Z622 15),(R (R Z7730 u30 30) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2367,Z3684,(R (R Z5725 u103 103) u106 106)⟩,⟨Z1074,(R u49 Z2706 49),Z4184,(R (R Z6833 u30 30) u94 94)⟩,⟨Z1490,(R u127 Z3051 127),(R (R Z4823 u72 72) u120 120),(R (R Z7124 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z7592,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2145,Z3324,(R Z5535 u106 106)⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z7783,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u49 Z2518 49),Z3769,(R (R Z5768 u100 100) u106 106)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R u127 Z2847 127),Z4512,Z6875⟩,⟨(R (R Z1630 u24 24) u30 30),Z3105,(R (R Z4867 u72 72) u100 100),Z7164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7176 u82 82) u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3118,Z5075⟩,⟨⟨(R u1 Z426 1),(R (R (R Z7633 u30 30) u92 92) u94 94),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2151,Z3399,Z5541⟩,⟨⟨(R u15 Z741 15),Z7793,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u113 Z2528 113),Z3814,(R Z5778 u100 100)⟩,⟨Z1264,(R (R Z2885 u24 24) u40 40),Z4552,Z6891⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7236 u82 82) u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1820,(R u127 Z3166 127),(R Z5138 u100 100)⟩,⟨⟨(R u76 Z496 76),(R Z7657 u92 92),(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z2240 u111 111),Z3496,(R Z5571 u106 106)⟩,⟨⟨Z889,Z7851,Z889,Z889⟩,(R u113 Z2569 113),Z3864,(R (R Z6522 u30 30) u94 94)⟩,⟨Z1302,Z2978,(R Z4652 u106 106),Z6996⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7286 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u104 (R u102 Z1953 102) 104),(R u63 Z3237 63),(R Z5337 u120 120)⟩,⟨⟨(R u79 Z557 79),(R (R Z7693 u30 30) u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2327,Z3620,(R (R Z5635 u106 106) u120 120)⟩,⟨(R u20 Z985 20),Z2647,(R (R Z4024 u72 72) u106 106),Z6809⟩,⟨Z1395,(R Z3014 u106 106),(R Z4757 u72 72),Z7097⟩⟩,⟨⟨⟨Z249,Z7396,Z249,Z249⟩,(R Z2130 u106 106),(R u63 Z3268 63),(R Z5416 u120 120)⟩,⟨⟨(R u79 Z658 79),Z7754,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u102 Z2383 102),Z3718,(R Z5737 u106 106)⟩,⟨Z1095,Z2753,(R Z4396 u106 106),Z6842⟩,⟨(R Z1497 u94 94),Z3071,(R (R Z4849 u72 72) u100 100),Z7132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7187 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1712,(R Z3122 u92 92),(R Z5081 u106 106)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7639 u30 30) u92 92) u94 94),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2155,Z3451,(R Z5546 u100 100)⟩,⟨⟨(R u79 Z751 79),Z7816,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 Z2532 113),Z3829,(R Z5788 u100 100)⟩,⟨Z1282,(R u113 Z2940 113),(R Z4572 u100 100),(R Z6907 u82 82)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7243 u30 30) u82 82) u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1827,Z3194,(R (R Z5154 u100 100) u120 120)⟩,⟨⟨Z512,(R Z7665 u92 92),Z512,Z512⟩,Z2245,Z3566,Z5576⟩,⟨Z962,(R u113 Z2575 113),Z3874,Z6713⟩,⟨(R Z1311 u30 30),Z2988,(R Z4672 u106 106),Z7023⟩⟩,⟨⟨⟨Z139,(R Z7333 u92 92),Z139,Z139⟩,(R u104 (R u102 Z1964 102) 104),(R u127 Z3248 127),(R (R Z5375 u100 100) u106 106)⟩,⟨⟨(R u76 Z606 76),(R (R Z7702 u30 30) u94 94),(R u76 Z606 76),(R u76 Z606 76)⟩,(R Z2343 u111 111),Z3641,(R (R Z5709 u100 100) u103 103)⟩,⟨Z1046,(R u20 Z2667 20),Z4148,(R Z6820 u92 92)⟩,⟨Z1401,Z3018,(R Z4788 u72 72),(R Z7108 u92 92)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R Z7567 u30 30) u92 92) u94 94),(R u102 Z292 102),(R u102 Z292 102)⟩,Z2138,(R u127 Z3291 127),(R Z5513 u103 103)⟩,⟨⟨Z682,Z7760,Z682,Z682⟩,(R u63 (R u15 Z2417 15) 63),Z3726,(R Z5750 u120 120)⟩,⟨Z1129,(R u102 Z2789 102),Z4452,Z6847⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3091,(R Z4854 u72 72),Z7140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7222 u82 82),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1737 u38 38),(R u63 Z3128 63),Z5086⟩,⟨⟨(R u65 Z450 65),(R Z7643 u92 92),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2212,Z3460,(R (R Z5559 u103 103) u106 106)⟩,⟨⟨(R u15 Z766 15),Z7837,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u113 Z2540 113),Z3847,(R (R Z5851 u106 106) u120 120)⟩,⟨Z1287,(R u113 Z2952 113),(R Z4584 u100 100),Z6929⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7248 u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1834,Z3208,(R Z5176 u106 106)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7679 u92 92),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u112 Z2274 112),Z3596,Z5586⟩,⟨(R Z967 u84 84),(R u113 Z2623 113),Z3880,Z6738⟩,⟨(R (R Z1338 u82 82) u92 92),Z2992,Z4692,(R (R (R Z7042 u30 30) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7341 u92 92),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1989,(R u127 Z3254 127),(R (R Z5394 u103 103) u120 120)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R (R Z7726 u30 30) u94 94),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z2354,Z3670,(R (R Z5714 u100 100) u120 120)⟩,⟨Z1057,(R (R (R Z2698 u84 84) u100 100) u120 120),Z4168,(R Z6828 u92 92)⟩,⟨(R u20 Z1409 20),(R u127 Z3045 127),(R (R Z4816 u72 72) u100 100),(R (R Z7118 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z7587 u30 30) u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,Z2142,(R u127 Z3297 127),Z5520⟩,⟨⟨Z704,Z7766,Z704,Z704⟩,(R u112 (R u104 Z2497 104) 112),Z3741,(R (R (R Z5765 u100 100) u103 103) u120 120)⟩,⟨(R u88 Z1162 88),(R Z2801 u120 120),(R Z4484 u103 103),Z6870⟩,⟨Z1606,Z3096,(R (R (R Z4861 u72 72) u100 100) u106 106),Z7158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7232 u82 82) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1812 u100 100) u103 103),(R u127 Z3153 127),(R Z5107 u103 103)⟩,⟨⟨(R Z483 u12 12),(R Z7649 u92 92),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2229,Z3488,(R Z5565 u103 103)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7845,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2548 49),Z3860,(R (R Z5986 u30 30) u94 94)⟩,⟨Z1292,(R u113 Z2958 113),(R Z4632 u103 103),(R (R Z6983 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7260 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1896 u38 38),(R Z3227 u94 94),(R Z5330 u100 100)⟩,⟨⟨(R u79 Z550 79),(R Z7685 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2295,Z3616,Z5607⟩,⟨(R u20 Z978 20),(R u113 Z2634 113),Z3885,(R Z6759 u82 82)⟩,⟨Z1382,Z3004,(R Z4728 u120 120),(R Z7050 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7351 u30 30) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z2084,(R u127 (R Z3263 u111 111) 127),(R Z5405 u120 120)⟩,⟨⟨(R u15 Z634 15),(R (R Z7731 u30 30) u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u112 (R u102 Z2376 102) 112),Z3686,(R (R Z5729 u103 103) u120 120)⟩,⟨Z1075,(R u49 Z2707 49),Z4188,(R (R Z6835 u30 30) u94 94)⟩,⟨Z1492,(R u127 Z3056 127),(R Z4824 u72 72),(R (R Z7125 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),Z7596,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2146,Z3378,Z5536⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z7784,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u49 Z2524 49),Z3771,(R (R (R Z5771 u100 100) u106 106) u120 120)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R Z2855 u103 103) u120 120),(R Z4516 u100 100),Z6877⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z3108,(R (R (R Z4886 u72 72) u106 106) u120 120),Z7166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7177 u30 30) u82 82) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u113 (R u65 Z1701 65) 113),(R Z3119 u92 92),Z5077⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7634 u30 30) u92 92) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2152,Z3412,(R (R Z5543 u100 100) u103 103)⟩,⟨⟨(R u79 Z747 79),Z7809,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 Z2529 113),Z3823,(R (R Z5780 u100 100) u120 120)⟩,⟨Z1267,(R u49 Z2920 49),(R (R Z4560 u100 100) u103 103),Z6896⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7237 u82 82) u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1821,Z3175,(R Z5141 u106 106)⟩,⟨⟨(R u76 Z497 76),(R Z7659 u92 92),(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z2241 u111 111),Z3510,Z5572⟩,⟨Z917,(R u113 Z2570 113),Z3866,Z6685⟩,⟨Z1303,Z2981,(R Z4656 u106 106),Z6998⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7287 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u104 (R u102 Z1961 102) 104),(R u63 Z3238 63),(R Z5349 u120 120)⟩,⟨⟨(R u76 Z593 76),(R (R Z7694 u30 30) u94 94),(R u76 Z593 76),(R u76 Z593 76)⟩,Z2328,Z3633,(R Z5650 u120 120)⟩,⟨(R u20 Z986 20),Z2664,(R Z4028 u72 72),Z6813⟩,⟨(R u20 Z1396 20),(R Z3015 u106 106),(R (R Z4761 u72 72) u106 106),Z7098⟩⟩,⟨⟨⟨Z258,(R (R (R Z7423 u30 30) u92 92) u94 94),Z258,Z258⟩,(R Z2131 u106 106),(R u63 Z3269 63),(R Z5471 u100 100)⟩,⟨⟨(R u79 Z660 79),Z7755,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u112 (R u102 Z2388 102) 112),Z3719,(R Z5740 u120 120)⟩,⟨(R u88 Z1105 88),(R Z2776 u38 38),(R Z4432 u100 100),Z6843⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3085,(R (R Z4851 u72 72) u103 103),Z7133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7216 u30 30) u82 82) u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1734 u38 38),(R Z3123 u92 92),Z5082⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7640 u30 30) u92 92) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2156,Z3455,(R (R Z5548 u100 100) u120 120)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z7833,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,(R u113 Z2533 113),Z3830,(R (R (R Z5820 u103 103) u106 106) u120 120)⟩,⟨Z1283,(R u113 Z2943 113),(R (R Z4577 u100 100) u120 120),(R Z6912 u82 82)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z7245 u30 30) u82 82) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1828,Z3198,(R Z5156 u100 100)⟩,⟨⟨(R u15 Z524 15),(R Z7674 u92 92),(R u15 Z524 15),(R u15 Z524 15)⟩,Z2250,Z3575,(R Z5578 u120 120)⟩,⟨(R Z964 u84 84),(R u49 Z2598 49),Z3875,(R Z6714 u82 82)⟩,⟨Z1324,Z2989,Z4676,Z7028⟩⟩,⟨⟨⟨Z141,(R Z7335 u92 92),Z141,Z141⟩,(R u104 (R u102 Z1965 102) 104),(R u127 Z3249 127),(R Z5376 u100 100)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R Z7704 u30 30) u94 94),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R Z2345 u111 111),Z3654,(R (R Z5710 u100 100) u106 106)⟩,⟨Z1051,(R (R Z2694 u100 100) u120 120),(R Z4152 u100 100),(R Z6824 u92 92)⟩,⟨(R u20 Z1403 20),(R u63 Z3024 63),(R (R Z4796 u72 72) u120 120),(R Z7114 u92 92)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z7578 u30 30) u94 94),(R u102 Z293 102),(R u102 Z293 102)⟩,Z2139,(R u127 (R u112 Z3293 112) 127),(R Z5514 u106 106)⟩,⟨⟨Z689,Z7762,Z689,Z689⟩,(R u63 (R u15 Z2420 15) 63),Z3733,(R Z5751 u120 120)⟩,⟨(R u88 Z1156 88),(R u102 Z2796 102),(R Z4460 u120 120),Z6851⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3092,(R (R Z4856 u72 72) u120 120),Z7141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z7227 u30 30) u82 82) u92 92) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1762 u100 100) u106 106),(R u63 Z3140 63),Z5087⟩,⟨⟨(R u65 Z452 65),(R Z7646 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2214,Z3462,(R Z5561 u103 103)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7839,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2542 49),Z3848,(R Z5854 u120 120)⟩,⟨Z1288,(R u113 Z2953 113),(R Z4588 u100 100),(R (R (R Z6971 u30 30) u92 92) u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7252 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1838,Z3209,(R Z5177 u106 106)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z7682 u92 92),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u112 (R u76 Z2275 76) 112),Z3613,(R Z5598 u100 100)⟩,⟨(R u20 Z972 20),(R u113 Z2624 113),Z3881,Z6742⟩,⟨(R (R Z1339 u82 82) u94 94),Z2995,(R Z4700 u120 120),(R Z7043 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7342 u92 92),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z2001 u40 40),(R u127 Z3256 127),(R Z5397 u106 106)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R (R Z7727 u30 30) u94 94),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,Z2355,Z3680,(R Z5715 u100 100)⟩,⟨Z1058,(R (R (R Z2699 u84 84) u100 100) u120 120),Z4172,(R (R Z6829 u30 30) u94 94)⟩,⟨(R u20 Z1412 20),(R u127 Z3049 127),(R (R Z4818 u72 72) u103 103),(R (R Z7119 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z7588,(R u79 Z343 79),(R u79 Z343 79)⟩,Z2143,(R u127 (R u112 Z3300 112) 127),(R Z5532 u100 100)⟩,⟨⟨Z715,Z7767,Z715,Z715⟩,(R u112 (R (R Z2503 u80 80) u111 111) 112),Z3756,(R (R Z5766 u100 100) u103 103)⟩,⟨Z1181,Z2806,(R Z4488 u106 106),Z6871⟩,⟨(R (R Z1627 u24 24) u30 30),Z3099,(R (R (R Z4865 u72 72) u100 100) u120 120),Z7159⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7233 u82 82) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1813 u100 100) u103 103),(R u127 Z3154 127),(R Z5112 u120 120)⟩,⟨⟨Z484,(R Z7651 u92 92),Z484,Z484⟩,(R Z2236 u111 111),Z3491,(R Z5566 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7847,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 Z2550 49),Z3861,(R (R Z6186 u82 82) u92 92)⟩,⟨Z1296,Z2965,(R (R Z4640 u103 103) u120 120),(R (R Z6986 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7262 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1923 u103 103),(R Z3228 u94 94),(R Z5332 u103 103)⟩,⟨⟨(R u79 Z551 79),(R Z7686 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2300,Z3617,(R (R Z5614 u100 100) u120 120)⟩,⟨(R u20 Z979 20),(R u113 Z2635 113),Z3886,(R Z6763 u82 82)⟩,⟨(R Z1389 u92 92),Z3006,Z4732,(R Z7056 u92 92)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7359,(R u65 Z239 65),(R u65 Z239 65)⟩,Z2107,Z3264,Z5406⟩,⟨⟨(R u79 Z646 79),Z7736,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u112 Z2377 112),Z3688,(R Z5732 u106 106)⟩,⟨Z1076,(R u113 Z2727 113),(R Z4274 u100 100),(R (R Z6836 u30 30) u94 94)⟩,⟨Z1493,(R u127 Z3057 127),(R Z4825 u72 72),(R (R Z7127 u30 30) u94 94)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),Z7600,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2148,Z3392,Z5537⟩,⟨⟨(R u15 Z728 15),Z7788,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u113 Z2525 113),Z3774,(R (R Z5772 u100 100) u106 106)⟩,⟨Z1235,(R (R Z2882 u24 24) u40 40),(R Z4524 u103 103),Z6878⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3109,(R (R Z4887 u72 72) u106 106),Z7167⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13333 ok13333)
