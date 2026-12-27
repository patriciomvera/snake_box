import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s28276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9150422825756193669166) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 134153237332072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104933028069) (lf 1098969576329019430) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 92368641532036) (lf 13826023502) (lf 92368641532036) (lf 92368641532036)) (node (lf 1548429) (lf 136353267253326) (lf 1548429) (lf 1548429)) (node (lf 8781650092016033906830) (lf 7231952413996934955016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792364093) (lf 107759119401008) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 114908697043081) (lf 864770298930003984) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 828743701672427540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 7231952416195958210572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 846777891995222072) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 95667980976156) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 860290895269298232) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449976939) (lf 7674728321559367811092) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 8117513256112264724548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 873778601320824964) (lf 3383707) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 864791188308672564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237857751449608) (lf 666607514862911496) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16577781975) (lf 7305793452179133595690) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 783705503086870544) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 860264503768612872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 7748515291257270468616) (lf 133605361377491) (lf 133605361377491)) (node (lf 1139548161054572732) (lf 114356457701424) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161191059) (lf 85765396856856) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 105014501376038) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297944732) (lf 936825695286984716) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375385) (lf 8117477220718175928376) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 117658213859356) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 103361341546556) (lf 12685107357) (lf 12685107357)) (node (lf 7449731119) (lf 936830093333495828) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 936857581124190278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 138551552344088) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 138546787287092) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027415749) (lf 6936723444023752441864) (lf 14027415749) (lf 14027415749)) (node (lf 141303956283577) (lf 936846584397054000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187981) (lf 9297861653864642740240) (lf 1187981) (lf 1187981)) (node (lf 102816619585683) (lf 990866691188293640) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 8117513223126915891208) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105567) (lf 6936804531906789441586) (lf 2105567) (lf 2105567))) (node (node (lf 46732801187861) (lf 100059182432280) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 93465736896554) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 846758097833033748) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 7748515319844572790844) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 100066832859176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 990900776048754758) (lf 1581121) (lf 1581121)) (node (lf 13577380159482921353264) (lf 1098959680724369428) (lf 13577380159482921353264) (lf 13577380159482921353264)) (node (lf 3490127) (lf 118761215295568) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 1597492) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 12482936890) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 882780298319101960) (lf 1695823) (lf 1695823)) (node (lf 16980599027) (lf 1098979471933243440) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 9297942718657935556624) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 891789698409218060) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061472918) (lf 6789068428839538032652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056833) (lf 7674737345251296985138) (lf 1056833) (lf 1056833))) (node (node (lf 5838921751) (lf 688152) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 6979838000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 801722104512135188) (lf 16443547845) (lf 16443547845)) (node (lf 3211569) (lf 990895279094595644) (lf 3211569) (lf 3211569))) (node (node (lf 1564833) (lf 138549740404776) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 114356457824336) (lf 614467) (lf 614467)) (node (lf 16309182643) (lf 7305793449980110340134) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 134154915053672) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 319523) (lf 9150449847353957941294) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 5460866824533992112136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355885498596) (lf 891806189405732906) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 2885787659) (lf 688195) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060967) (lf 14630469716) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465169) (lf 828737105475076104) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792886373586534460) (lf 118760543928368) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674566190327676371080) (lf 9298023783451228373008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 909808494965243924) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 7231970430594467725324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 7674728341350577111096) (lf 3260685) (lf 3260685))) (node (node (lf 10537361547) (lf 864776894657495068) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 101162049855544) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943819) (lf 882786897804951572) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 990910678431400004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 1135007169977434164) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 7231790284410349322248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 882798992701292586) (lf 2039929) (lf 2039929))) (node (node (lf 1206973497100812292) (lf 864770297587499024) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719377) (lf 860280996443275272) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970954113218) (lf 882780301003620360) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056879) (lf 115455700910128) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 10469212184) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 105014769352746) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 990868890815528972) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 8117513249515194957880) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 9298275991627431346204) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 936856481008582724) (lf 16980123837) (lf 16980123837)) (node (lf 16040911023) (lf 8117513229723985657876) (lf 16040911023) (lf 16040911023)) (node (lf 3424585) (lf 990910678565617734) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 16912449588) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 8117315064743311228936) (lf 13624713357) (lf 13624713357)) (node (lf 1153058410315284664) (lf 97863514603568) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 7084306408210998558736) (lf 1171471) (lf 1171471)) (node (lf 102266796662930) (lf 74774039224328) (lf 102266796662930) (lf 102266796662930)) (node (lf 12618104422856248672278) (lf 990910674404868104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056383) (lf 828760195219259442) (lf 2056383) (lf 2056383))) (node (node (lf 83418980840614172431630340) (lf 136347495333912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136902151184567) (lf 105015977410608) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 936830091722620948) (lf 1892547) (lf 1892547)) (node (lf 3424553) (lf 882808888305942588) (lf 3424553) (lf 3424553))) (node (node (lf 270351) (lf 102265856147496) (lf 270351) (lf 270351)) (node (lf 96718788228421268288176160) (lf 108858899685446) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852679251) (lf 882796790993518630) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 114356457898064) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751537157) (lf 927848737836482614) (lf 2751537157) (lf 2751537157)) (node (lf 10994736881380117200906) (lf 9298276008120105762874) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858300615) (lf 945830694041813000) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315739) (lf 945859281344233520) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175854093) (lf 927820693310439440) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716799950966136882) (lf 118756651819020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16644776150) (lf 9002677717688710758412) (lf 16644776150) (lf 16644776150)) (node (lf 141304157634752) (lf 945853785262669874) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 14429642887) (lf 16643981336) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 7248535600) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047274535) (lf 7674674278363839266836) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 7453376426261984362564) (lf 3375413) (lf 3375413))) (node (node (lf 1826971) (lf 864786790262145070) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 115455969452114) (lf 1663171) (lf 1663171)) (node (lf 68727329415221) (lf 891803992664358950) (lf 68727329415221) (lf 68727329415221)) (node (lf 3309933) (lf 134148204101736) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1876137) (lf 1116988373153251374) (lf 1876137) (lf 1876137)) (node (lf 7047094343) (lf 6936606350433440595976) (lf 7047094343) (lf 7047094343)) (node (lf 8121147447) (lf 118758664699946) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 14362894422) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 136353804124246) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 7748479262460251439112) (lf 50033618231379) (lf 50033618231379)) (node (lf 141304224719069) (lf 1098987168514752560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1204243) (lf 1134986279256752144) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 990873288258060308) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 7748515293456293724172) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408145) (lf 882806689014251576) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 7084369465202851627036) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 882808887433527356) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 972886381095862292) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 990899677141106756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 927847081589604404) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 7748299118475156291592) (lf 14698537163) (lf 14698537163)) (node (lf 13872528070710259515448) (lf 9002956957358282653738) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731940491) (lf 1134986279256260624) (lf 9731940491) (lf 9731940491)) (node (lf 4362477585) (lf 860290892048072712) (lf 4362477585) (lf 4362477585)) (node (lf 51132995625029) (lf 891787499989942280) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007711) (lf 14496399408) (lf 1007711) (lf 1007711))) (node (node (lf 29138736029715) (lf 92364614205464) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953542185) (lf 882810541734133802) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 747678905225494548) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 990893080339775544) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 95668786282536) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 107764958167108) (lf 532543) (lf 532543)) (node (lf 7449944113) (lf 118757188763668) (lf 7449944113) (lf 7449944113)) (node (lf 3195211) (lf 1098987168515031110) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 9150449851752004452406) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832771213) (lf 765686706665242632) (lf 14832771213) (lf 14832771213)) (node (lf 1153058410180837560) (lf 882806686598234160) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5301739535) (lf 9297915697060171284496) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 747674510333100044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748119) (lf 990866691792273416) (lf 119311441748119) (lf 119311441748119)) (node (lf 1958079) (lf 972880885550907442) (lf 1958079) (lf 1958079))) (node (node (lf 85771907383428) (lf 12214255640) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 111057050353712) (lf 136352328261814) (lf 136352328261814)) (node (lf 1089999768121016514) (lf 81370840170516) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244331) (lf 909830485801779260) (lf 3244331) (lf 3244331))) (node (node (lf 778267) (lf 9298023796645367906344) (lf 778267) (lf 778267)) (node (lf 869299194305118368) (lf 990902975072010314) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577896691) (lf 118758396264486) (lf 16577896691) (lf 16577896691)) (node (lf 3539291) (lf 118761349546066) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2751668233) (lf 1116999922186387510) (lf 2751668233) (lf 2751668233)) (node (lf 12550758539) (lf 1135012667535818816) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 74774038839304) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846119099) (lf 103361341259824) (lf 16846119099) (lf 16846119099))) (node (node (lf 44533509398537) (lf 7084369458605781860368) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 105012756578316) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 846753699786522636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 1098997068280528946) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 6862945485923151052828) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 860290894866645042) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 828743702544842772) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 891820485607211076) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627507527822) (lf 1135002771930906670) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 14967046248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727329169461) (lf 945847188192903206) (lf 68727329169461) (lf 68727329169461)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 136351119769646) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383241) (lf 8117197971152999383048) (lf 5436383241) (lf 5436383241)) (node (lf 16712130775) (lf 7748434245155675324458) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476885643) (lf 16913031292) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 138555109113976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 846751503984590856) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153060609606975708) (lf 945870276460675120) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 136349106503696) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 81371108990996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 882782500026875916) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 972886383511781432) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696718364) (lf 118759873044540) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1639378441399517284) (lf 9002920916466635718676) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178821) (lf 1098986069003403332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 113262784528408) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981128999046) (lf 1116998268757737524) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504331) (lf 666607518889443336) (lf 14698504331) (lf 14698504331)) (node (lf 136905775554777) (lf 1098971775352274986) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731940485) (lf 6862891436130552741904) (lf 9731940485) (lf 9731940485)) (node (lf 32439150206995) (lf 909801897895477256) (lf 32439150206995) (lf 32439150206995)) (node (lf 46734814781461) (lf 936823496263729160) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138689183988937637950) (lf 1098999263142838320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190542357) (lf 819750793317302296) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119913) (lf 118758665084970) (lf 66524279119913) (lf 66524279119913)) (node (lf 876611) (lf 7231889370199221420052) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 1098979471933669432) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 11274715176) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 1098986074036666436) (lf 1581247) (lf 1581247)) (node (lf 7315529777) (lf 990873289130475540) (lf 7315529777) (lf 7315529777)) (node (lf 3342667) (lf 8117513262709334491216) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 11677491246) (lf 11208417415) (lf 11208417415)) (node (lf 11342766217) (lf 119858981978166) (lf 11342766217) (lf 11342766217)) (node (lf 114362766885004) (lf 765686710423339016) (lf 114362766885004) (lf 114362766885004)) (node (lf 8389615707) (lf 118759604289584) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 7084333429808762830864) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834773) (lf 860288693293219852) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1098953083654569992) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056893) (lf 7674728338052042227762) (lf 1056893) (lf 1056893))) (node (node (lf 10470203524) (lf 12885426200) (lf 10470203524) (lf 10470203524)) (node (lf 33539064487979) (lf 14496292912) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 6936777493816350752788) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 9002956967253887303740) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 1134999473396285480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 945870277333106768) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577880275) (lf 7748434242956652068902) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 1098993765584797778) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 13087752250) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422538) (lf 138551351017536) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125297862) (lf 7748434226463977652232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926889492541) (lf 936856480001851440) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 82209907429036952849055752) (lf 7084387473004291375120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424767508519) (lf 105013292957716) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439131) (lf 118756651433996) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 7231970454783723536440) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598984) (lf 9297915703657241051164) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 118759201955890) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860263) (lf 846758100785922068) (lf 860263) (lf 860263)) (node (lf 3326265) (lf 936856481612562500) (lf 3326265) (lf 3326265))) (node (node (lf 4362346525) (lf 9150404811357684154414) (lf 4362346525) (lf 4362346525)) (node (lf 6912860231) (lf 120953259155548) (lf 6912860231) (lf 6912860231)) (node (lf 112434528969722038816768052) (lf 1098997067475222566) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 9297996778346138517550) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 134148204068959) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1135043461982863588) (lf 828755793683021866) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1138699) (lf 1117005970372755534) (lf 1138699) (lf 1138699)) (node (lf 12617859212) (lf 138552290541646) (lf 12617859212) (lf 12617859212)) (node (lf 1712209) (lf 7305739390291907379208) (lf 1712209) (lf 1712209)) (node (lf 114852675792889672658288700) (lf 107759387836464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114909770817677) (lf 8043645186436697161744) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407757334) (lf 860290892853379092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 7674674273965792755724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326217) (lf 846777892263657528) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 9150368772665060474908) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026781) (lf 882806688410271800) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 7748515297854340235284) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 945863680867319876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 100061195714612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477237857751433224) (lf 6567707497755597504520) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16577781943) (lf 972885283060613162) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559947) (lf 79168327057424) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288719401) (lf 630578720997998600) (lf 3288719401) (lf 3288719401)) (node (lf 120410953375891) (lf 972885280778911752) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153060609204125884) (lf 1098992666072973360) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12013723795) (lf 819740897712504856) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 91266445205542) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 936825695555420172) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 909828286778523704) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 119857237147676) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091067) (lf 1098983325056270396) (lf 16980091067) (lf 16980091067)) (node (lf 16040943823) (lf 936830093601931284) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 936857581392625734) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 878301993364799516) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 14362001460) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832771275) (lf 7231871349203642138632) (lf 14832771275) (lf 14832771275)) (node (lf 136905641107641) (lf 945853783786012720) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537246853) (lf 6420223621556246741008) (lf 10537246853) (lf 10537246853)) (node (lf 133603213631667) (lf 105012488110088) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 945830695518486536) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105535) (lf 7231952437086679138354) (lf 2105535) (lf 2105535))) (node (node (lf 83417800140907063963435012) (lf 105557411659800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 1098983323848310826) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 882786895388868628) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 972885284268572732) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 7084387486198430908456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222010417) (lf 108864469794886) (lf 35738222010417) (lf 35738222010417)) (node (lf 13577380159482652917808) (lf 765703203097755686) (lf 13577380159482652917808) (lf 13577380159482652917808)) (node (lf 3162451) (lf 118761215328336) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 138546787147828) (lf 13745036271623) (lf 13745036271623)) (node (lf 32438747488267) (lf 117660227125306) (lf 32438747488267) (lf 32438747488267)) (node (lf 43435743043599) (lf 891787497708060680) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980599019) (lf 882808885621522480) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 819734300642934800) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 909804096918732812) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050873) (lf 891810589734125618) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159251) (lf 136347495596056) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 12818645040) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2007269) (lf 9002812830075578630164) (lf 2007269) (lf 2007269)) (node (lf 3244337) (lf 103361341620284) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 9298275998224501112872) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 118761349439570) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 8117450189224807006246) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178861) (lf 134154915053676) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9298023799943902789678) (lf 352291) (lf 352291)) (node (lf 5436399685) (lf 6124949611188743929864) (lf 5436399685) (lf 5436399685)) (node (lf 138554908754148) (lf 909820588183650346) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033271307) (lf 1597524) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 16643981396) (lf 61026049810471) (lf 61026049810471)) (node (lf 663569) (lf 7231970428395444469768) (lf 663569) (lf 663569)) (node (lf 139105067245789) (lf 990900775847247920) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 936828446616682632) (lf 113259361976336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 936830092729516052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 972880883000770572) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 7748515317645549535288) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 85767544537116) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 105015709368376) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 882786898073387028) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 118760409989188) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 107214597963811) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 864793387331960884) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328513094792527882) (lf 7305577260705321746440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528306077753) (lf 891806191687614506) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1206980094371930122) (lf 79170474541072) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737416572945) (lf 765686709819359240) (lf 35737416572945) (lf 35737416572945)) (node (lf 981902380672499858) (lf 9002893888271801679880) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056863) (lf 1098993765584617520) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 783718697226534936) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 860285396771553322) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 990868891083964428) (lf 1827035) (lf 1827035)) (node (lf 3522841) (lf 9002956965054864048184) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 783718697629237288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 945863680263340100) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040714415) (lf 945837292588253204) (lf 16040714415) (lf 16040714415)) (node (lf 3490121) (lf 118760544206918) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 102266795671606) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832722061) (lf 747672311913824264) (lf 14832722061) (lf 14832722061)) (node (lf 9445854497302812229816) (lf 97863783039024) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1140973579) (lf 756683907872915472) (lf 1140973579) (lf 1140973579)) (node (lf 133053390700723) (lf 1098983321566609416) (lf 133053390700723) (lf 133053390700723)) (node (lf 12618104422856248573974) (lf 118756383457288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023663) (lf 9002839868166017318962) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840616371454885892) (lf 138546787024920) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136901614297257) (lf 107764957872176) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 945837291111579668) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 9002893916859104002108) (lf 3457321) (lf 3457321))) (node (node (lf 778273) (lf 864783493069537320) (lf 778273) (lf 778273)) (node (lf 96718788228421268019740704) (lf 936859779543466058) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852679219) (lf 891803990382477350) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 1098992666073170000) (lf 3424599) (lf 3424599)))) (node (node (node (lf 22541666230281) (lf 107214598209590) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550791339) (lf 113262583201856) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967755) (lf 118756382998536) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315707) (lf 118759872757808) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854089) (lf 79170474770448) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 990868890211549196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2031833) (lf 747674507178983436) (lf 2031833) (lf 2031833)) (node (lf 3162371) (lf 945853785531105330) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 16912449560) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 134153237332016) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 7748461254658811691028) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 7674737355146901635140) (lf 3391797) (lf 3391797))) (node (node (lf 1237135) (lf 927837185984856110) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 120960775348316) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 909818391173873702) (lf 68727597867093) (lf 68727597867093)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 1876101) (lf 1135002771931168814) (lf 1876101) (lf 1876101)) (node (lf 5436399625) (lf 7231754255613330292744) (lf 5436399625) (lf 5436399625)) (node (lf 7986667575) (lf 990885382684278826) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 14631329882) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 138552827412566) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026200147) (lf 972880882732335112) (lf 63228026200147) (lf 63228026200147)) (node (lf 141304224719037) (lf 118760812396592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1812111379) (lf 117657408552976) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 105013293416468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 972885281047347212) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440913) (lf 882806689282687032) (lf 3440913) (lf 3440913))) (node (node (lf 12550627467) (lf 102265050841116) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 909830485197799484) (lf 68723570810909) (lf 68723570810909)) (node (lf 1126030764498567338) (lf 891794097059708948) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506497) (lf 990899677409542212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 13086654488) (lf 10000343173) (lf 10000343173)) (node (lf 819750800968704134) (lf 105558753935412) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15772278987) (lf 972858892499451912) (lf 15772278987) (lf 15772278987)) (node (lf 13872496543863466164280) (lf 118758665158698) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537246859) (lf 6198808649475800924176) (lf 10537246859) (lf 10537246859)) (node (lf 11215908654132681310224) (lf 882780300131205128) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045651) (lf 891787500258377736) (lf 64327672045651) (lf 64327672045651)) (node (lf 974959) (lf 134154915053616) (lf 974959) (lf 974959))) (node (node (lf 46730922074131) (lf 11274616856) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953542169) (lf 882798991828877354) (lf 35737953542169) (lf 35737953542169)) (node (lf 876647) (lf 972868788909555732) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 9003002001051137835064) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 837761893560385576) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 107759119622212) (lf 516155) (lf 516155)) (node (lf 7315726417) (lf 118757188796436) (lf 7315726417) (lf 7315726417)) (node (lf 3244363) (lf 1098987168515063878) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 107214061076526) (lf 13355786375) (lf 13355786375)) (node (lf 10920724719606218145800) (lf 113261912113206) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832672909) (lf 7231889363602151653384) (lf 14832672909) (lf 14832672909)) (node (lf 2056315) (lf 891813885987192880) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 783705503489703952) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 860280996711710732) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 990866692060708872) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445859000902036996286) (lf 846774593460338738) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10470203538) (lf 1116992771199516696) (lf 10470203538) (lf 10470203538)) (node (lf 136351858475176) (lf 114355585286192) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876069) (lf 81371108605972) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 936852083566051388) (lf 3309867) (lf 3309867))) (node (node (lf 188431) (lf 113260972589096) (lf 188431) (lf 188431)) (node (lf 1153027620231151800) (lf 111063493050442) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846332147) (lf 91266444820518) (lf 16846332147) (lf 16846332147)) (node (lf 3178845) (lf 1098997070428012626) (lf 3178845) (lf 3178845)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014320695902262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772115115) (lf 117660629778496) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 1098953083654111240) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298289549712696230074) (lf 1098981670956531760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429028706310520840) (lf 819734302656217104) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772796951) (lf 76973062479884) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 882782497342357516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 97863783481394) (lf 3227907) (lf 3227907))) (node (node (lf 10330320810210796666888) (lf 7084306414808068325404) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 882810542271004722) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 9002839851673342902292) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 9002902928456405270596) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 7084369475098456277038) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 14497079404) (lf 125357547602052) (lf 125357547602052)) (node (lf 112434676557187077582389332) (lf 9002956955159259398182) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 138550143057966) (lf 56628003282983) (lf 56628003282983)) (node (lf 7046995977) (lf 630578721601978376) (lf 7046995977) (lf 7046995977)) (node (lf 16712130743) (lf 7674674290458467172394) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 1135043458626453624) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 105013293342740) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 9002857859474782650376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153060609606975676) (lf 118761215098928) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1098983322371915796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 9002893890470824935436) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 891813888269008952) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 113260167282716) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559227) (lf 103361072848956) (lf 12953559227) (lf 12953559227)) (node (lf 1957999) (lf 7748569341049868779540) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1098986069003436100) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 117660831105048) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 1135012667535654964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772246155) (lf 9002677715489687502856) (lf 15772246155) (lf 15772246155)) (node (lf 136905775554745) (lf 828760191729549360) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940485) (lf 7084252365015470014480) (lf 9731940485) (lf 9731940485)) (node (lf 63225878454323) (lf 936823495659749384) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158293) (lf 936823496532164616) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105595) (lf 7248609328) (lf 2105595) (lf 2105595))) (node (node (lf 29138736029701) (lf 864786790262095896) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279119897) (lf 105014769811498) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 972870987932844052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 7305793462074738245692) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730837) (lf 1134999473396023336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 909835982755938374) (lf 1564859) (lf 1564859)) (node (lf 7047094321) (lf 9003001981259928535060) (lf 7047094321) (lf 7047094321)) (node (lf 3359055) (lf 945870277937086544) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 107214597963828) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 136351656640566) (lf 101716168335497) (lf 101716168335497)) (node (lf 120960239353996) (lf 801715503818473480) (lf 120960239353996) (lf 120960239353996)) (node (lf 8389615675) (lf 990893079265738800) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 783705505637187600) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 846753702135431180) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571270) (lf 1098953083654602760) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067521) (lf 972885283597484082) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237015) (lf 1116998268757737496) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 14967046192) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852630117) (lf 7231925398996240449556) (lf 7852630117) (lf 7852630117)) (node (lf 3440943) (lf 990910677894529084) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 117659019165736) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 118761215221840) (lf 1597507) (lf 1597507)) (node (lf 16577880243) (lf 972878685722312742) (lf 16577880243) (lf 16577880243)) (node (lf 3514795) (lf 120960775422044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 1116999922454822970) (lf 79174032212100) (lf 79174032212100)) (node (lf 1548459) (lf 13825114190) (lf 1548459) (lf 1548459)) (node (lf 8191291231262545068174) (lf 972875385174114312) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329366109) (lf 945863679390810160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 114908697059469) (lf 837748701165731856) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 81370236190740) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733373595) (lf 990868890009862156) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 7674692312553558081592) (lf 3318163) (lf 3318163))) (node (node (lf 10330428900450345582600) (lf 783712100559470620) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 105015306682418) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 991337) (lf 846758101054357524) (lf 991337) (lf 991337)) (node (lf 3359035) (lf 936856481880997956) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 7084387489496965791790) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 120953527591004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 112434676543674628493180980) (lf 990883184466690086) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3309941))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 12953329809) (lf 864786791604420654) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 134153237332076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135043461982863588) (lf 846770192460939306) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1006739467) (lf 1135020368882270286) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 981902372551442516) (lf 1433647) (lf 1433647)) (node (lf 663631) (lf 7674674271766769500168) (lf 663631) (lf 663631)) (node (lf 114852675792889672121417788) (lf 1098986069003108400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 114909770817673) (lf 105562780467216) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957927) (lf 882786897200971796) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 8117396131735627300876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 9002857885863061717048) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 9297942725255005323292) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 891813887665029176) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 972885281584218132) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 945863681135755332) (lf 3277117) (lf 3277117)))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 12214255668) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 6789068426640514777096) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 8117450191423830261802) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559941) (lf 819734300642705424) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416622097) (lf 666607518017028104) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092909203) (lf 8117450172732132589576) (lf 133605092909203) (lf 133605092909203)) (node (lf 1056891) (lf 118761349333040) (lf 1056891) (lf 1056891))) (node (node (lf 14161207443) (lf 864776894657298456) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 105014501408806) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 9002956940865608237068) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 936849884542795832) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 136349911810076) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 891820484734795844) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943791) (lf 9002947938064399990804) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 9002947965552190685254) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 878304192388087836) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 14630469684) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027415693) (lf 7748380183268449107976) (lf 14027415693) (lf 14027415693)) (node (lf 141303956054201) (lf 118759201587248) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1155205) (lf 756683905725431824) (lf 1155205) (lf 1155205)) (node (lf 133602945163411) (lf 74773770788872) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 945830695786921992) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 7748461271151486107698) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 5637570584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94300641436780481642561560) (lf 105015306240048) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1925351) (lf 891794094777827348) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 8117450201319434911804) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615890572) (lf 837761895305265192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96716463925156082222497824) (lf 108858631249990) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13577380158383141290032) (lf 828753594659766310) (lf 13577380158383141290032) (lf 13577380158383141290032)) (node (lf 3227987) (lf 1098997070293794896) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1140924423) (lf 138551552344116) (lf 1140924423) (lf 1140924423)) (node (lf 10994520702000933650442) (lf 119859250413626) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929465414) (lf 909801896485978120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980599003) (lf 909830483788398640) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 837748699420852240) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 936825694683004940) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777878) (lf 7748299120674179547148) (lf 1777878) (lf 1777878)) (node (lf 17249050817) (lf 936846586007912498) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 14362001432) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 6980100144) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876165) (lf 6936804515414115024916) (lf 1876165) (lf 1876165)) (node (lf 3162419) (lf 1098981670956892220) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 819750793317351470) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 990907373118521426) (lf 1614019) (lf 1614019)) (node (lf 2007157) (lf 882796793409601574) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 1098999263142936668) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 113261375242286) (lf 417827) (lf 417827)) (node (lf 7047012421) (lf 630578717843881992) (lf 7047012421) (lf 7047012421)) (node (lf 138555110105316) (lf 936842186350526506) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5033517067) (lf 136352529055828) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 16912449620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 7305757404690416893960) (lf 14027448465) (lf 14027448465)) (node (lf 139105067245757) (lf 108858631045168) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 936836693155233932) (lf 9664364560) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669479) (lf 945837291984273428) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 846753702739410956) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326221) (lf 972885284000137272) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 10469408796) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 1098983324787834936) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250187) (lf 9002893894868871446548) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 118760410021956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 107212047810576) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 12482723892) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 7453151213295266594824) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13872528070710259515496) (lf 936842187961401386) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1206980094170578948) (lf 9663873040) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362477609) (lf 105012487651336) (lf 4362477609) (lf 4362477609)) (node (lf 1089988771729391762) (lf 7674737322161552801800) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007735) (lf 120960775323696) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 92362466721816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 860288695306485802) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 1098955282677825548) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 118759604682808) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 7084333443002902364200) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 118760409915460) (lf 16980091037) (lf 16980091037)) (node (lf 1076488969238724782) (lf 9002956945263654748180) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539273) (lf 118760544239686) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9597689991) (lf 107213658423336) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 864791189650931766) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832771269) (lf 747672312182259720) (lf 14832771269) (lf 14832771269)) (node (lf 1121531563521802424) (lf 1098976173398310960) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140973575) (lf 92368640737296) (lf 1140973575) (lf 1140973575)) (node (lf 133053122240658) (lf 860268902083624972) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311441748167) (lf 118756383490056) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023615) (lf 7231970451485188653106) (lf 2023615) (lf 2023615))) (node (node (lf 83418980840616371656237060) (lf 864791188308672536) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136902151184553) (lf 107758515421232) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925315) (lf 118757188304916) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 7674737350748855124028) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 105564391079976) (lf 221207) (lf 221207)) (node (lf 106115557171361) (lf 945866978798223434) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986896947) (lf 936839987327270950) (lf 7986896947) (lf 7986896947)) (node (lf 3359067) (lf 1098992666073202768) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677860873) (lf 963877534855512118) (lf 1677860873) (lf 1677860873)) (node (lf 11745452171) (lf 12885590080) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 990866690986606600) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250203) (lf 990895278289027120) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175837705) (lf 9664102416) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716799950966136852) (lf 105012756545548) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1794139) (lf 747674510937079820) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 990910677223440434) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 6420223628153316507676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 134148203995184) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 8117396136133673811988) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 972886384317087812) (lf 3424565) (lf 3424565))) (node (node (lf 1564823) (lf 95663149187118) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 14497079400) (lf 1613893) (lf 1613893)) (node (lf 68727597867061) (lf 936839988938145830) (lf 68727597867061) (lf 68727597867061)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 15302197380) (lf 119858445107246) (lf 15302197380) (lf 15302197380)) (node (lf 7047012361) (lf 7305541231908302716936) (lf 7047012361) (lf 7047012361)) (node (lf 16712130803) (lf 93465468076074) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 1135026965952036954) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 136354072559706) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033483997203) (lf 8117414143935113560072) (lf 50033483997203) (lf 50033483997203)) (node (lf 141304224522429) (lf 990902974870536240) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3422724115) (lf 119856431841296) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 81370840555540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716436) (lf 8117450174931155845132) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3457297) (lf 9002893914660080746552) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 9150422815860589019164) (lf 14698111115) (lf 14698111115)) (node (lf 11658630518499585720348) (lf 936852082962071612) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8389501035) (lf 972888580119150612) (lf 8389501035) (lf 8389501035)) (node (lf 3522881) (lf 9003002007648207601732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122437) (lf 107214597963800) (lf 1122437) (lf 1122437)) (node (lf 1035927981531660455) (lf 963875879145439284) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13893197963) (lf 8117233999950018412552) (lf 13893197963) (lf 13893197963)) (node (lf 13872528070710259417144) (lf 1098997067743658026) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1155211) (lf 6420169578360718196752) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 891817738707189768) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 9002902895471056437256) (lf 51132995624981) (lf 51132995624981)) (node (lf 974943) (lf 120953259130928) (lf 974943) (lf 974943))) (node (node (lf 29139004465171) (lf 1116985074618007576) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023605) (lf 936842187357421610) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 747678908983590932) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 101162318364728) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 864783491727261736) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 107764958199876) (lf 516151) (lf 516151)) (node (lf 7315726385) (lf 1098997066267262996) (lf 7315726385) (lf 7315726385)) (node (lf 3260747) (lf 118760812642378) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 878301994572759086) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 12214501430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120960239354052) (lf 7305676339897124077576) (lf 120960239354052) (lf 120960239354052)) (node (lf 8389615731) (lf 936849882931986480) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956875) (lf 6715398548333900709904) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 105012756086796) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 9003001974662858768392) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105473) (lf 9002857882564526833714) (lf 2105473) (lf 2105473))) (node (node (lf 10000416900) (lf 12482723864) (lf 10000416900) (lf 10000416900)) (node (lf 136352328261800) (lf 115461539381296) (lf 136352328261800) (lf 136352328261800)) (node (lf 7315726437) (lf 1098959680723877908) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 936852083834486844) (lf 3326251) (lf 3326251))) (node (node (lf 778263) (lf 11274977320) (lf 778263) (lf 778263)) (node (lf 9445602264933595545760) (lf 111057654505546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443662547) (lf 1098969576328527910) (lf 16443662547) (lf 16443662547)) (node (lf 3244381) (lf 990907373722501202) (lf 3244381) (lf 3244381)))) (node (node (node (lf 92918464454791) (lf 107214866645050) (lf 92918464454791) (lf 92918464454791)) (node (lf 15771984011) (lf 119859653066816) (lf 15771984011) (lf 15771984011)) (node (lf 113813078204559) (lf 7231925392399170682888) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 891820483057057840) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 100065222246416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424767508531) (lf 1098983321835044876) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439179) (lf 891789696731316236) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 1098976173398753330) (lf 3260675) (lf 3260675))) (node (node (lf 10330428900450345598996) (lf 756690504942682140) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 936846585403932722) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 7231970434992514236436) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 909834884116725828) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 819750795330633774) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 14496399455) (lf 1630279) (lf 1630279)) (node (lf 112434676557187077582389300) (lf 118758396723238) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 9298276001523035996206) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094281) (lf 6124985639985762959368) (lf 7047094281) (lf 7047094281)) (node (lf 16577880279) (lf 828755796904312874) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 702640708586242064) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 105015709261880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 7305793433487435923464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445872513900345000124) (lf 990906273405468720) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10403094675) (lf 756690501989793816) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 105014500917286) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 972886380558991372) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 891813888537444408) (lf 3293461) (lf 3293461))) (node (node (lf 51129505521677) (lf 10469670940) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187741) (lf 105015977771068) (lf 106115557187741) (lf 106115557187741)) (node (lf 909391) (lf 972891878654083092) (lf 909391) (lf 909391)) (node (lf 3260741) (lf 972888583474593862) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 1597464) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 13825065012) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 747672308155727880) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905775325369) (lf 882803388063301680) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537279629) (lf 702640712344371216) (lf 10537279629) (lf 10537279629)) (node (lf 92487031301390908245950482) (lf 945830694914506760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045637) (lf 9002947931467330224136) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105591) (lf 134148204068912) (lf 2105591) (lf 2105591))) (node (node (lf 46730922074117) (lf 11677319192) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953443865) (lf 93465468461098) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 801722100888240148) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7453367414664683094076) (lf 3490079) (lf 3490079))) (node (node (lf 6936696433977169445004) (lf 7084369471799921393704) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 936857580520210502) (lf 1564855) (lf 1564855)) (node (lf 13577380159482921549904) (lf 81371109064724) (lf 13577380159482921549904) (lf 13577380159482921549904)) (node (lf 3440975) (lf 945870278205522000) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 107214866432052) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 105565599039546) (lf 12416524425) (lf 12416524425)) (node (lf 120959836651660) (lf 828737101985349640) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255266875) (lf 101162049536048) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 882810539720867852) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 6124985642184786214924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056889) (lf 882803390479368242) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 13825064984) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 120959097602096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 7305712375291212873748) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 118759873118268) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 119858042454056) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 990906273606893648) (lf 565315) (lf 565315)) (node (lf 16846315731) (lf 828753597881057318) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 1098999269853921372) (lf 3162467) (lf 3162467)))) (node (node (node (lf 92368171745412) (lf 1135014320964337722) (lf 92368171745412) (lf 92368171745412)) (node (lf 1400973) (lf 117661569302606) (lf 1400973) (lf 1400973)) (node (lf 8781650092566125297806) (lf 801715507442368520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329366077) (lf 118760409694256) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114908697059465) (lf 102264245534736) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 860285395295158292) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 76972793659404) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 972880885953560632) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 7084333436405832597532) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 97863514972210) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8121032745) (lf 9002857866071852417044) (lf 8121032745) (lf 8121032745)) (node (lf 3391803) (lf 9002947964452679057476) (lf 3391803) (lf 3391803))) (node (node (lf 4362346521) (lf 837765193840148526) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 12818677864) (lf 127008023109831) (lf 127008023109831)) (node (lf 112434676557187076642734132) (lf 91266713714726) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3342709))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 105563922071696) (lf 105564793733166) (lf 105563922071696) (lf 105563922071696)) (node (lf 1035945575395639430) (lf 134148204101727) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138555110105330) (lf 882798990016774186) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1812045835) (lf 688163) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 14362001492) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 828737105206640648) (lf 5436465169) (lf 5436465169)) (node (lf 114852565098911132447113276) (lf 936857579513495600) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 720655664502898824) (lf 9150449830861283524624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 891794096455729172) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 828739304229896204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 7305793459875714990136) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 819740897712701468) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 105015709335608) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 8117450179329202356244) (lf 7181262891) (lf 7181262891)) (node (lf 3326269) (lf 9002956971651933814852) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 96218610196615) (lf 1116992771199516724) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 6936642379230459625480) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9150697582724241866934) (lf 882798992432857130) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887580933094851559428) (lf 837748699420622864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362477615) (lf 747672311309844488) (lf 4362477615) (lf 4362477615)) (node (lf 133605361344659) (lf 882780300735184904) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056887) (lf 990907372917112880) (lf 1056887) (lf 1056887))) (node (node (lf 12013756563) (lf 85767544340504) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 91266713640998) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 118756651892748) (lf 778327) (lf 778327)) (node (lf 3473689) (lf 936849884811231288) (lf 3473689) (lf 3473689))) (node (node (lf 85835946946058649289785356) (lf 138548935098396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 909834883244310596) (lf 12953559197) (lf 12953559197)) (node (lf 16040911055) (lf 972892978165727252) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 9002956972751445442630) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 16643981364) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832722117) (lf 972868788104249352) (lf 14832722117) (lf 14832722117)) (node (lf 1153058410315284696) (lf 990889780730806320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286285) (lf 6862945479326081286160) (lf 1286285) (lf 1286285)) (node (lf 133603213598867) (lf 105012488142856) (lf 133603213598867) (lf 133603213598867)) (node (lf 12617996332616565440534) (lf 9002956938666584981512) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056431) (lf 828760194950823986) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840616371656237074) (lf 426008) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115288719529) (lf 105015708942384) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990887) (lf 909808493555744788) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 882808888037507132) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 8043618178033072422952) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 108864469827654) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990771) (lf 846767993437683750) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 9003002014245277368400) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 878304194132918326) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 138550948364346) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929432590) (lf 936823494652854280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980598971) (lf 936852081955274800) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 864770297587728400) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 945832893937762316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16644776150) (lf 666609717644263436) (lf 16644776150) (lf 16644776150)) (node (lf 17249018049) (lf 972892980178993202) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159239) (lf 14630469656) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 12818677808) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 1098981670956924988) (lf 3326259) (lf 3326259))) (node (node (lf 1564827) (lf 837765192095268910) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 115455701016658) (lf 1630403) (lf 1630403)) (node (lf 68727329415253) (lf 882796793678037030) (lf 68727329415253) (lf 68727329415253)) (node (lf 3260781) (lf 1098999263142969436) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1384581) (lf 11677630510) (lf 1384581) (lf 1384581)) (node (lf 4765294601) (lf 6789032397843495747592) (lf 4765294601) (lf 4765294601)) (node (lf 8121147479) (lf 945849385739485226) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 138551552344148) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 119861129461846) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027440272) (lf 7674692286165279014920) (lf 14027440272) (lf 14027440272)) (node (lf 139105067049149) (lf 108858899480624) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 936836693155217544) (lf 1116971880478834704) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 100617327796375) (lf 118757188689940) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 7305793435686459179020) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375377) (lf 8117450199120411656248) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 1134992876326256668) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 882810542942093372) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250155) (lf 7674737328758622568468) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 1098997069488488516) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 1135009369000722484) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 7674512142180183867400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 113643749955258445950943288) (lf 8117513241818613563434) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206980094371930116) (lf 1116971880478343184) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3288670225) (lf 860285394489851912) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970752647314) (lf 972886380290555912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007727) (lf 14496366640) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 864783491727163416) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 860290894329774122) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 1098955282677858316) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 118759604715576) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 783718699776720936) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 990899676537126980) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449976881) (lf 990910675210174484) (lf 7449976881) (lf 7449976881)) (node (lf 3162443) (lf 108858899759174) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 878301994170105896) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 105565330604086) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027366541) (lf 9002758780282980319240) (lf 14027366541) (lf 14027366541)) (node (lf 1153058410315055288) (lf 846777889042399280) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3154255887) (lf 9150341744470226436112) (lf 3154255887) (lf 3154255887)) (node (lf 133053390676114) (lf 666609717040283660) (lf 133053390676114) (lf 133053390676114)) (node (lf 135804250415315) (lf 1098997065461956616) (lf 135804250415315) (lf 135804250415315)) (node (lf 1958111) (lf 7748479285549995622450) (lf 1958111) (lf 1958111))) (node (node (lf 85771907383428) (lf 100061195714584) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897448) (lf 108864469516336) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990851) (lf 990873288056373268) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 891816087292264508) (lf 3195179) (lf 3195179))) (node (node (lf 221199) (lf 9150449844055423057960) (lf 221199) (lf 221199)) (node (lf 141300197728441) (lf 118760812568650) (lf 141300197728441) (lf 141300197728441)) (node (lf 7718199347) (lf 945847186716229670) (lf 7718199347) (lf 7718199347)) (node (lf 3473755) (lf 118761349513298) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2751602697) (lf 13087719478) (lf 2751602697) (lf 2751602697)) (node (lf 15772016811) (lf 1116998268757901376) (lf 15772016811) (lf 15772016811)) (node (lf 114912858267791) (lf 74773770403848) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250171) (lf 103361072824368) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 1134986279256490000) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 76972794044428) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 828739301008605196) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195139) (lf 118759202029618) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 756690502795198492) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 860288695843356722) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 828743702276407316) (lf 16040911015) (lf 16040911015)) (node (lf 3506485) (lf 891820485338775620) (lf 3506485) (lf 3506485))) (node (node (lf 1564815) (lf 11677368366) (lf 1564815) (lf 1564815)) (node (lf 6778691653) (lf 14496366687) (lf 6778691653) (lf 6778691653)) (node (lf 66528305913909) (lf 972892979373686822) (lf 66528305913909) (lf 66528305913909)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9298140893534214635566) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 972854494452875272) (lf 7047094341) (lf 7047094341)) (node (lf 16712130791) (lf 6789203553321033809962) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 138553095848026) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222141603906) (lf 846751503716155400) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664395965) (lf 111057654333488) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5570207763) (lf 9298140877041540218896) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 105013293449236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 882782499758440460) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3490065) (lf 7674737348549831868472) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 864776895999770652) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227950108) (lf 945860937725395004) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8389501029) (lf 909808495569223700) (lf 8389501029) (lf 8389501029)) (node (lf 3547567) (lf 107759388131396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 107214866432024) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583082487942) (lf 12885426228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15772377291) (lf 666607518621007880) (lf 15772377291) (lf 15772377291)) (node (lf 13872528070710125199416) (lf 1098971775352242218) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86321394720901) (lf 702640710196887568) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284441139) (lf 891787499385962504) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 972891877848776712) (lf 64327135158341) (lf 64327135158341)) (node (lf 909407) (lf 120953527566384) (lf 909407) (lf 909407))) (node (node (lf 29139004497941) (lf 95661001654296) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 945860936517435434) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 765693303735009300) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 1098979471933636664) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682645) (lf 92364614303784) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 107759388057668) (lf 516143) (lf 516143)) (node (lf 8657936465) (lf 990873288862040084) (lf 8657936465) (lf 8657936465)) (node (lf 3293515) (lf 1098989367538286666) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 11677319203) (lf 13355835527) (lf 13355835527)) (node (lf 12416524455) (lf 117659958689846) (lf 12416524455) (lf 12416524455)) (node (lf 990906280788394124) (lf 972870987127537672) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8389615723) (lf 945857082320945200) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956871) (lf 6862972500923845558288) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 76972189679628) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 74774039298056) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067577) (lf 7305793456577180106802) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771907383428) (lf 105558753935384) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 14497079344) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 6789203541226405904404) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 945859282820808764) (lf 3359023) (lf 3359023))) (node (node (lf 778255) (lf 1116985074618368040) (lf 778255) (lf 778255)) (node (lf 1153027620231151776) (lf 111057922941002) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443662515) (lf 6789203551122010554406) (lf 16443662515) (lf 16443662515)) (node (lf 3277149) (lf 9003002015344788996178) (lf 3277149) (lf 3277149)))) (node (node (node (lf 92918464454789) (lf 963877535123947578) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082649227) (lf 136352327729216) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 7305712368694143107080) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727732019261) (lf 909834881834975280) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 82209907429036952849072136) (lf 9150404794865009737744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 860280997248581652) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 936825693676109836) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 1098976173398786098) (lf 3285391) (lf 3285391))) (node (node (lf 10330428896601853558792) (lf 92369446043676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 945853783786119218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108016365720617126) (lf 972880883537641492) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506487) (lf 972891881875308612) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 100067235512366) (lf 2214830097) (lf 2214830097)) (node (lf 5839118407) (lf 14967046252) (lf 5839118407) (lf 5839118407)) (node (lf 112434676557187077582258228) (lf 118758396756006) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3178869)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 837769590141796404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224662940811272) (lf 6272559592575707807752) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16577880247) (lf 846770195413827626) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 756683904919994384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 12818645087) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 7674728314962298044424) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153060609606779068) (lf 114356189265968) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013707411) (lf 783712100156669976) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 882796792805621798) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 891789699013197836) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 7748542339243313807416) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 1134992876326518812) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 105015977803836) (lf 139101174472891) (lf 139101174472891)) (node (lf 909359) (lf 8117504222524730900500) (lf 909359) (lf 909359)) (node (lf 3293509) (lf 972891882009526342) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 136352529055768) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 688180) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 6789149491433807593480) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303956283609) (lf 891810587452260400) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537279629) (lf 85771570872336) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 118756383383560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995510293) (lf 972892977360420872) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105583) (lf 134148204101680) (lf 2105583) (lf 2105583))) (node (node (lf 46732801155093) (lf 1116988373152940056) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 105014769844266) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 828743699055116308) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 7674728343549600366652) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 819747496795750440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 118760544133190) (lf 1564847) (lf 1564847)) (node (lf 13577299093589848621104) (lf 1098959680724336660) (lf 13577299093589848621104) (lf 13577299093589848621104)) (node (lf 3457359) (lf 9002956978249003581520) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 13086916660) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 113262180548666) (lf 101166412513416) (lf 101166412513416)) (node (lf 120960239304844) (lf 846751500763267080) (lf 120960239304844) (lf 120960239304844)) (node (lf 8255135803) (lf 101162317971504) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 9150368766067990708240) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 882782499154460684) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 666609713886167052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658034753) (lf 882803390747803698) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838675991) (lf 119852807913496) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 120952655151152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 972875385979420692) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 1098997068951617596) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 136350717116456) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 114356189388880) (lf 581699) (lf 581699)) (node (lf 16846315699) (lf 846767996390572070) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 14496399464) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92368641532038) (lf 13087801408) (lf 92368641532038) (lf 92368641532038)) (node (lf 12684976269) (lf 119860592590926) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125265038) (lf 6936804508817045258248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329235005) (lf 990899676335603760) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88520417976457) (lf 9297996761853464100880) (lf 88520417976457) (lf 88520417976457)) (node (lf 93694038668630720082395158) (lf 860288693830090772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 6936804511016068513804) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 8117414170323392626744) (lf 3350935) (lf 3350935))) (node (node (lf 3959660571) (lf 783712102706954268) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 105015306715186) (lf 1548349) (lf 1548349)) (node (lf 860201) (lf 7305793440084505690132) (lf 860201) (lf 860201)) (node (lf 3440955) (lf 972892981386952772) (lf 3440955) (lf 3440955))) (node (node (lf 4362346513) (lf 102266258800686) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 7248609375) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104933028083) (lf 1098969576328986662) (lf 139104933028083) (lf 139104933028083)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ee297847a88f314bc23c447f8a5e11fa18ac3bd06290c661de831886370ef418d44a987d612a21bec3bb06f90dde1dd837686eb0eec1ba44ab87d612aa203c3e7080d138e29684e289c314b427044df8a5a137a189c3bd06250c5e1de83169fff0eec7ff440987ce1022202c3e7080910061f3840088070f9c20144af87d612ba26dc52d09b5137629684dc87a70ee41e943d587720f521e8c3b907a1142629585088a0b14ac28245038a56140a283c52b0a0d43961f390e4a1eb158c84350918406424281dc52d2075412e1de904a8e4b201c39250f38532038406c80788e731ce40ec4749900e1d223bac8070ee943c61358374a1df062c0de50ed846608d4006853d042943ae3cf87faa1d31c743fd50e78ae6192214bc6d3052e07c2872c05d0aea1022871c0e101ba008267dcd4f1cda067c67d4fef83263fba7bfcf7f097612dc6c24f7f9b4e130c7bf44ad87d612b27c0c4bb1f013f5e26184bb1f051cd63cb873487e7199c1bb4037806e0fca402c807100930d664b8c1b033e30da60ccfd71832068c0d28c08983330d40cf8c189faf309c60881a119293e566dd8f9509723f5a870c6bd0d8a1a62256c5e10959437e0c480b303793d666be8f5909723d2a86ece851aaa12e475544ad825612b286dc3e90b22154286cc96913be01ac48c437987760de286bc03500a201e23aac585011214ec13387e10f121d5286ac121095d434e86790d180a208e2867c5730ade1b4a866c26b06ed0af610682bca1970aa450450c987d6048425650c78cce0de2862c6e507a9430e1f584ac8fdf0c640b3807c8eaf170c3f78756a183033c147437b87760dea85fc3bb0cce0dea85ec6d70bda1a0a85dc201017a043214fc3bf053d42e61dc820307a142de4a990b084cb082c0448264a16b16142c38f74a1670a6c2d2c5a90b4a1542858c20b011209a251cca391f1610547b64a398836103c7d54a2784ae0c5c11d4953a0361c124a4c953129228e45108341144d28e6194832f147125264a9894912820cac4a150af807e053a856c6c50d76193a676c24f048233b2855cc4d18e2090c66b50a98db21a0a853cdc904923a02852c3bb0ba6175c1be501787c2161c80b909ea14700b484e50a18776174c2eb8376a13f082c0468268a13b15741f8474d8aba16141ee820b011200b4134874d07e11e7e3ec879e99ab159402182149983158c302471d8fb21c7238fc7890e3d32966608cd5096e329284dc5450a8e19ca84cc53f0a8219ca800c5752001425e0a081a8a12b1b9434f50938b3e0edc15480cf051942461d5908f8dca0f5a846c6db078d422e10283d6a0b3022482c47c78ab61f1a844d07b0dc61b4a3b2c08d04cd043e40787648217043c0ef810aa10f00fc10a48d985460ab446c508581b60422180c3b50601420e1f3805701ca1022840c30520010b160109007058a0c5a83fc52d201200840c381f0a0fb20843ab472f902e1cba83dc6630cc2154283cc5890b590f661dc86e706920f6283bc3b907b141d60e780f4a0e7199428e869e88fb14bc072847ca0e31474837c3ad0d4141b606c810aa0d70ea434d50698072408401050678cbe06141af50658a560eec33886d2a0c7178409582cca0c3036482fc205020d07162e885510c2e18220e1c1c303b6071282bc53b20ae1662821c0990a92151413c818f004119468218f2c8c9b194435e864ca0bb1f244108720a0b719ec2cc5059804a03bc05450578fc6203c3ee505581ce01ea821d0431e5d414e01a807aa0a31034786504f8f361f963ff87e4a09b19f42fd5045833205423a6d0450e991bde37b87f90bf5412e312816b062d41261b282cea08f105c79647af8f5e41164078798a08716d472c5041802a003c03d503f8abe00bc26183f0a07b12ec08b814aa07718940b584dea07303dc40a88170e211c6e3f6871aa06f1ebc4078704a06b0684057503382f240c631a902f8e521f6c405502d83be077414f86cb063105661da815d0c220c0c31a8771104220020a9c6650a0902060ac801102a501fe040800d00fd40ae185902980b208e2813d021029d40962c18598a04715442d685d30da5408608e811b03e1407e3b2880f0fed11f62d5847c853b0efc14e46a38a5e16ac24046a18d421aec35147478a5e11f237fc6ff0e8d1ede3db874ca03b1ae42e1881f0fdf20843f747a3901e1eba376c6ed0f45406e407874c8f8f19f42cc47798dfe1de23d2c6f70f8d1bc637887a4a0331ecc3ff87c4a02f10ac80ac6fb0ea5404e2cc87af0f6f203c3f1474190221d0214cc3bf05311bee37d87b6a0231d04408874e8e7f203c39f500f87ca0fca3a8c7ff0ea1403609081568e2b1fcc38a500b840202dc0df500982ca05a4010500782ce058c01043d787720f5a802c665031a1412801c0cf054a03da800c05d04713ffe1ce820307ad0f261d883c894a3047c166460d80ea01dc01046078c1a1504303495392a6294419d8325129929464a98a510646256a4a9c335063e0ccc4a94ffd8b7616e479a4ffb823e3fe62eb82cc9fef07740f181c09feb077c0f281c09fe7103420d8cae9fe3151c161823a9fdf1b0c35d827106f53fb615388d78562235a779cef30b7216cc7374ef39ce216ec7b14e4b9fda392c2dd8ef29fdb16e42d98e489fd7015402c81f091bf0a9c15888de8d831b0435d81970a09) (ReplayFast.packedGroup 6 0x138a8e8c60f0c6104a60c381bc824b04a409281f0a39f003c00a807ca39b07f41c786db06660f1a8e5c18b06f545660369158a393121454051c78b56039423f51c586c21df43c644f38cbe13ca8e1c51f0d3d47060c590c6a37f175c30451bd83fe424c370907d0f160f2a8aac1810a1e425a83ac1f70e2e1ccc83a4737887e117237ac26b06f50aee15d82b90dea1e9424e46c18d761b02075c1f7026e01b48aa817a81d305fc1d981f701d6069c07480ed0e6e1c940b840eb8e621cb439286fd01d605c28d8d1b103220b228ddc047044146862d591a0a37301b40bc51b1a0c646c416551b7826e07d40d451b582f21dde3948776a367465c0d451b18bbe14128d7c03300f546b60b18312a3570adc1af51a9823e0b228d3c16b09c1469613090c0a347438c14f51a181ca0a7a412c033104a01ea8cec431233944b689687bca33f09ec86050cda19a03da8cec6bb0d7e466e283919983ca1d1a8c2c34720ee1af435f918483571cd40d551978e661e023acc77d0eb146563928736a32708dc18c5191808e15a437c518f8e6a1a0a8c6c26d0539462e1d9877b0dfa0d7c0ad82b5062d46260f28506a263089414d82990d9644c28c3c4430a114616112829f226307ac18c46c1832e44c436051838aea01742035137873644da8c0c26b21830394860517f815245f638687a082fb04d40be517b81b642ea8bcc6c90d3d45de05f9084a2eb19bc139837aa2970eec8a551738066405c01051719ebe35dc2618f42a2df1c943c783caa2131994884516d823e05528b5c53f0a9618228afc27122bd45a6130837aa2cf0f240d591658e661e4a89bd13704d60f5c0ed81df2269458e363881ca2c3077c1eb515f858200828aec18703121832899c17f2265456e0c38189004144ce1c59132a2b305740bc5157840a423a859c57f00de42ca8aac71301ed454e35e86c50d3d45462cc914f8e1a1faa8a6c61d0da5452e33583792293176c36951478b420a328a2d0f708b9450e35f829ea28300b4056513f80a601ea89ec58f04f144ee337837aa2731744304513784d61aec35f837b03ca207289ac81d0d8e0dea899c65b06c144c68318378a25f158480746858db60f2434287f90f1944b63e584caa25701b407b5129831a4422389c7250e25449e8499125a0fa1c3a891c0770172042a890c3c721e205e288fd007063144760698466a23719c4284417d82fa06a288cc0b90162008288bc3c9220603d288ac66b031e0b1c1be511381b22076135829c8e731cbc39c47358e6a2072888c1850cbe0d82279c18509e5443e06c90baa0eb41d40d5510d82be05e287cd0f902e5442e03780f6a21310c428346a9827206a22e2c0c1021916fe2e286a90b7d441e0fc91058dc20f22881c7170f25440606c829ca1ff00d410a50fd8182117a87dc7950fe943e63978722a1e31ca43c944f1892213c2801d00301ed43363dd870ea18316ac14e50b381ee400c2e1509d806a01f2846c7a50f39416e0af8174a06b397c7018e510e9a33ba816c20320ed405e026804f03e11be637c873a8fbf07643ef50038e321fd2513c01500f1236625b8d42905304ac2f082ce904f0034412c01702ad0a5e1df82968eab082c3aa4823944e08da162c3bd05891fbe1de87ee90430efc85948179efe3e3a40ac02b206920462ad905a82b30cbc0ac480f877643c2403c08d202d1ffe1db90c08fe70efc86647db855e23621d8c3b121191f661ee909c8ecb161c3b247c183c240b21e5c3b107950a361db828c84d3082c13442678416099a217c3e1085d1e5e0ff900286070ed418142218412088210fc209043d088e1048222851f0edc147442b87c210aa17fc3b505fd0d761d9835c857f083415f43c787620f1a1e2c3b107890fc61ee83f089370f8c24d43fb87be0fea24bc3e3092d127e1f1849e89330f8c24c44f38a4a13ca3cac7970f291e0e3cb87828ebf1e5c3af472b8f2e1caa38cc7970e3107663ed81d88e671f6c39947ab8fb61f0238bc7db0e2d1e263ed87aa8e531f6c394400b8f12002a3c3c7890f0d1c363c4870c8e071e2438147678f121d9a37cc7d90df11c2e3ec870a8fe31fcc3f847bf8fe61efa3a5c7f30e951db6403876c8f97201c3e547a9900e1ea23fcc81710291df640b877c8ed7205c3b547dd90421f7237ec8210df91f3641087cc8f9320843e447bb90421eea3bdc8210ef51dc641087708fdb1fb43fc47d78fda1f5a3c2c7ed0f091f563ff87d48f671ffc3d947638ffe1d8a383c7ff0e0d1d8640887608a77203c29d46eb901e1baa3e1c80f0f851ae641286b8903f20a435c47e190461ae23efc8270d711f7640f86b88a771f7429d473d8fc214ea39dc7df0a75076639e81d88e6f1cec0ec46fd8e6e0762005c6fd00151be637c800a8deb1bd400546f38de6002a377c6ef00151bae375800aa1ef10fc234845e86c70ecc1b1435b87660d6a1afc3b306bd0d861d9836089e3149427844c98a4e1322263c527098d132e29384ca88cb14a423244678a52119a214c3e1085110b61f0842c884f0f84213449d87c612721f9c3bb07e500de1f2803682a714ac0a950d784b2435a862c3b92189431e1dd90c6a1ab0fac86a50818aea420284fc587213d40fe1ee903ea0cf0ecc83350058a3a401214dc3bf05350a861df82a0890314bc24045018a56140221fc3e9087d)) (q (ReplayFast.packedGroup 6 0x4abe0a0813912854ab64928989027e265a955c38107062632175c2b705d54aa61d49156a54f168c2a852a58d8e1d1a951c0d10912167423352a188561184247529f8d7e1b1c34c529d8dc6191a2e2c48d01b608142e25177840245da94dc5cb05794a661bf81bca52f0abc07b52958bae1812949c977026e26e28e8d1d10f922002947c563251d4a462b1803b251f095c10a528d84ba01f2945c54104294a262b18a1ea48b0b8c92245f9897617e2943c25924054a1600b82cca507097401a8b96a1a3096c8685281860a0b2a93fc1bb010148de1058555246d49f60638080a4f70b341be5279866649de0ba9275a1e20f1a38dc1190b9e1c6a939c67b0be5413e1ee84bd178e413c85152718036055a937c7a10e1a48ea8b3c2eb0eda1dfa5fbc19901592d6e5ad916717ed45f615489fa97e30fc48be80ac96b72fc42da916716b549b633a8520a4d715a40238249043d49a6019825b172d499e2eb9265823e0b3a931c25d21fd41262eb9048a4c342c48be87d894570d6451546f38de61ecc215525d8f5e1f6292cc5670a751bde37b879ca4af29c41538a12a46b02742c8843ea4431a5c29051d38bae0b3a8b3c52d09c9451e20084030a8a005421f504d92d6251c2f68968a07b034c8a34bf18a5a13945f850138fb245f458d4c058e0e1bca5d1c48514f92e5e028807c971f0a1c10f4b8d823e42ba5b9c05308052d0e338819706f52cde1c082dd20cd2cc63be835e965f151c11c4b1b811602a258bc18d0a112c0e2758af98c321392215c08b0b0610aa38ec2e5209a067c3fd871d20792bd6182823895e3199c34d47418ad246ea377c7410ddd2b7618282cc95b318948e94ad58116160c809842a8ec71d8c3a14ad3a11a0fc2566c8630c612b2e0fc916695630bc45c542bf80120afa517c5850b31287e321860890c71e5440647f78fda1f9a38dc2bf0ece1cf20a5c14b0e361fa63ce83f08beb0eec1de83b9143e28841c18986865749743f4859882932ad41dd83bd077e496492d82c9059647fc00d854b04f205245b98b1b15ea2d0c1408ba316d60a1c10e8b8d04ba2b2c20d8c00843b0efc1dc82df24c505261dd83bd05920b2c2a583bf003609e42e3811115e2496c92c9261156a2ac4566821d05022b745698ad5050e052210ed25924b62bc41de83bb0596152c1df82c9003609e45588acd0b8e044493092210d921b0c34d821d16622cdc5178b2e843b0b8c55a8585043a19f45c78149050e2d220a4c4c3005e0b8c1de83bf077227940a489e8843b2ad410483bd077e0ee44f88a3b1452218c10e832b0a761fdc2fa4acd956a1b2436183bf159a2bdc140869b16062be41708ad895632bc492c8ab115f216d45894ab187760ef416482cb0a960efc00d8279022247fc578925b24c2488455a86c90d862ac456e8b3105021a6c5c78b1716952b6633e828713e12ac655a86c90d860efc56c82810d362ac45aa8b97166e2c5e14382e50cfa27c256cd26715b12ac636486c30d3628bc5c0825d1562106c5ce4a2f898600bc1dd83b905ca19f48268a2f14761fec1c1923495e3496c6029259176a2c5c578926917160b8c55a83bb077a0efc1dc82cb0a96495c1408b3f173e49945b35269a3fe0974563841b17f9499e12e8aa108362bb2932c28724c70f0c4f45261a4c2157c2ad8bb4a4c30eec1de8b730aba4874602525f8b8e0b2a92ec79f207d496e1dd83bd2439413625d85c920992dce15a8b72a4b30eec1de91a8a4af0eec1df923ca49f12dc2fc52318c5617e25e3c58510212d3e04584ef08592c762889024956b2ad458e90e917612c7658e924f169e2c749188bc7082a2b1a5a7cb1d249e48c42da8b4f082a2ab25e1c7530e1642c255acb1d249e2c749188bc31569495615482b112752f0e58e92310836103c5e152538baa430a928c67b2049493e12c91faa49b06ec0a8524b82321baa924c15f23a240be8178174a48f0ac41548a04a48b18ac52352438a961812561c5d521912ad6561840d15694906006801702a948fe16582c90a8e2ee600b823a96e70eec1de8bb9243a2dca91ec09304f148ee04480a8a473164404e8278a46f161429d52358e3a052a919c257210d48c61de83bf245f15d402e823aa45b1334915c053080d48a604685870859489e04580aca44b133427252238baa180a910c3bb077a487e09585e105a143a60218565201d05261958329029243a42fc521d8bae0b2a90dca3b054e27c2858c089015928ae1e18a2a964b006c0aa4b218b0a42c258ecb25163a16d45905219808244ba90bc3bd077248563218350a427133486452118b9e046424d520f82420552906c67503320eba905c041201d48262b08036a40f172c2fc52058baa4352901c0352403158c10a51ff87760ef416582c90a8247f60088214a3f70ef41df805104650ec61c783b08fbb0ecc32d87dca3f31dc43c551178dc207fc1589116a3ef151c2029149894a138a2efc5df2291463601090e3231947d614e829f04de08a42a851f38c1e18b28f8c59f09160aa42e151ef817e08040e051ed832e19c428251eb81aa035c0105103a2060f2a8f4c17f23cf196c1af51e5874642fa8f1c623063547861d383d6a3bf08148eec34d23ad476e3ba877ea3b33a342078e80a3af1b9c83b5069812641a28eac5110a1e2a32181c32f02ba184418151d382d6) (ReplayFast.packedGroup 6 0x131c88e53a392b207d44cc53a1a6ee0d429bfc6cb256e100402e84df04be08449bf8350a73f0304085539d85060de413c5397823e4e5a9cdc53f0b594e661538980a72f47ac2a782cca72b0a9c4c2c38d071e26129c3c6d10d8e1b3c35f9386a7270df41d7539194ee0a9c50c538f854e27ba9c6ca6d133228dc9b3c5ef02824d9a048c5d71981023e048808f03e14e2e093836705914e2602b8404a70f433c11d53858ade097a9c1c929270305044a3537fa6ae0c6a9bec33b1369305e20d8c16a6e707749b9537b826e07d436b85ed205d1cd641483168cb3196428881810e691da63b482e8a6c70cbc4f247cb82be183c19d93628ed71dac17547bd8d8e1afc34d47a9871a455220fc48703f601b420f44c78f561e4a20fc3f702be44743de87250f521f2c0b9841f0972131a7d2c56d25f93df67d28f7ca6f3151c2a585aca64b04dc1c681f5264a0f1a9bbc25706354c963c787930e4a1ccc992473583521cd485e502f82ba18448175375862e0c540b38236a6e707ac086537189d6137a9b7c4eb09c12b361a091cd0bda2b329b6c78106bd4dae1c380e8a69b144c9a65369841a1c6a3bbc137056e05d43bb92c6a64b4c940ba51b3a2520e2c0bf91b2a6cf15ec6df5365868e4bc2055c57b01554a9e2d392a6a4ef0ccc0fe9276a6c704fc2f7902ea6c30ccc523535f844a0d2c9945277826e0e3493b535d844a0d2c12f535b89be136c0b48404a6b30fac1f384daa6af0fac2f08550a30b0a4c12f47c1868e461411287c08c6f402427046338c6e1a9c31945078a32141a401c2b70c220ba44018769039a4d5a401c2e90ed21dac3bd880306be1a9431753578ee24b1a4ecc5ef0bda276299cc4e12672136a9aac77706014d4e7e08f77081a3e7a9a8c50903c6138a9a7c13f027225ea233c0d302c2119a9a6c6830e6a06a29a5c5f1148d184e2f685eb136d0d7632d835c88cf0fdc3098466a6931dd418053479bd2379278bcf251e2e10347844fa59f4a3e642088f72a68b15942b18f9a980b3014056502fa05e18c29a1c9f7056e27fa9a0c7710ef60bfc143835ca67f05ac18d533d86921922896c1fb1199132635f86cb069a1922233d12d08cd124624884c8a6770804297505da0ba05e299cc165095d36466c28d91081a36c27becfa51ef94cde0ae92c6a66b141c280819121854cce30784ca9fe705740ba4a3994723fca998c48514d54cbe66585b5199946568ca8174a4eb07f409b838d24ea05da996c12703e13cce340867d1e650fee2b583faa657065c0c784aea65305ac18c5327a122181a987d2c9002e01ea7d7ccd71f2e103c7d741c7824e4c3a0bdc13702e105de0bd81c702ed4c960e681a8a5db4bb46de53238bda04dc6be5321a1ca420c14c531f880a038414c52d7a62a017496b531d8a1214827fec18f0c19340636f912091ef23dc68088a3064a2292680c32f0676238a47bc8f7148e0c8c4574c0f981e341c20d8d009bbb3ff479385b51e4930fe6ee8c87048630fa6eec24f04823772890c1fd22414c6e02784e2a633146434c5317832e0df298ac05d046d40c6308903122b14c4e3b58772a3f31b7c0fe91f8999f333c7f0841b1f1d3fce6658ff3194532d665a8cd9081a32aa988c05b09aa101a987c367059d4c262da8f7a9b474c246d1530d9f8216d47e1530b9b12327c6df53098b7616e46de4da39b4616d46d05307827e2402982c48f19394c0e36b85ed0c614c06308815d0fbd4bfe028804f06354046808821e8ec71d8c15952fd88da4bee02e8404a3f30c0c8fc83c6a5f33f846d882dd1ddd4bde1cf82cea5eb07ac08352f3882a106c7b852f1840a41da977c62b1fc54bb661c841b1b1542ae12790aaa5d71c1c3a140af8c8613aa055c6110c69000605780010155404e0169012a5d310647a952e7840202fc08352e59bfe090466c52e381b20a62970c2930b594b7e2bd8a46a5bb076c0f28106a5b708040de52d980a6101296bc5ab256d4b5623692b69e7b160c79e52d38402041a942c115253549ce182928515e932f67be841b19791c6e1f1871aa3eb16948fa42c58a9e0b12918c557246147ee2ad92728e3b156c38e515983f64562869d1fb21a54ace09392b2a5a300b41f850258aba40928dec2b1237932c60b38cb0a2ef12348bb51e984921d028a4c61d229144a61c591e8a213146488450a38a3644a2802c3dd21451d9610587648a5714ac8024e2d9c5a0a1c6f652cf83b6079408652cd81121614133524d807e4932965c43501be11ea964c03302a9469e31291a6a3c3080c8f052c78c220c02962c26b16854b0e0c68504a583016c20152bf83c607740df51f7802e05948fb52bd8916121448552bb8b1210fa95cc51b095d4ade2b684049edf1b44365852d02d213847b5c05703e132c61158318995b080406b81f0993f12f42618db6993b327464f8f6f082a32c264fcc9d195a327c2088ca6993b3dac64e52b584ba01fa7b5cf6f1ed632c264eccad19393dae7b7841d1ed532c66588f789edf10647b74fa59f4a10342058fca9f4b3ec420b8fa49f4315a410f4f6f8836103c7d04cb1883a104c7b74cad996232e42068cac9963105c2058cb09bd3106c2078de8a56707a40f392b18bbe0b3a297c52f01b607c2957c3e70aea41ea41dc83b0aa14ab63ea87c49523149c5484957a55a4abc519813712ad))) (q (q (ReplayFast.packedGroup 6 0xa8c49d4da98546281a69dc2a71361347e68f8c6798ce3a7c20d8e789a3f347c20b841d18c1347e63784191d01318e68f8c6f18c610346304d1fa3b2105420d8e74943b0e0c50e4c859e12321420d8f249a03362420c8c36991f340464b8c8b082e323a680cd01083a106c79f4d01a5d23d1a598c47320f127c69bc92b713e2005c2574acd8bc24f42565c58501124544054471b84160d6438d48e195962384740840b1d192b2e73c8e87081a3a7a45ac8b5274528760bf8aca94173c5c20b84111e0d280e197902e940315ec2e149f18d9615b49ad93a8930736a425b8d8691df3a24757840d1cf9239637083ca8b831b842e048d991b2352a470c411082e39d2469c40f1a3d2306218847a917343ec882410983ba07ac08448b583fa07e449448b191620e141c889929163299c1c189a6915f030422c48a784d6062c1d0837a8f131e243c04777870e419c8cb91548ee70eb483946a98d524e541c993cc839b4b1c0e6835e8d530ac4505465982ba4daa263c9090726239a0f9c82915b102ae26386bf0156478468540ab898e1b1c35f86cb01564f6c1a383d320ee0dfc1cd83a903e6076c0ee8317056a20a432c93bf0d520aa44c046a9a4aa0aa49eb833b026e286c4ff85ed22ce44a232cd3bf117e246447681370d52142c282891b0cb22452354c91b236623f2175c5130d5102ae2638d3b06fe23841cd83a901561ddc9df82eb055227da175c2a913020aa43b993d7026e17b419789ff26860bac98993368ee7057419789f1140604dc15b817f26d64cdc3588b310ee51dde45793d5148e0aa40ae83231402260c50e82b7026e44a49b5877f0d6a4d22055c59b11ee246405588a5113a228c45388b10dba0ed430882b70cb644a43bf877d0eea1f840ea92c6815723d40ae89190c2223dc05588b5116e230445c9303056e40ca055c6dd0eee4dec46988e5159a2004055477783ea0574477877711fd238669d837f098e237c45088d511c24f0c71a83a303f605741978d01279a04dc0ba87210ee24cdc15b917c9c6b23849e184c71142237c46a8d3b06fe38d46808a0a959b1dc43bd8303050e44ca470c4c71142235446f8d3b06fe4f0447083a327ba05741978d0111761ddc47c48e191aa1b749e088e10c220cbc566937b117538d636b8611065e2b349bd93cc82a300cc08e81509a0305741978d0123f2018410b93e69a771afc69d831d07a6252269dd0cb1a76131c68593bf27ae0aa44c0813713ee1b740fd93bd1c6a40ba865d2551a77131c35f88f72196342c9df88bf07ae07d40ed8d3aa197131c48c4d3b91ea057447688bf026e432c0ba87210ee24cdc15a82b7218e23f246ad3c911a934ce69982871a754f9e1a8825ea7cb03440678a0ca7c70e4c53353e18b7616e47f453df8552283a9eec1fd03ea22ea828c13720a14f6e2638d0a91b7240415388da91c3238448453d98d8e1afc140869a9c6b179471a53c985624f22367c6cf00414f5e15489eea7ab0aa44fc53d3854e22d29e8c12b095d4f3e9c484e2a79b0aa44be4a0b8552282a1fdc04b07f54f2e018807a91ab235447853c9855227ca9e3c5ed0bde24429e2d3c5071e0e4445b53c591820e3447753bd855226049de89ee91ab0a9c46a53c1a782234a3eec6d70fb94f0e15882a913d14f0615388e68fbb149c3ee53bd93ee4dec50d525585522862865c91b115a23b447a937b117d38d636386bf20d5238615388e09bf338d41438df89a174ef415893c091bf342c46f90ca915f24fc15488ae9143495445482a711414f061548a06a77f24f415488aca77b237415389049a17237c4834c93992603b468553bba0ee077418c53518d8e1b2c9a85051856e46ca78ccf1920a23cb28f9c48512b940ce32d934110013cbe512898d0c2205742bd81f520651b3e36886cf02464cb2263c4c70d7e3cbc12e92f08fbb183c2f687dd100247ca9dcc271013d3ff60c98ffca76f3c0c2da8f00a76b1b841e353b384ba4eca797d3a51e5e4e4419d930c9e5f131c12e84eb1e5d4ece12c8318a76313ac32853af933229741c58a7885ff057417f538d854e283a7aacf550b6a3d4a9bfca79054e286a986d38f146d32ee98685bb0b6a32ea986ccb90b72335a97ec0db08f5017e06b805ea09b1b1c13f83791edd32de5c683a124c932be65b904d083a1044657504d9996104c7d54f9fa61a16ec2dc8fde898f4e7c24684c72736083c80744c78182123427584c708ba41e42b68a38898f03042634f439eba3d0c20d8c929edf162c13c44c789d628e497a92dd09063e7c27586d10d9e166c1fa856d08da101497e840126f2003400b8cad04be3dbc660814f063a07cc102850b199e41349c8938d0dbe131c992938e9f3f4dfc9cf4cb7996e3f0420a8f9ea7334e644cc53ad996e3ddc20d8fc0a6ff12349bf53ab84f2006c167537f8d8e1afc9bc939b26fe182434c4f2f9e5a16d479753a98ada100297ac1dd25e94e8606b816700bd4dfe226937ea73714f49cd537f89d64de49bf92b714714dfe954937f089a28e29bfc017002a0034365856d26fe016c200858b09be4e841d18b43095d4e9e53782a714213b2e16c8eca9d833c146b282dd1d814dbe365936ea7431b2c95b805d002e097c16793a0a74b2564153893c858b32c41624637a6b218da9bfc3e7080240249bf44c7934e26344cd89810762) (ReplayFast.packedGroup 6 0x14048c484cd1485462623c847b0d8e4622280c5010a061b1c8cc54218a525054367942d2841446e0cb911aa85b2b8404794150a3250b2a1fc48311162a34a1a8665254e128428c85008d9f14943678a88a87b036ca1cc48b12291b3e2948a7b0906023c04b94390d9e11e41f394348d9f1b1c3658483011e025ca1c888b254e122c250890d26a214242f180db07fe076c0ca86cf0176421401b8458a877128495354398a4e2a1aa1bc2b5236550d623c8747099a0ff40f2942f0a1150ce9a88478a85f19a43368550812f50bc218809715c2023ca0a942d8a5250b453d4bc5978a102c5d9542f812e2b8404794150a4a2a24a16cbf9097a1304a15cbb324162c52a11c5250a4e2a3a04bc5250a4e025c547941f8a52149c2188a7c812f025c2238ae11765054626184b7161a054455e4097a856508ca0f9433012e026c21f81e503c60fa40479415090650b423f84d307fa14940f38523151250bc26184b703622c32a19d42307d2023ca0a85290a4a148c24181dd03be078453f942b285a11fc26983fd1512130c25b8b0d036e50baa18c33b148950be290908909d550b6365847309c550ae57084cd08162f1204bd4230a52149453f942b099a120c04b81ef0da211fa04bd4232856134426683e9282a149429181f1012e2a242618523081610645838ab7024245caa15d42315c25054a1484b717cd50a62928a88a84f14a42928a7ea84b10645625423a82a14a428c843114f6508654185f1147949c60079270a83f10dc2948525086629fa570c5b315c2105c5db541d88222e92916c41d15652eee25e8bea95c3023c01b841d1591161e2668bba8aa72b9c2a98ae11546151c916442f8a5214940468587085d506e142922ea51b00d4946523185c648c2047c565011d48b69168ae8a833109ca0c8514a55b1864323408f811e505254fc5290a4a506a2a9cae7159e2b849098ae88a2b1494a0f44978a4a149c2e48496811f150c2a9853d0a4a148c29385150832105c2058ac5153e2fbc5e292d92622014c91584cd17ce12dc2e484970f4a1e7495680db07e240fc011802d162a2bbc047941ca55b01ec01183f08a2b2ecc2dd8b4c81ff149429385c9096603fc956849681ff149433d84b30a29023e04780ff2795024e0498020a11b149429384b70b9242343ec541f8cf61452a0ec02101fe4082846d08d092d109e29485250b06109aa0dc08b08515056a0a8c06a8331e8c3e9541782420082a0ac5b916d90af62e782bca0df147c83754138dca0f4aa08c5830859503e2ff8601254d502e1de861b0da50aae15586e127853fae02e940a9c4f18643244e219fd608ea629ce211c4e10546294d1d9a2634742068d26a81b2314036892ca81715d4202540980e201bc451488f8c421382446c5df0595217e42f888f113617bc432485fa69622342f6885ea69717ac9a554078bba176436954058ba6174436954038ac6182a885c2ab03fe121c88554018c2e18542a853ff8796074c3c7872521e145660ff832922de4562881c1ff22054ff658d903708554fee0ff806b0556440e88180f6a667057c99951b98dce4bc2878c1fb2371239687888e4a7f31b8c34c46b38d66170a9fbc5ff25394fd630c84e0a7e7129c28453f1898240fc3ea8516a7df0ccc93a53c38b3e033c859524798d63abc20d8e7c91b7491c46d53a988024ea44ecc5710da5275e4ec89d6a7834f0c9e049ad935a0ac415388c2935b26b415488c8a7db460c14f85ab27514fae25884bd1fb1278e01090e300a20a7a4ebca4713ae17c44f148cf939e0ac446748e98916121447453e983fe0f22500c6dd14014f9e88180f499233d047ab841b1921363e6c78da0a7bb151c30453db9d1a3e62819d0331cf94f562a39388a32f465c73f8eb90986353a9e8c4bf1cf54f2673f841b18d94efe73f8ea70972353a9dec3a72115053606381c2828f3bcc7334003829a000c0a3496d92da0a9c4b953af834206946a04d8f9b0210346c7534387ce4d0a458c8b1275d36a64f0851112ed34ee6d48d3a9d173ad4745840d1cfd3c5e2bf85be94173c5c5058f1108163c6a38ec02b0e3945562c591549e1306e4784535f83f64f7299bc61b26bd4ca61979336a23b168488e51f78c3a47da98ac625265147062ba9314a29305948a443a5874a470215dc3e3057542ce24590b2a7473974728840d1ca54c6e029931aa5af15bc96b539580a6013c27184e8a68715b42a85303847e09346fa52e98022005c03e52e184aa1d243c752c780a64ada92ac40b082e3d3a0bcc17923b343c41e250dd8a2a1f563ea879a9a2312ec6884e8d9fb212e46df48d99d1a236486e5197a32e355425e8d42a32f130425f8e84938f06040bf89c69e5b03640834ddb9e5a090c6ed517d8ade08d28b3c15d02be295a6d4c2ad1b5134ee69d89cc925724bc153892a8b83170447251558ade4b826e2cc5d1cba09246e251518ada11b42d650fb9cba394420d8c5ca19712144e94c15982a103460d50738836103c7d845c1a1f61702833c4bd0962331a37cc04b0df135ae4d782a71395359e6b38d73096e35aa795d067098612e479550679e2a12ec7854c3ba0ce30a461884b71875419e83384c30972331a833ccab09763282819ceb309863532784c03920193a3686e84bb098639ea744ce8918d610547574dd198d63abc1248dd09c6b)) (q (ReplayFast.packedGroup 6 0x14a42928a7f0a36020c294852514fe025c05d818d201e010480592bc8177031c241845e812f023c2b0853d01062ce496c84f6810710a4a1084830106025c05d808f233a1a4430541098d22181a04bc525012e0424a188966887b08141e84109812e020c292843d08922a5c372810914e9112604b8457101a1e5429281cb08ea112453a44758a4a122c2e2891488af023c2f286b50d5618c2224c3b1148910f604b857b17fd042604785e50d6a072c35585b30b72115a04bc083284602ec35f808f0a4a120c4498a950c7e5084245891501b62df404b8746817702ec04785d50a9e150404186c30d7e1af4292852709062a3c21484df03c607740f5816512ce1d1c21a81090a4a148c5448be3157e00dc8b98bad09722c3a084c525090601840369085122a112408444298106023c1eac63f09d502ee04785d501061afc35d8483086211e423a87468107023c35881cb0906020c36785010a1602ec2a085d30baa17441ea9429162e446c81884df287e2674530838b091610a4486857b0b7616cc2bf8a8b0d0a27548ef8a6c87ab020c2928431151102ee36784830cda10f41ea80bb254e10c4a1a40bb810614043368431011e158428585e50d6207440e584830a36146422c899d151a028405d8393147d0f56a1084830d9e19b421e852307a910f61f583e907ce50ca1ead2a7254a223ca178551087a1d1c0f783d50da519b604194288a03020c2928a890d9e023c24184310a0246241f585d507fa13343e2919b0cda2e0c22a47c5811e168c5c18bee8d9f149c0418a868357174c2ea92c2817706ac8544083817618a404786070a4a149c0418a8f011e120c28c85250a4e2a3c3328431266a1754280462f832e19c41bc40bb8106149c4b28083152214942938a8f011e02ec4d08a43027e1b3c549852b15862a6c31746cf8a4e020c0478a91148602ec4d08525151e1b3c1c48a630ce2428a367c6750a4e020c0478a91148604fc05d89a10a4a2a3c367860b0ba6428a367c08f0ac21b3c5db8b1917422b0c0dd8be909622fea367c5b90b662d9205dc5271486149c05d8a73077204e40cc85e50d6207440e586ab010218bc5498393115d18be29388910a4a2a3c2918665281e502c3698a570c760c8c58040bb8272066429388910a4a2a3c358852303a2072c35583c101762a4c332940f148602041998a9b160218ec36940bb8bca22bc1c983911469020e05d80830a4a50f227bca9d284a2eca22bc3cb10c618ba1eac6c509ae11d205dc0bb0106079488481ef0a46023ca0283d50c0613aca0a43d58176120c218847907fa0f9c04181e5221207bc291808f280a038c06d81eb03be186483286d30cda2e0c1ea84df09ee115c9e5908487ab0ff41f38b830862133432185010a3611649e583d5191e41dc1d743d586fe0f5445840bb810607ac04786cb0b4e168c23b84e307d617545c18b3881071f142418ae10f8a1b1c04188c1099a11cc2848191032a120c2d183ff07ce2df404780bb0d9e2e0a05dc3e70042120c05d4a9d882e48b2460c483118122be289918f05d51f1624187c5153a1d1c457847a970715842a848af8b46023c29284832686122c2b088af12292a763e2848316fa020c0479437153a133459c4b7d8b4e0ff423f4b39978a105ca0e4a9d81061f14275808f0a4a120c3218967153a11fc1fe9437091624545228ae906460cdc1998a5913ba4d9453a4ae99712105c5c14a9d8b4e11cca1b8ad9141629641918a448f8b020c04785250a46175c36784eb0c862914825896714b20c8c54e8b89280a10442398b848853023c2ea85d70b8e10a2367c08f0baa175c2e384290b66105c20e8bb724122b22214c5250a4e2f545be8be70232127c3e287b3084e2ffa041c08f0a521494293848326b650ac36585ab2672171c2eb85d50d9e137c23981e3179e2f8c5bc8119093e1f143d9842f08522a7c59c8083209a2ba299cc6cb0b46023c99c8bef0ac24d0aa15c08f0a46120c3a3847f28560ff45f7943787d2158404b535b89064d6c570542ba80a17542e881ed09bd4d6ea10808f09064d6c2ea86cb26b24a9aa10c08f282b15845f7cbad082e2fba9adc6cb0d9e137c2399030a54b151c1fe888ea33306440105165894218749ad488fa54e11e423f843d03d6223c2a85085975a106455f503183c607ac952850895c310c43a3447583ca11d428446cf89ba136c0f586cb08fd05461979030818b45941e340bb818a1162047c08f15c22fba04bc4330aa1023e29485250a4e120c04b80bb151e29fc04784cd25fa50e2047c6cf15c2023ca0a8be7096e12eca1540bba842025c047852702a202ec1f59085233250ec5495199a842025c24191990a3246228ccd2250175421629384830e8e11e40f284cd22122a4a05dc1512842025c0478483210a50cc1f39435012e1b1c2848b17090650840a8908528660ffc28086cf15c2023ca0a848b0a3202ec48d50858906140429385191525054636794150a4e17c452180972882120c047942128660f9ca1a808f0d9e5084a0a848315c2025c8cc850b2882446ca1983e709a61b1c58b850907fe122ca1b80bb832206540ed83e7004202ec8428061006e05445d954378d8e072c45f88fd254e22b42f18139286d51062419415011e025c36794210be20faca1684cd09424a9c23c542d8a4e290a8ccc5f10a4e) (ReplayFast.packedGroup 6 0x53c0e68861108e08141eb854f0a861b9c302913704fe226444b9323107909fe1c9838710f907360098205003215240e691dd07b208e4971827f00fa41820e6c013003e053c2a79137059e50c41f38837148e220c424887b107e0ecc0bf81f5026e073443882b7064605746ae85290a9e150c30283e910be36642319194906f150c1bf8013003e053c89b8861106e50d441d483790be153c2a18605226e0f9c1f5884110fa21d441b86d702820cec0fa924910ba2b6443b48418a9e007c89b82cf039a21148eb8840908b05fc0fa81371ac60adc43588730cb61b5c9a6483b908a212c531884290730584954887e8e5b139458184e2830b058443f8543002650d42a480d9277a4b9c8c486bf21a20a7a0b0c87f02c21cb4423886105de20c4a1883e907d644dc84891e10d761b9c58b8185112e298c43c483583f601ac94b472d8e5a21fa186c30d047120ce10191dc8e5b150c43780132869058643f94331062142ca1883e707d607dca1b913702c220cc41a81cd10d2216c433852901a20e2409b83b302fe196c0d4872d0e661bf440d815b02be42f443688710c32138a41ac543002650d4439483382c244dc4189431003e153c17782d1033220cc442886510f920ce41988788e7305741da8739236d20ce0fb850b20a221820b0c83128620584068883882c320c40b08835039b1f049b54161a862073489b816102fe20da0e6c5291071058689b83b503ee210441b838b02c207643c09129056e20ca0b0c54f0a8615342a483e707d6056c0b0883b09c6186441f81cd106550de43f8b01063a44dc41881f72862220429480d110f220f444583b302fe04e48ca83e707d605740af886f15b22242a1ac7c104294c0603d8c9ca3af298c41a489b9fea0a7a44ac20323ad0eae10183ab2189061643e8885112a226c42088730b3a1b741d981850a52034432f81fb26014dee1d486a090bb219c41b887b10ba4dec43e5433a8620f941f4848f08a94dae2a18013042921962948865056e212c00f80131082053c0ae813706464dac69e534d828217c49a654318b560f9c1f480e5090150ae00c801300f550a625a84b118511a8e07286a2a84b474c414812702a550861a483d2a83b0d2430d831703ba0f62817c5eb205d505e80091a087ab0f5414e54158c7e1ba29e5c2b113994ee636984fd26c94ebe10283d8a6cb501c257535ba4721172877c3a121dd4d6618c933f8ae218949154fc583264ee26cecf771f8a130c6ce53398dc6139432753358ae21864915436b8b1e0dac13c509d80a642724d5c9ab136926f61998323137926ae15389aaa667233415489b0913f227c15782ad11514cb64db82af11d54c2698488e7055e26d2984c2ad05622312480c2ad12014bbe35d85e2a567186c952c6e30c9d49ae27a8520a48714fc921522da02204ac81d51c583be1afc14e489f913e0ac4497519d82ca3f428cdc5d5095d466636586bf0c9d463e2ff86010aa146261d390b8a2ff45fc2dd9308a2ff3de42dc8f9693f34bbc7ef49a18dce2682483c32313f1233e46782af055a241a8b7d001053d453615782b113953d567798f54a21318643128352a19b0ebc1414af18dca2bc26d9cdb309863f8a851c25d0c99024e02983e70062024a84fc2870b0a3e840028266a12b09749015085a00a00b48bf447588ea22827e8c61909bd281615682a314090afe2a58fd084d30d6415f8268a0bb20a4825504d82be4174999503181b20a7a808c625267d403e27a8acc97872f0c590500b84e619bc1be4fd184de20823b8c77121c93cfe23492c09e5711a47f54d67844a0a7a3abc757212533c619482a70b811ede2cc87b7213d07ce0f9904a97e714fc2a5860a97db0ac447549099212234415889d092130ab4157890896af2fcc5ab85b517d92fbe14392cc97cf12f49684bc5850e49aa5dac697280514b6296914c86b705fc1ad4bb1a04205521b3c36705a107261d283790cd6182a07cc033282d03ce07981c901f11ace3598634970707fc15880d1219a4a8a5bec383220e05fc8e24b4b8d5a0d7a59cc66721292c061d4941295d33fac8d34a9d98e63af420d8e8495371b9c8f04a938a7a2a462a3860a94c70e240e64219855e086452bc0cf0b3e1ffc89280f693430d2430d864e91833cac6b346138c2626ea449cacd15b1223e0bb81fd22dd0af608c82bc90c73d1c79f84111e751f169ac84df03e204848f547958aba15642af8fe88ee340ec80046f9877a058c99686ef8c360c5a367c6ef043d1a1607680a88cdb00ac0cf80ac8c632ed45a585b51761158681092c88a4736cc7c684b91fa114060fe81ff11590dc61b892b288cf168423344f7a75e337c0d18cf0893b082c04486ea88eb0c8c46a445784121be2224c1170976172424e4429a022099a0e6c325056e196c2f687690ee21dec0e643d5a38203947f5419580da05ca05dc1dd20ed025e30c84da811f0efc2d486d2810706548cc403d807a2fbc04783d5010602ec01e852909ee4b642a392c70a4e29f45f784d3099a025c2928a7f011e148c21486030cca146436981e702a510a605d8083007a14a45f78feb0a4e29f40478643262a2ba44ae8a5308270c8c51e403d812e120c8078037007a042c04192bc8177020c294895d010614a405d899b012e023c53d8b39027248248078041160e104c55240bb8106)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1a7e9c559005e0fc27dec0c120bd3ed651f81371339121e541848712353eb62448a7a9f5712bc2ea86610d393e762f885130d05289e0078a269eff045c25c849a8def157c25e867b0dee1f627bbc66526313dae38290b090b7060442d445b8862116a00ec33300393ca633484a725853c6e02d8f6a9e0f34740df40e381c6008205bc0b725b528d634b85d52656431a518c6650d35119e4f48a311442119c51a4e2b83e63fac98a4de98d961afc3244de183f601b48018a009b330eb40e14d698082483a6b3c5d70ac6474c1658011044a08524ecc56d13b1004e009918e9ac7004c8d142bf80260afa07cc01301f13576009942e8107004c04149e38026278a68ec01322b533ee00994009917004c88f4c838026503a618c01322bd30b60098ffc97cf004c8ae4be180264a9a5efc01323192f7600991ea97b7004c8fa4bd9802641a22d2c0130b492f2e0099172977b004c88c4821802620825d4c01321112e56009907e838b004c0e24b83802641ea5bac01320452d4e00990068eeb004c804460d80261832010c01300411546009855086031e3c3c587750ef60c025a7c53710211fde5e387f723f52d2e0a983ae82f307f40bc486790ce11620f4c1e703d1210e36d8842966b151c8b242ab83fe0aaa58bc0d122152c2e373942086cf049c1b345078cca141a572c55f17cd2aee0c893f2952f18549fb49ad807a2c2a480c03d16a5226601e8ba8912f00f455d4895807a2f7a448c03d17b9222e01e8b74910b00f459a4883807a2b92440c03d17c121fe01e8bca90f700f45ec4875807a2ef2439c03d17b521be00990e290070c9440142eb83ea0baa162c61f058921b619993248f5307e43d4486b865247e2434d0c12641219e22f851b087d218606d874690b714448db4855807a2e52429c34d106d214618e83c4909f1afc8b0484d8d7e077c83b484781a2440a421c38527d120f619e93fa906304dc035817686271cbc3c683c481770c5418986bd017520be0fd806b02e10c065a583008d13186c1a746878d121a94343482d899a460a415c6390c7e1b4a40bc4bf09723ca2407c6cb0d7e191a3edc6170aed118e7bf8463102d153e2878513152d13de27b8cfa87d707e40fb890487d31f6c4d643e787ce0e3c1c6899e87cf29041c8898a87cb13ac8d343dba29a2404465401f803e322c20a8f46803f103c2068c968027004c430401d80da440a00cc6e122b1004e41e888b0032004c00f83db0a9e055400e40198a9e0fa400c83e500260f9c980401d827e007443a83e507d6366c6b4864310e5153e1ed888b0a9e04fc41e454f90ea007c00983e707d6153c4488ad90c3221bc41e815509c605740f181dd03d6203c41691dd105621fc41886e105624562416c8510afe01c461b482b90ea477c43f92e70dc249dc423480f907a007443a80190026018403e807b23be040443f86e124ea448494c88468a9f1314272454d869a2c022a4c81d03ca203a1fbd3471bd210546f042bb9e0e3c4420a8c80834f320c2068c8682c3103c20d8f1a803b20f400e887b063a21d42a7801f0a920b3c0d3861b110a058443f91df26e9069e00e8875034e477c15d43e987ce0fa4241848525fa220215ec61b27650aee441887e834f069c4268323109d069e19b832d10b500769b5887b063a21d42a7801f003a058419482bb034e21aa15dc019002601ec1f383eb05760af456c886e857b21d49ae886c85770584a1882bb10d220bc24383f717050aee43a854f003e069e11281a684c70b5c15e401d84c6007400c801300f60f941f38c6310f621d42a7801f059e0aeca0e82a510fd13be3cb91250ffd098e00e887b10ea153c00f82cf04c6214a168c41b1c550aee43d88750a9e007c167882d04c75074199887e834f0b3c22b401d863a21ec441887f003a0c8c430401d8032152411d801f0a9e0b4400e854d04f2004c03d886710d620bc42a8895112e1c44397884302fe07ec415801f07ca004c1f383e907d6216c0a78387026e307c8db8c1d185a30c46158c23034e098ca1484ef0096029415d4895912a21d244bc85b019e07ec00f83e500260f9c421814f026e307c60e8c2918560a1c20580f690f721ec442c33310c1220e194833310b521ee18e887510fe1b9c43d83d290fb186c18c487b873621fa43cc6e707360f4a43bc6dd0af6054243ac4eb07b521ce6d284b71b0121c625b8fbc90d701b441748658dca4bc242fc201017a3cb242ec40d1a8520fe19b8343148d20e606c8d668ffb0abc859477fa5ee43123b3d3490efd125636d9102892701ac10c41e983d21b4a15ec55f0b960af43b387fd249d115e30d831487f30fe47c543db87b60f947c58e7d07f316d47c643db87ce0fa41ed8f9d081a3ed21edc3db0aba15647ef43db907200641f2801307ce21749b5825911de41542c1883f011600b41ed83e707d602a49fe87050e1a1e8c3d0941125a216d47e78fab1bea124c24a83f908ad21761f38fad081a3f7a425c18b06e920fe42583e51a263e2c41f83e507ce3db441c810108223dda425c83f10720f941f38d1d020221269a9840b082e3eaa422c5270a4a127a420c7050f462d3a41fd42b107120ee373908a90730f941f38a38906f1b9c1e9454389de48a2231cdb509723f4a13fc649039b1b1434d418584f20a0a0b0c83902c2061443f801f0026) (ReplayFast.packedGroup 6 0x2972955d2ab071a28b2a37c9992556264aa36c9c113c226e44ef8a6313910fde1fb8c42a8d70b248fb82ca9f2b30b47ca5469951a29841c28a6ca8cf4294a015465943627dc50c89ef14c627faa31c9b913c20e4c4bb52a784e64a9c1bc42c784e20de4163860ca8c31dd426f545f84fa4284a01536b80ee18343ba812509c53e5604c82789f033e549b58f811305517609290e2a8b718649525459820a03f40f8452d8a5a1b4aa2bc5d50259515602c8236a8a70da486954518d8e1a7aa27c4c309763d0283fcab520fd512e960944aa89b40448e08ad8a89747048f18400a893381c20d8c50a88f0b0c1a754458382070c0198d1c8a07020c281544383c6027c5a95441a62e14829a9c4ad08c5177e1bd818f0bbe0dda7b6c3bd16a600840f881270635272e49989cd065227024adc9cb065226fa424d35310923db42088f8a867f20fc19f83310672256a19fca4706860cfc4a144a7894e054aa1fc3bb03e13f9e01c9026990b12fc7f34c81990a320420e84191e2132066408417190d3f2690486489f470f9427444fb887e13ec22f409b8136020c21f4cdb9f463dec2068fc8998b32a466d84b719894a5e5ad929703e150f67a48c9908363d8a574cae9202124d67f59010925f24b44978335126950ee20d8c709b8f39bc62f841b1cc535167378c5f0492371a67accfd19e6103467a485d9aa221746a2543994c62542a1bc5590aaa3a0aa1ac1fb117d50a630f831694b70c8c52d5249865e0cec5124907a49250a419d8906a85350a449f534f9392196c4f046358dba18d248fd34f123e050449b534d86fa19ac9a6543388c62582a18d29f175150be335837ca8431b14a10542b99f6191a873d0e70c92186c11d5429864a24e2a10c5930c3d504609185dea62f19c498b540f80ea4a32a05c18f03e2048c1be5407a096460aa02c4350e8d4fce9f985de83df07840f78106a0bb417481d5401869a32329fdd0c719813c6e3738f1aa7ef016411953f386220c2412f53e9a0c63e129cbc03f272d4c863479320a78f040c07d81f09a1f0efc14d829d00aa343a60ac0550471304e8d0840491a7304c60a841b11a54ee65ad8402a4ef101c51c4ccd999a3e3420d8fde9a2f1b8c8594d0fa0fe08e2609cd0f1a2e10546094fe7a4ee3f9a9d4c4bf13054dae4c184c31f293f4e09680208c4328dc7e989588a5b14b43108550a6cb251c1978a2491c7005c82948a391ce228c19488e2a6c713ac71384e4a6bb440435f92f0a69b19bc2a85083877e2764841534988363fa29a3cce71812106c671533d89ea48d2992d2350a32117a991c4e50dc6389a692c4b909863492674c125218533966718ce9096e3392990c6950da549ae9358458a633130c2608f88a60327642024c2b9856362461b840f1b2530ae980841b081a30aa980cc29082a35fa30fc6230c3e154297ec58d0da536ce6d98f8ca5e718ec32086d2a4ef130c2608f92a34740c48d15255825a21ba821d3c711d53ebe31e86450da53d4e26986d29e9b3fac00f4f3b82ba49da77ec40325b2135482181f09a4f18345ee809e9a273bf47ae862b1ebd218e43192551ea610347a64c578836315a659c77525813156616837a98a73ebc9798ca9081a32ca168cc531a260b4462a4d13881a103c62c4c8d99f6192200fc01f191a3cea60bcd27182e344a8a1c3d107a6077c8a152f78aee2e0a96bd2dd25b50c362b9830ca5631b8c34d4f4f8d8a1aec3244c8d9e9e106c64652a7858e154294cd0c70aa14a5e26a8402a50b00442ef4d09840a0432608cd091822106c6865275823e008245bc67b0d0239ca44ed275116e228c0a0889c916f04e409f88b6a4eb22ac4758137117942de85b923aa49f13a498a8948a493291c9b18936a463026c0f851f9810614128fac1e103de04328f5d1ed0a0a48e43639030a3af09cc2c9514b809e452c03d51b7991625228d1c07b002e358a8c7d23b093a1c128c6c2ad266145ce2428a828bbf177c1665165890a266a8b0c48514791fde2e587f6a2bf163421f44ff89fe07a23dbc5850f6d45761b98278a2b7020c21c809ea29b064c0c78020a29703049b94685804a1a1289ac8e1258e347a500c59f05522802892c34b2261447e06f80d5091d436e86d845884ef09dc0c991349eff11a4872405980b201540f84dbb8b923dfa6d6c2dd25090f5696b83d5238106b60d681f09b1b137c0b281549b0700cc8134983930636346d684bd1b05363625884b31b19260e4c18dbaa23302640f84f1b8c364cf23fec0d10b3a1ff21cec20303160e740de4b5b96b63c6a4eccb5b13b120ae5ad882a911b2d6c446510b96b64ee2871cb5b26c92ec65ad8bb08f8b2d6c3e2408f96b6023a2b0cb5b0ac11be65ad86f8a1a72d6c95850cf96b6501a863cb5b280942f65ad93a89c432d6c71050b396b6502a656cb5b1959177e5ad85de97b32d6c5ec412596b604925e5cb5b179542265ad914aa02f2d6c80b429796b60a5a83fcb5b219d41ee5ad90d297532d6c5d44b7596b62dd2813cb5b204d40865ad90208da72d6c36941f196b607c23d4c13914050c4e0fc838d06261ea2834cb5b035a409a82acb5b1e36101280fc5cb05e24a1480f9230a0a3172491b5023874e0d52804c8a1027e236a452c8a5063e22a2803c06b0001400e060807e9fa70c8c527479f8f3e3f4a7fec5fb0a6e)) (q (ReplayFast.packedGroup 6 0x51041d74b979f8a0082513ca271a2a068c6714a27834a067c6c349e3a64a116203cd00300f1260e041850892573574282484d8b66354a3f7ce9b109a3aba27fc6cb28410dc664586bd07a50d9e167937921a506160c2892a83db048ca3a40799b76335403c41c79f02260c2608f86830b0ab471a4079a406071c03c84eb1606139403f8105030a0ee48dc86e707ae123427f4185838e01e427592e9239e2c0c272807f213a07b401a90ff144e1dd429f8541069e138c3248e59095e1b8ca2c818d26560ebc0c241ed838e13ac97491cf00fe00d451389e3069e37a20e3d2030fde071c03c807f020a03f41b8864d292e203c1a783b90dce191c1eb907b0c2a18646748463147e07b497c89d50b6a37da0f6c1ed06ce51623f7c07f038e4ebc1b8909d234e186c326880f24d60c149a990311409071e0e3835300fe0dc472b8865087a0e6c01a8b971b8a51b20e3d20300fe395c0e392f10d7a00d43f741c79cae01fc954807906e243cc97483bd00fe041401a90ff251a2e5c7b68541202e275c0e38df70b6a4be2879d2df1b623e2c7f084c3147d3db67f085b51fc5395e1aa8e569cb31b343618648944f4ba48e78079006a43fc5cb8b530a823db24d5ca271355395e84e833f1e3126f619b89bc9c2308c43ed437186e236ee97492c886e33354901837095d31a2c332915f08b9256e6a184b11a950dc6708807f00f24ba4246837115d22c0c2728e592372256c46c919721fe19242a086c30dc64ae4a4d495b898a40ac4ad8e5f1a7e398472887d90f321f0c6dd8e57099a4e8a72cc07f00f238442468ae909ca2c0c1b881050c8a0d3c1dc83d709ff01e408280fd006a43fc946827b172e4c6c80b90f3273613fa574c37120662ba48dc895b1cb12ba61b8834f0dce4ab48fa437180f20ef457484e502d651641b8931520963faca3d8ad886e30ef403c8ae909ca05aca2c861b0c8a0dc4935d2ff25190dc61de947b26362b6496a837126012ba603c8ae923eb2dcc47744ff89fe5172574c3bd02d640ec574947b28b13db608280fd077a186c7b681c728b143be6a88ebd05ba39220e3c1c7059e0db41414e1199aa13ac901902b00fe039c81990ef24f23abc67c8e7d04f650dc1f8926f1c2143be96f8eae9c773fe42eb8e03824e048ca1f82ca9a1334fc73082dd1c7525369308e0289f74b0c1d74321866e0cc4190894c80f3335403f8d0900f101f6157889c80f343fc29f803521de4274497807923ea4b3c9b994a1239e01f4656948d09f5289e15682a313d113ee22f843f0a322c0c9354079a1fe14fc01a90ef144e0fa4a548079077e219c27d937ca6171b8c32450ef806a43bc03e50bba17603544334c9fa616327ca0854ad8bae182aa55c0130a4152a684e91c707d1529e30592fda6f2431a2c4c58925f952961728ebca91b471c69d537d840e405a95dd15f257642ca9b0c13702ed43be02988e08b1b16242c68faea16f13d4255502ba91a00bc0168cde9b27161485b484d8b663ac223dc47b109a11e2684d2e9006a34224e7c20121dd102e2058d92925f335422c4297811e40ac14b433f867e24bc4e7834126c1273e9be89cea94718045d454a1a13a212280fc6e70c36407aa4fc725105d162e2c7858b25e5527619b8960993f4c2c64f84bf1fc932363718c8ca82f1b8c34e497da82e471a4b6c97d055a25b29a8c51d03851e263c49132a4d74dcc935845ea51709bc94550db83e20a4443e46d18a8a14fc86d44f98da2110c29084f926a149ae272926b09c535ae7c58db109863f82502ca051ad50dce13c83bb0da60dcca2c549ba32e2364272852109f3134427c9458a933014c96a54978d8a1aec3235493a92648e2684cbdd1a1152567398d410986398aa49c62f246951ce2c8845ca67b116499e845e92b7256ca398a4d065a2582981c1e103793ea67ed8f89081a3ea26e2d3031b89297e2448a5ea923169414f548f8f0e0e52a46ccf30056350aa45c6c529131b1c2bb497d92da0a8c4be54119f3213047c853bba022139a3f7cb970fdd4a2e11885509fbf187c6454869a38215d44344df79fbe090c6fb52799cd63acc1728d4ca05f1d9480a92289c1742c4056808b1c15407e1a493ba8f5307d43d44f9d85c6407a2d0c3931f39107e2d0841e8daf1b5c8174cf183fa33c20f6c1ed282128062458a00857f14fc15f5261805a498213bc03f2515037606e8276957719a455d507f842e41fa39cc1f50e711b3e10486ce915f07d4457502f865e40ba0e4c18b039133c62cf8cf089df07f493c42a5854a13ba9e1c2af27854a9e0c792a69f1f3e247c784c11b09436e2a590da89f713ec22c54578bae515a7b6d2ff1ed951f6a3e947fa8fe0e3c1c8898ca90f0cdc51b5485a906256451b83371399520ea418333066224caa41c947067a26e2a40cb53062d4ea698b83aea5174a2c9324f87896a4ea47c3547f946e0e4c4cc547d934e29e41c68a48932f29c41c98996a8f71784995882894df0cec5374963866a0ccc4b1539384f64e4aa1cc94712d22554a1c896aa8f309c41be46218c4251dea3b8947063e2542a3bc32906662892953d2a706f551d609381f092b7256c4985473867a0c9c4a75471831e4f1a942d285042949ee00d819324f5376e7808e4f049e31fa6e2cddb1cb130fe61f8dc4a8df397420b8e50a55751bc9558a37070e) (ReplayFast.packedGroup 6 0x3c2e25a8f0a8bd7121c2f591c494fb149c2948a7ca14b42941d7408f802633ec04752a780364a9c13c4fd39a3a3f4a39cc17f0e71427e64b82411bbd3fbe25089d69fb71b4c2bb8d5c9f133fbc5234cc99f12332420d8fda9d8305549078ec09d4f3a9c25b8eb89fcb328473f841b25593f567f28fd49f730b047dc506983ce41a2708c243213d16a62d48e10894f1aec95c41918322129a1b7c59106dd273e05e89ce95e30e7c5784efd80a63bf2942c6bd27e50b1e163837a9a4f01dc69351ffa3fe4a12974c28128bd4b063739400a0d3076c8344de18916378295cc6c728a54ab67f28eb4934f269c4ce51c59f5a2432298c7ed0a6135961e991c507a1338667f81a5034633824a9c0892162254c1334cff9aca3bfc0d08cfe9d83046c27148f7920e0aa447b4127859a0b2c09390be9d2b089498a4e73855223e249bc937148d124e2498a3693d31af44f44ca59ce63a52650cca11949272e4e58ec0a51b0b3495382ca8b7b1b742de5279807e409a7bccf792095474611683189ce747446aa82df1ce5474617082e31a81228646f833b114124de49d8341126d3fbe4c4834112413a567278e6105ca34fa6d2c1ed059120f637083cb107a1e3c0e9949e8313062404f48079c26201c74a4d9b9b4a13042598d9a9f8f0ac49e64d31849234c202ad0010d4601527dccfef0041132e307815f23a2132a6cfcda51f7212ec6cf4fbf9d4e353c25d8eb89b4b36947df84b51f8d26a611389a8a4df089c5ef461d8c3a363211dcbdf04752bd60088add0a8e2bd28bed48b0aa1102e20b840aa2930c241b486d2a22b037c23f4f81891623b27afc26d10dd158601080df280906f62b081bc9de314bc9dc4dfb9f0233ca6dac3bb28e136861e786e89b030a9c4f64cbd94c648ba63bc40d18ed1066808944a846732f4119841708323362531d0c114c503869f680e101ca100a410c821222a21ba6bbcd811b42106c6174d5fa7923ad2627ccd1048237ea531d17d1fd614f498f484f8532213c14d49199232298c4764a999abe3d7c6da82d91de129a6410914910df21bc14c49a985262f7a286c50d1219265653489a9071226524c9c993070e4f8a48dc243049e313a286c91b0a1a24524d2ca8b134a144c54c4d5f9abe0b9416e8ed09abf357c16d8d76a4d72464531c91b11ea298c47e46a9824242ba263d3c10d52131a73fce7b1d0a12cc73f5255a77e12d49e8521f856228da5f6cbed1465480e0d88826a3eb1b1c88051cfa30640ec9174971870225c2613cd751af2106c613517da1823fac41093d50531457e01f916ca2770f9c45885dd038d4466218909aa1ff47a401292eb216143ce5c690af02360c6a869c23b069608da64dcc9b1eca106c7a550738bba22c27e5c29903ca07ac92a4cab83ca077c0de4b5390de0a722d6cb2502aa2d4c08f831a846732ac20e8f9880ab4704119917d00aa1202244c8ad09122572071c5ad0da5037e06f80e2997b32f47e54493a0e627ba0dbc1fb092506c60db81b103e13eee1a484ea9ef3380c81d4b25801e2c922d6d07f0b5936de7bc8fbb096e3f2a678ca37144a27bc6788946992b2d4c18d4c19899a3b82513cc19192a289c20d8db720cf067c69444718592223416581ed08e24de27a2c1a3034a4d1a64acc951e8a106c7b04fe5a7d63e0c2598f989fab3f947c884b71fa932868338ca1096632aa6c3d0d31b0e0e3c1c08a669ee71af47b950d3870a28da2eecb43159a0ddc1ba85dd265541ce2cf85c0934f269c28689a29faf199c4464f738d8a1b2c2964e03959a2d0c4144dab85964de44464993934e0e244c94d7d917e12244cd4a09949226341c58a2c93d31b1436586cd0a5926ce70182cc86df02741b78278927727a4504833b12750e0e4d9896f070626d2692c2e31969346e9ed8fd71b5612dc6c44cb5996a41cc7b984151f31275e6ae85088c27275c3098a4699cb3394688cd251a22346a6acc0ed27f9272e4e582e305ae35624e5cd7d05aa3b52452d08913962292867d21f0ce22b3284ecb830d3541ee5ad81f120aa037c010494180220b3a04ac0952231229684489408577047c86941a7914a228a0b0c2bb02c2069a801d23905053e2e272930109c53cce4e089b9064624ca510c61714413be677c8c7f98fe106c7804f319e663ce433f8f309ce339cc738867b1cd93e1e38580009f0333f420d8c0c898f4f1426388ba9d870b747614f6d83d6510a7a0cf6d1f023d044ac4f8186760ccc53b4d5785b60b946ab4f6d948e28dc1a089469e830cd44b44e338d8a15da711c9b513860e244e84c5783ee22b2061ce3318ae388a059c0c30166322a772c45706413b8686784a8939709cc2a843218642272a76cd07f28a9328e7f5931508024b042b88318854316ac1504a218c32101a4a1d3ad1286332c20b8ca29287107420c8f8a854303941504941a276154230fc1dd218917f630f83148bef15642ae8f348a6317f429885f6864f17a429d4321864228844a183271281288619e832d14413abea41948712b1395e8c18573a076400426d84dd0ae640a271ac1ed059d29a61c3839314d1265e4ce8a6d070629821c2ca2d070a29221f3c3e7132e28ca6d3cd851b4e12c46d744fba3da13ea6fbcee11db210347724dc58af6277a6ddd331071a45926c3ca5d071229e26a9c4b51e81345694f92f699c7))) (q (q (ReplayFast.packedGroup 6 0x4bd406a80d72352095c01f827b21d20084907845d022233942628619233a47dc3228f8b0b1a19cc27684991bf63f946af8795184e1fdca24449981ce3454283849900023f5465087050836406c7c98de317de389268ad38d1faa328420d9347096616d47c24ce58806139451c4ce38102017a664c6bd25dd30ee4a381fd146d2cc602f80c116620204275820525ea4b748f0803f21d21af49078d8d1de228e2613d43b1d051fde3fb841b209e31ca3fbce3d0fee3a123cacebd1c2a3aec8278e808933141c7c88795005a0fc43cc87a10f861c3424c923b1c5d2cc6060805f02164bd42468257007e0d4427590e9248245b48088a388ec72e3c143876293e31b8c3de8fd7256125ee65e8c628adb15b4598416d9b36367a02dc05b02d922de18289b28e731b84277471d81b23ef2360c61925391a562da8cd080bf030402f466189a233a2313c67f116e3afa296ceb70cfa3ae2284d37d1a8510a60cf8d1880970a1c025842887bf0f7c143804b0d9d141e69485b51a5511c634c90e11a2904b663084151ce9034e2668c62818715a4110405fa5ba017c96d83a725ba017c96d82011e5a4b4c8748257139e083c13d8bdd01a60d2c0968111248e039c60b80c307f200b41ee932f231e106c0238df4825b4b7497a82010a5e06643228dab025a13942668c6308e2339c46982d118a632d461585b524c20b7476e447181ce234c1688c53196a30ac00084c30e0a406c2da8bef1bc9034e87492f504ae0d44275922d1b2e28e202fc0d300be4bd496e8471040a0d1c830915707ae041c29780d70d76042c87492dd041e0a0c5ee850708ba48e436092348a0f148422185090946129e2018a3888e3034c02f825708e20d2c407903121d2084414194972562042c96e84a7091a117491c92350b221b04a1544a78a42110c28490630c5e22c47a1447181a6017c12b90e906a2084423884a71e8633241f389a50af6327a253c6e906a243a42908f431162491c76692c5015511c614192f50f7a40c423886bd25ea0c6c35087bd2062042c2218519159a118c7a192470e3a339a238c69b213a198c33086672756478a069c05f01a60d2c8ef821104f6525c08590e925ea4b740738471075e4e4c1ab90631fa2461c290848d08ba451c6c94471901e525c37193f9279a50aa069c05f021643a497a92dd04ae083c13d92e301a60814954834720be0f3c1cd852f08e2035c5ee8a39260210140968d970946426a069c25704f64b8c108805f021643a497a92dd06a2141c069831b08ba189c256812b10522b348d384a7074610dc6d091510a59189e0e3938d248d141e1a8810b21d2095c02f827b25c6084497a8695091a110c27f831b0a0e0ebc8a480ab248d141e7bb932113e23602250c4d70ae2176431340d38d8a0c24870939280bf13ac322863d021643a412b80d3091a1394250845d25ea4b741078283013a48d402f84cd23d5017e02f84e309460082250c10b088613948ef90e925ba084425084cd0e7214848c3850911621b1c81885068e731ef495890310cce4aac283cdc727da309a250d2f509c6141c2908fdb094216944bd45078f7a38ca069c4eb0c7a0d2c12b84e523be43a497a92dd042209ec97180d30a0e13340e38a3f14da1b8452a89611e762672283c27b09c6418c28383af272652249a64507a53e1f6ca1840d38216139496e850b08861ce426680d327c60eba069c10b091a0dfc96e86750746141c61d942701a530ee07388d919ca30ec68d802508364ebc9f692ed159634e239cd2f509c6418c39c867519c51ce6073932a81a728fc5078a7b14c225844ce8a5501a61ce29a3d3471f35051e7aa81469ad74b7c6b554058c9a4a94305540193b2101a808d01123c6102234ac6951b414fde68d824f18754fce12b827d05313e467c885b51f254fb69cc938d02824c3287ec68b21f9098e17882628137026c22e515da9261172698cd511a6230820f4c09903d2163c8ae53eb8afe37129f1d1870a414f7633e93a78b0a0caa4bdcc631856007c65a88d3033e0b944bd82a713113606290867501ce09ec9954ce79b0228ca38ec0e70e3a15ec9d3471d9b7a1c74673538da71a29b2995cc2b11a600ac9954e699a8239a425c8e62a7b734d46f884b91bc9224e449904a9aa712fc6a953d580ba0082787cf0f102e35b29e8c7950aaa156c7cc53cd8886164a9e4c53d27b94f1661582df003d461e338918723d9313666b824318994ee63ca93afa75e3e642ad8f96a75f15542ab8f9aa5ab4b546c553ad9d76335c1208dfca2f31b0c8bc537d9aa2106c61053478b6a3e6296ac2e51f350cae2ad832a9f074b546314dbb9b7645826cbc1ef268d1c7638e9005005a1e843868b1b0002067c6cb471d9b123e0c38e8f98a68f4b747784dbd9ec636f41728fe899cf339c1728d2c9b27234c615802b1b254cae6298cb50ab64caa6c9c2d111a6364c629532b98a6234c56582d0969747b45a54485890a294a992c3b925ba41849fb531f977a4bd28bec379201645f297bc50125ee07ec4824c5783ea315a7a5c81d075d3b3683283090c5d35d67a58ecd05ba35d297fc03b04294be61248ebca5ef14044ac4e338d3638cc84e4c4f9c52022468c4c49989e093c1218c48a57308948d052ad897a12c47555083a1060a7a6e7c2491b9d33ae606824919d53da61ee83df1ed1) (ReplayFast.packedGroup 6 0xee44a484191f922d8c5a28b2916ce2d54a1b856905a61c6a683c3bd077e0ee45c08419169133c687a8ab5042e097c90b8b5691af0eec1df83b911ae27ea672c7db0aa1338e7988f051dfe19ec7814cd984da0a4c365820f191502e664a831b01724bd2662c3bb03b607940c5927897e300b45f84c9b897e052e017814a972f353425f8eac964338f46a182dd1d0929be063886689773e147cd84bb1b1526d602f8354885310a46c54963810612ba49fd14d211124ee0f6893b172e38d249dc1ed061e48c40104937a29a42fa3f9d1630fe5246e6ed824d0496325a2fcc5c90bf10f2e03881fd0dc215fc97083ca8f7f3dcc26d4531a07e0b8c298879c89ff3db427f8318862b4cfc18a4785806640323acc7590ffd1dce30d930a8e0f3bd477b85b51c9917de12e80788717209c026800d20d206cc80b40ad81121d4438387e5164202b41c58a2e8a57097402f43918a560e4c1c889b48a5725bc1c7897280d32a7465a823d0a2e4704531827d196a145c7f5846104663cac2bf8fe919b23edc696806f00d24ff228bc91b25c906ae4148ad928d503e6369882b2271023e063808f193603e47898b8b1e6a0eb420b8f270356080420d8c8900f22f9c07e81bc8357326c04780f91e263cd420d8c89081a3c74029905281f303e40478c9b1e2216d472840f9818e023c2fb8675033203e4683802d09563c8c3c28e1d20de24dc1d6851f03863fdc8a9809d0b22326c27586e30ee624ea07cc3ad0506023c33a819901f212ac2da8cee81f3147c49b906f011e326c1d6915308ea45e47fb81c3164a03e490284eb0c022ea42a281ab1276145c2588f1e81f341bc49b9241164a023c64d80f8835724dc837808f19360eb48a98ff703863c8404e893b248203e629581ab01f2484c0b04517811e17dc49b906f19360eb428591531fee070c59285171276117228bc675033213b429585170f7e483a49dd20521ee13ac2719338926f023c328451d807e483a255c08b204a453c8a043ab9aae3b2c6b941f3a62a47040f940b3964a437a047c3ab075a02cc4a486e304fe0eac05983211292023c1d68c9b0956199c34580c720061172255c3ab016612ac4a4408f8bfe180437183ad17b6031c7fa82830d1609bc04744a9926e24ec19a8333127d02ce28f83ab01660cfc25484e7262a08b482583ad0d4245ac2eb85630aa102ce1d686e30c36192430084ab0d162e0c059822d21ea1472059c61b01663fdc43e451da5fe3662255c6e3075a470a254d2b3018e12a481d896307560cfc64d830d02aa45b48d6822d04b2490493b44a987560cfc10783ab067e483c1088a6f0a3a12a4255801b0589147628e907103561822537c3ad1ef2412c13e93511599258e1d5820f067d0d064b0834112c629ba1a0ca47068228ca64dc0c719360c32650c5a51edd326e90c906e839b1af40e6430d875a0c32648c1e726051c6e2c2871a988332a41208de698774f242b1929891cf239c98388a898231a8434f93c90ac62e0a150c6a3054216ac7a9918297bb19840f847d58faa0fc2598ce7f255a3a9a4a6ce5f19de253472847f79e9e1a623f4cca315b11efe3eb80230fd11e5632191be8f0b42c48a78a2e8e1300cc98746df8a8214f493946b9a0c647b48d8467387c64142278c2b1091616ba0c0c18109e1194e10b8ab5294518f63cc83f087970ab419e83ca8bd3033c2cf82a91bc116be0fd806d0dbe0d042c6d3ff2205159e0408d4c8a0f01e408544d58dba277a24dc49b09d61b9c9de8080894f101451c449b807e129c874849a894f0e9c040449b80f208141dc83d70d7a28e44a1849b25ea4b743e28d96893708141dc80fb017a3f9a24cd3270101124e772833e890b4cc48f983290909012e2b5804a88eb1afca28441988ea4f02184c6d30612223202dc4d500b50ed68d0848e861b147c0e1405980b20c321cbd0ab27590bf684f824f048631020e0d1c10831017e060810b19c6080424c80c125ba070402f803f1662483c22692d317ba0d2c9cb80d525ea32b42418f2d22ee06648ef831d0506084424d83b50c8a18f47c584e505fa163c8fb82790aa20d5c2b380e71bf600043848785072e2a7416d8c5b1c92106c71e43979876124c1cb93d10cfa165475593691c990ed68ce84a685fb126c24c8ce30a0e0844060828304024b740e0851b0886017c01f8b31241e11349698bdd06964e5c06a92f5195a095c2418f2d22ee477c322863d1f161394329858f23ee3b0413c855107ea0d5c2b3858d05fa17a492b8cc50b5e0b6c1da841b1dbd17a69c685f1198a16be9a48f9a85fb4f4417e92570b6a0ed47cc8fd91f6e37fc77a83dd0b0608242e79056876b0b6c76e84b71dd10bf61c7867d0cf229d45278a0714d614942da85af076a44746ff8ef50f7e0bf435c458da43633c49e8867d0b6a16547ec93691de9126e67182010932030496e81c1089a3d0c02f8ce304021264060850725ba07042268b311b8e0844141803f25a62f740888443241e0d2c9cb80d525ea32b479691770332477c322863d1f1613942c784c523ee09e42a883570ace039ca1e8c1119224f4400087050e1a1f0c3f5858d0936326c2f884b71e7a166224dd257093648442f48ed48b1b486c2ca85b526d23b4a283c51f0d411266598805f19c606ec06082011e5a45dc0cc834b23be18a4973906f0742)) (q (ReplayFast.packedGroup 6 0xb6c76f86df14a249d46f382ef008a15a41108745171a06647c34249918a126c4d5826b10be0e0a078c11701c209f40248f9701e23d242148ca91a323a0c12780ed1ad903c67c68d8b009203c47a4411781c201e2053cf8d04fa346404585f701c209f40248f491f2e314c08b8d8b210e14f49a29311014e087e0cc8080814f32a468c8e8301da093c2a0853d004a18c405387050e7e087c16d8edf0dbe29446f382ef0e81087e4b788c525a64b7499d9388822f32a413e8d191d0603b468c80491e92067c0978ca901c23e5c1278d6d01e30b9416c92d5268a1e5476f40e180923d247cb823d04ae09747418de71952011c2b48249025e009c0788265050a087c3a2917f18a63e3407084cd1f0a0f8c08b86cf07aa3dd404582671a310f562228d1908523e1a132c2651c5203c412e824904ae379c11e804904fa04bc7a484291a3232a40138f970ad2011c1048c53083a3dec00087050e7e46ec17783d51eea0f8404586eb022a045c9f48ede87ab02742c8844308d243dc35c949284cb097465482491f2e095c6f38e8300923d241308287178a1d0c8bf87510eca3dd42218f930346189c2228d1881e33e5c12b8de704ba32a474180ed01e234647bd827d04c9099e6f38285043e1d0c3a8826704fa38a2133c28510d109967148287178a1d0c3a888688493362c10882490c623e3401f86430932079c2d6424984ba32a47418d8b0c6214ac93e8d1901da01247cd8f4922be3b7c16d88ec809309ec02485f7195101260248de704ae01841ea8c5280930a0468c8c4f00920dfc18e8e831f2e09242b48047042e00940308e2901da0a1c5e287010ec61d0c0fa86e1078e16ec8bf85b10ea21e4c3c5826504ce1d943d5877b18a610540bf865d0a7242d4232835f14c611a436782b913d5012602482811a3121a63b284451ee901260248e8304ba32a412b8de71f2e09ec313c02501da02847148c4f178a4bac05340499f2e0a0468c8d731b1600fc843827b00f23a0c9a28e29189e32a40768025014e1c1439f87c3178a379c36f8edf24fe483c7c98f850966189c9088049098a21a47b84d7380f209ec6548d731dbe04541408d1900563e5c7148c4f1d0603b405387050e7e2f146f38d77050a47046294d779f2e3a0c714873f178a379c80d802b04ce14e485a917f093a01247958f709ae70a0468c827b1d0638a4627807900563e5c65480ed014e1c1439f8bc51bce42046294d6d92de4b5c4624c41a07e0b94a4787a08ae715cc43447019bce3104023828700e61c0480d873f04ce14cc5c74d579aae068c0d08d0c9aaf419c7b04d55a89e3d6269ccf8f263212fc7ee4d2b8cfa156c7fe4d01930614822fdc5fb0a6e0caa497cd771a0235dc20e892e8bf7156c2fd90eb200909a633e855b0b0a28bc3f1901b021e172c1344d29803e32d41728c2a9a2b0b249c58dab024614ba683d0af171a046c377428f8b3e0a3a682d22511b133fe03c8c2099e32e0c34f462787c6189a1c5c1b90715060628781808d9b0eeca0540598d9a01625ecc1b917b133861a5807896730e7c59c4193832651e20d9c3e11ed106b60d981b9035930061bf913a89f3526427c483d855a20f25d1c6cb2509177e1dd85de970f0efc86d4a1f802a456a163c66b058d20c619b883093a308f4757401380264fe2062c1fd071a0ccc062909693772f9c96e4979a2aa097a405c05f069d18d69f58e5c8c1f134c0704391872227444dd838d12f115c66708cff1a0a067c6b6451f93d233ec2744503a3da48e428144df81b2524205fd0e9017d121606c8bda817f01e412e80bf0182120c9b9807900ea121426584df237213aa26fc079090a02fc060848326e6018403a84cb1606138c202854521764cc48b091f322ca1b849f744cb89be13742b88404890b147c03c80bf04ba132c8ef8619090a183c32685630baa5012307c483099a282a265c07904ba13ac26590471e19147e03c80c109064dcc05f8625276502fe05f80790997132c8b040bf80c247cc5d1851f266218d405f860e8c6b07f488687250f1e4ed2307c51f1b7502fe05f91608a3f458405f91f322ca07d48f9806100f2477c5d191c9221a183c82687290822202c31a44cba3e60ccc19d933123be472205fc07900ea2e8c05f91df099502fe8f980bf0402018499881fd221a1c943c783b122e6147c1d69444899747cc8e4833b09d242448b985ed17461b7426584110c0e3f82497cc37082e30a2430c5470a7a287a23ec92f1f3e169c23c83fd09d2169c3a3886108fa077c8ee8d0a925f14f497f892e96d742b48cc8592828b00ac336819f001205125b3c46925b12d7614291ce969335546df85b51b812d1612c80789653110c35146618baa1982313c20d249514b673886270a59296e9248a5a94cf3b6c777841b18f51ede7368e4706b2384a258ce7d09623a9238dc55d0f6d1b2620d8ee88d3b13ac51c45ad86a20d5412b85ac858b0b14167469b9f8e22ea0f3c6bd0d8a1b2c07c41b985021a7478481b90e361b2436181e708961a6c98e45f585e217d234ec0a121d2052438d83bf077209f414080c11a161b0c364869d07762dac5a28b5d16522d2433f835914cd279e1ac89e696ab300433e8bfc8e3709f4140803919e2425438d80bd01011c6e1de8ffb241e341c38d8b87171616d45a3471b956a1b0c1de86cd077e) (ReplayFast.packedGroup 6 0xfc87a8517096e483c6f8423f87da04bc26193db0a2e16c46fa421b828a008c10d8c4b047e30fc1218c37098612e428b8ccb0b62330a121c23d007e43d428b84b7241e330a10dc145004608f41268243187e086c60e803f21ea145c25b920f1889086e26184b90a2e311c2d88c44815b02b40a2c023047a0514127824119aa37920a2c023047a05141218cd51885051611e8cd5194d02b601180ad048a0bf410d8145183649f461b4245804609141218281181509161408c1a843702b4011823d028a306c01d83972402145c13e867d274e31620a2c02301df16d41cb40ad804608f4676824f048200ec1408ddf1bfa480413e85171b8619f42c2927d065634d2011c23d00463354853857d015a33f4140827d00763aec6a28e152402161429c867d24fa0cac69840ad8afa3aec10d8d45004615f46e98047047a335485382450052157480287990f421e743cd873f0e3e1c343f687e5015a0514698803f210e43d42a085390cfa34ac3e382db0a6614dc2c08e490be6294408f86dd05de088c14580ef0ead0a2e3869045000105160a2819f200d086e2be8dd3004608f466a90a7048a3aec802879b0fca1e84386879920361574023820916c22d9401483dd04f6385482c874d0b0a4b34517849d06ae196c145821b0db2044480e853b0b9a171c1678e488afb008c11e8cd50836429a122c023048a30fc2e48d31098612e429c8dd10b6215f22e4c023047a00fc87a8539096e483c2be424584a209146e9457d9b9e3aa2011c23d187a31bc1238c3f19aa31842be8c7321ea34c401184b918d631a42d8c5d52511008e6388c6f047a30f42be8c73240200ec675802321ea34c466a8c610ab240143cc87a10f36406c38687e50b62351413d8c5124c21d34966923b145e16cc0fb81a10cb642a406790388b6308f466a8c61200a1e84386871f0f321cfc3cd9201004600442ac8569033e02b40a2866d00020014004808502960b6462d8ff905de088c20b9127106915f62f285b11a6208f466a8c6118e215f4606827d050231449ee8d448afb08f461e8c6f18e2335463084c307ba15a480287990f3a1e6c3f687e50afa48dc628827b1a8a0b94695457d847a31c466a8c61200a1e643ce87ed0f361f942be8c690a6e172c3e38c5b1a8a20a413d83570e9a31422d8c23d18de33546308539007e17d4638927d19d640143cc879d0fda16c42becc6f0aae30f42b485c90ce6314413d8d450cfa15f42f9462799aa491a2facc61096e16c69078c688a7331cc97c8dd4897709c401044ab84ae1b7c10a4499986208ac1de4465a0361cfc70844298aa209e433592a6883b12f45a443e39af235ec2da8d4081bb09ac14e86c701b90efe1358820877b09cc1388fde877707ec47290f086eb09ac1ba81e50fe5063e228828281bb09ac06e837b031e083c01083b9844e21ba1cece9f1caa3a8c9228d48843b02cc295825e83df25840f0c91d028224b20dcc08b0b0646420a4c3e101161bca08bc441090102ce87483bd022e02cc5a383b90c4102ce2fb8117016618c420d8aac822f02cc08b85f703dd045e0f08117014206e40a4827d077a0efc1dc828111aa4f041ce821d15ee0b7c596439d956a2e041788b7083c3045c05081b9029209f40598281017a078420e411781660e7408b827b083a0ee45ab83bb07c64aaa20ec5b5173d0f8e1dd86c3077e0f8c0478b2526c62fcc13c439d8bee02cc0f7c631083616d4563411783de02cc1de83b9073a25242da8e5924b62ad41de83bf07722cfc08b828707ab27cc4f2833312710e760f780b30b6a2e2a10fc2f113c907be05986310bee07bc20d8aa883df17dc0598ab5050e15a4318855907ba0eec1de83bf077207bc9e088d711aa0adc10f8aa1158e2abc92f8754843f02cc20d863083c32ad410e8af716562cb416c85f48167107431883d5167609f457683bf077648e45e98bfd016619d410f84aa81670e741dd8b9d077222c4318839d07aa2cec5fe83bf077648e45e9827d15da2e740f0819909562d545f980b304f110761ce83d5077e0eec59d923917a609f45768b9d0c620ee41f18b13033e2ff4255867511610f8e0638c9087ab09841ce83d503720a0a1eac261073a2ad41dd83bf16c62e74589828707aa02840a483e316f5087655a828707760efc10e8aff16de0f8e16c89e6843b2ad41de83bf07720f0c10e89f305e22bf21eac283073b18c41ce802d16c62ad41dd83b904f62ff459d855d17de1d4c80d870b0fc642c49068a2e873b0a04576424989863e7208bcab515622dfa078c115028503862669252814f18249a192f2809327a4a3040459f2e01247a480e1008a03c4124811723961aec4e780a700763a0c9008fff25aa4c22053c84b1c5234641ce8079069e32a41778305014e379a124c249022f045c0788d8b01c201247a482d925aa3b7c133d2010022474a08bc117195203847cb8e83049e26e2124c0e100f203c40248f4907c610a402283d51b163e34133864305ca09244c543e381e232a402280491e9203847cb803b1d06480412792d5049226da1eacf8d009203c46c58f4904ce0b9496f8f9684cf01140248f9b21424a22132d2ff050509262ee84ba81e30114024927d0505029e0cc90fe808b03840248f491f2e09f468c80a71eea027408b8ca901e200fc8438541268a3a0c12780ed0492))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d65e0840d17f105ce34a89af0cfa200c294852503a2072c0ea86ab138a13ac4e8895d14fe146c4cd813903521cc439787250f1a05cc0ba806d00e20c7448589d323be29ac19483c914a60a9c74a8a0c93a31a544d785f10a4a12344e8851b148927462f8867d03a2072c0ea894711da2634175806d027243e24e2c5f12859200e34a84bd096613044e2880321d22eaa4e2c4bd21d22eb2401c50b0142200c8748ba5137e1172401d0e9160a04844018415176526be4d790e9176d26be5fa8975179226bc9128be8937f13342348a7c935f1a542af84b70f5e125c5eb87a508861e745728bfa92ff2b4c24b4975881a2ffa4a7cbb3082a2aca4a2d2c91581220e441887f1132157c26187ae90d7149457284bd21b91ebe54f87af25a10e661e1839890074b2455945078a0e26b443d9123241d1c7625e84c316211a566038c030b6a2db232cc06d0b961c4c0b943dba1da41841a743cb83fe4f9a1cfca0507b60bfe1428004848300141ed8005048222f415789748483020403c8961000a283c89b824105fe507480f8d671e350bfe09b890d05fe309419b8323137d0bfe03589d48483258409b808100f20c741a4839f00da232c47d88f304820e1c15b82e726260bfa1cfc31d026e2a941cf83cb11950e7e1cf8022879704dc4e28659137d0e7e8008cd518550a660e985ca82cb0c748c440dd82ca2ef2002c0dd00f20a641cf8005042e0f044b089d1055a0f2a1eccfb512c10a6606e89d4847708ec4a7831f1289089e669869518d906f61008be7020206f206eca0f073e089c1e0837f01ba265c06c820110be02f44dd81bc844f283c14c822704b2217a11dc3330652288a113c29904b202045078299044e089411483d901b20e7c1e08211041e095c5ed823b0a6e030406c821117b6175c2e9820f25ea4b74a2b939313520a0a11dc64d1bd21394880823b04fa2bb48fb429987b2283c06c82990e3a09ec11190e91e851c76818871d23420e5c30680d909ca47dc1088bda8e3b1afc365825d0c9d0f661cf8a0f0e3a085c11283d912c11c761cf8a0f100640c4365839707821c741a84803941e036414c839f07820d0413d8e4f1e0616d42758f5c8e3b0844107852b237e32521ecca5510d62a2a1cfc39f0e3a0f642bd8a10873f1c741ec8a1113da29b44bf89af10ca455c295834706fe0e7c2f289f5100627f24d7c97f0e3a27b44b083d914220cec3038a130a562bda4bfc71d13da0f645088a6d135e01e466a802323824aa43038a130bda32d21ecca6d23be01e453686e7277a1c7453691df135e08144bf80a107b24c94011497f8e3a27b44b0897f026e020453691df135e1b9c10283d907ae0a049928cdf1812090466e471d94da1c7453685f726ba09ec21e4af78bda3cda576c48d20d92b1e8a9857719e12ad67df8ab51a9612cc5a4481581da205200cca3311d6251400c8a22956b3efc25a84c11d55202e09b83e2816702cc40540a78166029a558c0b31a291986059866083cf02cc0f34aaf81664cea49dc0b3127526d605989b4812b02cc04a4aad816630ea07cc0b301f114ae059852a8f7f02cc3df42a181660a8202fc0b300bd27c605989f0861302cc1844aa981665002550c0b31b4929460599454945f02cc6d541bd816606f24f9c0b32405038e05980e293d702cc60c41b1816606c215dc0b3057527a60598ee093cf02cc83d49e581663b624ecc0b31c6907b605981ec8b1702cc2c549b7816633a21b3c0b306cd16260598588934f02cc97e496f81664daa49cc0b328b124b60599296923b02cc99048e581664fea46bc0b31745231605993c6911b02cc980486981664bca425c0b31f5d20ae0598efc904702cc6c14821816641523f9c0b316b51f1605989d88f5702cc4154763816622323abc0b322151d5605990e28ea702cc5d8475181661f123a6c0b3218d1d1605990bc8e8702cc710452f816614ba3a0c0b31959049605981248e1702cc5e547018166208a379c0b317511b4e0598b948d9f02cc5ba46c38166409a336c0b32041197605986d283e302cc0f8463181662f722a7c9a723aa153c544441d897e10722fdc5ef1691064600d916b0c12064421f45f5870e0f8a2f9c1eb279d1736059809504f1172e0fd912a87e7122c4664127824e0fca2e4c4310d4516c62d291008b0315f438382e51ab6308c20d8d608afb0b6416d8b488a7707d47f94397801e0e5a29cc2570422083c1df45378c0217fc24240dd81b2037228bd131044a3364818439780363d7a1bacfeb19390cae9378d6285fb09ec48d42ef868e2c02145c49d1ed5093600882c12901092e05994a6848b41fc12f423f822a0b5464d422384be190c10e421b86ea22c20a2d239088a0a0a077c443090102b61779062804708f403c8005804603bc11f821b015a05140118245189a0bf462580a1047a40143d0870d000a145c87a8c35055e0002054c2ef1ff10016802879b0fca1e743f687a10e1a1e6439f802d047a34ac12187c705b630dc15782a30a6631f484380a90a82001452882ef04450916011823f1896086c0568145072e40143cc901b17de09ec62c423f843605140568023049e0904076823e84870b9433e85fa847f00b46fe90050f421c3491d80011636370c6f5827b05fa06942dc8c49088637b210dc145004608f410d824b049e090461f823f1a6a) (ReplayFast.packedGroup 6 0x14a453d895d027e28f207fc5250a5229fc0ba83ed02a5025e07f809702ea0fb404081538a36117207fc5250a4e2a3c0139205012e03ec0a9903b179e2f8c7fd80fe82a714944b3852914fe04bc0b98027007a072c0ea81d7015e123448a8659056229d48c4808081ff2de454f901901fd025e259812f004e14a429284b7012e29fc21a8a530826257422486192482020420292b7031a2a4c0a986e302421d5a209c0970a5210d4529852514fe10e425b802709b602bc4ae8413170a10bc5c444138a52104a26dc52902ea257409784490c322efc31b840f00662afa224c5291502009c2f281cb0d56280a21ac4b70892009c8258435015e469a21ac4b7012e112449a4097896e05cc013852508d2025c218920515b2296204bc027012e10c4902409782e611a425984b7025e025c0b98469096e10d458184e3007e1dd204bc0270bca14940e586ab09b6025c26e86c503c6141454a8a0312cd12dea0f94228967110c0b94449889205d48b6803317fe106c5644497a4ce175c7fd856321ea00fca018cc5237e0d2c24c91e4889305cc013844324ce3fec2928527089247b4a13846915b22a3a224c173004e05d422180fb24ce0d5c08f802d240a51ec21884390892077c385808103323fd45e190491556106c59e44498102009ca3d8ffb0bae43240b581f102e606d48f7848e885f10340bad0e9089105660138043225d040e54f9037244d03fe2e78119108903ee56b8af30b6a2bba01cc7a70f66109a013d0e902b21a540ba802700722b7c5d784c124fa2c1201cc02702ea05644018694804f05d401c802700521ebc0b9869501f6103c3d187c3092e11143ea8bd7085e09f45a040fb8072009c01486950abe18f201cc17502e6056434a8adf176e03ec5d7402782ea05cc0ac869500722b7c5db8baf004e03eea0c8445174d009e01c8ab302ea2ebc0ac8adf004e1a5426084b3160a03fc5d54039804e05d434a803901f612f425b871d15822f9407fd1af0f0a013c02681ac81f700e40ba80fb01fe49f458840ff82ea2fec0b9802f04d21f5a07dc0390d2a03ec017873115921a540178731004e2ffc0188695005e1cc4206913f179103ee01c81730d2a03ec93e8b0f1632145407f87d3161a1e8c2068427160e26fc58440fba4fa2c5201cc695004e05d40ac8af315d62a8c25e80ff0a2a1ebc3e9802f0dda435c56883fb0aa5009e0ba80270072141c07d80c102b22bcc577869501fe10342a940fb82e605645758101158100e6013817502e6056403087c715be2c1408180fb00724b9c36147c782b21a543e387e7100712f425b871d15d62f9401c920e8fcf00a40b986950f5e09a439887d7888a2f42398c55f0e611f1e58c817302b22bcc01c80fb00c21f1c5f492e720191f1e34a8bfb097a00a42af897e804f1f1c0ba802708932edc5a685b51765009e0138695025e1c742af852507e21e643e1840f08921f5420d8bfe8fab1a542af83f10f3a1f5c0b982690a2a2f945e88bc1137e2faa3e3c12f02ea05cc34a85070e3a00bc3d78101159209a42228ab88f5f1a542af815915e62bac398c7d50a29141e0b9815915be040455944f5800a111e142938c860700a40178aa484d34974213417582e6056434a845108862bcc56f8ae30b06109c3da87a30f4a1e643f1903f159e09a424b817484d305645798695096e05d65738121249a1f1c56d4173910222542da890082b31a540b9888102b2224433d886b060505660b98695110209a4181817510f621cc2ad80a10a4a149c1f6903f0986220c3cc879d09ea403c376810f0fda2a1444584cd05ba36b4903887502b2257a134c1730d2a22040ba887b10e6156c05085290a4a26b409083c9007e215433e8ad510fe111c27a900f216e222c26682db04d2221499e9115238e1ef450b89010a0e0aa448b43c9824249320bac175060743a444c4175805a42320b9c695135e156c0b98303005a42341f887af0f3a1f5c28a8175179a110c5f241758d2a26bc0b98303005a156c1f8879d0fae14543d783c917a205d45f543c98d2a26bc0b983030e6219f42ad87af08862e4c4e2848d121a09ec1e48b508e6300b42ad83f10f3a1f5c28a873102ea110c5f54175937e110c0ba4731805a156c1f8879d0fae14543d7852517a22a2428c8a8c860743a43984159865e072c0ea86ab07f60564181841523691cc63988ba702e626bc050869510062ebc28a87d30fae1bb43f38bc71666251421889c58a5229ea4a2c09d0b22149491a90f7091a2e9448a83fb163e259c86b806d1565200e4a2873182e61a544d7852908561ed43eb851521d22ebc294852514f62a242468519121a2a3433e8b9104f62d341e4d0c127bd05ce34a880302e60f245dd90e9175d0f260b989af0d2a1cc41e4494588862e9a398c731089a2eb2398c55b0a52130c587812108862f3c56a867d249a2e621e4c44d175a00b48468be282e71a544d7855b21d205cc1e487310a52110c56a8ba68e6305cc1e48695135e156c294802d211a130c4a284430e622b5458449458a52110c56a8bcc87f714a429383fa8e630f2427284d1010204840d88731007e037a398c5290a4a146c53f43c9a1d2200c34a89af175e1c74016908d17ca04844a2802d0a52103c5e08b5f137e35645e84173a1d2200c34a89af014205cc5d7802d211a2f945d7845d137e)) (q (ReplayFast.packedGroup 6 0xb7c5a445f38476258467383231499172621e8837228623da2decf0f102e3c2a2d6c5c9091d169e44e82b112ad06be0d781b503e109a61348cf688df5024a06403988de00e22c3c8db11be4f0480485fa8aa719146d04549802e430a17ec2011e0d058e0b1931e84cf4d5ca1442419ade35c42da8d3e831b1df40c642358be22d2203ec63b031617fc30085a480ab08f402a8f1b283a2c2c1cd826680ab154c11e802300aa08d403e83a90dce41fc1cd911880fb154c011823d200208d42d386e707ae077c23f8837211641fc29e805523c21104221843123fe085484390ed0a920044142909b0d423eac430807d1b4e090211ac23d0046154c02a86e723c201e411c8235001a005c41382850b5643044be82fd091a11042218431251e1d540e3824085fb0f4c1bf82fc848309049964553847a154c011807907b63fac66a930487b70d2441d828107b5154e11e86e70aa6335411e807906ea008a2a9d2f1091d14a618e820f04b246da293cfa31471149643e83208923057c24845158d161a4432e45078ffe085c80f44ef895a4c5483144dd80f231ba0abc03f280605d40ab44db9652123a265c5ab14c64b1c4bc44b792ae08ec153891e831f1a5c0c74169936e118a06ed2f502d20372259c4d109c9125e2ea94028893190c51c44398bae500a21acb971cf910be36286191551109e026848088270afc7ef43fb83224a521f7cd5d25850e0e271846f0be50db65668a34861b3f1c9e9430787060c1c4b9838713850c1e1c68970814f158c0c885d7060e076c0ee80a70cce0b3c940801b09be44f418688c50505029e053830da4c64e7a053c5d70c120c343ca830703b6077449c85d70b1643a40538a38861b0c1c0ed81dd118a064414143078bae06441868e3b13b20c1c33381f106da0fbc06092dc87df315403c430d8182035c87485d70322455c1419263061a199c139855107de1b8c32187c514710fbe1a88355041e30c2186c191050607ac2eb830d0b9a162c304430d89be036445b41918d2e1a341d690e90c020a042eb8693061a42cc5f083a3032211721d6c5d7074b158c30441918d2e1a4c2eb82cf284a0642186c3a324390c0e7e08fc30b6a3a6a134c1a11a91064600d843f257614fc0c841d99aa60f8a0ebc33f0c69009e01387de83ab009c8ca40e9804e03a20e8c0272315072e01381d8838b009c37e41a5804e207a0c6c0270fc1062e349868d0cb9061e83c845c82eb023c837909102ea05e401f856322d607142d64179a0de023c0ba8601246605d4837808f164a17fc30083ad092e49f41d282831942162c43482790d16226a0bac0c7061905ce93a948082b31b8c3fb4153a1ca420a0a8c4eb01f5043620d8c5a820720a446c40ffa4aa256c9df40bf8216043406d80be81f73e3c69c841d1b5d025e69085b51a4500e62658402804f05d401c841b004d00f6a038cbc804f00f40134039804e00e401ec895007a111458a8bd5005e11445ff8bf9097e09a201cc03916b216d45fa40398072025c07d8ab7112e2a9c416803d157a3cac1818aa509722ae41348ac881f7025c07d8b450b6a2c9a04bc02701f609f404b40fb804e24045b4803d088a2bec5a8802f04d2114425f8b5e812f025c2da8b40812f009c29282870b6a2204222902f17ad00f693e8026807300e40ac8150807303fc01380970202040c0ac803d174e00e407d403d81fe009c04b8101020610345ea84270f621bc41fd803c812f025c0ac894e82a325d45db4103804e111407fc1591132103444a40fb87f62c7c5d9841521ae2aca04bc40f081a2b1201ed0d71645009e04b817501f6009c294852501fe00f44d1810307de05440a992210a4219d40b9819f16122b5458c41738a522e8456a8b9282a705440ba83ed08b9054601e8525020603fc4d181510272259a0a8c03d0a4a05d40b980970a5229fc2348b07081a2c52081c525151200f60b9817501f6009c2f2803d0d6214a40e881cb03ae1aac0a9850b088614640bc911b0206054453d8a8d030e2984246819f121a1a0c40d881310321c5c3bd87f106c209848608a0f27be47c420d80f682a3025c0a88b19162a16d457d4151820604e49c0410382f2054c0b9844301fe03ec0ba802d133a054408184b91799061e04b80fb02ea00b45848269163105e60a980270baa1464a01802682a705e407f81730a520754355848d133625740a9818715064aa453589c50272104a0c3c52901fe266c0a980270bca1ac40e886ab115e29ea0bcc17507da05cc247843108b9054e04b80fb033e069458840ff82e606640ba85250a4e03fc221851b151e2a240a884b902a603ec0ba802d02062f545e6842f0b0d054e07d8175005a040c5e74151812e03ec0ba802d02062c2207fc17301fe123404b817507da149435592bf08ba11a421884b7122a054c9fa91a7152a29642bd815112cd054e292817301fe12342188915096e11a4235809703860dfc95f819901f605d401680270bca00f435b86b50d6207443558153030e062c5328179152a15ec316880110121dec3f883610b7a28042c2895282f3186431f875709c5054e292817301fe123448a809703860dfc0ea86ab037e080c4b38a7500da0ac48ac817914b20c7444940ff8a52149453f818d012e03fc0b98443037e080c535895d03860dfc0ea86ab02a6104e2778a3c82a7) (ReplayFast.packedGroup 6 0x38b410f8dec87bf3274162807f104a363c16f88630bee0a041088a0b08be0b8c16a8f7d1bee1a5ca5642df993a0b7c2fb8a0a87ab363c6bf84111b110bfe17f8ce6858b030464e8555058a46e49b98b4510fa188450542c780f23272162c4eb10910ace2fb8c9c84d32e0c372906a817705fc32d8026809700ac01a8b4500f209748c48b01009602e41e8885322860f4c03d904103b61af435d8371058e13a498d906306f20bc4162404b80f209741088b45078200ac140827b009602ec6f48f4f23724b042c985b508661aaa05dc02b07822d1403c825d050209ec025839b231208442da825d168a00d473082c5040a4b8c05f803301fa208c5a482b301764c5427f84e9088209a2159caa105650b16730807b2082238c413808916920b24159c70705aa1cc2044c2c50175012e0118ebd1bfe34b471b828717de02242c2874f00961d847d882b300a6039c82942f192320aa4a3242c79d6616d47f04269a6a6283c6fc8eb2822b01ec134848e805701e412e8b4500463afc70080350eae37a48d182c72372214c8c486e7203e01ec471828104f60e6c857876300a634bc71c8b490e0e3ecc044802b022a0f7a163c75700f209745a28fe9006a0b1c178842f262a21f482080b11eda4dcc2208f3f1f3610347d942f19d7e2d1470082c71c720a1c03c825d1e7210649f08fcd01fa041408082830efa0e84550870705e20f523bec2c71c723afc03c825d1e7210649f08fcd020a03f45a28e01050e208c2488b48858f01e412e87571e9e3ce475f8fe304f63d9c958877d08324f847e681bd01fa04144588c2d058e26cc1bc477d84ba2d1498a84e48eaf01e412e8f39168a00d47f18757249d104e898826d08251d5e1088f391d7e380427493150b9209ec71c8287120e298c53441f183e204944b147558c9a277a0c2c18512da04dc4d54549864219420f0d29303c106be0d788268807100420185470a9112ae255800d15e91cc69b28a4687570eac4e5441d883a36e2356ccfb0c9d07be94981ee8923247c507418183021ab4248471d8d161482330d3b300f112ce25989388a4b149419f43cd879a1b0a19ec46908b90a5e19e866080b3016414b43ad870e0eb2087c2d7021d19be33791d68e170e4c42d46fd804a356205fc483017d0ee600683b8875717ec1d546f1801e287a126c01b049915ae49d89b2832f065c8c343df8ad60f7a376c205264919860fe883c852f0a5c4f24531898614c2249c31d092512560f586608777122c036849503a60eea375c4eb0dd6024403f8dc519951bae499809100da2332367c09125e11adea23942e8d6b49f41f144b189623ab2358c65326151aae24792bd00651a56a0384568d273e0c68f466d918e0ac44e1430b86160a440f8463da30628e2308d22f147117e61588a6c8b9b0ac453940e982ba03a22e2c48d2469149e63b8c7c86d31b9c585941d21660da415d44c5a59a405421544c1810205d45f9449b8a7a151c30b9404887b02041008752822f045c247442f8c36322a1edc4e90ca10f5e7618f1483730f840dc43cf812246e21d3c74d28050d7e3719183085e194c71341078cda2f6430681068383196c15b838906bd02e621e8091818217142aa92dd20c2417c06a85f9038220ec1a9820507ae1aec66a92f5074e0de418280c10aaa417c2e292dd20c203542fc820503820f5c35e883b06a602e495492f519aa126c1d3809106ae0f047dd8ccf182e491c7a183cf033e31041fc43cf9866361420d8db0874f0a0c2e685451042149a0e0c55525ba418482f80d50bf23354102839b079e070426083670692004410a853d10421a720e0c55520c207041a483db00460e6c1d3893306fe13144dc41c199aa15541a981c10d3917e6954834d0a5602449218cc10ba6269c1e7939c8aab503c03c44c5a55225dc4e4934f138207d41d9817f075a05747de87810192072a260cab101b22a8225ac13702ba184415b93550a75109e24180c1017d0eb60bf91aa873b252432842cf8cf6130452042478c7e1a44911410f821e1cfc17882472536001c061426980a6109a08bc0df022d098e2eb81910c15092601286eb0e0a2fdc04041b9804a15540dc403380663a6a0abc1210baa055a091c56325fd00ce16783ed18ce17dc8748e550066352473c8e9f024639041318ea304922d146e642639caa00cc6a481230ac600d410a928704d1048e01981231a9100ce38483ad1d463a7c874807904ba39543158e79168a3734019839d241e39041318e98875b158c04081e702ea443c8bd84eb17e62a4c31f86ce873b048c6a4811f2591048e091807884d309a46e64315898a460a134ce9f1c8209a47518249059f43a473c4269863a085c12f82691c820bc416a92091cf210347438315144509a674d92091cf212e474c922511c1048e12e8e550246097472a83ad1d35048e12c825d1d3a0e742fc8e9d025e175c25a82df1cce0a0413d8cf704d23a84706802b17860d5c16782cb024621f225ac5d71d3a500c0ba81911cce13bc0d18e99096a262a1cec12f073a02440ba81912826399c16f81a31f110eb6097825d0c7a0eb41ce463da1d217e42b185d70c161a2c3d58c83226917e674f90e91cf2156412c8dcd0c52097475182e30492130c72084ef1d3217e43cf87fa8c6b465c86a8b30837b03f40de462d8c0e4d2c5a445fb85c2))) (q (q (ReplayFast.packedGroup 6 0x26dc24a945a8137040407e8105104601e403a848d111a0e62009c395168a01e412e83bd0322115c300827b0d2e04040ba8077225e17fc26f81450dc64aa403a8cfb0026062c95287c51906026c07e810510460404318839927da1884120439981fe21744ab947707310ef608080fd020a01e403b8395225e2d1430085ff09be051403a8283077a12ec1388c2d04e607b49ce43bd872a2d1403c825d0bfe03f408289d908ae05d4411860109be4aa41de92ab07c50ef64ab8491054e4aac3108e4e828b1a2c333868d028a11721ccccef1cb606844a64395a55213ac03c916b042246fc12e8211168a07060e086508727123403c807501fa0414202892d2412123403c81011376014c03b80830a42151404d438b8be2125c5a443718cce0e8c95843619fda39cc4fd4235827e08d2133c0fb08c64d4c0b5905d04ce403c337435da1d20d841ae4363862e380c24c882886bb45c432885fb06b90d8685c808086bb19346b5431f945e036c55042e99aea15f438382e51ab5050e040814285cf0b9c4c489210652261a173c2e7124a0c7c49142e786660c8c4c8428f83961d7414742b993262822145d383027204fc4c6419f9a06067c77d428988a200ca129c03f0d8509264748d7d090e03c424441f98b7a09020e0c5fd1291060e246843e82770304247413188c60012031c33f07b5007600e817503f100764b08131051229b400e9469151a07e40cc8a61121a17e4245812f147e210c3c5877b110e222414b89d500c6073c06780d10382283c53d92b914a9018e421878b0ef61e4c38b865b03fe445c07b802500c604ec15c82490516021c1b0413ba3ce0d740c1828a826328fc1448a6d121a17e400e8a61151a210c3c5877b0f261c5ca3481f9033207fc44480c705ce04ec0988253166e0b7454491e706ba146c0e782e9222e03dc031828a85d3120c22d8fac84a70ccc421878d0ff21e3c3b687490cb61b84341850b257e0ba415a82b714aa186c12986ee85cf0ccc421878f0eda1d24392824105ce0adc1b18a5502b60d2c41789d486c70ad415b8a550c36094e1a5831b13aa085c035825283f324341448a6d003a29844ce8a3f03f229544b08081066604dc120834b13aa122c14b41f983f225821a2cc83031500761448a6d121a17e41a28a0f147e033c24586e1003a25821a2c90d051217e48c086aa851324344b08a9b01c20d140408961133a28fc09b82890482527419189d514aa1f0450793df0b3e141c51f899d12c204dc3ad8725150e057c0ca434595360204486896101c2267451f813705120904a4e832313aa295498a87c1042e283c9ef806d0916295a144c137069a2754144832d80d633fa180c4e50ca107e60bf833303f20e340ae82b706020f1c35286a70ece0eb2186c6a50d5e170a144c055073d09fe531803083cf3fc4a17418d90ee291a0a1c61303de2d22089c6750c5904464a3832d144903c61c9880a81c3315ca1a40c38dc609fa054c0a900e201bc45540a9919601b449840938dce1ab2001c079005e1c7c0a18111000e002400184b9098603c438686ff025e0fb411e80e101521c1c1c58e8d04b223646f98569171e38c425c84c307da030c7d3809322823442061c4c3025e103474640a98152038411e802f0e3e050c0898111000e000c25c80f10f0e1bfc12e8259006a079c06183d5092d030e7748b771c863764762856901863e845c782f90512386413d8ecf1dd60f0c1cc83950cee19e40c6836283cf158c21c826303ce3fe48e98cb1077a24da054c0e1005e1c7c0a18111000e000c25c84c3061a03c43c387790dfe04bc1f683fb047a097412c83df06e20d147738def0152030a1a2c6510ac617542778eed176a3b441e18399068a19d4314860287f71c1c231838b84ba096427740e1805e1c7c0a18111000612e426180f107da0384667856307be106c63d838b197d0f7e2b18eef1f9e0e2e21c85d724a618247fc834b28b5038638f8003005e03c40a1838b022212e41ef83fb01c21026293840f08363b8a1fdc6c918f10f7e21c83d582ea24821c5c4b9098604bc383838b1d1a106c663438b87da12b42668cb486e339142778ea4861b12fc00142dfa5c60ed2163c7f308ee1022159d26319c214f4868421f88fe111424041d582ba075204bccbb01da025a028c00d002a08bc64540318062471c0284089861a1a6a028c2c500a23272018c2c5193a00c4028c8e1256a014416293c1193a410450588a10832186c01a8b45191500c6044805100620b1464e86d113c64104433826b116209ec4314089858e0b1464e88e30772414a028c2c5193a01fc10f82b314160144044883307bd022610f82b3141601440448836843f0acc8c483710d7a0b1464e8825043e0b7c47082b31416014464e8b4501120f442e481dd0cc10b7e1598a0b00a20b8c16f82d51efa218c6fb856307f50dc61598a0b00a240b41e983df0111014618e82c5193a00d45a292bd2596008c23d91891f0220941f98433043e084417182d51fbe238c7be8ff91c9500c61628c9d208200c41598a0b0716238403d805105020dc42e4438b993a0b14018807b00a2238c1c5821f050209f443188e110de0b7c9e0438b993a0b141c591ae843f363c20583d48113238464e82c5006a01ec82088e300fe17dc5058b4504f6336c1dc93c10736022416485b51bee) (ReplayFast.packedGroup 6 0x2ac081416782ce031418e8de9123a05ae581864c82cf031418e815882c732c4825820f1f7103160ba8131002602444da86e300be05d47bb80c5125225644a3893312c2059c4b340c5812205d400989b506e24aac02f80b901020f8c3718f7702c603120b3c2ad062503164e689b913aa25dc4ee89c70dc2143c062416396920304009867521d2039c0388c09187230a4016855b159609ec60f415b82ce058a098c081048202e614583d8816302c497a409181720304048839b0262004c1e790e90d3904c6432820500264bd496e852f02620f3c7f58ca304be51b2098c023047a0814009809101721b3c35e828125ea4b7483086ed062e294429e85470736250410a4129891a38aa092c8b90b7d041e2c188411635041610092e7017a07940df4101947242b43a240fda51640c204fd0e90131026e01f9274813345fc01940958986090a01bc565006d020e45883bf098d016e6528098802701e4009852b01fa041402d807900ee1d4a02dc129020e004c03c807500ee0404082805b089a3c1c0ac8441020a03f403c91df00263d3c04d81ed012a04040928d271542078c15e405b820e04a40098f4f0c9a01e48ef809500ea01dc08080fd020a4d8c371805b013e1484221809b010607b4693409f89ca025403c807500ee040407e810517ce1b4c221809e80b7041c09480130c9a4d8c37184e51e9e01e48ef807500ee040407e81051e0e026c09881c700b504c626885e103e1026e03c801305fa0eaa02dc09b00f201dc0808075020a3c1c08380130c9a4d8c37191df012a03f47a783af185a1b34098893900b613d41cc4129928e041c009864d264601e408391df02521b8451b412980f2041c8ef812902d60254080815b127226ec866415b820e04a40b5809500f2477c080806102b643340de837f146e1884890418994520ca451d416b81fa02540098f4f00f201dc616837d024a418c874843d0886071c51f4129820e04a4098c079020a03f437c860d00263d3c6f48095185a0df4092893905860c3c21d816b1e7e08446724129820e026c03c91df00263d3c6f48d170c9a0ebc5f3893902d6139204dc0950135041e04a801300f201dc08080fd020a018424681070312219436791890daa1af436181e90382291c12c8ca3025204c4220844307b613a44fc8d911f520b3c0254259948e3cbc9248a46838307a40c48105020e0f441cd80fd04b22a8452d81c084b307a403c818900ee041c8c486cf0d7a219424680950202328c09481310882110c1ed84e91f520cec4d241e9820a041c0c483d107362194246894712d22574a1c896b12aa15ec2ce81310fba25920e0c0fd020a01e403b91890d8643a4120809500260f5c6848b45009640fc16e87991d8e3b2470b84651bad062608381699e824ec2098cca307c904a67b693b2824b025403c810101fa041461686cd1a4d041e03c80130a5502568748094813314b427b898e812b09ec08280fd020201e403b8075002606242218107013209d4108825d012a06f425984eb191a3d3c680409580f2040412e82590172041407e807700ea004c0c48443020e3f1413a82110c9a025441481c0812b041c03c80130202097432682590172025408280fd00ee01d40c484431f8a09d400d8131042212343df812507b617f44ec83670a8e4de437481751046099c1a04095820a041c04a8131091a004c03c807701fa20ac5b984d9207609ec05c90a3024b25241a88650820f04c403c8211091a01d403b80fd020a00840f681070d8a1aec363858f06d644f40f4837304b224fc659917c820f041407e807900ee01d401081250262123409486bd020e20aca308b72820f04a435e8013020a03f4080807900ee01d40c482110262008408381250886260c1ca896f05fe13940b442ff820a01e409486bd01fa25bc03b8075004207b4083813100261234241825d04f60eaca4080b905fe4e8ca3b846685ff02e417f412980f201d408280fd020201dc0c48443004204944c183930a8a041407e807900ee01d4009821102020624094852104f64272094c07900ee041407e80750042041c080827b02510e4e08280fd020201e403b8075031204c4010810703da049422189831f2a09e41c9939c872b151c2a5842904f20e4e4e783a30a4104c603c80130422123403a807701fa0414142826f04da1214010810703da04948fb8cc90726178c28f813087271b3c009807901fa1b14363829f10724a0c324894907b50626246845d031248d433484fd0a0608442424189891a117404e9235004204948fc40138026062430342fd875e30b49c94189802601e41ca863f05fa13940c481bd09f20e9a0c4c39505fa13940098bf300f203f40828a930c7204041c9896f04f6062217ed0e90202117403c807701fa04143a98101072a01d417e8013152618e48ef8b67077a0ebc6168939092a47b4246923528cd0ef603c810101fa0414141809d12de13921cac0131526123496c807923be0e5400990e911de01e403b80fd020a1d4ca018d9107f2175425c85230b6a3f3a0c4c4430de20624a55439580262a4c874848d25b213d4477409b82020a0a009c07900ee0e5489785ff0c021b8c95480fd020a05d44118075020209745a284df028a0ef434b819104f6115c00985450786026c22e8b670b1218e478c85f3096e369a1e1c5ff03e2)) (q (ReplayFast.packedGroup 6 0x3034638901318c902c60488013136a0f6c0b98948802b0304874845d0162030400992dd25ea029c048801504024b9c42f8aaf037e47bc3a080d5087e00fc93a80210a3a3ca4a0184fb00b626d427581730739016e05394030122004ca4b8f4f09ca02cc02f944c802b02c400980c125ba4bd4053809100b614f42a080c50422038c14183af01fa040c6f48f4f22020df45c6801503061ae407c8318802b00548c9927a8207004c06080b100b614f4062821101c60a0c04880a7075e084c059848d02060054202812b060a08dc8fa8192825749c41cb81448207024400980b3014e0a0c1d7853d25ba43a421f931716962e3409586df00424e8420084cd248e03ec1cf40fd8026024407e40e380b6031410880130122038c07ec9b5067e4ec2071c27b0b8a029c04890e90026038c3638671247222c408140e384f61714062801301824b7497a80a7012243a428280e3258a22c441480fd020740c4080cf2b003d03f60488013052637a418d80b281c7171400980c125ba141413d809d00b6084c10880b125ea029c04890e904f24e748318c3101fa4e842b680e281fb2e3407cd1c10289038e18c802310960402062c56300b702c400980c1014e024406280f9013a171402d80e301fa040c35c832102760ebc45880dd9c9e376c06e413b80264b7405380910275040e058801301824bd4a148319171a08c42ba814481fb029c2a386050b8a0274009809121d2190c320834f01fa008c13d810187223d0a07ec56f0462419413c40e38a8e029c30280b10026030496e92f50122121409880e280b703e42e2809d018a151c058801301824b7497a80a70122016c242810301c709e435c813a80b703e42e2809d018a02c400980a7012243a402d80b3136a03f418282310aea09e4338862f01c628e207ec0130122031407c809d0b8a016c4da80b30a8e02c406092f521d2137c879831b04f20dbc8f68101109645440a2405b8a8e02c400980c125ba029c048805b0d7203f426f8279027719c49c9862e81fb43a40488321014e004c2b790ed22260ebc4588ef880b702c400980c125ea029c048942906322e34118827906ca016c4d5896d030a15c42fd83e281f303142a3801301824bd40538091050616c41d780fd0ce247b498b86b9196e123407c81030276328c0a2c09121d2004c615818518c504ee10a800d196e02c4009809121d226d4080884b22a21a4c0c28c2a820304ac56e80fb020104c61a591d08207017c8e840fd818a03040588183001e085407c801300be02440538283075e151c246810301f904164a481608207006c25784e509d61fa47a7927a81fb004c02f80910c9a05a207cc0a71522031605880c100264b7405380910aa203142ea892b0b8a429414140c58162030406240e38aa6212c23580e2818b02042a8801325ba029c04890e901f2040c14183af269a4d5c0cb81c70a9e28fc06280fd1cb5040e2a880f90102004c96e80a7012209ec02d81051162040a082c0810cd60de49ab8197018903e600992dd014e024402f80f904f6040c458866b288e0de2081c08101720f8a07cc2830d6e0eba058c0130182029c04890e90a8a14fc2a580b101f216242c886e90c8219142d8805f042a421c00680fb21a6040601189d481f343a422e40b1818243a422e80c10a9602c41ab827300264b748059175074232dc2a580a721d210dc07c8bf30c6a40d42a78a3f01fb3ae41718d4e81f3029c5f980c5812243a456681c709e902c62a5853f016212142a280c100264b7497a80a70122031414183af040206fc3a0926528061c0410e40c5818243a4a3940b18a7e421c29f80c1014e02448748013020a085405883af08ba164414140b1802200342a5853f0a8a004c06092dd25ea09cc80585b123260b32053c0b1018a029c32190e9002603e451c80fd22a215b42c580c108ba1a5c14140fd8162031405390e901f221a4060814481f3031405385ff0c0202c404885370b62169407e834e814f0244058835506a2031405380130206056c9bb40dd860e4eda058c0b10122037419f808f026103760478131018a17fc30080dd0b4a02c40488013064203e40c88c8302b609948aa852481f30c8436593750ade124a06ec0c50162024406e861b0c72152206ec08f018a17fc30086e301620244874818b0cba099433186650cce1c7406e80fd064204c206ed23d26b502c608080b10dc6193c272801301ba031405885370c021b8c080808f21d2193c12f820f02c6138c246813b01f24e1483c9155031e117207cc18b01f20a0c1b186650e3a433c8ae41639fd611b41ff83fd06bd02c60808013018a43a412f8563041e04a406e80b11e563fac23683fd255e197434893710ac617542a8845d04fa164a058c4eb0161037600980dc8163004c27080b10c6d04a6274863c82031af406290e90026123408186390c320402081c0c50ba20e92062c0c5063a0244081812901862522094c103039a031418e81630dc60dc4325812909c9058e08181cd018a05d4040831d012243a4009833f0682056c18b8167105212b456681631461059e2758462820703140ba8081063a024487480130746059c4a4834102b6040c8708735038d040e062809102ce252418e833f0a2e12a4009815b06820e8c0ba808121d2040c31284e7206636cc15385b512ae36c2081c91d062e) (ReplayFast.packedGroup 6 0x14d42988b4506860cbc1108dde81bb036c07180dd07c5038e06a870881bb3d8c8748f47207e1e643d180c501aa110c9508f5081b73d5473740d78bee3c0206ac0631cdd034e6898754818b343493e83e30abe40fc3cd87e5017b11442228f611ea249447b140b785ca3cda059c109016345ac55640a784ae12aa04dd1a10d55009e06781a5004e1d7c17b87fe813341047ef4091968a0dd2031c0050182042c2aa8ddd000a03049b9810b0aaa2d1401b82c526b2018c3104077806e00c203ac52907b5018e10284270029017e58083a9211e0a0c0ef829d00764a3c9ec405b841e0844112841280b30014950402b9aaa0f8a00ac0c1000a042c0028015006e026200ac005002a0f3c2758302802b016403c825d000a00cc03b914b168a005443e8621000a377200ac005005601e45a2825d00ee452c06083ed01ce016c9ac89491a063c94016855907e21e84386923b0002386c0cc827b0102005202dc005006100ae03c800500ee452c1f6802b09d600c45a2807904ba4d641ce402b800a0fb4018807904ba001406083ed0056132c2b684588057001403c807700ea452c06092cf04ba084402d83ed00be139426683ed000a36dc01985b5000a21c4015405f800a18fc3d5874d21fa500a02dd3350c9a126c8cc940525b248ac2b094570baa187202cc0c1002500560cf82408027042c002c0050d961b14053809100b20054009805f00b602c40319113032600fc0a79087023a046c6da853f27264e7202dc05f00b5004e02c80050d961af4053801311ca158c30d91fe802700545c68059000a1b2c35e809121d2004c031861b01660c843b182412226061487d4063802a016400286cb01220d5419f80b10482444c0c281d6802b016400286cb0d8a1af4048801304024b9c42f80d501ae017c00a809b139e018c18f401580b200140488013002a1a244da405f800a029c2e89402802b080402c801310be001435e86c5017a4b744f2809109264b9c06d80d701aa4bd40cc801521d2017c01f80b7118209ec1cf894c80bf08547e9853f273a06ec961873680b3001436286bd21d2004c02c805f043a09140628201017a4b9c42f92dd01ae1d0c87380d2818b03e4009800500b2017c10e90e9018a03740718f111ca216d478940f98026001436286bd00b2017c122821d0422176c18888d7090a2ee2071c013000a1b1435e805900be091410886cb014e0244071837f116222941bb827d25b9038e00280590026087402f80c501ba038c1408c7e81c7001436280a70122004c96e939318fd0376048801321d2034c4a440c58122001430d8621000a186c0098059043a084430a848500be48bc874816080b3084400286cb0d8a1af405390e9002617444728059090a186c3d5861104bd018e184861b0c4a018a058c091014e22c41d78013136a0cfc06e4015800a43a4009801509ae133c51c4015816203140488015002626d403140c5802a004c04880b1136a0014874825f018a034e3128128818b0244874801309420412058c01500b7024400980050c3602cc0b540598c76330200ac0a7000a1764a0140058026030496e92f5000a1d04557885f04020054053809121d2146c02d86bf0d8e4de49cd92b70c1602c402f8059016626d418d8647159a1cb2058d3631471016e00280150a36029c04880c500b61ba40588acd000a0304100801325ba4bd43a08aaf014e02440698feb1042404454980b30935034e00980d281630014060801325ba4bd43a092e721d200e451c405b818a0304002820100264b9c06a92dd25ea1d0442f80a70cba038c4e7866b007e49d428e94030ea2016c05840e3800a005406080130a364b7497a8741155e029c874909b094d031600280150182004c28d92dd25ea1d04557885f014e024427584e5018a197407189cf2132426c12584050c9202cc0d590d30635038e00280c100264b9c06a92dd25ea1d04557885f007e49d428e815523ee016a062c005002a030400984e525ce035496e92f50e82217c35d80c5007e49d40dd851d273a15141c140c5800a030400984eb0c8a139496e92f5155e273c715863f012243a40628c630a122a7487d8d0505c651dc51940c5800a030400984e525ba4bd455784eb0c8a273c715946b0c7e217c04880c51fd6088c69d40c5a1d24ee400a8443000a004c06092dd25ea1d0442f8199014e024407381b302c232d461588d318a60b8c19085f30986000490d825f0b6a3b7438285950bce1c041069258800b005422180e30122029c040800501b2031407c938f01c6029c06280910102001406c80f926fe1b6c9cc93a5002a142c43640f9a1d2004c1358a631855038e00a8081000a024405380d90a42065c5368a37071629e206cc3af11620f8a069d0e91471001606980c5002a030400992dd014e0244874852112ae123415682a70922001406c81e104222f6c2a38b3513ae100c51c40d3818a0054060801325ba029c04884e50a42255c15682a70922001406c81e104222f6c2a38fee818b020400a80c1014e43a4073902b018a39dc6798e830116160c58d87050f4610b42768520818b030404080f901fa43a400980e701c6031425c84e501a631a2071c0c1010203f4874801301ce106c74b8dfb01c63aea07ed0e90026142207cc0811a9a43a406080e71d2633e47588e7d01c7022c1459084818b)))) (q (q (q (ReplayFast.packedGroup 6 0x1c23741bf800e169a0dec00709b506e600385ac8033001c00c40a9800e02a20d9c007076906be00389088357001c47341a1800e10620cfc0070bd5067600392f6832f001c2864193800e238a0c8c0071f01063e003926a8313001c9994185800e0fca0c1c00717d905ae00384c682d3001c9964167800e47120b1c0071145056e0039042829f001c804414b800e0faa0a3c007119d0516003889e8277001c984412b800e1402094c00711a90476003935e822b001c685410f800e44b2085c0072579042600390d8820f001c1034105800e23aa081c00711d9040600388c281fb001c45940f9800e2322077c00711f9039e00388f881c7001c47f40dd800e237206dc0071215035e003891281ab001c45e40d3800e2442062c00711e50306003890e817f001c47d40bd800e233204cc00711e901fe00388ac80f7001c4784077800e22ea03ac007117d014e00388a8809f001c482404d9206001e0608006806f36a44ee4035800209440434003806e000c04c803500f6014c477804f0e5a000c02688e30baa466c026856300ee026400180350d562f842188114809b02f401a800300f6014c04c80751d7a01dc95a804d11c618a46f480d3017e3a2c740855f097a1aac10f8cf51d764b443ce879b0fda1f945a791fa80eb01dc04c8003256a00d403d805311c641045a280751d2202f42178de91e9e034c3ed80bf1d16000c04c803500f6014c73a84bd0aae4ad4729862b168a372c026807f0d56087c67a8e8f25a2413c3cc879d1c12043c3f68e3f23f6084413d85c7251902f627580bc80eb02f403a84eb00064ad405e86e726c501d603b809900064ad401a807b00a6238c8208b4500ea10bc6f480bf018a034e6f48116818b3d3c206804d00a6013c7288e851d160314731941705c219fc0c4894a818b06bc8cb8012817f01dc001803500f6013402980ef091d01d6206809900064ad401a807b009a014c02780751ca23a143158a47248a0b8442e81af1cc502f604c8003006a01ec02990e911dd01d603b8003256a01fc01a807b00a6013c4719041022e1b2c9b7807480ef000c01a807b00a601da04cc035000601ec029807700062d141da8003256a00d403f9041168a02f41088099085e466405f8093091e10cc08a40bf8832194204cc00300fe02ac5a2803500f6238c95a80bd0422014c2478117022a3c64219809911ed02f6001807f0422000c247803500f6014c0278b45017a02fc08a84330a3e15dc2a885d30baa1eac9ca40bf97c2175439640bd817a000c03f80bf099202aa05fc003091e00d403f811508664b0427540bd8006342a044c08911b60d840a085f4813b0a043508281194a14b4520408b80a6000c8d740879932317c2da8000810b160c3cc879b0f461f94216902509da49b2039d225003d0016002848e80c70cc419a89de80b3102476e8ed7082a31d2016c999146e29ac06880ea802b3a0c33e8e84802708ec4b08a4d064628ca004c2090371001e0098003818200540318555006e51bc0028555006e00c45a2800526e6005400193590c41000e10280be8003002478085f700023d847b180bd028e325c2218f510116016438680068003002478080bd21d202840a3850b00060f8c000926902021172000cf63017a02747b2867b0a161a8406a8ddf000239bc011807911a203b464b4001a1d23d1c05e809d1eca2b943cd87e50f421c3438187990e7e000c0048f011ec600b45cd823d04ba39bc64b868501da011c4088087010a00040398533033a0754110409d80123c0487480af212a3d0a001c0031eca00247808f63017a43a47a384bf200a1e843869095018a325a001cf63017a43a47a384bf0142142c097845d1aae498470f8591013a070c2f280030cf61a849f884ed131e43dc69440bd828e34342228147017a113c7a340bd84fa051c22886b51ec2387c73780091e023d8c01784bf0fb21e6c3f28799203615747a88147017a1d947b282872522377a062c8151cdd00267ae90e91e8e3d8c2ae80c507c6034c68680d71ec2355c25f80db029600245f840db81ae3d848748f47018a0f8c25f80d31aae070c49380c507c60b8c7b285631ec6034c87480d708ba3d1c6868f61097e355c9308e1f0b22157411f8ed3063a03540b78c97006a2d1447180991ff1035e7b180d31a1a051c2218f5121d23d1c06283e3005e035c3ec87990f4610ac23080d5091d035e06283e321d23d1c0698d0d028e110c7a88f63005e01643869227028203141f190e91e8e130c7b2856309723d5c12380d31a1a051c2218f5101160c7406a8e6f07a61a1464b8b45091e46849e040598f720162069c14708a23d847b190e91e8e03141f1802f097e1f643cd87e50f321e8c2228f510aba09f470f854324523d5c2768acd1da62c7411f40c5863a038c0628f63192e49f46868025028e39bc12f80ed01a63d8406b8f510882040206bd27d1a1a160c58d81070e1a3d5c3f5815710223d92069d27d1a1a051c069844d1e8d034e64b814707da110c7a886fd08c23d32062c0e3063a031448d8e6e818b038c874801f063a43d406980d5028e39bc93e8283007e0c7406283e904d6183c1368277290240041da40c5906e13aa003c6851cdd000e06b83e321d23d1c81f87990e7e1e84261855f005e0b8c06e8f6101b603140d08f630006052c37b867b000e) (ReplayFast.packedGroup 6 0x15344d880ef906a1c4c41840db8692187c43e4067827205d400e82370b3618042ff8be10b4a060404c8067071a281c9558a6b0a320db406d831d0c4203bc3f48a7281df107c00e40db8b4a04545f093310059019e070813f22ca4e644cc898127ca0e0419986e1111e46f42e083cb00ce2f0a04cc13902ea026403a838d009d02662ff8601046e2f8406d817502720264077838700e902660c081750272007409f80810bfe180411b85a517c2049c8aa80750a9a01441308099207a008c08040998eb61c9405e8337048214ec1a48098824f1a2c34b85ff024e0ddc85f82c10692076c3bf418180fe05d449485ff0c0208dc5f0895d0bfe180411b85a5127a1a5c2ff8601046e04e41c681f717c247cc1c3895901a21a2c15489550a9a24cc0c0821901ee2544387834920fa431484981db22d1060609c838d12b2153403789328273251c0ba898d020618042ff823717c200740ba85a50d2e04e42a69161261a28f44f793e52556060438785ca830341f43dd87c90f9a424c951826107ea2d0c2ee8127148a2b640c08a42827318042ff8be122c2007409c85a50b361a5c4dc81b7052e28da0dbc05113de4f944dc81b7106a2894387834920fa43143ff81dd042e21f211bc6970d1621a411b86e307a508de34586e30d2e08ec3008236847705d4955423982ea020211bd0b30cba177c1398cfa8467487c08141eb83ca0b1a01cc1eb007104c630b8130802f005c1dc414780a2051a055c0ab00a907d60fd86588037006c21440d78b9a035a0bdc3250969015e0fa817a8073015c01c423187da3212110c233125e0b9464742138b020ba4109800080b70d2c02d421b876e0be417d828e840b4c349bf85ed272107be0df83e283ab122c027418380b20b44631801f05a628aa00cc183003104960ff8124834f000c51c41898c46004400d8215045a322a0b9d32309d5058e2d5938680f7058c0d38333064601ea0a9c00304bd05162e98f4e8247368c1028d50823f047c02a826b048626e45c68123126601444ef833b048204dc4bb412380a21baa08fccd500d1039e89b884f25023592034c08900ab0154151818880ab26c415780dc80a3014469d805503110146073827b02e6014409d8123023e05d40d7806919aa203c14d82b3147215cc0a2839f0a3a08d2073c17300a204ec0918069101e039c1418265053649f436f8a9881cf05cc08f8175035e054c073821c82a7048c08f8069292e229a091c05102e6047c0ba81af00d2335409190950ac628e40a980e703aa09ec53141d5843a0a0a073c13b07120e3c0ea82af01cd054e13583a104c9047e0b9806919aa01440a981ef00fa425451c811f14c501f631d8a9700fa18042d2828324c621a428a826d04de28e4332914483df01a40f79497101e086c3718d170461086e034880f292e07bc0b98051075e09ec40e829b03ca029c9c941ef82a60a0c135817300d2525c122415382e601a4028815306fe048c13e92ff292e203c958829b0dbe086a0a9c12302e6054c0348cd5050245c41cf41538d5201e487a806919aa28e40b9880f03de054c3b886e3023e0a6a0f7c069101e525c66a8a3902e64684860900104d6345c121417380a201a403c8cd514720d2480091a100aa2a6c0f78081000a368a0a9c647292e203c30c815280d33354028864300d201e454d80551e3607bc0408da3185640040d9406980a204ec03c864319aa0e7c0b98175035e17c40348cb514c609ac10e838903a905ce1cf8051027601e43218cd5010205cc07e8141125e4bb461581b30b6a20b468d417380464fdc03480a7105a088208fc26b048501460b98051023e051409d839f027e08dc120803f22da0204920815502ea046c54986ef2002304a11bc11f0276051419b83331399047e0b9811f00a2462458086e700aa41dc0f780811526077c11b9199134245ba11bc7ab0b564bec0d98da282e701e40288cd521ea05cc8c4805503de30aa0b9c13b028a0e7c09f8cd502e5087e22086a30009047e08f81b321d2047c363829f03ca077c35d9077053607ac5c38079064232020b9c0791855047e028811f0ba6500a08fc6c70d8a01440ba8b010ca618049578081028a04ec0df85a9137a0902028c2371bd23d3c0288023053609ac10f821d04f64ac47114051846e047c3b981af1bd2186c02881730276051411a839e823f08dc6f48f4f200208ec01f8321023e343c35e8ec10601047e11b823b023e0c840ba81af0522421c13d853d19c608e481489f2823f3d3c6f4823b007e047c11b823f04f6091695882439162087211fc29d182a14f4843411f914e09ac4138b53229a047c1be423b9bd23d3c11d826b103a079460a837d0a7a151c8fe82cc8477400411b813b04760eac66a827b00624304002423b85920b2c00b8b2e846f37a47a786e707a63c6c118c27b1a1d088e9e580bc81fb03f415889728443016416e8c2a843f0ac405e421d99aa09ec00085b51e92000c109c41b010d0826043824f0001081e4ac82b100fd05ce01f8bdf003605ca102c84d006508060a083e283e30a445ed41ed88ea2b1a003c00726190226860800504fd001e00380888137001c04d41a7800e069a0f4c00706c1020e003808283c7001c12440e1800e038200ec0070039078600382f083af001c35541d5800e19b208bc007022d070e00385868383)) (q (ReplayFast.packedGroup 6 0x19c2a0884f226e039c02f8143041201dc0b482af132a15f40ad870680ef49f40288cd5009601dc05ac4eb1b3901de063927d00ce014413e80550502213c02f814300f233549fb8d6506a608bc01d80b508a2008407d8c9f09ce093c251854f044d019e0a3839f027617bc5a4814101fa0abc15680768097031c140814d0096214c13e927d00ce02ac9ec90c103c5019e140804b0422120c13e803b24fa05640f1806721d20a040a6804b10a604e493e815080cf14842258ae108fa037c6ae8abb00ce15420acc281029a012c10884830d4209a4225847d0215053609c828124fa05340ba801102b24c349cc93672721056613e90c102150536025813904fa0a0493e80c7022643048b08113037e0f8c06c85fb0a720902089d30d02d608049cc404ba4fa0a0413e8139009609f402a90c1231a432a025c055218201444278d6500be432c8b991c9033e029c089804b0e0e458416c820882730a0493e85bb0b7236f451f40c9823a120c2d98ef3294a048a04ec2810d4249f4050813921d205348cb809d0a5a0c7453880d30dc20f2c06480cf27e6283a0a6d0e905021a8413e927d02b20a0493e814c82b330040f74139a1d20a04350827d24fa031c6008ef2824f214c30386e5182104968508608823b43a40018c271d75040628583ef032d03e62248cb481eb1d3405880112805014e07c807100a5033606680f681df298c02a40eb8bde15f438340e99cee106c63240db84f64ea2061c079012902a60018094813308342e7873a812b322403ecc5d0b6a321a03ac5b51c9d019e2d18592808715ec36e802d0fea2034359402d8e321cac2e581d321e100660ba8081003200b400686e31eee43a400686e30d82203c4f49432803300b44ac8067063a0ac400c8043001a1b8c7bb896706262582033c067001a05ca033c00d0c9900b6016806702ea02e42b3407382be07d2016c06700da05d408e801106fe010c00c802d066647649b04067822a019c028806d02ea01d4119810b000a04dc03986210102090412e8c2e80eb467c008407380b60142033c17505622662016c95900da010c0ba80190916019c03989cd290a20c4075802d0e4e033c3a58a072342085c2bf825480e72564245806702ea041c00c8043026e01b4039831d01d603240678a070136094c12d8c2080e725643718019008604dc0ba88b500220034040824116920b5c7bb83a314ea29b43bb8a5c80cf0064021813700220dfc1d18a5d00ce0454028933709c9019e527862101d1010e0ba88b5003200441bf899900ea24a403682b112520ccc1e2878f0e4a02e40bb4019803205d400686e3131a0644021850b0d321994522850f147d010e00686e300863ddc5224043937200441d18a2d075228dc0818175131a22d4028837f001a197c03384f300861a3c0398b170e2a1e44428815880e728dc081801106fe0aac2bf86e1024a2df42628a1c80cf040c03787cf0fa21c543c18b170f2e444451e91a513dd010e00883a9146e05d44c6805106fe010c3bd878b220d010e00883a3145a13cc2128175131a05fc4dc83a9146e040c45a837f0dc644441308067147a2c5c021871080cf26e451b810305420aac4f740438e5e02e40d44019801a019c0ac834b0dc61a6433290e1008615340ba90e904221bcc00c84710452096c9868c628033006404089eb038d019e021801115f22472021c00d253e15340ba8011032249fc0218005089a16ac236930d01722172021c081006600760df81228023004400e800d02ea02041a589f104ba010c8748212808743a4006801d2562199c0ba8011069a073494e80810696097400c92ab00e600aa00ec00d018500460ba800d25621a84333800f80a243a40408079001e371c0408079002202a446c88290425004663982e51841003e03c8191038200cc630808718e631c46108451012a3032006d0e90c02003410a854d00ce0074371800f0472004423a869f215a4a3c04c807d04fa0a6a008c00f00ce1b8c34f800f0dc6019c30085ff19e2190c11c800d042a1534001801d02ea1b1c33386650022062402189eb0c420582021c6c70dc6199c3218601001e019c2ff8cf102ea0074001800d042a153411c8665002206243b181f905ce07e4333804304fa097c957818280230cac25780108087289c7a281d88023001c07f400f82ea0204300800d04f60a0434682150a9a000c033801d0bfe003c0c583450b4a02643219385030d003e36586190c7233ec31d859304be117c7bf8a38801b000c0068043001e185c30c863924ed003e00783450076010c033800508bd003e0338043007e007400885ff0dc61a7c33284af001e00ec06d864302ea199c3008cf108be1174574846903da0f4c07f80510452001a06dc00300ce1b8c34f845f08ba2ba42348a388133045421a406780ce1a5c0ba808107c605d405c4067827206040ba80810132019c06d81750a9a25dc077801d027e0cb206dc067013204e42ff8601046e2f841c380db14be153409390cb22aa008a077c54d00a1036e04c82370272060403383870202033c00e813f0bfe18045f08697055203bc07a819b036e036c8aa81270a9a27220dbc54d1381066e191853a81eb033c1db817501c208dc2cd86970e421c9c83e8715051a1ffc07a8261042e066c09380db038a057452541018bfe18042d28be127ca) (ReplayFast.packedGroup 6 0x1cc43e085e913dd005e021831d1602292436c80a9131a02840818853073628b432d817f002e289401389ef2182098489987810e6602ac51f401782061f04a0e901f13de005c15a82170b3e1d6489440ad928e010c18e89b9107e21e44a38043137220fc04e8a490222186c081806b055e02a44c680a100c228f418e8191145a0ae432d817f015a033c4f785ab00f20da405c8c20815b02b441a40a982ca010a050c10303f6251a030c10301a216742308043063a02a451680b5231226345808a4905721b640508a250f820182050c65b02fe0ecc05082fb05ea072c9b640a18cb60ecc0d280a10f060bcc89440b5820611844dc82af03ad02b60e8870e8153118489b8061802e075a021c061008601e2030c0a9008626e42bf8103055e31ba021c0610086040c00b82330f820d34512818d128d010e05480610322040c0218a370dc2211c8818a3d019e27bc12b91a0808701840c88103069a251c0218a4680cf019c4a3406180c20254054c10300da251a030c0610151019e081806d00ce18840544067946e02b411980b500ce27ba05ac103032228dc11985af148e006403681fb0b3e1e5c152870f0e2a085c83e8791262a424c882826106fe51f41c291cb09ca42b2056c1031372520c03580c281570d5c33a898d057205fc17540a183ee02ea04ec3a9002102360038282804f167c06782a9076e086c013408593de24f419189f680ef0e8c1cd8204801331840258dc90886002473b4067a572075a02fc1fd0b19012e8748d1e808f2b546ca40459f3e1fba00dc08102ea181c54d8045036a05d4303801b0c76190454980af007e17dca0180470ea61d340f58e88808b011400d8175015e158c21c81c928d239aa022c1750c0e18ec0578045008f00fc0ab8d8c808b006c0578047037601140dd81751b0e39aa023cac3003602bc90c84b0803705d4303863b015e04bc028803f1066483c6c6801b06fe0e843038051069606742f2831d0466035c103916720b61ce43918a4f0ed6297200dc03f02aa046c057920f02ea181c02888330c821304549927d008a0844141801b0bee03d414a81b11b0e3d6c6498100808b05d42b194ad039100ee66a800e806711b4002400f801e000c2848d1f05c60b9487d8dc7023a4ee4140902b1bf600cc13d80a7007631847038e811b92011c10580450e0a1f8c5e38d5f03ae1184221811d1c1603a409a8148808b15a439f867323d202b473d403b9bf60f7481f87990f421c3401d8c6f1ba6385402390b1026a127201dd03f0f320f7408e841b289230f410593a70b0a15a41934033801e142416e90ef021a2c82007d0e9001d00be86081d6803b4c349bf838903d1005e9eb8102801f000c54e4007818e00bc007856304fa00ec140927d003a0f8c0198011002e18242ea85d7008a4a3c7e58006808b504c0df4033801e00ec900800f050249f400e83e3005e181c42981be803b003c01d8281003a480430392e910a622c200ec00f00764804140827d001e005c008802f24fa0074003c0ab000e1b94058401d8502004413e802f24fa019c05f847508a20072017c28104fa003c0258017002219d4017811d0ac649f430485d50bae017c22980450066112c7348359145a0b646a1871b1a8d017e93e800f0ac600bc0258281002218242ea90e901fd012e007827d00760a04025805f018e14845a188b12402214c303405f8096114c1408e630002105c144404b801e00bc93e90e9092e03fa019c0331c0d011671e8e43097234f2019ce0f097234da017c11d005e0114063844b088a00cc0b385b30862153c75a4045805e0114007827d00760a040ba844b009500be063802f21d20114007827d00760a0493e845103ae04742308003009610e402f8681133e068c284404b8096049c900404b802e265a017d0e9023a09f493e80330b66031c22a81231c2a3a5c740808d005e02143ec4045a1d20474140827d1c0a161493e83e31cc6157401787d9018e1e643cd87a30fca166433a80451cda153c27692291cca1114218816700650116290844b09da48a473240178022158c092400f818e0a0413e8017001e0114025852d1519012e1408017001e49f42288033019228fa022c11d01421a843de850b08a2112c019899d02ce16dc3a381e503be42fc8478a6d143a2982007c017050249f400786a10f7a114ca4a903311b200442288519089600cc56684e7099a11e48b080eb2391003e874927d002e40cc1409197008a09f4025800f09d5011693e8017008a43a4275903280bf1edc403404b8bba23642298ab4808b005c13e828124fa214c04e8453292a41cc46c401784fa00ec140927d018e017c03b80b5008a214c0df811301b2005c29c914d1e9e0dea022c0b524fa0a0413e80c700be01dc025803b008a005c03380bf037e1b1c06c914d0de9011693e81c3008a13ac1ae4045a4fa070c1a380c1089e114464f85b5008a08c420e40c1a4fa13ac6ce845302da17740f040b5a4fa0a0413e80c700be01dc02586a10022114c22880b4817f019c14d81bf04ae08944a4824080ef01dc00880770f7a02fc033829b037e0d0412b8240817f25849c68a0f16022bc41548347017e035408280c102f6031203bc96100ee019c50782a901aa034c078810480ef06fc1f383e280cf213c12b8d6480bf031c13e828124fa0154028807925fe))) (q (q (ReplayFast.packedGroup 6 0x5c066803100e6417431e4073811e0024272904b0872033c0074021a1d2041c1078211050209ec00180cd006200841d7800d0ee500c6056897a8043186c126822d045600848a6934d01820c3c2b589e7223e00c201ac5fb006901c6028820f0422001c407807104f600440398083837e020c1f14073995601cc067c447010a08d40544071901e01c40508d32819b054c01b4089843a0232005c089001501de1428076805f00bc005401d850a007202ac28500a9032e0f8800a81930a14102405b80b6002a063c21f0015026e04d800a818b0a140f440c385be002a060c28503cd02fe8c0800a817b132c00540bb8366002a05cd185001502d6307800a815f0a149cc40ad850a0682055ca63001502a6142937e814b26a400540a3a24a002a050c285029d027e6b3800a81330a1491f4091a342002a043c2850251021614293a480ff0a1408a4073853e002a038c29b001501be114800a80cb09bc005406384da002a02fc29d001500b6031802c80832c94920920b008235a4510853d28c2101a02cc38f0702038a02bca3900ce250a013c0710031007e02083ed022e007c01340539e86333c33e8ccc809f02840a3403780460062012d1370015006602c807900a60064499802500aa44dc05a805127d601540c28cbb000a4304130803707ea10844f089770f12272201bc185037200dc0274025926601e402b80b90049015e49980bd00da016403c8053003225dc02f831d0692005ca3189c1010e05741cd8057269e2724390877b0759017e49980bd00da030c02c897700a61b9c03c8019002e518c7998137010e0e6c02f809b005e507461082930575017e499805912ee005c09b806d01863ccc0c2800b03e6033c03989da80b302f403c893300b201449f5806d015901660298a9b00f224cc036802480a7006402c805100a606ba02cc185005a24cc3708059017a01b402f405992660194016401992660164016801913be13c405e4019803202f202cc175002e24cc0878977026e02741d484d513be2c0484781dd00b214644ea80810bde1f2c1f18b4913b60e1c88489c906da4dc202ccb0107522ce49bd89c9003617d2027ccb9037a334201ed3c502c1002e005803d1362281c0378a0f00b201fc50d8a1915e21b7449e85e502ea26043d4804f13ed01660428a0f0016281c06e803d13620164429893d002e0d1c50c81fb027e1b5c4fb40858016281c1cd806e80b3002c503806f127a0e6c00b808d04e24624a0983d107a6260450d81db0d7603c41bc803f104e49d2005c00b127a286427880dc80170374245800b03320374048885910ae24f45078059239a005a02cc7930e2e1e3c39282b103fe02a402c83ba80cb0ccc00b400b81ba0ac40ff83c1010a005c4c291050f221fc43c687f90f261c5c39980910dc2216442b89810916283c0a085f10b42144c34386570caa0c3483a817d0352165c2bc80a3014a073c39e80f700ca002a048c3c11436021600c80dc80df24f40378a1b00de01fc4ff803d1362286417783a913ee05d400b808d056e26041309329070e476c1ad407f807a26c42a68a1a80df19d401e89b100de080c8c491dd010901be070898100de01fa042c03d13620d1ca32407f943219d401e89b128ca013e1a3804e80df27fc01e89b1069a477400b81db03ba04dc01480850dde04c415a88292366142c2888a15042224aa02cc16f026604f407b80f3019a02aa027c017026e0cec014403d847a03744d8806f0afe015426e40298ca200241204025a7d631ba00fc1172229002600f802501024624004802302a6088a012c01f22be49f40048081164a0094275834d022a43a40d991a1057e219a012c05127760d4a00fc009007e007c040825724823474028835506a6015481182030616023200fd15f002e007c00190e9013e00f402e91830aea4c442698701052201fc040401f800602bc87a825f09d643a493e800d0c7e500c3a6801f006211642398090803f457c00b927d00063e94002816100b211ac169845d010206ec00f401582c61d32004d27d00060024874804f18c50026001804b22be49f4001811d089a37ec63181d708861184912800918de3a047248ea91d2e00a4106811927fa01940a440098006113463181d7244a1184221927d1bf6457c08e943701d200241f085830856106c37d857918d2026462d400983ae1184a1b915f24fa000c08e8e7718c233cc71e812d08562b5401287b90f6a19d438687a5244e066429084ed001239ec1e48157002a398a004c0030b9e04640048315093d01fe0d681b1009d01c6037807100fd02e603880b580da02f2056c4eb199501ae007801680a701e4016812b067e0d5404a801707621e3c40281090bda0284319404f80ce117a016c07900a6013c00c8a79005a0664a3f89cd02961b643fe8a6b2786281c2d580e500de3d2c043402d80a626640bc8a790db2013c4ac81fb139a07543fe93c314d6281ca42857f00f201ac0288095005a1eb43fa842108463c5c1fa83ed238e06f4668867b01f1014e53b801700f2273419c8355012a273403780528157032c60240a983f60a640ca40a18c524faa03ac00100ea3c0a04fc161196a0b5c02c4067867a0012021c04302c10186615816105aa0162021cd251855009e085809e802f010c18e80670142018451e80430206251c0568017148e) (ReplayFast.packedGroup 5 0x86005815304f602ac1088003003a004c0028009007e06ec1e4920b1286333c01c83cd0191007e13d80aa8027084400180050012482c9234005a1d20012006cb5d2306018c02440058026003400380030016250c51c801f00ae0014348846d0161007e006801d8016181a008c003009643a463190e90016075c033846d01650036874800d0026005c003800300a608846668ccf2772305c7a182e500ae00142218461008d00360098045003a095c006827b002e030c03f83470736004200ed0e9001a004c00ac27b0006002c12f8a39199e460c65e80ab00ee4172009c00b09d500461d4800b000a063c1548090801b43a4035400b8022002c028800319aa318c923800d0c860332008c00b00a2004400480790c4d004600b800b00a200ea006c63f001a190c8c1805d1fd610e4a01904b0029002e009802b0036002c1a6880f0022069c00e8e89195e069c03f80c6803b064c00f40118056002c02080130056022c00d803f00160d34108924724660084008805301520072010c00b002600ac0459247069a0082015d0e90016069c0058013002e0d341a58003248e250c108825700561904017803301e900be00685e5063a0dfc13d80ab010a021c054815d04c600bc1d080c50cb60adc9a08768805f02a4042837f116a02bc06d813705da1dbc3b687330e521e3c3858171076201b4026402b80e2491a010c27b00fe02aa005d0e90026002400b834b069a48540078003000e095c0108c2b18a634a4469827b05a2002c0428287027e04dc93083f68043004c12b80030012005c1a5834d242a008405d80ab04f60882010c0090026005c1a5834d242a01fc00740138026008409780288043004c32880130482008487480cd00de005c0098003012a001c87d8161181e3fac05a80ab017a03b405f827b0d6220dc03a805903550086009824121d2033400b8003002643ec0b0941b00420282009c01323ba214c0ef802b04f6083c02f84c9225e002a015c2110026214c13d800307360334010941b013200ac0498a39195e11045b5402b8006005c00490e900c1008604e941d08723c6a00ec091011a018c032809b000a29bc04080828027008400b820f0422000c04680cd003a016c03280b90196018c0528cfb028a197487480cd002600f40048a38802700448c18775094a004c7e88009282a17ec015401da1d2008400b820f0022000c06680310c3608ac01780731e8628e4923864f0d2a3ee400e4031815a506c631402f802e083c1088003011a0044683803d0d2a126445880d90142371a010c00304f60a0401080a300f6122c055800b005e031c04b4021a1d200841d0827b0006)) (q (ReplayFast.packedGroup 3 0x2451c80ef248d003e13d800519aa005c034800e801b0014001800d025e002400a8055002e335400e801f034d003600b8003000a3354007804300aa02ac13d8213001a504c8c4811f004e00d404a400d800a335400780550006002c02180ab04f600b40278089016e0902002c00d02ea0204002400d802602341088005001200fc00580212432006c0ab924302a600340d34021a1d2005c0018013000a00247a18ccf05b6299c8af8004803b3d0c66782e1005100568749246802700140048013000608449058a3880270014004801d00260084108923304f600540558d6916b9008600280090006001c01090e900ad) (q (ReplayFast.packedGroup 2 0x2c012809f18fa0b64000827b00d1002e00b80090016001403c802719ae0d54016807c8013001400593ea800f000c003801080070014007808d00063354006803f001228e4923805500c6004c0118e5702424f52009c00500310036002800d19aa000c00780170426029c01b400f800a000c66a827b001e) (ReplayFast.packedGroup 0 0x1200140038055002e000c00c8079004e008c87a8cd5186e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28276 : (runProg 6 (evenMask 217) (s28276,get4 s28276 0) p28276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h56 h76 h82 h86 h88 h90 h100 h102 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R Z6706 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z3002,(R Z7397 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4636 u48 48) u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5833 u48 48) u112 112),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2029,Z6819,Z2029,Z2029⟩,⟨Z3197,(R (R Z7528 u88 88) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z392,(R Z4852 u106 106),Z392,Z392⟩,⟨Z1364,Z6123,Z1364,Z1364⟩,⟨Z2342,Z6972,Z2342,Z2342⟩,⟨Z3351,(R Z7640 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5098 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,Z6450,Z1501,Z1501⟩,⟨(R u49 Z2701 49),Z7130,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,Z7755,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3881,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R Z5510 u90 90),Z941,Z941⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6734 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z3061 127),Z7444,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,(R Z4736 u76 76),Z247,Z247⟩,⟨Z1181,Z5954,Z1181,Z1181⟩,⟨Z2121,Z6842,Z2121,Z2121⟩,⟨(R Z3228 u118 118),(R (R Z7550 u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4907 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R Z6282 u116 116),Z1396,Z1396⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7019 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3432,Z7663,Z3432,Z3432⟩⟩,⟨⟨Z689,(R (R Z5179 u48 48) u112 112),Z689,Z689⟩,⟨(R u86 Z1534 86),(R Z6527 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 Z2826 63),(R Z7155 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R Z7779 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4120 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R (R Z5571 u90 90) u106 106),Z976,Z976⟩,⟨(R u102 Z1951 102),Z6768,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3110,(R Z7494 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4767,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1273,Z6015,Z1273,Z1273⟩,⟨Z2155,Z6870,Z2155,Z2155⟩,⟨(R u127 Z3251 127),Z7567,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z478,(R (R Z4966 u76 76) u90 90),Z478,Z478⟩,⟨Z1413,(R Z6343 u118 118),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z7084 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,Z7691,Z3500,Z3500⟩⟩,⟨⟨Z721,(R (R Z5243 u48 48) u112 112),Z721,Z721⟩,⟨Z1606,Z6587,Z1606,Z1606⟩,⟨(R u56 Z2883 56),(R Z7172 u118 118),(R u56 Z2883 56),(R u56 Z2883 56)⟩,⟨Z3686,(R (R Z7824 u44 44) u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4408 u48 48) u90 90) u112 112),Z141,Z141⟩,⟨Z1023,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨Z1977,(R Z6796 u88 88),Z1977,Z1977⟩,⟨(R u127 Z3151 127),(R Z7511 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4812,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z6067,Z1301,Z1301⟩,⟨Z2240,Z6889,Z2240,Z2240⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7598,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z6389 u88 88) u116 116),Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R Z7104 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3546,(R Z7727 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5309 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6647 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2958 113),Z7353,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,(R (R Z7847 u44 44) u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5462,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z6713,Z1817,Z1817⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7402 u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1136,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1136,Z1136⟩,⟨(R u56 Z2040 56),(R Z6827 u118 118),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3203,(R (R Z7534 u44 44) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z401,Z4858,Z401,Z401⟩,⟨Z1371,Z6139,Z1371,Z1371⟩,⟨Z2347,Z6982,Z2347,Z2347⟩,⟨Z3376,Z7645,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z646 79),(R Z5104 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,(R Z6483 u116 116),Z1507,Z1507⟩,⟨(R u113 Z2738 113),(R Z7134 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7759 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R Z5520 u90 90),Z950,Z950⟩,⟨(R Z1893 u38 38),Z6738,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R Z7451 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4740 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u56 Z1192 56),Z5970,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R Z2130 u106 106),(R Z6846 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3234 63),(R (R Z7554 u88 88) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,(R Z6294 u88 88),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7031 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩,⟨⟨Z694,Z5192,Z694,Z694⟩,⟨(R u86 Z1541 86),Z6543,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2850 127),Z7159,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3654,(R Z7787 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R (R (R Z5583 u48 48) u90 90) u112 112),Z980,Z980⟩,⟨(R u102 Z1957 102),Z6775,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3119 u116 116),(R (R Z7498 u88 88) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6023 u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2212 u44 44),(R Z6874 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7576 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z483,(R (R Z4977 u76 76) u90 90),Z483,Z483⟩,⟨Z1427,(R Z6358 u88 88),Z1427,Z1427⟩,⟨(R u113 Z2532 113),(R Z7088 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3510,(R Z7695 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5254 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1630,(R Z6595 u118 118),Z1630,Z1630⟩,⟨(R u49 Z2920 49),(R Z7310 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,(R (R Z7830 u116 116) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4440,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1048 u22 22),Z5707,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2004,(R Z6800 u88 88),Z2004,Z2004⟩,⟨(R u127 Z3162 127),(R Z7516 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z356,(R Z4818 u90 90),Z356,Z356⟩,⟨(R Z1310 u18 18),(R Z6083 u44 44),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6900,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7620 u116 116),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R (R Z6395 u88 88) u118 118),Z1480,Z1480⟩,⟨(R u49 Z2598 49),Z7111,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,Z7733,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z750 79),(R Z5420 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6667 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2972,(R Z7367 u116 116),Z2972,Z2972⟩,⟨Z3816,(R (R Z7852 u116 116) u118 118),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5492 u106 106),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u36 Z1824 36),Z6720,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z3025 63),(R (R Z7406 u44 44) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4680 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z5858 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2084,Z6833,Z2084,Z2084⟩,⟨Z3215,(R Z7538 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z406,(R Z4888 u106 106),Z406,Z406⟩,⟨Z1382,Z6155,Z1382,Z1382⟩,⟨Z2358,Z6995,Z2358,Z2358⟩,⟨Z3393,(R Z7649 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),Z5116,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z6495,Z1516,Z1516⟩,⟨(R u113 Z2745 113),(R Z7140 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7763 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z5534 u90 90),Z961,Z961⟩,⟨(R u102 Z1899 102),Z6742,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z3094 u44 44),Z7478,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4750 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u56 Z1202 56),Z5986,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2141,(R Z6853 u116 116),Z2141,Z2141⟩,⟨(R u63 Z3239 63),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z462,(R (R Z4930 u76 76) u106 106),Z462,Z462⟩,⟨Z1405,Z6310,Z1405,Z1405⟩,⟨(R u49 Z2511 49),(R Z7054 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3454,(R Z7683 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z704,(R (R Z5218 u48 48) u112 112),Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u56 Z2866 56),(R (R Z7164 u44 44) u116 116),(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3663,(R Z7795 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4240 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z5606,Z990,Z990⟩,⟨(R u102 Z1965 102),(R Z6779 u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z3123 u116 116),(R Z7502 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4783,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),Z6039,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2219,(R Z6878 u116 116),Z2219,Z2219⟩,⟨(R u127 Z3261 127),(R Z7583 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4987 u48 48) u76 76) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6371 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7092 u88 88) u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3521,(R Z7709 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z734 15),Z5267,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1653 u88 88),Z6615,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2940 113),(R (R Z7315 u44 44) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3741,(R (R Z7835 u44 44) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4464,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1057 86),(R Z5737 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2013,(R (R Z6804 u88 88) u118 118),Z2013,Z2013⟩,⟨(R u127 Z3166 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z372,Z4827,Z372,Z372⟩,⟨Z1343,(R Z6094 u118 118),Z1343,Z1343⟩,⟨Z2318,(R Z6948 u88 88),Z2318,Z2318⟩,⟨Z3320,(R Z7626 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z586,Z5061,Z586,Z586⟩,⟨Z1492,Z6406,Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R Z7116 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7739 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z757 79),(R Z5430 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R (R Z6680 u44 44) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2984,(R Z7385 u116 116),Z2984,Z2984⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R Z5504 u48 48) u112 112),Z922,Z922⟩,⟨(R u36 Z1831 36),Z6727,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z3050 127),Z7417,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4720 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z5871 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2105,(R Z6837 u118 118),Z2105,Z2105⟩,⟨(R Z3224 u118 118),(R Z7546 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4899 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z6163 u118 118),Z1392,Z1392⟩,⟨(R u102 Z2382 102),(R Z6999 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3399,(R Z7655 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z671,(R (R Z5144 u48 48) u112 112),Z671,Z671⟩,⟨(R Z1526 u22 22),(R Z6515 u44 44),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7151,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3632,(R Z7767 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u81 81),(R Z5540 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1906 102),(R Z6746 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3100,(R Z7488 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u86 Z285 86),Z4756,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1241,Z5999,Z1241,Z1241⟩,⟨Z2145,(R Z6866 u116 116),Z2145,Z2145⟩,⟨(R u63 Z3247 63),(R Z7563 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z472,(R Z4953 u76 76),Z472,Z472⟩,⟨Z1409,(R Z6331 u44 44),Z1409,Z1409⟩,⟨(R u49 Z2519 49),Z7072,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3462,(R Z7687 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z715,(R (R (R Z5231 u48 48) u90 90) u112 112),Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6566,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u56 Z2875 56),(R Z7168 u118 118),(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3670,Z7819,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4355 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z999 82),(R (R Z5643 u48 48) u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6790 u116 116),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z3127 63),(R (R Z7507 u44 44) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4802,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1294,Z6054,Z1294,Z1294⟩,⟨Z2230,(R Z6882 u116 116),Z2230,Z2230⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7590,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5008 u48 48) u76 76) u112 112),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1452,(R (R Z6383 u44 44) u88 88),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z7096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,Z7722,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),(R Z5297 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z6631,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2952 113),Z7326,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,(R Z7841 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4500 u48 48) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1075 u81 81),(R (R Z5749 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2024,Z6812,Z2024,Z2024⟩,⟨Z3192,(R Z7524 u88 88),Z3192,Z3192⟩⟩,⟨⟨Z379,Z4838,Z379,Z379⟩,⟨Z1350,(R Z6114 u88 88),Z1350,Z1350⟩,⟨Z2328,(R (R Z6954 u44 44) u88 88),Z2328,Z2328⟩,⟨Z3325,Z7633,Z3325,Z3325⟩⟩,⟨⟨(R Z590 u44 44),Z5072,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1496,(R Z6431 u44 44),Z1496,Z1496⟩,⟨(R u56 (R u36 Z2653 36) 56),(R Z7125 u116 116),(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩,⟨Z3587,(R Z7751 u116 116),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z761 15),Z5441,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1771 36),(R Z6691 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2989,(R Z7391 u44 44),Z2989,Z2989⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z5453,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R Z6707 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z3012 u106 106),(R Z7399 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z194,Z4644,Z194,Z194⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5834 u48 48) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2030,Z6820,Z2030,Z2030⟩,⟨Z3200,(R (R Z7529 u88 88) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z394,Z4854,Z394,Z394⟩,⟨Z1366,Z6126,Z1366,Z1366⟩,⟨Z2343,Z6975,Z2343,Z2343⟩,⟨Z3359,(R Z7641 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),Z5100,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1503,Z6455,Z1503,Z1503⟩,⟨(R u49 Z2706 49),Z7131,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z7756 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z943,(R (R Z5514 u90 90) u106 106),Z943,Z943⟩,⟨(R (R u36 Z1844 36) u44 44),Z6735,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z3062 127),(R Z7448 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z249,(R (R Z4737 u76 76) u90 90),Z249,Z249⟩,⟨(R u56 Z1189 56),Z5955,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2122,(R Z6843 u44 44),Z2122,Z2122⟩,⟨(R Z3229 u118 118),(R Z7551 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4908 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R Z6283 u116 116),Z1397,Z1397⟩,⟨Z2401,(R Z7020 u118 118),Z2401,Z2401⟩,⟨Z3433,(R Z7664 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z690,(R (R Z5183 u48 48) u112 112),Z690,Z690⟩,⟨(R u86 Z1535 86),Z6530,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z2846 127),(R Z7156 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R Z7780 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4140,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z977,(R (R (R Z5573 u48 48) u90 90) u112 112),Z977,Z977⟩,⟨(R u102 Z1952 102),Z6769,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z3113,(R Z7495 u88 88),Z3113,Z3113⟩⟩,⟨⟨(R u86 Z290 86),Z4769,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1274,(R Z6018 u116 116),Z1274,Z1274⟩,⟨Z2156,(R Z6871 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3252 127),Z7568,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z480,(R (R Z4968 u76 76) u90 90),Z480,Z480⟩,⟨Z1414,Z6346,Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z7085 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3501,(R Z7692 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z722,Z5247,Z722,Z722⟩,⟨Z1617,(R Z6590 u116 116),Z1617,Z1617⟩,⟨(R u56 Z2884 56),(R Z7304 u116 116),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3697,(R (R Z7825 u44 44) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,(R Z4419 u90 90),Z146,Z146⟩,⟨Z1037,(R (R Z5694 u48 48) u112 112),Z1037,Z1037⟩,⟨Z1990,(R Z6797 u88 88),Z1990,Z1990⟩,⟨(R u127 Z3152 127),(R Z7512 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4813 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,Z6071,Z1304,Z1304⟩,⟨Z2241,Z6891,Z2241,Z2241⟩,⟨(R u127 Z3291 127),(R Z7602 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5040 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1473,(R (R Z6390 u88 88) u116 116),Z1473,Z1473⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7106,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3547,(R (R Z7730 u116 116) u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z747 79),Z5312,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6655 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2961,Z7358,Z2961,Z2961⟩,⟨Z3810,(R (R Z7848 u44 44) u118 118),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5463,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1819 36),Z6715,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7403 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1142,Z1142⟩,⟨(R u56 (R u36 Z2049 36) 56),Z6829,(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨Z3209,(R Z7535 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4879 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1375,Z6143,Z1375,Z1375⟩,⟨Z2348,(R Z6987 u44 44),Z2348,Z2348⟩,⟨Z3378,Z7646,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5108 u90 90) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R Z6486 u118 118),Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R Z7135 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R (R Z7760 u44 44) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3922,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,(R Z5521 u90 90),Z951,Z951⟩,⟨(R Z1894 u38 38),Z6739,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3086,(R Z7458 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4744 u76 76) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1199,Z5971,Z1199,Z1199⟩,⟨(R Z2131 u106 106),Z6847,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3235 63),(R Z7556 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4922 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z6298,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7032 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3439,Z7677,Z3439,Z3439⟩⟩,⟨⟨Z695,(R Z5208 u90 90),Z695,Z695⟩,⟨Z1542,Z6547,Z1542,Z1542⟩,⟨(R u127 Z2852 127),(R Z7160 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3658,(R (R Z7788 u44 44) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z987,(R (R Z5594 u48 48) u112 112),Z987,Z987⟩,⟨(R u102 Z1959 102),(R Z6776 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3120,(R (R Z7499 u88 88) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z302 15),(R Z4777 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6026,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2214 u44 44),(R (R Z6875 u44 44) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),Z7577,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,(R (R Z4978 u76 76) u90 90),Z484,Z484⟩,⟨Z1429,(R Z6362 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2534 113),(R Z7089 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3512,Z7696,Z3512,Z3512⟩⟩,⟨⟨(R u15 Z730 15),(R Z5261 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1631,Z6603,Z1631,Z1631⟩,⟨(R u49 Z2921 49),(R Z7311 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,(R Z7831 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z158,(R Z4444 u106 106),Z158,Z158⟩,⟨(R u86 Z1051 86),(R (R Z5728 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2006,(R (R Z6801 u44 44) u88 88),Z2006,Z2006⟩,⟨(R u127 Z3163 127),(R (R Z7517 u44 44) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z359,(R (R Z4819 u90 90) u106 106),Z359,Z359⟩,⟨Z1311,Z6087,Z1311,Z1311⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z6918 u88 88),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3317,(R Z7621 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z6398 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2610 49),Z7112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,Z7734,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z751 79),(R Z5423 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6675 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2977,(R Z7374 u116 116),Z2977,Z2977⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z5493 u106 106),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u36 Z1825 36),Z6721,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z3037 63),(R Z7407 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4696 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z5859 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2089,(R Z6834 u44 44),Z2089,Z2089⟩,⟨Z3216,(R (R Z7541 u44 44) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4890 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,(R Z6158 u116 116),Z1388,Z1388⟩,⟨Z2367,(R Z6996 u44 44),Z2367,Z2367⟩,⟨Z3394,(R Z7650 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5134 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,Z6503,Z1519,Z1519⟩,⟨(R Z2750 u118 118),(R Z7142 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3618,(R Z7764 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4068 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u81 81),(R (R Z5535 u90 90) u106 106),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1900 102),(R Z6743 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z3095 u44 44),(R (R Z7480 u44 44) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),Z4751,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1203 u22 22),Z5991,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2142,(R Z6854 u118 118),Z2142,Z2142⟩,⟨(R u63 Z3241 63),(R (R Z7560 u44 44) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z463,(R (R (R Z4933 u48 48) u76 76) u112 112),Z463,Z463⟩,⟨Z1406,Z6311,Z1406,Z1406⟩,⟨(R u49 Z2514 49),(R Z7063 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7684,Z3456,Z3456⟩⟩,⟨⟨Z708,(R Z5223 u90 90),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u56 Z2871 56),(R (R Z7165 u44 44) u118 118),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3665,(R Z7796 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4316 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z991 u18 18),(R (R Z5628 u48 48) u112 112),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u102 Z1968 102),Z6783,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3124,(R Z7503 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R Z4799 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,Z6042,Z1289,Z1289⟩,⟨Z2223,(R Z6879 u118 118),Z2223,Z2223⟩,⟨(R u127 Z3263 127),(R Z7585 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4989 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6375 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2541,(R (R Z7093 u88 88) u118 118),Z2541,Z2541⟩,⟨Z3524,(R Z7715 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5288 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1654 u88 88),(R Z6618 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2943 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3742,(R Z7836 u44 44),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z162,Z4468,Z162,Z162⟩,⟨(R u86 Z1058 86),(R (R Z5739 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,(R Z6805 u88 88),Z2015,Z2015⟩,⟨Z3175,(R Z7521 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z376,(R Z4831 u106 106),Z376,Z376⟩,⟨Z1344,(R Z6095 u118 118),Z1344,Z1344⟩,⟨Z2319,(R Z6949 u88 88),Z2319,Z2319⟩,⟨Z3321,(R (R Z7630 u116 116) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u44 44),Z5062,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1493,Z6410,Z1493,Z1493⟩,⟨(R u113 Z2635 113),Z7117,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,Z7740,Z3574,Z3574⟩⟩,⟨⟨Z758,Z5432,Z758,Z758⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6682 u44 44) u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2986,Z7387,Z2986,Z2986⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R (R Z5505 u48 48) u112 112),Z924,Z924⟩,⟨(R u36 Z1834 36),(R Z6728 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z3051 127),Z7427,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4732,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z5883,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,Z6838,Z2107,Z2107⟩,⟨(R Z3225 u118 118),(R (R Z7547 u44 44) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4900 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z6166,Z1393,Z1393⟩,⟨(R u102 Z2383 102),Z7000,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3417,(R Z7657 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z679,(R (R Z5168 u48 48) u112 112),Z679,Z679⟩,⟨(R u86 Z1528 86),(R Z6521 u116 116),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2806,Z7152,Z2806,Z2806⟩,⟨Z3635,(R Z7768 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4100 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),(R Z5541 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1907 102),Z6747,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3101,(R Z7489 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u102 Z286 102),Z4757,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1242,Z6003,Z1242,Z1242⟩,⟨Z2146,(R Z6867 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3248 127),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z473,(R Z4955 u76 76),Z473,Z473⟩,⟨Z1410,(R Z6338 u116 116),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z7077 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7688,Z3463,Z3463⟩⟩,⟨⟨Z716,(R Z5234 u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6571,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u56 Z2878 56),Z7169,(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨Z3680,(R Z7820 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4372 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R (R Z5648 u48 48) u112 112),Z1004,Z1004⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6793 u88 88),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3128 63),(R Z7508 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4806 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,Z6059,Z1295,Z1295⟩,⟨Z2236,(R Z6883 u118 118),Z2236,Z2236⟩,⟨(R u63 Z3268 63),(R Z7592 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z512,(R Z5010 u76 76),Z512,Z512⟩,⟨Z1468,(R (R Z6384 u44 44) u88 88),Z1468,Z1468⟩,⟨(R u49 Z2546 49),Z7097,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3539,(R Z7723 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5299 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z6635 u44 44),Z1659,Z1659⟩,⟨(R u113 Z2953 113),(R Z7338 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3763,(R (R Z7843 u44 44) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4508,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2025,(R Z6813 u44 44),Z2025,Z2025⟩,⟨Z3194,(R Z7525 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z383,(R Z4842 u106 106),Z383,Z383⟩,⟨Z1351,(R Z6115 u88 88),Z1351,Z1351⟩,⟨Z2330,(R Z6955 u88 88),Z2330,Z2330⟩,⟨Z3326,Z7636,Z3326,Z3326⟩⟩,⟨⟨(R Z591 u44 44),(R Z5088 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1497,(R Z6438 u116 116),Z1497,Z1497⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z7126 u118 118),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,⟨Z3589,(R Z7752 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),Z5443,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1791,(R Z6695 u118 118),Z1791,Z1791⟩,⟨Z2990,(R Z7392 u116 116),Z2990,Z2990⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z5457 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R Z6710 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z3013 u90 90),(R Z7400 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z195 1),Z4648,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1129,(R Z5838 u106 106),Z1129,Z1129⟩,⟨(R u56 (R u36 Z2036 36) 56),Z6822,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨Z3201,(R Z7530 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z397,(R (R Z4855 u48 48) u112 112),Z397,Z397⟩,⟨Z1369,Z6131,Z1369,Z1369⟩,⟨Z2344,Z6978,Z2344,Z2344⟩,⟨Z3372,Z7642,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),Z5101,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z6459,Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R Z7132 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,(R Z7757 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,(R (R (R Z5517 u48 48) u90 90) u112 112),Z948,Z948⟩,⟨Z1871,Z6736,Z1871,Z1871⟩,⟨(R u127 Z3063 127),Z7449,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z258,(R Z4738 u76 76),Z258,Z258⟩,⟨Z1190,Z5959,Z1190,Z1190⟩,⟨Z2125,Z6844,Z2125,Z2125⟩,⟨(R u63 Z3232 63),(R (R Z7552 u44 44) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4910 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R Z6286 u118 118),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7026,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,(R Z7670 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z691,(R (R Z5188 u48 48) u112 112),Z691,Z691⟩,⟨Z1536,Z6535,Z1536,Z1536⟩,⟨(R u127 Z2847 127),Z7157,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,Z7781,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z4144,Z88,Z88⟩,⟨Z978,(R (R (R Z5577 u48 48) u90 90) u112 112),Z978,Z978⟩,⟨(R u102 Z1954 102),Z6773,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3116,(R (R Z7496 u44 44) u88 88),Z3116,Z3116⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4770 u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1277,(R Z6019 u116 116),Z1277,Z1277⟩,⟨Z2189,(R Z6872 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3253 127),Z7572,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z481,(R (R (R Z4972 u76 76) u90 90) u106 106),Z481,Z481⟩,⟨Z1420,(R Z6350 u88 88),Z1420,Z1420⟩,⟨(R u113 Z2530 113),(R Z7086 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,Z7693,Z3505,Z3505⟩⟩,⟨⟨Z723,(R Z5251 u106 106),Z723,Z723⟩,⟨Z1627,(R Z6591 u116 116),Z1627,Z1627⟩,⟨(R u56 Z2885 56),(R Z7308 u88 88),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3701,(R Z7826 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4420 u90 90),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1044 u22 22),(R (R Z5698 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1998,(R Z6798 u88 88),Z1998,Z1998⟩,⟨(R u127 Z3153 127),(R Z7514 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4814 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,Z6075,Z1307,Z1307⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6895,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7615 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R (R Z6391 u88 88) u116 116),Z1478,Z1478⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7107,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3553,(R Z7731 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),(R Z5418 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6659,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2965,(R Z7359 u116 116),Z2965,Z2965⟩,⟨Z3813,(R Z7850 u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5484 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1821 36),(R Z6717 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7404 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4668 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1153,Z1153⟩,⟨(R u102 Z2060 102),Z6830,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3210,(R (R Z7536 u88 88) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1376,Z6147,Z1376,Z1376⟩,⟨Z2354,(R Z6989 u116 116),Z2354,Z2354⟩,⟨Z3380,(R Z7647 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,Z6490,Z1512,Z1512⟩,⟨(R u113 Z2743 113),Z7136,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R (R Z7761 u44 44) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z952,(R (R (R Z5528 u48 48) u90 90) u112 112),Z952,Z952⟩,⟨(R Z1896 u38 38),Z6740,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z3092 u44 44),(R Z7471 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u56 Z1200 56),(R Z5974 u88 88),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2133 u106 106),Z6849,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z7557 u44 44) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,(R (R Z4923 u76 76) u90 90),Z455,Z455⟩,⟨Z1402,Z6302,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7035 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R (R Z7679 u44 44) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z702,Z5211,Z702,Z702⟩,⟨(R u86 Z1546 86),(R Z6551 u44 44),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2855 u120 120),Z7162,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3660,(R (R Z7789 u44 44) u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4200 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z5601 u106 106),Z988,Z988⟩,⟨(R u102 Z1961 102),(R Z6777 u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z3121 u116 116),(R Z7500 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4780 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6030,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2217,(R (R Z6876 u44 44) u118 118),Z2217,Z2217⟩,⟨(R u127 Z3259 127),Z7578,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z485,(R Z4980 u76 76),Z485,Z485⟩,⟨Z1438,(R Z6363 u88 88),Z1438,Z1438⟩,⟨(R u113 Z2535 113),(R (R Z7090 u44 44) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,Z7698,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5264 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1644,Z6607,Z1644,Z1644⟩,⟨(R u49 Z2927 49),(R Z7313 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3733,(R Z7832 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4448,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1052 86),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2009,(R Z6802 u88 88),Z2009,Z2009⟩,⟨(R u127 Z3164 127),(R Z7518 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z365,(R (R (R Z4822 u48 48) u90 90) u112 112),Z365,Z365⟩,⟨(R Z1314 u18 18),(R Z6090 u116 116),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2295,(R Z6929 u116 116),Z2295,Z2295⟩,⟨Z3318,(R Z7623 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u76 76),Z5058,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R Z6399 u88 88),Z1490,Z1490⟩,⟨(R u113 Z2632 113),Z7114,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R Z7736 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5424 u90 90) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z6678 u44 44) u116 116),Z1712,Z1712⟩,⟨Z2978,(R Z7380 u116 116),Z2978,Z2978⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5499 u48 48) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1828 36),Z6722,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z3045 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z5864 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2090,Z6835,Z2090,Z2090⟩,⟨Z3219,(R Z7542 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4894 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z6159 u116 116),Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u48 48),Z6997,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3395,Z7651,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),Z5136,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1521 u22 22),Z6507,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u56 Z2755 56),(R Z7147 u44 44),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3619,Z7765,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4072 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z965 u81 81),(R Z5536 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1901 102),Z6744,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3096 u44 44),(R Z7482 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4753,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1235,Z5994,Z1235,Z1235⟩,⟨Z2143,Z6855,Z2143,Z2143⟩,⟨(R u63 Z3242 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z465,(R Z4935 u76 76),Z465,Z465⟩,⟨Z1407,Z6323,Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R Z7065 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R (R Z7685 u116 116) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z709,(R Z5224 u90 90),Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6562 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u56 Z2872 56),(R Z7166 u44 44),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3666,(R (R Z7809 u44 44) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R (R Z5634 u48 48) u106 106) u112 112),Z995,Z995⟩,⟨(R (R u102 Z1971 102) u118 118),Z6784,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z3125 63),(R Z7505 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4800,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,(R Z6046 u88 88),Z1291,Z1291⟩,⟨Z2224,Z6880,Z2224,Z2224⟩,⟨Z3264,Z7587,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6378 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7094 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3525,(R Z7716 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5294 u48 48) u106 106) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1655,(R Z6619 u116 116),Z1655,Z1655⟩,⟨(R u113 Z2946 113),(R Z7319 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3745,(R Z7837 u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z173,(R Z4488 u106 106),Z173,Z173⟩,⟨(R u86 Z1059 86),(R (R Z5743 u48 48) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2016,Z6808,Z2016,Z2016⟩,⟨Z3177,(R Z7522 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z377,(R (R Z4834 u48 48) u112 112),Z377,Z377⟩,⟨Z1345,Z6098,Z1345,Z1345⟩,⟨Z2326,(R Z6950 u88 88),Z2326,Z2326⟩,⟨Z3323,(R Z7631 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z588 u44 44),(R Z5066 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1494,Z6423,Z1494,Z1494⟩,⟨(R u113 Z2636 113),Z7118,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7746 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),(R Z5436 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R Z6683 u44 44) u118 118),Z1765,Z1765⟩,⟨Z2987,(R (R Z7389 u44 44) u116 116),Z2987,Z2987⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5508,Z935,Z935⟩,⟨(R u36 Z1837 36),Z6732,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z3056 127),(R Z7431 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4733 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z5907,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,Z6839,Z2108,Z2108⟩,⟨Z3226,(R Z7548 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z437 65),(R Z4904 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z6238 u88 88),Z1394,Z1394⟩,⟨Z2384,(R Z7004 u44 44),Z2384,Z2384⟩,⟨Z3418,(R Z7658 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z686,(R (R (R Z5174 u48 48) u106 106) u112 112),Z686,Z686⟩,⟨Z1529,(R Z6522 u116 116),Z1529,Z1529⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z7153 u44 44),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3637,(R Z7771 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R (R (R Z5562 u48 48) u90 90) u112 112),Z970,Z970⟩,⟨Z1911,(R Z6765 u88 88),Z1911,Z1911⟩,⟨Z3107,(R Z7491 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u86 Z287 86),(R Z4761 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1259,Z6007,Z1259,Z1259⟩,⟨Z2153,Z6868,Z2153,Z2153⟩,⟨(R u127 Z3249 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z474,(R (R (R Z4962 u48 48) u76 76) u112 112),Z474,Z474⟩,⟨Z1411,(R Z6339 u116 116),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R Z7082 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨Z718,Z5236,Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6575,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u56 Z2880 56),(R (R Z7170 u116 116) u118 118),(R u56 Z2880 56),(R u56 Z2880 56)⟩,⟨Z3683,(R Z7821 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4376 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1010 82),(R (R Z5659 u48 48) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6794 u88 88),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z3139 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4809 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,Z6062,Z1298,Z1298⟩,⟨Z2237,Z6885,Z2237,Z2237⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7594 u116 116),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1469,(R Z6386 u88 88),Z1469,Z1469⟩,⟨(R u49 Z2547 49),Z7098,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,(R (R Z7724 u44 44) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5303 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2955 113),(R Z7340 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R Z7845 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4512,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5824 u48 48) u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2027,(R Z6815 u116 116),Z2027,Z2027⟩,⟨Z3195,(R (R Z7526 u44 44) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z386,(R (R Z4845 u48 48) u112 112),Z386,Z386⟩,⟨Z1356,Z6118,Z1356,Z1356⟩,⟨Z2338,(R (R Z6956 u88 88) u116 116),Z2338,Z2338⟩,⟨Z3327,(R Z7638 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z619 15),Z5091,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R Z6439 u116 116),Z1499,Z1499⟩,⟨(R u56 Z2665 56),Z7127,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3591,Z7753,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z764 15),(R Z5447 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R (R Z6702 u116 116) u118 118),Z1808,Z1808⟩,⟨Z2991,(R (R Z7395 u116 116) u118 118),Z2991,Z2991⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5460 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1815 u100 100),(R Z6711 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7401 u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1130,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1130,Z1130⟩,⟨(R u36 Z2037 36),(R Z6826 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3202,(R Z7532 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z400 u88 88),Z4857,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1370,Z6135,Z1370,Z1370⟩,⟨Z2345,(R Z6979 u116 116),Z2345,Z2345⟩,⟨Z3375,Z7643,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R Z5102 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,(R Z6482 u116 116),Z1506,Z1506⟩,⟨(R u49 Z2719 49),Z7133,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3604,Z7758,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z949,(R Z5519 u90 90),Z949,Z949⟩,⟨(R Z1892 u38 38),Z6737,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3068,(R Z7450 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R Z268 u22 22),(R Z4739 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u56 Z1191 56),Z5967,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2128,(R Z6845 u116 116),Z2128,Z2128⟩,⟨(R u63 Z3233 63),(R Z7553 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4914 u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R Z6287 u118 118),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7028 u44 44) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3436,(R Z7671 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z692,(R (R Z5189 u48 48) u112 112),Z692,Z692⟩,⟨(R u86 Z1540 86),Z6539,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z2849 127),(R Z7158 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,Z7786,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4176 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R (R Z5582 u48 48) u90 90) u112 112),Z979,Z979⟩,⟨(R u102 Z1955 102),(R Z6774 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3118 u116 116),(R Z7497 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4772,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1280,(R Z6022 u118 118),Z1280,Z1280⟩,⟨(R Z2211 u44 44),Z6873,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7575 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z482,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z482,Z482⟩,⟨Z1425,(R Z6354 u88 88),Z1425,Z1425⟩,⟨(R u113 Z2531 113),(R Z7087 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R Z7694 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),Z5253,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R Z6594 u118 118),Z1629,Z1629⟩,⟨Z2912,(R Z7309 u88 88),Z2912,Z2912⟩,⟨Z3703,Z7829,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,Z4424,Z152,Z152⟩,⟨(R Z1046 u22 22),(R (R Z5704 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2002,(R Z6799 u88 88),Z2002,Z2002⟩,⟨(R u127 Z3154 127),(R Z7515 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,(R Z4815 u90 90),Z353,Z353⟩,⟨(R Z1309 u18 18),Z6079,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6898 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7618 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R (R Z6394 u88 88) u118 118),Z1479,Z1479⟩,⟨Z2594,Z7108,Z2594,Z2594⟩,⟨Z3561,(R Z7732 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z749 79),(R Z5419 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6663 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2971,(R Z7360 u118 118),Z2971,Z2971⟩,⟨Z3814,(R Z7851 u118 118),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u36 Z1822 36),Z6719,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z3024 63),(R Z7405 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4672 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R (R Z5853 u48 48) u112 112),Z1154,Z1154⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6832,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3213,(R (R Z7537 u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R Z405 u88 88),(R Z4887 u106 106),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1381,(R Z6151 u44 44),Z1381,Z1381⟩,⟨Z2355,Z6992,Z2355,Z2355⟩,⟨Z3392,Z7648,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),(R Z5114 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,Z6494,Z1513,Z1513⟩,⟨(R u113 Z2744 113),Z7138,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7762 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z5531 u90 90),Z960,Z960⟩,⟨Z1897,Z6741,Z1897,Z1897⟩,⟨Z3093,Z7475,Z3093,Z3093⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4749 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u56 Z1201 56),Z5978,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2134 u106 106),(R Z6851 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3238 63),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,(R Z4926 u76 76),Z459,Z459⟩,⟨Z1404,Z6306,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R (R Z7680 u44 44) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z703,(R Z5215 u106 106),Z703,Z703⟩,⟨(R Z1549 u90 90),Z6555,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u56 Z2863 56),(R Z7163 u44 44),(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3661,(R (R Z7794 u116 116) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4204,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R Z5604 u48 48) u112 112),Z989,Z989⟩,⟨(R u102 Z1963 102),Z6778,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z3122 u116 116),(R Z7501 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4782,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6031,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2218,(R Z6877 u44 44),Z2218,Z2218⟩,⟨(R u127 Z3260 127),Z7582,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4984 u76 76) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6366 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R Z7091 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,(R Z7702 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z732 15),Z5266,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1645,(R Z6611 u44 44),Z1645,Z1645⟩,⟨(R u49 Z2932 49),(R Z7314 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3738,(R (R Z7834 u44 44) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4456 u48 48) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1053 86),(R Z5736 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2010,(R (R Z6803 u88 88) u116 116),Z2010,Z2010⟩,⟨(R u127 Z3165 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,(R Z4825 u90 90),Z366,Z366⟩,⟨Z1341,(R Z6091 u116 116),Z1341,Z1341⟩,⟨Z2300,(R Z6947 u88 88),Z2300,Z2300⟩,⟨Z3319,(R (R Z7624 u44 44) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z579,(R Z5059 u90 90),Z579,Z579⟩,⟨Z1491,Z6402,Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R Z7115 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3569,(R Z7738 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1726 36),(R (R Z6679 u44 44) u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2981,(R Z7383 u44 44),Z2981,Z2981⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5502,Z917,Z917⟩,⟨(R u36 Z1830 36),(R Z6726 u44 44),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z3049 127),Z7411,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4716 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z5865 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2104,(R Z6836 u116 116),Z2104,Z2104⟩,⟨Z3222,(R (R Z7543 u88 88) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u1 Z415 1),Z4897,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z6162 u118 118),Z1390,Z1390⟩,⟨(R Z2373 u38 38),(R Z6998 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3397,Z7653,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),(R Z5141 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u22 22),Z6510,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u56 Z2764 56),(R Z7149 u116 116),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3620,(R (R Z7766 u116 116) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4076 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u81 81),(R (R (R Z5538 u48 48) u90 90) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1905 102),(R Z6745 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3097 u44 44),(R Z7487 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z284,(R Z4754 u90 90),Z284,Z284⟩,⟨Z1236,Z5995,Z1236,Z1236⟩,⟨Z2144,(R Z6864 u44 44),Z2144,Z2144⟩,⟨(R u63 Z3244 63),(R (R Z7562 u88 88) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z471,(R (R Z4952 u76 76) u90 90),Z471,Z471⟩,⟨Z1408,Z6326,Z1408,Z1408⟩,⟨(R u49 Z2518 49),(R Z7068 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R Z7686 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z710,(R (R Z5228 u90 90) u106 106),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u56 Z2873 56),(R Z7167 u116 116),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3668,(R Z7816 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4353 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z998 82),(R (R Z5639 u48 48) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1972 102),(R Z6788 u44 44),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z3126 63),(R Z7506 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4801,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,(R Z6047 u88 88),Z1292,Z1292⟩,⟨Z2229,(R (R Z6881 u116 116) u118 118),Z2229,Z2229⟩,⟨(R u63 Z3265 63),Z7588,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5005 u76 76) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,(R (R Z6382 u44 44) u88 88),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z7095,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z7720 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z739 15),(R Z5296 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1656 u88 88),(R Z6623 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2947 113),Z7320,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3746,Z7839,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z179,Z4492,Z179,Z179⟩,⟨Z1063,(R (R Z5748 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2022,Z6809,Z2022,Z2022⟩,⟨Z3186,(R Z7523 u88 88),Z3186,Z3186⟩⟩,⟨⟨Z378,Z4836,Z378,Z378⟩,⟨Z1349,Z6110,Z1349,Z1349⟩,⟨Z2327,(R Z6952 u88 88),Z2327,Z2327⟩,⟨Z3324,(R Z7632 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5069 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1495,Z6425,Z1495,Z1495⟩,⟨(R Z2645 u116 116),(R Z7123 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3578,(R Z7749 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5439 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),(R (R Z6684 u44 44) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2988,(R (R Z7390 u44 44) u118 118),Z2988,Z2988⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5509 u90 90),Z940,Z940⟩,⟨(R (R u36 Z1840 36) u44 44),Z6733,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z3057 127),(R Z7441 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z244,(R Z4734 u76 76),Z244,Z244⟩,⟨(R Z1180 u88 88),(R Z5943 u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,Z6841,Z2109,Z2109⟩,⟨(R Z3227 u118 118),(R (R Z7549 u88 88) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4906 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z6255,Z1395,Z1395⟩,⟨(R u102 Z2394 102),(R Z7006 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3420,Z7661,Z3420,Z3420⟩⟩,⟨⟨Z688,(R Z5177 u106 106),Z688,Z688⟩,⟨Z1530,(R Z6526 u118 118),Z1530,Z1530⟩,⟨(R u63 (R u56 Z2815 56) 63),Z7154,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3639,(R Z7777 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4116 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z975,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z975,Z975⟩,⟨Z1923,Z6767,Z1923,Z1923⟩,⟨Z3109,(R Z7492 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4764 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1260,(R Z6011 u44 44),Z1260,Z1260⟩,⟨Z2154,(R Z6869 u44 44),Z2154,Z2154⟩,⟨(R u127 Z3250 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z475,(R Z4964 u76 76),Z475,Z475⟩,⟨Z1412,(R Z6342 u118 118),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z7083 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,Z7690,Z3498,Z3498⟩⟩,⟨⟨Z719,(R Z5240 u106 106),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6583 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u56 Z2882 56),(R Z7171 u116 116),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3684,Z7822,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4396 u90 90) u106 106),Z139,Z139⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5683 u48 48) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6795 u88 88),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u63 Z3140 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4811,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,Z6063,Z1300,Z1300⟩,⟨Z2238,(R Z6887 u88 88),Z2238,Z2238⟩,⟨(R u63 Z3271 63),(R Z7595 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5037 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R Z6387 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z7102 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3543,(R Z7726 u44 44),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5308 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6643 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2956 113),(R Z7350 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4540 u48 48) u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),(R (R Z5828 u48 48) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2028,Z6818,Z2028,Z2028⟩,⟨Z3196,(R Z7527 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z390,Z4848,Z390,Z390⟩,⟨Z1362,Z6122,Z1362,Z1362⟩,⟨Z2340,Z6971,Z2340,Z2340⟩,⟨Z3328,Z7639,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z621 15),(R Z5095 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z6442 u118 118),Z1500,Z1500⟩,⟨(R u56 (R u36 Z2666 36) 56),Z7128,(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,⟨Z3593,(R Z7754 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5450 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R Z6703 u116 116) u118 118),Z1809,Z1809⟩,⟨Z2992,(R Z7396 u116 116),Z2992,Z2992⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28276 ok28276)
