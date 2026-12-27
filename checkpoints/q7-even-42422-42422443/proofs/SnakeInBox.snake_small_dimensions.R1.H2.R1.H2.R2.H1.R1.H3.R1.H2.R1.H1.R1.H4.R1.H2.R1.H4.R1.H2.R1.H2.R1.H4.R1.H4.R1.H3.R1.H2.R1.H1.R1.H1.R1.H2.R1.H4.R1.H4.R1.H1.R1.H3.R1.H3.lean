import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s28725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819750800632234030) (lf 57349) (lf 57349)) (node (lf 3825541157) (lf 1135043453861691420) (lf 3825541157) (lf 3825541157)) (node (lf 50033618231379) (lf 936849883938816056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599019) (lf 7748461254658811691028) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731907719) (lf 1117015863829921888) (lf 9731907719) (lf 9731907719)) (node (lf 1089971177395601554) (lf 954858786031042606) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120868889) (lf 6567671468958578475016) (lf 8120868889) (lf 8120868889)) (node (lf 3178761) (lf 846766897684250660) (lf 3178761) (lf 3178761))) (node (node (lf 3422724115) (lf 927820695592353808) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486450858) (lf 9298276022413756923988) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1153045214564941984) (lf 7305793433487435923464) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260741) (lf 1062942978333311018) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663780156267462668) (lf 981901273039798296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 129207314800843) (lf 1004392886789505044) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 7674692288364302270476) (lf 16040943787) (lf 16040943787)) (node (lf 3408255) (lf 8117504244514963456060) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 927848737836482614) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 7822257249148155150376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 936856481008582724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139105067180253) (lf 8707745989688981749780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13624270987) (lf 79172353589264) (lf 13624270987) (lf 13624270987)) (node (lf 3825508373) (lf 9150422830154240180278) (lf 3825508373) (lf 3825508373)) (node (lf 138003407790235) (lf 7231790284410349322248) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473693) (lf 909817292467552292) (lf 3473693) (lf 3473693))) (node (node (lf 1946361877) (lf 9150593946049359642640) (lf 1946361877) (lf 1946361877)) (node (lf 12685090977) (lf 1135043453861691504) (lf 12685090977) (lf 12685090977)) (node (lf 1892515) (lf 945830696323792904) (lf 1892515) (lf 1892515)) (node (lf 3162451) (lf 8707746006181656166450) (lf 3162451) (lf 3162451))) (node (node (lf 1826971) (lf 136347495825432) (lf 1826971) (lf 1826971)) (node (lf 7315628107) (lf 1004418175557320724) (lf 7315628107) (lf 7315628107)) (node (lf 16040911055) (lf 8707773006888699510796) (lf 16040911055) (lf 16040911055)) (node (lf 954870333050617872) (lf 8707809066472044118084) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 10000343173) (lf 102262098124858) (lf 10000343173) (lf 10000343173)) (node (lf 15906349197) (lf 9298113868637915480104) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045637) (lf 108859436556358) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105595) (lf 1062930883705405460) (lf 2105595) (lf 2105595))) (node (node (lf 5301723147) (lf 7600815242275805528080) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669479) (lf 9150539925943575281722) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 8707601867903835865096) (lf 8389402717) (lf 8389402717)) (node (lf 3227943) (lf 7231952430489609371686) (lf 3227943) (lf 3227943))) (node (node (lf 14429642899) (lf 837761893560287256) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 909801897895477256) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 6125057699778824273932) (lf 1876133) (lf 1876133)) (node (lf 3440993) (lf 7453367412465659838520) (lf 3440993) (lf 3440993))) (node (node (lf 352291) (lf 954858784151683100) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 945846088077295652) (lf 61028197556295) (lf 61028197556295)) (node (lf 1126035163082014898) (lf 7453223277486374420500) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 116561319460888) (lf 8117513262709334491216) (lf 116561319460888) (lf 116561319460888)))) (node (node (node (lf 11208302727) (lf 1117009268907638868) (lf 11208302727) (lf 11208302727)) (node (lf 130853629116558) (lf 7896026214343152943150) (lf 130853629116558) (lf 130853629116558)) (node (lf 5839151127) (lf 1062972121565462608) (lf 5839151127) (lf 5839151127)) (node (lf 8657969249) (lf 7453286336677250744356) (lf 8657969249) (lf 8657969249))) (node (node (lf 1140957193) (lf 9297942718657935556624) (lf 1140957193) (lf 1140957193)) (node (lf 12416639145) (lf 1008919573745631310) (lf 12416639145) (lf 12416639145)) (node (lf 138553499295956) (lf 7674647250169005228040) (lf 138553499295956) (lf 138553499295956)) (node (lf 3424565) (lf 7748569350945473429542) (lf 3424565) (lf 3424565))) (node (node (lf 3959660571) (lf 1135002771930857496) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 882782497342480396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 6789203536828359393292) (lf 15503777959) (lf 15503777959)) (node (lf 3309941) (lf 8707809059874974351416) (lf 3309941) (lf 3309941))) (node (node (lf 96218610196615) (lf 963886874261880860) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965263) (lf 1004400584847409194) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 6936741465019331723284) (lf 16577781975) (lf 16577781975)) (lf 107214866432028)))) (node (node (node (node (lf 155659) (lf 954870335063883822) (lf 155659) (lf 155659)) (node (lf 101716168335525) (lf 8043564134837543878696) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410953392339) (lf 101162855161912) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315707) (lf 7231970434992514236436) (lf 16846315707) (lf 16846315707))) (node (node (lf 11342520453) (lf 138551552344176) (lf 11342520453) (lf 11342520453)) (node (lf 3825623077) (lf 963865985285799982) (lf 3825623077) (lf 3825623077)) (node (lf 1549304248285167640) (lf 7305541231908302716936) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3293449) (lf 7748515306650433257508) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 8265096187314162008080) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 9150593984532266614870) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 8707745983091911983112) (lf 876647) (lf 876647)) (node (lf 3211591) (lf 8707691962986127622194) (lf 3211591) (lf 3211591))) (node (node (lf 221207) (lf 1135023662652096536) (lf 221207) (lf 221207)) (node (lf 1053962173398212802) (lf 828743701672427540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 7453367388276404027404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539327) (lf 1062952873937961020) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1089541) (lf 1008913531129298998) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 837761897184313384) (lf 12550758539) (lf 12550758539)) (node (lf 5704933445) (lf 1004423676336767044) (lf 5704933445) (lf 5704933445)) (node (lf 1153060609606910140) (lf 7674755343157132083220) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7453250302387237781643) (lf 783705503086903312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852236837) (lf 954863184077553718) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029609626) (lf 7748299118475156291592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408159) (lf 936838890231824420) (lf 3408159) (lf 3408159))) (node (node (lf 83418980732527781374738436) (lf 9298275985030361579536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140750106329248) (lf 666607518017028104) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990851) (lf 6051198665889813790732) (lf 1990851) (lf 1990851)) (node (lf 3178841) (lf 891810590539431986) (lf 3178841) (lf 3178841))) (node (node (lf 1318945) (lf 819747494782369820) (lf 1318945) (lf 1318945)) (node (lf 7315529797) (lf 81371645861908) (lf 7315529797) (lf 7315529797)) (node (lf 7584194641) (lf 936825696092291084) (lf 7584194641) (lf 7584194641)) (node (lf 1008913528579162128) (lf 1062957271984472132) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 11074117765) (lf 963883583041880142) (lf 11074117765) (lf 11074117765)) (node (lf 129754989936780) (lf 9298122875837170237480) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330785989) (lf 945866978798223434) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 7453232293481722200100) (lf 2056439) (lf 2056439))) (node (node (lf 9731956871) (lf 8264898028930557345808) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685179542) (lf 9150566947541339553850) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 6936723444023752441864) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 8707709970787567370278) (lf 3195179) (lf 3195179))) (node (node (lf 963870385950048390) (lf 92366493253656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 8707746009480191049784) (lf 3539297) (lf 3539297))) (node (node (lf 1400995) (lf 1116988373152940060) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 1062972118612672548) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566549) (lf 738671710534139924) (lf 8389566549) (lf 8389566549)) (node (lf 123156241842200) (lf 1062963869054238800) (lf 123156241842200) (lf 123156241842200)))) (node (node (node (lf 13355901063) (lf 1008923977362178134) (lf 13355901063) (lf 13355901063)) (node (lf 7583686673) (lf 9297978763947629002798) (lf 7583686673) (lf 7583686673)) (node (lf 999917328870719638) (lf 1004423677276291154) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018081) (lf 8707664933691781955620) (lf 17249018081) (lf 17249018081))) (node (node (lf 82209907356971112272592904) (lf 8264961079325340647440) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 1135020364117442638) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 7231952413996934955016) (lf 778327) (lf 778327)) (node (lf 3506487) (lf 945847188998209574) (lf 3506487) (lf 3506487))) (node (node (lf 14698111123) (lf 1116992771199516696) (lf 14698111123) (lf 14698111123)) (node (lf 1712327) (lf 909804095509356556) (lf 1712327) (lf 1712327)) (node (lf 1876137) (lf 8707664920497642422284) (lf 1876137) (lf 1876137)) (node (lf 3449251) (lf 1062950674914705464) (lf 3449251) (lf 3449251))) (node (node (lf 6715398561535624495238) (lf 1135023662652096540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434513) (lf 1004406082942500914) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 6936777493816350752788) (lf 2039929) (lf 2039929)) (lf 119859854393372)))) (node (node (node (node (lf 1204357) (lf 1008901984982138926) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 6863008542915004121128) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410819158163) (lf 936852082962071612) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298289549712696230074) (lf 7748479269057321205780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2885787659) (lf 783705503086870544) (lf 2885787659) (lf 2885787659)) (node (lf 4094058517) (lf 9150566940944269787182) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357895706) (lf 8707493781512778776584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260685) (lf 7453376408669798318116) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 8265105194513416765456) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 1008926170815397978) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 7674755336560062316552) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 8117414167024857743410) (lf 3162443) (lf 3162443))) (node (node (lf 778263) (lf 1135024762163740696) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 1004410478975811604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 8707745985290935238668) (lf 16980484325) (lf 16980484325)) (node (lf 783715955024183312) (lf 7674755369545411149892) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 4630585349) (lf 1135014320695902262) (lf 4630585349) (lf 4630585349)) (node (lf 11476967565) (lf 8265069178910537269288) (lf 11476967565) (lf 11476967565)) (node (lf 46734814781461) (lf 122608700784708) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060608667254972) (lf 8117504222524730900500) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1946296333) (lf 981863889643995152) (lf 1946296333) (lf 1946296333)) (node (lf 1499191) (lf 1008906379606097974) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 6125057697579801018376) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178789) (lf 990882085760368676) (lf 3178789) (lf 3178789))) (node (node (lf 116558232961156) (lf 117653515763736) (lf 116558232961156) (lf 116558232961156)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (node (lf 3359067) (lf 8707800049377184710706) (lf 3359067) (lf 3359067))) (node (node (lf 2214797329) (lf 963862685005709340) (lf 2214797329) (lf 2214797329)) (node (lf 7315529741) (lf 1004403882979688484) (lf 7315529741) (lf 7315529741)) (node (lf 7852679219) (lf 1062926485658894348) (lf 7852679219) (lf 7852679219)) (node (lf 1135014318145765392) (lf 936857581929496646) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 13221798021) (lf 113262784806990) (lf 13221798021) (lf 13221798021)) (node (lf 3154468879) (lf 1008898683024703528) (lf 3154468879) (lf 3154468879)) (node (lf 120960574963908) (lf 1062960569982378058) (lf 120960574963908) (lf 120960574963908)) (node (lf 1958111) (lf 747687705881919524) (lf 1958111) (lf 1958111))) (node (node (lf 13892706443) (lf 6715398548333900709904) (lf 13892706443) (lf 13892706443)) (node (lf 3825655833) (lf 1135009369001164858) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 8117315064743311228936) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359023) (lf 7748515307749944885286) (lf 3359023) (lf 3359023))) (node (node (lf 1677893641) (lf 837765192095219736) (lf 1677893641) (lf 1677893641)) (node (lf 12027736546106338197510) (lf 74774576095240) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958119) (lf 8117306059743079727116) (lf 1958119) (lf 1958119)) (node (lf 3285391) (lf 7674755362948341383224) (lf 3285391) (lf 3285391))) (node (node (lf 11342749829) (lf 100063074762780) (lf 11342749829) (lf 11342749829)) (node (lf 113813078204559) (lf 882796792805621798) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 6936723450620822208532) (lf 8121147447) (lf 8121147447)) (lf 7516741656))) (node (node (node (lf 13745036271623) (lf 1135024766928781398) (lf 13745036271623) (lf 13745036271623)) (node (lf 1369155862459121680) (lf 8264979110216524578862) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 6510272597) (lf 1062970465587003455) (lf 6510272597) (lf 6510272597)) (node (lf 3187075) (lf 7305739405685070168100) (lf 3187075) (lf 3187075))) (node (node (lf 114908697043081) (lf 7822257235954015617040) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 9298122900026426048596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 8707691939896383438856) (lf 1827031) (lf 1827031)) (node (lf 3391803) (lf 7231925411090868355114) (lf 3391803) (lf 3391803))) (node (node (lf 981886983751221386) (lf 102262098051096) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027366537) (lf 1004417075508805644) (lf 14027366537) (lf 14027366537)) (node (lf 7315742795) (lf 7453313345080875483148) (lf 7315742795) (lf 7315742795)) (node (lf 3375485) (lf 7748515319844572790844) (lf 3375485) (lf 3375485))) (node (node (lf 8486322024707295297670) (lf 1008926169741606940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 1004411580500721714) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130745) (lf 7748434233061047418900) (lf 16712130745) (lf 16712130745)) (lf 136352529055772)))) (node (node (node (node (lf 1204359) (lf 1116999921649516590) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 819747498674798632) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605092909203) (lf 891820484734795844) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658419804) (lf 7453367392674450538516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403029131) (lf 954842291477086224) (lf 10403029131) (lf 10403029131)) (node (lf 7852154901) (lf 1116988373153480750) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139083) (lf 6272559592575707807752) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424537) (lf 7674755351953225105444) (lf 3424537) (lf 3424537))) (node (node (lf 14161436819) (lf 8265123208911926280208) (lf 14161436819) (lf 14161436819)) (node (lf 2072765) (lf 9298276025712291807322) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 8117504215927661133832) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 7453367409167124955186) (lf 3457359) (lf 3457359))) (node (node (lf 1319055) (lf 1135026961187029016) (lf 1319055) (lf 1319055)) (node (lf 5436432397) (lf 1004413777510744084) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 891789699818504204) (lf 7584210991) (lf 7584210991)) (node (lf 837759150552727568) (lf 7748569367438147846212) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 2483200005) (lf 981891933633462330) (lf 2483200005) (lf 2483200005)) (node (lf 15906201741) (lf 8043735271623384268840) (lf 15906201741) (lf 15906201741)) (node (lf 6241820693) (lf 945864779774967878) (lf 6241820693) (lf 6241820693)) (node (lf 1007711) (lf 8707809040083765051412) (lf 1007711) (lf 1007711))) (node (node (lf 79174300680324) (lf 1134986279256293392) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730988573316399126) (lf 1135007169977909302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 7231862342004387381256) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309861) (lf 7231925408891845099558) (lf 3309861) (lf 3309861))) (node (node (lf 3691192343) (lf 136347495137304) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 882780300131205128) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 7748299120674179547148) (lf 7852564517) (lf 7852564517)) (node (lf 3539291) (lf 990889782341763122) (lf 3539291) (lf 3539291))) (node (node (lf 15100813457) (lf 1116985074618007580) (lf 15100813457) (lf 15100813457)) (node (lf 7315628045) (lf 1004411579561197604) (lf 7315628045) (lf 7315628045)) (node (lf 16577880243) (lf 6789140490831622602772) (lf 16577880243) (lf 16577880243)) (node (lf 107214597963800) (lf 936859780952752202) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 4764803079) (lf 981901280086278228) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 1134999473396514856) (lf 131403384971407) (lf 131403384971407)) (node (lf 990909030104334484) (lf 945870277333106768) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658067569) (lf 6789203550022498926628) (lf 8658067569) (lf 8658067569))) (node (node (lf 7600842263877932630150) (lf 8043564121643404345360) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825541145) (lf 8265105228598277226574) (lf 3825541145) (lf 3825541145)) (node (lf 123160135155924) (lf 6789203534629336137736) (lf 123160135155924) (lf 123160135155924)) (node (lf 3309873) (lf 8707755006783841157158) (lf 3309873) (lf 3309873))) (node (node (lf 84626873552489231146975240) (lf 981880382318559256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15503843527) (lf 1004392886252634124) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 7231871351402665394188) (lf 16040911047) (lf 16040911047)) (node (lf 3482023) (lf 8117504242315940200504) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 102262098051100) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 1004423674323501094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130775) (lf 8707610881700160389140) (lf 16712130775) (lf 16712130775)) (lf 138551552344088))) (node (node (node (lf 9740061023700435124228) (lf 1117012567442522202) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213631667) (lf 7822347324439237607470) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510272537) (lf 129750157590623) (lf 6510272537) (lf 6510272537)) (node (lf 3285391) (lf 7231970443788607258660) (lf 3285391) (lf 3285391))) (node (node (lf 936836693155233932) (lf 9150422809263519252496) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001394393267) (lf 9150593983432754987092) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 7674692286165279014920) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 7748461266753439596586) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1008919572671741976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 1062926485121916940) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8707691942095406694412) (lf 16846266603) (lf 16846266603)) (node (lf 3506557) (lf 7453376421863937851452) (lf 3506557) (lf 3506557))) (node (node (lf 22542605918217) (lf 1117015860944044060) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573265) (lf 97864320278578) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389615707) (lf 7231952420594004721684) (lf 8389615707) (lf 8389615707)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 90117) (lf 878301994572759086) (lf 90117) (lf 90117)) (node (lf 2751766537) (lf 6715398561528040243240) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020456222141603906) (lf 1004418177973239864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599003) (lf 8117396136133673811988) (lf 16980599003) (lf 16980599003))) (node (node (lf 11342520455) (lf 1117015865977405536) (lf 11342520455) (lf 11342520455)) (node (lf 1089973376418857106) (lf 9150539919346505515054) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967193) (lf 6789032397843495747592) (lf 8120967193) (lf 8120967193)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 9150512881256066826256) (lf 5570207763) (lf 5570207763)) (node (lf 1126003273486450842) (lf 8265123247394833252438) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564843680) (lf 7453367386077380771848) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293509) (lf 6936804531906789441586) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736230924) (lf 1008922871206674456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410416439435) (lf 1004393986301149204) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 7748479264659274694668) (lf 16846250187) (lf 16846250187)) (node (lf 3441023) (lf 936852084371357756) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 954870335600754742) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 7896044225443127574568) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 945863680263340100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224653533) (lf 882786898610257940) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476885643) (lf 1116971880478343184) (lf 11476885643) (lf 11476885643)) (node (lf 7852204069) (lf 8265069186607118663734) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675210) (lf 7305577260705321746440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 7748569349845961801764) (lf 3490077) (lf 3490077))) (node (node (lf 46731190542357) (lf 9298167898639304491024) (lf 46731190542357) (lf 46731190542357)) (node (lf 17248526521) (lf 122606687084582) (lf 17248526521) (lf 17248526521)) (node (lf 1990891) (lf 8707854069482969071624) (lf 1990891) (lf 1990891)) (node (lf 3195219) (lf 882803391284674610) (lf 3195219) (lf 3195219))) (node (node (lf 1237135) (lf 138546787516440) (lf 1237135) (lf 1237135)) (node (lf 6241738765) (lf 990873288258060308) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 909804098328018956) (lf 16040911023) (lf 16040911023)) (node (lf 963877532305375248) (lf 945863681672626244) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 11074084997) (lf 1116999922454822970) (lf 11074084997) (lf 11074084997)) (node (lf 103365502861452) (lf 8265105207707556298792) (lf 103365502861452) (lf 103365502861452)) (node (lf 51132995510293) (lf 122608835002438) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105591) (lf 6567788577942053109796) (lf 2105591) (lf 2105591))) (node (node (lf 5301723143) (lf 7822176171160722800656) (lf 5301723143) (lf 5301723143)) (node (lf 828762948696850582) (lf 9298113878533520130106) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 738665113464373256) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 8707691956389057855526) (lf 3309863) (lf 3309863))) (node (node (lf 12282159239) (lf 954855485616750616) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 1004413776705437704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 6567779557548658819084) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 7674728341350577111096) (lf 3473761) (lf 3473761))) (node (node (lf 417827) (lf 981880382318559260) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465414) (lf 1004418176631062564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727597867093) (lf 7674584206371291693076) (lf 68727597867093) (lf 68727597867093)) (node (lf 117658683621400) (lf 945870278742392912) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 11208351879) (lf 1135023667417153620) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 8043600166933097791534) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 114356994695248) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050873) (lf 7674647265562168016932) (lf 17249050873) (lf 17249050873))) (node (node (lf 5435957261) (lf 7822239221555506102288) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 9150593980134220103758) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 8707664918298619166728) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 8117504232420335550502) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 954863182198259736) (lf 6107144219) (lf 6107144219)) (node (lf 14027382981) (lf 882782499154460684) (lf 14027382981) (lf 14027382981)) (node (lf 2040039) (lf 7231925394598193938444) (lf 2040039) (lf 2040039)) (node (lf 3252619) (lf 945857084602859576) (lf 3252619) (lf 3252619))) (node (node (lf 127005338443943) (lf 1008922871206674460) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 1004403883382341674) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 8707628896098669903892) (lf 16577781943) (lf 16577781943)) (lf 113262784528412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865988708352046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 8264925063722461151272) (lf 11342766245) (lf 11342766245)) (node (lf 133605092925651) (lf 122607895478328) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846250203) (lf 7305757411287486660628) (lf 16846250203) (lf 16846250203))) (node (node (lf 11342585993) (lf 1135043458626453624) (lf 11342585993) (lf 11342585993)) (node (lf 3825623061) (lf 9150548926545760272430) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 8117450188125295378468) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 954842293356625936) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 9298167937122211463254) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 882780301540491272) (lf 942183) (lf 942183)) (node (lf 3260743) (lf 828760195756130354) (lf 3260743) (lf 3260743))) (node (node (lf 221199) (lf 1008923970718318616) (lf 221199) (lf 221199)) (node (lf 981897982089117834) (lf 1004403881905946644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 7674728317161321299980) (lf 1941613) (lf 1941613)) (node (lf 89619861536784) (lf 7453376426261984362564) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 872488965) (lf 100066497790006) (lf 872488965) (lf 872488965)) (node (lf 15772115115) (lf 9150422822457658785832) (lf 15772115115) (lf 15772115115)) (node (lf 7852433491) (lf 1062957271447494724) (lf 7852433491) (lf 7852433491)) (node (lf 1153060609606779068) (lf 8117477200926966628372) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1155085) (lf 819734300642738192) (lf 1155085) (lf 1155085)) (node (lf 7852236821) (lf 8265105215404137693238) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 8117233999950018412552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440927) (lf 8707809048879858073636) (lf 3440927) (lf 3440927))) (node (node (lf 10000416900) (lf 92361661317144) (lf 10000416900) (lf 10000416900)) (node (lf 17181409440) (lf 1004384089891045384) (lf 17181409440) (lf 17181409440)) (node (lf 1990819) (lf 6567707499954620760076) (lf 1990819) (lf 1990819)) (node (lf 3211609) (lf 909824989048946738) (lf 3211609) (lf 3211609))) (node (node (lf 2214830105) (lf 837761893560287260) (lf 2214830105) (lf 2214830105)) (node (lf 5436383245) (lf 122605479559188) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132323242064) (lf 945832895347048460) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 89619862257680) (lf 8707773038774536716358) (lf 89619862257680) (lf 89619862257680)))) (node (node (node (lf 13221601413) (lf 1008919577168183374) (lf 13221601413) (lf 13221601413)) (node (lf 129754989887628) (lf 8265123222106065813544) (lf 129754989887628) (lf 129754989887628)) (node (lf 121510330785941) (lf 1004418179181199434) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056431) (lf 7674593222366639472676) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 756683909751963664) (lf 11745239183) (lf 11745239183)) (node (lf 1107986125593821334) (lf 1008908578629353530) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556701) (lf 7231871349203642138632) (lf 68725718556701) (lf 68725718556701)) (node (lf 3244331) (lf 846767997195878438) (lf 3244331) (lf 3244331))) (node (node (lf 1677910037) (lf 1116985074618007576) (lf 1677910037) (lf 1677910037)) (node (lf 56630687948871) (lf 990866691188293640) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927751) (lf 7453223273088327909388) (lf 7449927751) (lf 7449927751)) (node (lf 3162467) (lf 882806689819557944) (lf 3162467) (lf 3162467))) (node (node (lf 1466531) (lf 1135002771930857500) (lf 1466531) (lf 1466531)) (node (lf 131405666967755) (lf 90167738884132) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389332) (lf 6272640663966070390804) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 123158389325848) (lf 1062964968565866578) (lf 123158389325848) (lf 123158389325848)))) (node (node (node (lf 13356032135) (lf 117660831318102) (lf 13356032135) (lf 13356032135)) (node (lf 7583637521) (lf 7822257252446690033710) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553951382) (lf 1062964968028889170) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105593) (lf 801730901410463780) (lf 2105593) (lf 2105593))) (node (node (lf 79724190736521) (lf 819734304535265296) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924883483) (lf 8265105231896812109908) (lf 67623924883483) (lf 67623924883483)) (node (lf 778319) (lf 7453313342881852227592) (lf 778319) (lf 778319)) (node (lf 3522871) (lf 8707854085975643488294) (lf 3522871) (lf 3522871))) (node (node (lf 12550627467) (lf 954865381221548056) (lf 12550627467) (lf 12550627467)) (node (lf 14027382921) (lf 909804096918732812) (lf 14027382921) (lf 14027382921)) (node (lf 2039977) (lf 801717707270930444) (lf 2039977) (lf 2039977)) (node (lf 3473785) (lf 7305793462074738245692) (lf 3473785) (lf 3473785))) (node (node (lf 8486322024707362447522) (lf 981902372551442460) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7584096337) (lf 882803388063408178) (lf 7584096337) (lf 7584096337)) (node (lf 8658034805) (lf 7231925398996240449556) (lf 8658034805) (lf 8658034805)) (lf 123156241842204)))) (node (node (node (node (lf 1335429) (lf 1008913530592428078) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 7822239234749645635624) (lf 12416524453) (lf 12416524453)) (node (lf 133604958691475) (lf 945859282216828988) (lf 133604958691475) (lf 133604958691475)) (node (lf 2072701) (lf 8117414150532183326740) (lf 2072701) (lf 2072701))) (node (node (lf 5033271307) (lf 819734300642705424) (lf 5033271307) (lf 5033271307)) (node (lf 7852236851) (lf 1008901981559586862) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 630578722407284744) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457297) (lf 7674737337554715590692) (lf 3457297) (lf 3457297))) (node (node (lf 14161207443) (lf 963849492611383312) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 9150593986731289870426) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 8707773004689676255240) (lf 1925349) (lf 1925349)) (node (lf 3391821) (lf 8707709977384637136946) (lf 3391821) (lf 3391821))) (node (node (lf 86441664369572614215221262) (lf 1008926169741606936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436432453) (lf 891794096455729172) (lf 5436432453) (lf 5436432453)) (node (lf 138554371817700) (lf 882782500563746828) (lf 138554371817700) (lf 138554371817700)) (node (lf 878297594512916496) (lf 8117477227315245695044) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1409392645) (lf 927848738104918074) (lf 1409392645) (lf 1409392645)) (node (lf 15906201765) (lf 927833889731887144) (lf 15906201765) (lf 15906201765)) (node (lf 64327135158293) (lf 909835982755938374) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056863) (lf 8707800032884510294036) (lf 1056863) (lf 1056863))) (node (node (lf 9887580933094851559428) (lf 1008885487810871312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93694038668630720082395158) (lf 9150593966940080570422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 6567779555349635563528) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195173) (lf 1062939679798427684) (lf 3195173) (lf 3195173))) (node (node (lf 116558232961156) (lf 119852807454744) (lf 116558232961156) (lf 116558232961156)) (node (lf 581699) (lf 1004400582565707784) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 7305577262904345001996) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 936846586813218866) (lf 3391835) (lf 3391835))) (node (node (lf 6509830169) (lf 981877083783626780) (lf 6509830169) (lf 6509830169)) (node (lf 7315628101) (lf 1004406082002976804) (lf 7315628101) (lf 7315628101)) (node (lf 8255332435) (lf 6125057704176870785044) (lf 8255332435) (lf 8255332435)) (node (lf 13086457880) (lf 1062958371496099910) (lf 13086457880) (lf 13086457880)))) (node (node (node (lf 7231862348606289805445) (lf 1117005970372755534) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943849737030778894) (lf 9150593959243499175976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990909030104334484) (lf 1062972121162809418) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058960071049438) (lf 6567806592340562624548) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 11745222791) (lf 6862972500923845558288) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 7896161339924160348238) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766869) (lf 8707610875103090622472) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178801) (lf 8707745999584586399782) (lf 3178801) (lf 3178801))) (node (node (lf 3825410069) (lf 927837185984806936) (lf 3825410069) (lf 3825410069)) (node (lf 12027736550504384708614) (lf 122604674252808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2023655) (lf 8707601870102859120652) (lf 2023655) (lf 2023655)) (node (lf 3408241) (lf 8117477220718175928376) (lf 3408241) (lf 3408241))) (node (node (lf 15369314469) (lf 1116992771199516700) (lf 15369314469) (lf 15369314469)) (node (lf 8781650092566125297862) (lf 1004410480183771174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575)) (lf 13087146008))) (node (node (node (lf 22541666230281) (lf 1008926174237950042) (lf 22541666230281) (lf 22541666230281)) (node (lf 167133283942416) (lf 837765195719196718) (lf 167133283942416) (lf 167133283942416)) (node (lf 8120885333) (lf 1062970465587028060) (lf 8120885333) (lf 8120885333)) (node (lf 3195139) (lf 7674674287159932289060) (lf 3195139) (lf 3195139))) (node (node (lf 114909770817677) (lf 8043618164838932889616) (lf 114909770817677) (lf 114909770817677)) (node (lf 94905178124558541550600218) (lf 8265123246295321624660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 828737106011947016) (lf 1827023) (lf 1827023)) (node (lf 3440955) (lf 7674647268860702900266) (lf 3440955) (lf 3440955))) (node (node (lf 33537050976269) (lf 1116994970222805016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613961) (lf 945832893937762316) (lf 1613961) (lf 1613961)) (node (lf 7315742763) (lf 7674674273965792755724) (lf 7315742763) (lf 7315742763)) (node (lf 3391869) (lf 8117450201319434911804) (lf 3391869) (lf 3391869))) (node (node (lf 1384489) (lf 1117012562409111580) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078771728) (lf 936846585403932722) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018041) (lf 8707664924895688933396) (lf 17249018041) (lf 17249018041)) (lf 138551552344092)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 1004411581708681284) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852675792889672658288700) (lf 7674728321559367811092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11476770955) (lf 963849490866044944) (lf 11476770955) (lf 11476770955)) (node (lf 4094107685) (lf 1135002771931398190) (lf 4094107685) (lf 4094107685)) (node (lf 121510733373595) (lf 6567707497755597504520) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 7748542328248197529636) (lf 3375389) (lf 3375389))) (node (node (lf 7748434236364146507923) (lf 981863891120898064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 1117015860944175200) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351)) (node (lf 3490127) (lf 7674728338052042227762) (lf 3490127) (lf 3490127))) (node (node (lf 1826977) (lf 123152819290136) (lf 1826977) (lf 1826977)) (node (lf 6241738821) (lf 936830092729516052) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 7674755338759085572108) (lf 7449731119) (lf 7449731119)) (node (lf 878304191582781456) (lf 8117504248913009967172) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 4630683653) (lf 1008908582051905594) (lf 4630683653) (lf 4630683653)) (node (lf 12684927117) (lf 8265096200508301541416) (lf 12684927117) (lf 12684927117)) (node (lf 7852433477) (lf 990900776048754758) (lf 7852433477) (lf 7852433477)) (node (lf 1007679) (lf 945837293393559572) (lf 1007679) (lf 1007679))) (node (node (lf 1171471) (lf 6420223621556246741008) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8265069188806141919290) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 7453223270889304653832) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 7453286337776762372134) (lf 3326245) (lf 3326245))) (node (node (lf 5838675991) (lf 138546786828312) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 1004410478170505224) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 8117234002149041668108) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1062947376379822130) (lf 3318163) (lf 3318163))) (node (node (lf 1843361) (lf 1134999473395925020) (lf 1843361) (lf 1843361)) (node (lf 12249124504285802479628) (lf 1004413778584485924) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16846315731) (lf 6936714443421567451156) (lf 16846315731) (lf 16846315731)) (node (lf 107214866432024) (lf 8707809069770579001418) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 4765048839) (lf 1008922875703066708) (lf 4765048839) (lf 4765048839)) (node (lf 96218677297294) (lf 9298275998224501112872) (lf 96218677297294) (lf 96218677297294)) (node (lf 120960574849172) (lf 990906273606893648) (lf 120960574849172) (lf 120960574849172)) (node (lf 8658067553) (lf 6936777502612443775012) (lf 8658067553) (lf 8658067553))) (node (node (lf 1187857) (lf 8264925050528321617936) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 963883577471844430) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 7231925392399170682888) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326257) (lf 7674755353052736733222) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1008901980485435416) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 1004393985764278284) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 7674593209172499939340) (lf 16040911015) (lf 16040911015)) (node (lf 3506545) (lf 8707800052675719594040) (lf 3506545) (lf 3506545))) (node (node (lf 88858040197222780681601030) (lf 1116994970222805020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 1062972118746890278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 747678909788897300) (lf 16712130743) (lf 16712130743)) (lf 107213658325020))) (node (node (node (lf 9740061028098481635332) (lf 1135026965952036954) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133603213598867) (lf 9298086850338686091310) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885273) (lf 129757338304620) (lf 8120885273) (lf 8120885273)) (node (lf 3293443) (lf 7674692301558441803812) (lf 3293443) (lf 3293443))) (node (node (lf 936836693155233928) (lf 9297996761853464100880) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393259) (lf 9298167936022699835476) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890896033) (lf 8117414143935113560072) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 7674728333653995716650) (lf 3547567) (lf 3547567))) (node (node (lf 85837127537679366701088780) (lf 113257214492696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6107553867) (lf 1062972117002059788) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 828739305035202572) (lf 15906726091) (lf 15906726091)) (node (lf 3539325) (lf 7748542341442337062972) (lf 3539325) (lf 3539325))) (node (node (lf 3825541159) (lf 1135030259721961500) (lf 3825541159) (lf 3825541159)) (node (lf 15101206673) (lf 122607492825138) (lf 15101206673) (lf 15101206673)) (node (lf 8389615675) (lf 7305739396888977145876) (lf 8389615675) (lf 8389615675)) (lf 92369916395560))))) (node (node (node (node (node (lf 90119) (lf 837765199141748782) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 6862972514117985091624) (lf 31338833158153) (lf 31338833158153)) (node (lf 102157552558725185994768402) (lf 1062950674377728056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980598971) (lf 8707691946493453205524) (lf 16980598971) (lf 16980598971))) (node (node (lf 92918464454789) (lf 1135030264486920288) (lf 92918464454789) (lf 92918464454789)) (node (lf 8929061901273685835922) (lf 9298113871936450363438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956272724) (lf 6936606350433440595976) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3227913) (lf 7453367401470543560740) (lf 3227913) (lf 3227913))) (node (node (lf 5570256915) (lf 9298086833846011674640) (lf 5570256915) (lf 5570256915)) (node (lf 1126003273486385306) (lf 9150566962934502342742) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 7231952437086679138354) (lf 3342661) (lf 3342661))) (node (node (lf 270363) (lf 116555749425176) (lf 270363) (lf 270363)) (node (lf 129206509461643) (lf 1004396185324437524) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 8707709956493916209164) (lf 16846250155) (lf 16846250155)) (node (lf 3473791) (lf 945859283626115132) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 963877534855512118) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 8043618178033072422952) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1004418178778546244) (lf 1744981) (lf 1744981)) (node (lf 139104127525053) (lf 8707754996888236507156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13624369291) (lf 1134986279256260624) (lf 13624369291) (lf 13624369291)) (node (lf 7852204053) (lf 7896161326730020814902) (lf 7852204053) (lf 7852204053)) (node (lf 8191345281055680184474) (lf 7453151213295266594824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522845) (lf 8117504231320823922724) (lf 3522845) (lf 3522845))) (node (node (lf 5704458261) (lf 1116971880479064080) (lf 5704458261) (lf 5704458261)) (node (lf 12617973920) (lf 122607492390962) (lf 12617973920) (lf 12617973920)) (node (lf 1925315) (lf 990866692597579784) (lf 1925315) (lf 1925315)) (node (lf 3277139) (lf 7674737345251296985138) (lf 3277139) (lf 3277139))) (node (node (lf 1826959) (lf 1135043453861691416) (lf 1826959) (lf 1826959)) (node (lf 7315480589) (lf 1004423673115541524) (lf 7315480589) (lf 7315480589)) (node (lf 16040714415) (lf 8117504218126684389388) (lf 16040714415) (lf 16040714415)) (node (lf 981891930814890000) (lf 8707854102468317904964) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 13221568645) (lf 1135014320964337722) (lf 13221568645) (lf 13221568645)) (node (lf 129754989936804) (lf 963862686750916648) (lf 129754989936804) (lf 129754989936804)) (node (lf 64327672045589) (lf 936859779543466058) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105583) (lf 6789149506826970382372) (lf 2105583) (lf 2105583))) (node (node (lf 5301985295) (lf 7895963147455695224848) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685277862) (lf 8265105217603160948794) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 6567788562548890320904) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326247) (lf 828753598686363686) (lf 3326247) (lf 3326247))) (node (node (lf 14429642887) (lf 963862685005709336) (lf 14429642887) (lf 14429642887)) (node (lf 14295801989) (lf 936823495659749384) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 7748515317645549535288) (lf 3490145) (lf 3490145))) (node (node (lf 1351843) (lf 1008901980485435420) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 1004423674189283364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 8117306064141126238228) (lf 8389599349) (lf 8389599349)) (node (lf 117660831105048) (lf 8707854109065387671632) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 13355835527) (lf 981902379597906006) (lf 13355835527) (lf 13355835527)) (node (lf 3154452497) (lf 8264961095818015064110) (lf 3154452497) (lf 3154452497)) (node (lf 118211661586583) (lf 122609506091088) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050849) (lf 7748434241857140441124) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214731785) (lf 7896026197850478526480) (lf 2214731785) (lf 2214731785)) (node (lf 16711622825) (lf 9298167932724164952142) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 801715508247674888) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 8707800042780114944038) (lf 3408183) (lf 3408183))) (node (node (lf 6107389979) (lf 1008906378532012056) (lf 6107389979) (lf 6107389979)) (node (lf 1630405) (lf 1004410478438940684) (lf 1630405) (lf 1630405)) (node (lf 1892521) (lf 7674647252368028483596) (lf 1892521) (lf 1892521)) (node (lf 3375481) (lf 8707854095871248138296) (lf 3375481) (lf 3375481))) (node (node (lf 100617059360903) (lf 116555749425180) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 882798991828877354) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 765693308298412052) (lf 16577650871) (lf 16577650871)) (lf 116561319460892)))) (node (node (node (node (lf 1106053) (lf 963877534318641198) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 9150368779262130241576) (lf 12416524455) (lf 12416524455)) (node (lf 118211795902611) (lf 882808887433527356) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250171) (lf 7453331363877431509012) (lf 16846250171) (lf 16846250171))) (node (node (lf 756683911430455428) (lf 79166716444688) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852204083) (lf 8265123225404600696878) (lf 7852204083) (lf 7852204083)) (node (lf 104575551798932480008470554) (lf 7674476113383164837896) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178765) (lf 8707745998485074772004) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 9150539902853831098384) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 1117010363386036310) (lf 8389107771) (lf 8389107771)) (node (lf 942115) (lf 8707754990291166740488) (lf 942115) (lf 942115)) (node (lf 3293511) (lf 7231970451485188653106) (lf 3293511) (lf 3293511))) (node (node (lf 778267) (lf 117655261069336) (lf 778267) (lf 778267)) (node (lf 1053955576127045770) (lf 1004406080929234964) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 7748515293456293724172) (lf 8389533805) (lf 8389533805)) (node (lf 107212047581200) (lf 7674737355146901635140) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 1409359877) (lf 107214598438966) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 9297996775047603634216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 1062972120760156228) (lf 5704933397) (lf 5704933397)) (node (lf 9445872513899808129212) (lf 8707773011286746021908) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944059559947) (lf 837748699420655632) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852040213) (lf 8265123229802647207990) (lf 7852040213) (lf 7852040213)) (node (lf 1810525) (lf 8707529810309797806088) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 945846089486581796) (lf 3490079) (lf 3490079))) (node (node (lf 116558232961156) (lf 95660598853656) (lf 116558232961156) (lf 116558232961156)) (node (lf 17181376672) (lf 1004392885984198664) (lf 17181376672) (lf 17181376672)) (node (lf 8929278100447367282850) (lf 6789068428839538032652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277145) (lf 7748569357542543196210) (lf 3277145) (lf 3277145))) (node (node (lf 2214830097) (lf 927833887449874460) (lf 2214830097) (lf 2214830097)) (node (lf 7315628113) (lf 1004393987374891044) (lf 7315628113) (lf 7315628113)) (node (lf 1990771) (lf 8707854071681992327180) (lf 1990771) (lf 1990771)) (node (lf 107212048302096) (lf 7748569368537659473990) (lf 107212048302096) (lf 107212048302096)))) (node (node (node (lf 11074183301) (lf 1008919579315667022) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 981877085260431400) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 990902975072010314) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056415) (lf 8117315080136474017828) (lf 2056415) (lf 2056415))) (node (node (lf 13892722831) (lf 9150341744470226436112) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 9150593969139103825978) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 7453232278088559411208) (lf 8389369885) (lf 8389369885)) (node (lf 3309867) (lf 7453367402570055188518) (lf 3309867) (lf 3309867))) (node (node (lf 1677910025) (lf 1134999473395925016) (lf 1677910025) (lf 1677910025)) (node (lf 12027736550504854511682) (lf 1004423672310235144) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798663) (lf 7674584201973245181964) (lf 7986798663) (lf 7986798663)) (node (lf 3309923) (lf 7674737348549831868472) (lf 3309923) (lf 3309923))) (node (node (lf 1351717) (lf 954863182198259740) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 122606553301028) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 6567788569145960087572) (lf 2023543) (lf 2023543)) (node (lf 7516479512) (lf 1062970466124005468) (lf 7516479512) (lf 7516479512)))) (node (node (node (lf 7305658333200028598407) (lf 1117010366271782998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 167128854757392) (lf 7896044228741662457902) (lf 167128854757392) (lf 167128854757392)) (node (lf 1108007568553853078) (lf 115456506323026) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105569) (lf 6936804524210208047140) (lf 2105569) (lf 2105569))) (node (node (lf 114908697059469) (lf 9150404794865009737744) (lf 114908697059469) (lf 114908697059469)) (node (lf 94902964506261946789871642) (lf 963886876006727764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 7674674271766769500168) (lf 1843423) (lf 1843423)) (node (lf 3277113) (lf 1062940779310055462) (lf 3277113) (lf 3277113))) (node (node (lf 14698111115) (lf 963872580610506776) (lf 14698111115) (lf 14698111115)) (node (lf 1630345) (lf 1004413776973873164) (lf 1630345) (lf 1630345)) (node (lf 136354878750888) (lf 7231952416195958210572) (lf 136354878750888) (lf 136354878750888)) (node (lf 3187075) (lf 7453367414664683094076) (lf 3187075) (lf 3187075))) (node (node (lf 8486285992611741450374) (lf 1008923970718318620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223377) (lf 882803389875388466) (lf 6510223377) (lf 6510223377)) (node (lf 8121131065) (lf 7305712375291212873748) (lf 8121131065) (lf 8121131065)) (lf 123158389325852)))) (node (node (node (node (lf 1597573) (lf 95668451278894) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 7896026211044618059816) (lf 11342749833) (lf 11342749833)) (node (lf 133605361377491) (lf 103361878417468) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329366109) (lf 8707709960891962720276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5033517067) (lf 837748699420622864) (lf 5033517067) (lf 5033517067)) (node (lf 3422855189) (lf 9150593962542034059310) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 6051198663690790535176) (lf 138003542139091) (lf 138003542139091)) (node (lf 3277077) (lf 8707755005684329529380) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 9150548910053085855760) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 9298167939321234718810) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 909801899304763400) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 846774594265645106) (lf 3359055) (lf 3359055))) (node (node (lf 1319067) (lf 119854284357656) (lf 1319067) (lf 1319067)) (node (lf 6241787979) (lf 1004411578487455764) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999)) (node (lf 819744752043212816) (lf 8707773037675025088580) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 2483134469) (lf 954870335869190202) (lf 2483134469) (lf 2483134469)) (node (lf 12684976269) (lf 9298086847040151207976) (lf 12684976269) (lf 12684976269)) (node (lf 6241820741) (lf 1004413780866187334) (lf 6241820741) (lf 6241820741)) (node (lf 1007735) (lf 936830094138802196) (lf 1007735) (lf 1007735))) (node (node (lf 9731940491) (lf 79172353622032) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407855654) (lf 9298167919530025418806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 6789140484234552836104) (lf 8389369947) (lf 8389369947)) (node (lf 3227941) (lf 8707628905994274553894) (lf 3227941) (lf 3227941))) (node (node (lf 14228299908) (lf 123151744991256) (lf 14228299908) (lf 14228299908)) (node (lf 614467) (lf 828737104602660872) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 7453151215494289850380) (lf 7315693605) (lf 7315693605)) (node (lf 3473755) (lf 945853786067976242) (lf 3473755) (lf 3473755))) (node (node (lf 6509830161) (lf 1008898681950502940) (lf 6509830161) (lf 6509830161)) (node (lf 6241689613) (lf 882795693293994020) (lf 6241689613) (lf 6241689613)) (node (lf 7718199347) (lf 6272631656766815633428) (lf 7718199347) (lf 7718199347)) (node (lf 95668450738200) (lf 8117504252211544850506) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 1105927) (lf 1135020368882270286) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 9298167911833444024360) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960574963860) (lf 111058459811914) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105473) (lf 7231889378995314442276) (lf 2105473) (lf 2105473))) (node (node (lf 13892706439) (lf 7822203192758487072784) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 8265096221399022469198) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218709) (lf 747672312719130632) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211569) (lf 882796794214907942) (lf 3211569) (lf 3211569))) (node (node (lf 2214797321) (lf 954858784151683096) (lf 2214797321) (lf 2214797321)) (node (lf 98531217821735768159698950) (lf 666609717040283660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892551) (lf 738667312487628812) (lf 1892551) (lf 1892551)) (node (lf 3441009) (lf 8707773031077955321912) (lf 3441009) (lf 3441009))) (node (node (lf 1026913085091496068) (lf 954865381221548060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8191291231262545068174) (lf 1004411579695415334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130803) (lf 7453232284685629177876) (lf 16712130803) (lf 16712130803)) (lf 136350381572120))) (node (node (node (lf 79790579942186610048679940) (lf 1008926176385433690) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 1062972122370768988) (lf 5839167513) (lf 5839167513)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847))) (node (node (lf 720655664502898824) (lf 8264979093723850162192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 981901274516242516) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 7231970428395444469768) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 801734199945347114) (lf 3506491) (lf 3506491))) (node (node (lf 51129237020685) (lf 954876376337989656) (lf 51129237020685) (lf 51129237020685)) (node (lf 1712265) (lf 990868890211549196) (lf 1712265) (lf 1712265)) (node (lf 7181262891) (lf 7748461250260765179916) (lf 7181262891) (lf 7181262891)) (node (lf 3416479) (lf 8707746011679214305340) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 1135026961187029020) (lf 2751782949) (lf 2751782949)) (node (lf 15101206735) (lf 1004418177570586674) (lf 15101206735) (lf 15101206735)) (node (lf 140754200477880) (lf 801722105317441556) (lf 140754200477880) (lf 140754200477880)) (lf 878304193193394216)))) (node (node (node (node (lf 1204363) (lf 1135014320159031342) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 9297978760649094119464) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043744303020015894674) (lf 909834883244310596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 114852675792889672121417788) (lf 7748515297854340235284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13624254603) (lf 981863889643962384) (lf 13624254603) (lf 13624254603)) (node (lf 4094107669) (lf 9298276001523035996206) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139035) (lf 6789068426640514777096) (lf 138003542139035) (lf 138003542139035)) (node (lf 3391773) (lf 8117477209723059650596) (lf 3391773) (lf 3391773))) (node (node (lf 1220629) (lf 9298140877041540218896) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 1135030259722092640) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 936823497069035528) (lf 1990887) (lf 1990887)) (node (lf 3539279) (lf 7748515314347014651954) (lf 3539279) (lf 3539279))) (node (node (lf 1269911) (lf 1117015860944044056) (lf 1269911) (lf 1269911)) (node (lf 7315480645) (lf 1004417076045676564) (lf 7315480645) (lf 7315480645)) (node (lf 16040943823) (lf 7748542315054057996300) (lf 16040943823) (lf 16040943823)) (node (lf 927831143100301328) (lf 8707800059272789360708) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 4630814725) (lf 1008913531397734458) (lf 4630814725) (lf 4630814725)) (node (lf 15906349221) (lf 954855487496159272) (lf 15906349221) (lf 15906349221)) (node (lf 5704818709) (lf 1004423676470984774) (lf 5704818709) (lf 5704818709)) (node (lf 974943) (lf 8707854076080038838292) (lf 974943) (lf 974943))) (node (node (lf 3154255887) (lf 6715371526736136437776) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 8265096210403906191418) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 7674584199774221926408) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162407) (lf 7674647266661679644710) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 783718697226534936) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 891787499385962504) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 8707529812508821061644) (lf 1941733) (lf 1941733)) (node (lf 3375457) (lf 846777892800528440) (lf 3375457) (lf 3375457))) (node (node (lf 303139) (lf 819750793317302300) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 936838888822538276) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 7231862348601457147924) (lf 16846315699) (lf 16846315699)) (node (lf 113262784528408) (lf 8707854105766852788298) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 9597689991) (lf 1008922877850550356) (lf 9597689991) (lf 9597689991)) (node (lf 130853629149350) (lf 6863008546213539004462) (lf 130853629149350) (lf 130853629149350)) (node (lf 1761367) (lf 1004423677142073424) (lf 1761367) (lf 1761367)) (node (lf 8658034801) (lf 7231925407792333471780) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140973581) (lf 783705507516235792) (lf 1140973581) (lf 1140973581)) (node (lf 8120639513) (lf 9150548944137946316878) (lf 8120639513) (lf 8120639513)) (node (lf 138553499295962) (lf 7305712368694143107080) (lf 138553499295962) (lf 138553499295962)) (node (lf 3375413) (lf 8707773021182350671910) (lf 3375413) (lf 3375413))) (node (node (lf 1946378259) (lf 95665028186136) (lf 1946378259) (lf 1946378259)) (node (lf 15503909063) (lf 1004400582834143244) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 8707610877302113878028) (lf 16577781959) (lf 16577781959)) (node (lf 3178869) (lf 936849885348102200) (lf 3178869) (lf 3178869))) (node (node (lf 88859811084653856798556166) (lf 1008919572671741980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 91267250511910) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 6567806583544469602324) (lf 16577880279) (lf 16577880279)) (lf 95668450738204))) (node (node (node (lf 9740061028098951421958) (lf 123156241973344) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 837769598262853778) (lf 7896161322331974303790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967253) (lf 5460866824533992112136) (lf 8120967253) (lf 8120967253)) (node (lf 3326211) (lf 8117414159328276348964) (lf 3326211) (lf 3326211))) (node (node (lf 936836693155217544) (lf 7896134284241535614992) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393243) (lf 1117009263874408532) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564942032) (lf 8707709954294892953608) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 8707746001783609655338) (lf 3178821) (lf 3178821))) (node (node (lf 85837127663781805736280084) (lf 1117005965339246616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 76973599350796) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 7231970430594467725324) (lf 15906726059) (lf 15906726059)) (node (lf 3359103) (lf 8117477222917199183932) (lf 3359103) (lf 3359103))) (node (node (lf 2751782921) (lf 136347495825436) (lf 2751782921) (lf 2751782921)) (node (lf 123159329751184) (lf 1004406083345154104) (lf 123159329751184) (lf 123159329751184)) (node (lf 8255135803) (lf 7453313349478921994260) (lf 8255135803) (lf 8255135803)) (lf 1116999921246863400))))) (node (node (node (node (node (lf 155655) (lf 927848737299611694) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 7822203205952626606120) (lf 3825541129) (lf 3825541129)) (node (lf 102158438002440724053245970) (lf 1062972119954849848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 828743703081713684) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731907717) (lf 136352529055856) (lf 9731907717) (lf 9731907717)) (node (lf 4094107699) (lf 8265105211006091182126) (lf 4094107699) (lf 4094107699)) (node (lf 1549291054145634328) (lf 7231754255613330292744) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681))) (node (node (lf 5570453523) (lf 7896161305839299887120) (lf 5570453523) (lf 5570453523)) (node (lf 1126002723126591642) (lf 1008923971792142422) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942181) (lf 7748515291257270468616) (lf 942181) (lf 942181)) (node (lf 3162439) (lf 7674674294856513683506) (lf 3162439) (lf 3162439))) (node (node (lf 778273) (lf 1117009263874179096) (lf 778273) (lf 778273)) (node (lf 129207314768011) (lf 1004400583371014164) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 846753703544717324) (lf 15772246187) (lf 15772246187)) (node (lf 3506559) (lf 990895279899902012) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7158066364012550996100) (lf 1008906383028650038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 8264979106917989695528) (lf 15772016811) (lf 15772016811)) (node (lf 6241820755) (lf 990899676537126980) (lf 6241820755) (lf 6241820755)) (node (lf 1153060609606910172) (lf 891794097865015316) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13624500363) (lf 756683904920027152) (lf 13624500363) (lf 13624500363)) (node (lf 4093943829) (lf 8265096208204882935862) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675162) (lf 7674512142180183867400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359007) (lf 8707800041680603316260) (lf 3359007) (lf 3359007))) (node (node (lf 5704491029) (lf 1134986279256981520) (lf 5704491029) (lf 5704491029)) (node (lf 17181409464) (lf 630578720997998600) (lf 17181409464) (lf 17181409464)) (node (lf 1925283) (lf 1062924286635638792) (lf 1925283) (lf 1925283)) (node (lf 3342675) (lf 8707755013380910923826) (lf 3342675) (lf 3342675))) (node (node (lf 999887088542466190) (lf 783718697226534940) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6241787973) (lf 1062930883168428052) (lf 6241787973) (lf 6241787973)) (node (lf 1076488969238724782) (lf 8707800028486463782924) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1008895936393117712) (lf 990899677946413124) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 10000375941) (lf 954876383787122766) (lf 10000375941) (lf 10000375941)) (node (lf 129753781928076) (lf 9150548923247225389096) (lf 129753781928076) (lf 129753781928076)) (node (lf 64327135043605) (lf 1004417079669555274) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105567) (lf 7231871364596804927524) (lf 2105567) (lf 2105567))) (node (node (lf 9731956875) (lf 8043537100045640073232) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675685277846) (lf 981886980865081402) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369941) (lf 6789149491433807593480) (lf 8389369941) (lf 8389369941)) (node (lf 3162411) (lf 7231970444888118886438) (lf 3162411) (lf 3162411))) (node (node (lf 14429905047) (lf 1008898681950502936) (lf 14429905047) (lf 14429905047)) (node (lf 1026937276495052932) (lf 945830694914506760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 8117450199120411656248) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 95665028186140) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 1062939679261450276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131093) (lf 8707601874500905631764) (lf 8121131093) (lf 8121131093)) (node (lf 119859854393368) (lf 990906275016179792) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 11208417415) (lf 1008923975214694486) (lf 11208417415) (lf 11208417415)) (node (lf 7583686697) (lf 9150404811357684154414) (lf 7583686697) (lf 7583686697)) (node (lf 1108007568553951430) (lf 990907373118521426) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105597) (lf 8117369123332002562084) (lf 2105597) (lf 2105597))) (node (node (lf 5435957257) (lf 8043600150440423374864) (lf 5435957257) (lf 5435957257)) (node (lf 136351858475176) (lf 1117005965339525198) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 6936804508817045258248) (lf 778331) (lf 778331)) (node (lf 3424567) (lf 936839989743452198) (lf 3424567) (lf 3424567))) (node (node (lf 12550627475) (lf 100063074762776) (lf 12550627475) (lf 12550627475)) (node (lf 13356277897) (lf 891789698409218060) (lf 13356277897) (lf 13356277897)) (node (lf 2040037) (lf 8117369110137863028748) (lf 2040037) (lf 2040037)) (node (lf 3424633) (lf 990893080876646456) (lf 3424633) (lf 3424633))) (node (node (lf 127005875364007) (lf 1117009263874179100) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 93466273767466) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150697582724241866934) (lf 6789203541226405904404) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 117660831105052)))) (node (node (node (node (lf 1138821) (lf 981891932828155950) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 9297942731852075089960) (lf 11342766217) (lf 11342766217)) (node (lf 133605361361107) (lf 1004410481660166204) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846119099) (lf 7674692292762348781588) (lf 16846119099) (lf 16846119099))) (node (node (lf 1138699) (lf 756683904919994384) (lf 1138699) (lf 1138699)) (node (lf 4094058533) (lf 981880383795314734) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357961242) (lf 7748263089678137262088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 882795694703280164) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 9298113855443775946768) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 9298276023513268551766) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 891787500795248648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 7674692309255023198258) (lf 3342663) (lf 3342663))) (node (node (lf 188431) (lf 1117010363385823256) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 882786897200971796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484331) (lf 8117450174931155845132) (lf 16980484331) (lf 16980484331)) (node (lf 107212047613968) (lf 891820486144081988) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 2483101701) (lf 1116999922186387510) (lf 2483101701) (lf 2483101701)) (node (lf 12684976293) (lf 7822347321140702724136) (lf 12684976293) (lf 12684976293)) (node (lf 64327135158341) (lf 107759924928580) (lf 64327135158341) (lf 64327135158341)) (node (lf 1139548160517701820) (lf 909808496374530068) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1946263563) (lf 954842291477118992) (lf 1946263563) (lf 1946263563)) (node (lf 11363716799950966112276) (lf 981884781841825846) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510321755) (lf 666607519426314248) (lf 6510321755) (lf 6510321755)) (node (lf 3522847) (lf 8707854084876131860516) (lf 3522847) (lf 3522847))) (node (node (lf 14228299922) (lf 116553869918232) (lf 14228299922) (lf 14228299922)) (node (lf 1597507) (lf 747672311309844488) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 6936642381429482881036) (lf 1876069) (lf 1876069)) (node (lf 3293529) (lf 8117504239017405317170) (lf 3293529) (lf 3293529))) (node (node (lf 6509830173) (lf 954855485616750620) (lf 6509830173) (lf 6509830173)) (node (lf 6241787917) (lf 1004400584444756004) (lf 6241787917) (lf 6241787917)) (node (lf 7852679251) (lf 990868891620835340) (lf 7852679251) (lf 7852679251)) (node (lf 1116999919636250640) (lf 8117504250012521594950) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 13221666949) (lf 113260637323342) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 9298140890235679752232) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1004423676739420234) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023663) (lf 8707610890496253411364) (lf 2023663) (lf 2023663))) (node (node (lf 11745222795) (lf 9297915697060171284496) (lf 11745222795) (lf 11745222795)) (node (lf 3825655849) (lf 1116994970223247418) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 7674593206973476683784) (lf 123709890978005) (lf 123709890978005)) (node (lf 3326251) (lf 7674728331454972461094) (lf 3326251) (lf 3326251))) (node (node (lf 31337759285257) (lf 819750793317302296) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664488512300269574) (lf 1062924286098661384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 7748371178268217606156) (lf 6912794663) (lf 6912794663)) (node (lf 3342691) (lf 8707755016679445807160) (lf 3342691) (lf 3342691))) (node (node (lf 10773348921001831055364) (lf 1008906378532012060) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 1004403883113906214) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 6789149498030877360148) (lf 8121147479) (lf 8121147479)) (lf 10939662360))) (node (node (node (lf 1122313) (lf 1117010368419266646) (lf 1122313) (lf 1122313)) (node (lf 167133283991592) (lf 8043618181331607306286) (lf 167133283991592) (lf 167133283991592)) (node (lf 9076798001593970114710) (lf 122609640308818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7231952429390097743908) (lf 3162371) (lf 3162371))) (node (node (lf 88520417976457) (lf 9297978747454954586128) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550665770) (lf 9150548947436481200212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 8117396129536604045320) (lf 1827035) (lf 1827035)) (node (lf 3359035) (lf 6789203553321033809962) (lf 3359035) (lf 3359035))) (node (node (lf 14698373275) (lf 1008908577555300376) (lf 14698373275) (lf 14698373275)) (node (lf 1712325) (lf 936825694683004940) (lf 1712325) (lf 1712325)) (node (lf 1925227) (lf 7305739392490930634764) (lf 1925227) (lf 1925227)) (node (lf 3219847) (lf 7674728343549600366652) (lf 3219847) (lf 3219847))) (node (node (lf 8486322021408760414342) (lf 1117010363385823260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965201) (lf 1004410480989077554) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259515448) (lf 7674647256766074994708) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087146012)))) (node (node (node (node (lf 1138823) (lf 1116988376039227438) (lf 1138823) (lf 1138823)) (node (lf 12416524425) (lf 8264961092519480180776) (lf 12416524425) (lf 12416524425)) (node (lf 120410953375891) (lf 122608163913788) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329366077) (lf 846758101591228436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9597722763) (lf 927820693310210064) (lf 9597722763) (lf 9597722763)) (node (lf 7852154917) (lf 9298167915131978907694) (lf 7852154917) (lf 7852154917)) (node (lf 121510733439131) (lf 6124985639985762959368) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326229) (lf 891802893958037540) (lf 3326229) (lf 3326229))) (node (node (lf 14161240211) (lf 9298122862643030704144) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 1135026961187209306) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 7748569334452799012872) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 7305793456577180106802) (lf 3408207) (lf 3408207))) (node (node (lf 1319063) (lf 1117012562409111576) (lf 1319063) (lf 1319063)) (node (lf 7315529803) (lf 909808494965243924) (lf 7315529803) (lf 7315529803)) (node (lf 7584211023) (lf 7674737324360576057356) (lf 7584211023) (lf 7584211023)) (node (lf 878301992559493136) (lf 909834884653596740) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 4630618117) (lf 963877535123947578) (lf 4630618117) (lf 4630618117)) (node (lf 15906349227) (lf 7896161319033439420456) (lf 15906349227) (lf 15906349227)) (node (lf 7852499029) (lf 936857580520210502) (lf 7852499029) (lf 7852499029)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 9731940485) (lf 1116971880478375952) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 1116992771199991862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 6936714436824497684488) (lf 6241869853) (lf 6241869853)) (node (lf 3260709) (lf 6789203551122010554406) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 7516422168) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 1004403881100640264) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (node (lf 3490139) (lf 8707854092572713254962) (lf 3490139) (lf 3490139))) (node (node (lf 1319057) (lf 92366493253660) (lf 1319057) (lf 1319057)) (node (lf 7315431437) (lf 1004410480049553444) (lf 7315431437) (lf 7315431437)) (node (lf 16577880275) (lf 6567779561946705330196) (lf 16577880275) (lf 16577880275)) (node (lf 107214061027352) (lf 8707800062571324244042) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 2617319431) (lf 963886881576763476) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 1116985074618597416) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112082825364) (lf 122609103437898) (lf 117112082825364) (lf 117112082825364)) (node (lf 8658067577) (lf 765702104391434276) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892968591) (lf 7895990169053459496976) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 954876378217087054) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520916) (lf 8707628889501600137224) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337))) (node (node (lf 3825410057) (lf 963865983540641816) (lf 3825410057) (lf 3825410057)) (node (lf 14430101703) (lf 1004384090159480844) (lf 14430101703) (lf 14430101703)) (node (lf 1892519) (lf 6789149493632830849036) (lf 1892519) (lf 1892519)) (node (lf 3457393) (lf 7748569360841078079544) (lf 3457393) (lf 3457393))) (node (node (lf 1368103) (lf 1008908577555300380) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 1004418176765280294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130791) (lf 7748380189865518874644) (lf 16712130791) (lf 16712130791)) (lf 136352529055768))) (node (node (node (lf 9739988966106397196292) (lf 119859854573658) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 9297996778346138517550) (lf 3959873587) (lf 3959873587)) (node (lf 8120967255) (lf 120954064461916) (lf 8120967255) (lf 8120967255)) (node (lf 3260675) (lf 828752499174735908) (lf 3260675) (lf 3260675))) (node (node (lf 7674566190327676371080) (lf 837748703044780048) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399648923) (lf 1008922872280514644) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321745) (lf 7305757404690416893960) (lf 6510321745) (lf 6510321745)) (node (lf 3522875) (lf 7305739408983605051434) (lf 3522875) (lf 3522875))) (node (node (lf 51131384569869) (lf 963883575726948376) (lf 51131384569869) (lf 51131384569869)) (node (lf 114362498449544) (lf 1004423672578670604) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040960235) (lf 8117396131735627300876) (lf 16040960235) (lf 16040960235)) (node (lf 3441021) (lf 882808888842813500) (lf 3441021) (lf 3441021))) (node (node (lf 31338833174565) (lf 123152819290140) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448465) (lf 1062972119552196658) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 6936804515414115024916) (lf 2056315) (lf 2056315)) (lf 963877533915988008)))) (node (node (node (node (lf 1335435) (lf 878304194132918326) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 7600896320263237877800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 1004413780731969604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 114852675792886373586534460) (lf 8117450179329202356244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11476787339) (lf 1008885487810838544) (lf 11476787339) (lf 11476787339)) (node (lf 7852236857) (lf 7822257256844736544822) (lf 7852236857) (lf 7852236857)) (node (lf 120410684874907) (lf 6936642379230459625480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 8707773020082839044132) (lf 3440925) (lf 3440925))) (node (node (lf 1946329107) (lf 1008885488885170192) (lf 1946329107) (lf 1946329107)) (node (lf 516143) (lf 9298276029010826690656) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 8707809033486695284744) (lf 1892547) (lf 1892547)) (node (lf 3211601) (lf 8117450195821876772914) (lf 3211601) (lf 3211601))) (node (node (lf 1269903) (lf 1135030259721961496) (lf 1269903) (lf 1269903)) (node (lf 5033730061) (lf 945837291984273428) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 8117477196528920117260) (lf 16040943791) (lf 16040943791)) (node (lf 927848735286345744) (lf 936856482417868868) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 9463472261) (lf 102265521045562) (lf 9463472261) (lf 9463472261)) (node (lf 15906152589) (lf 9150539916047970631720) (lf 15906152589) (lf 15906152589)) (node (lf 7852433429) (lf 1062958370959122502) (lf 7852433429) (lf 7852433429)) (node (lf 115457138689183988937637950) (lf 990873289667346452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301739535) (lf 6862945479326081286160) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 954865383100809274) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 8117306057544056471560) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211559) (lf 801732000922091558) (lf 3211559) (lf 3211559))) (node (node (lf 12282159251) (lf 819747494782369816) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 1004411577682149384) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 666609718449569804) (lf 1876165) (lf 1876165)) (node (lf 3408225) (lf 7305793459875714990136) (lf 3408225) (lf 3408225))) (node (node (lf 319523) (lf 837765192095219740) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 1004417077119418404) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 7305649324896429572116) (lf 16309182643) (lf 16309182643)) (node (lf 116559171977240) (lf 1062960570519355466) (lf 116559171977240) (lf 116559171977240)))) (node (node (node (lf 10134560903) (lf 116561319690324) (lf 10134560903) (lf 10134560903)) (node (lf 130853629149326) (lf 7822239238048180518958) (lf 130853629149326) (lf 130853629149326)) (node (lf 5839151175) (lf 1062963868517261392) (lf 5839151175) (lf 5839151175)) (node (lf 8658034785) (lf 7305712384087305895972) (lf 8658034785) (lf 8658034785))) (node (node (lf 1140973577) (lf 9150368766067990708240) (lf 1140973577) (lf 1140973577)) (node (lf 11511308765289750265880) (lf 8265123242996786741326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553297944788) (lf 7453286321284087955464) (lf 138553297944788) (lf 138553297944788)) (node (lf 3391797) (lf 909818391979180070) (lf 3391797) (lf 3391797))) (node (node (lf 1946378251) (lf 1116988373152940056) (lf 1946378251) (lf 1946378251)) (node (lf 14430036103) (lf 1004403881369075724) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 7674611223571009454092) (lf 16577781927) (lf 16577781927)) (node (lf 3277173) (lf 8117513249515194957880) (lf 3277173) (lf 3277173))) (node (node (lf 100617059377319) (lf 113257214492700) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223439) (lf 122606687518758) (lf 6510223439) (lf 6510223439)) (node (lf 16577880247) (lf 6789167512429386874900) (lf 16577880247) (lf 16577880247)) (lf 107214597963804))) (node (node (node (lf 9740061028098951421956) (lf 123158389456992) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1089973376620322978) (lf 8265096203806836424750) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510256153) (lf 6051162634893771505672) (lf 6510256153) (lf 6510256153)) (node (lf 3350935) (lf 8707709969688055742500) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8265069165716397735952) (lf 1204243) (lf 1204243)) (node (lf 846779546229620890) (lf 1135023662652325972) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1013431976714698912) (lf 846751504521461768) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 8707854088174666743850) (lf 3195205) (lf 3195205))) (node (node (lf 85837127663781805736280076) (lf 963886874261880856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 122604942688268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 7305757406889440149516) (lf 16040943819) (lf 16040943819)) (node (lf 3383707) (lf 909830486607085628) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174537) (lf 138546787516444) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 882806688410271800) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 7674674278363839266836) (lf 16980599027) (lf 16980599027)) (lf 1135014319756378152))))))
set_option maxRecDepth 524288 in
private def p28725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c31f474d8f0618fa3a5c77d0c7d143e3a5850e8d5f1d3c28746ad8e9a143a0c9c6ad03251aae35781928d4f1aac0c9467d8d4e064a005c67d001519ee33d800a8cef19dc00546738ce6002a337c66f00151a760d784e509f21cfc3ba869d02c205f43b985fb0c361cf43bf86ef05320bc285cc04f089e0d1a176c31b05d90bc618d82f085e70c6c179448f89ce123a1e1c4eb07850f1e27583c69c6f10f471b50a58672429209ac4ef026942de0dd9068a0fb071c83e4fd386723f4a842c3392109421e0e49086a1070cfc841502d8ac240b2826c1b5209941460db9050a0570cf481550358b7e40d2809c33d2025401618d9004a03f0cf480f4ffb86663fea808c4ef20210f6e27983daa16b0cf47e944a389de128a1a3c339068d0e4619e839087170cf41c54389867a0e221eac4f307a90f4e27983d287b313cc1ec41ef838e07ba0f5c1c703d507c60e381f084fb072c13e428183960a02211c33f0845107619f841c83d3071c0f4446f89e211ba236c4f108d911ae278846a850b072c142427f839609fa141c1cb050508b60e4822c86c30cec1b0438d867a0e321c7c33d071d108619f842088cf13c4233446989e211a2280c4ed0a0112ae27784aa894f13bc25344a589de1292254c4ef095113fe27684fe89fb13b427e50a38676428a0eac1c503a93fb62788feca003072c8004fe7838e3f9a859c04120fe04aa858c0fb00c607b2857cdb302a232c234cc7690d3142b62ab81eea157043c09950a984b6034c065808c8d531aa40c950a78aae07b2774c03b06851b9e3b486e68ec31c0c3b04dd79bae3ba2852c543068d428e035856106c1428606980cf004d0d0e19883429da310ac21f843b1c39107e19f841e9baf42846eb84471da14286219842f1ba5427e0b0817ca13b05b406381a6a13706bc3a4817d0d4b1bec35243018c0a0c0284cc48108fa11cc4c550978e821d9e3b48766a12b155c2b6509380c201040465091873a0edc6d14fa39c4610b47d1441f8b7e107a847c33f0672115a846c4f10bc20d742364ee99bb63ba42188ed4a1172eac63784311861107e08c841e8ffb1ff43eb80730f5d422605888a2a10f0cf42c3852c8d9f1be4367508580a20d1a841c10f0841420600a801b011941fe00c808ca0fb01840f7507b8abe156c32950798c0a0c0a83bc33f083d1a2639d86889b3336646d183bf1b5141d60e3855703d541ce3028304a0e3195c2e2861aa0df09742d1c5a30b3e14b2836c45f091141ae070888e844307040488220a0d319b41965067a0ce41a46c7839d1b5941a6833906907363642834c3a120cf36846cf83b31b1141961d783ab07323e4a831c0e301ce320a830c04d0255417e1d1839f1f491c0e39d870283ab151c02881d4a0bb1c1434bc6f90d2d3f762b08fdca0b7049c0be50598a7a155c2ff50578cda06ec19450558cce18b2829c66d03760caa828c0cb01f1413e333832aa09b139433083f109f1412e0db832aa09316a474350478bfe198c32950458372408a281c66d0a05410e2f885f30ca5410604a821ea07f0544698503d838a01340ea450389da06ec281503ba07614e429a8fa8a0773a342988e8ea073080c0fe8e46a06f40dc7ce85371f9140de29885331f3d40d608c8422856f0c7415b50338d061bfa818c0310056362a817c33b00ca035c1b0502d85763f72815c09d07151b463bf86d0a053139427c817b204f1cfc300c7750d3917fe30085ff0a5940960db9023819603ea810c57f0b4d07b60e381eca03f02741c64fdd838e3f7280ac66b05c60cb26d3cda71f3a40547c84da7a03e0e7c1ce8da6a03f3edc1db8d9aa03b160c1c68389003e181c296501b83f23a9a688cd051a360e746885019867606dc07d8065019a0d8207ec1b701f9405e0b18490a02b0e941ce8d8a87af13cc06b83d6a02702741c750118c0e103c253500fa01e3e741da8da6a01f0ecc1dc8d8aa01b36947e283b71f351d163a38744a01706dc07d50098cd617fc803c3190c5140162fe816505e1400e0ea8051009a116a800c5bf02320a027ffc0cb1ffb06dc07a4ffb8a9e016c1a94ff983f23fde0e780790d661a0e3b786829feb04347f84ff3837219b41fd8fe89fe3011c0954fef8bca051c1634fed8bca051c23546958ea21a527f5c199032e098432782c8826b180c253412f826a00440974fe989da140a388c33d0e213f9e2ab820d057e019c0f747258e1a04aa388c587014e0e32386c10b0212069a1ebc5a507ad18c627985a507b518be31786410c611b1627983d68cff19fc36247098e761c32383c76d0e2119c633887068d9307140ea46c78eda1b1a33cc6790e4919d633a87088d7f1afc3b786c88d7b1db435e46cb8ec61b2a7f2c7430d271d643494fe3828205140134fe1828604fc0134fdf89de033406480270822129c252858307193f7603581ee9fb71bbc3bf87709fb311fc23e8471131d33be6bb80e119dd3c0e7818f55076e3d02781c3a5073e3d220e7c1bd039d0a1e1438f031fb63a041448f14850f3f6414f8287053639aa7edc28d0546396a781cf031fb33f6414982a91cb13f6673b828f1e153c0e7368f03052e3cf27ebc06300ce069a7eac6470c8205bc2534fd380960d1a7e8c047026538de21484351c6d3f3e7e78fd1005600bc6944fd19f9e325401a8c7c9f9f00b4019803918fd) (q (ReplayFast.packedGroup 6 0x130426184af13e9456e2048466a28f102422b51438982130c25d89e8a27317ec2fc8ac696272b8c58d8b1f1626430c4fc50dda1ba2c6a899c5a501ae0f623b0c7610b9543462fe90d0a1bb0f7c573500fa01e24841f58924a01f0fb41f78b1aa00b04f42e981930dd20ada7eac6411fa92b06204846a81bb058418d81ad158205e406e80e10d4e1a640ac4ac18d3e1a6c34c867d01be05624f9c5a5228d276e12d81a305951a4e3368500831f063c34988b713b623e44f986a1124127ce45b84cd0b1a19640d783eb0eee432c3a186370eaf1d5c2d549db899a163432c85fb02c218743bc86a31146274e09081ab02f91dde0d783eb21fd1a4e0c786930d421ddc87686ce8eef2a840d69133209a1d0439f86990c024372367c26913911a4e0c786930cda403c36786930cda140434990b7059a196456089db13a616342fd82770c3a1ddc3b886e10dde40144f984cf13ce17248a14ac18cb206b42c680b121b225cc09081830d461de430e861f227217242678ac0a2b344c40be500f831e1a4c33686cf0d2642dc170826b201d455e2c690d8a01f19644dc915914551a4e3498aa1898213344fc46938cb2456c0da83f1209a1a4c8ab87410e7e2a844ed86e70c021d7c2c680b1201e187c0c1817f0c6a0a9414c8189056d456e32c89f9159a45660d6858d016243628abc5fb22ab1634865469387e2196413582690d2643dc4dc915514551a4e4e4869d14e9063e49289fd031e2b3c3498b1b0d430c4c8294693924a27f426680b1035a0fb487f873f0c02060c09089a0831f133405881ad02c217ec0bf869f0d361a8434c86ef0d260bc413b8ab722aa2c6c85b82cd05c2268452b812100e605640c7850307ba03a28aac3ed0cb61a7209fc13f0585454e13b9004a29b04f48a65151821a09f28a7c14708d94536274831b0ba609dc15b86eb0f01432e32d90ca83c309840f081e505cd452e8508260a2930cfc19e84a4a28f035c13051458e7a13e28a1c9e712720494157826b04d226e44e490f721da274c13b89daa28317240938e3ea27f1aac38e513d82d2069a89dc19f0d8944e62fd85f9159144de0978e34a1ef0b8419686430c8a43da89ac77b02fd44ce13490ed152944c635186f4a1b305842fd90d902fd44be3bd861a8d3b131434e512d844a097a895c6f90de944a60cf84a8a1bb09a41358313064a43741668a0d05c2257c53381210272060c0708158a1ef077c13081a305913f560b790f71fa9449e2048feca1db0c4c86e502981ae40a233dc67b0d99047e08f90eca24b0204013512380964292890c04100ba009a88fc05d011944760cf80faa23718040bf5119821a04c288bc7330e7d43d687a8342a1f7130c27c50dda1ba088c1958195033243ea88ac1990655444e2dc85e6a1f3058418790f8a09f06dc82751118e661c5a316c6430c9218b2887c5dd0ca544361bd910b8b360f12884c6090606441e2dc8652a20b191413051038c1a0c12880c60309a218b287fc4c521fb196c27c50dd844619043228305033e437287dd0dd0c960c1287cc5fb05e543de8008302a01f1984807904ca1eb1aec38250f38bfa0dec24850f18cca4162042c085016e03f2877c60f095543b60ae817ca1d7090407e50e9816e02d401350e7895612a420484e0a1cb08ec10880fca13b165c84e50e3808e02e2870c0c901f5437e06590dd8446097a861c58d0cb213340b185f906f618748618490a1b7180435450d98c3a1dee352877aa1af022c07e50d5819a03ea869c1650bfa0bca868c1650921433e03081eca19b0f641b680faa197403c27c50c987ba140a863c597078943162fc8490a1871be43bc50ad835e42b2860c35707a942fe091817ca17b0d5c1ec864f08d942ee065825e8087010c36450ada09a409c0bf509d817e0f1282fc17f204e13e282cc3fb208306e47f450298b4a097a80ec6790e01405e1cf8e86a01f1874806c75f0e7d1b3e25685008d5f1b3c357405f809a1e2202ec05d00be069a356c67b0d59400e29e856c9ff3005c0464fdf86ae11b2067c0cf04b53e8e02187898a821b223a4c6f70e911e1e08c85bf05051e160638fde8f07071c856477f835e40a23bac02f1ff11dce0e290028edf3b447d1476da01e40323b4c4ef21391d8e1d2905e8eb3071c82c47478aea410239dc4e7202d1cde19e901c8df7198c315421f8382087a1bfc33506fd13e627284f8869b0ccc1a6435386660d4a0eec1bf03b9076e0df81da85730c7415c42b5863a0ad2159c31d05650bbe18d82ee84a70c7c129421d83820872203c337080d0d3e199834e86a30ccc1a8435586660d52201c3370805101619b8404891b139c246449189ce12421e2c4eb07891aae37d86aa8def1bec37b46eb8df61baa0c9c74703251a8e3a386a28e371d1c38d46f98e8e1cda005c6f900151b6e37c86da8d771be435d468b8df21a2a33dc73b0cf51cbe39d872e8eaf1d643ab47198eb21c62370c7690dc11d7e3ba87728e671dd439947138eea1c4a378c7750de11b7e3ba86de8e971dfc3a5467d8efe19f2398c77f0e611c563bf87148ddf1dfc37746e38efe1b8a3a8c7510ebd1cb63a8872c8ddb1d4437646d78ec61b5a347c7630d1d1cae3b7872a8e3f1dbc38f46d58ede1b52287c76d0a1d19be3b6866e8e431db4390463f8f0a18fa3c0c7890c7d1df63c0863e8e9f) (ReplayFast.packedGroup 6 0x4b2696089a115fa11fc58d5299a5323a7c746839b1d5d4b1e03581eca557019c95546df8dbe1b92962cc9b19854b0e48083df123d4b06960899b08fa2612960c48309022bda919c5c52465063e0c78b20a57f27dc57b914116394af62418a92a577120c45052b986f6368295bc8a50902243a95ac5fb22994ace13b9276a563453c17352af9a9a038465e52ad9d520a347314e439ca236cc366c2991c851afe34486cc83bb1afc0ee47098d861c247fd52ab857e07ba954c05923994a9e37e92a58ce20d4a951c0e7239941161fd90448ed700b465c40cf87961c4406747578eae1daa950c1a301e94a7e0db832ca53b0fdc07d529b87961c4294cd2991d160e847425299873a0ecc74e52978196096a3a1c7570e854a5694a8e85074a351a94ac3b7073a352a949c3a90762351a948ce87076e353293fc195033e03d27dfcfa91f7e0e7c6d840cf8b4e033c1c6512d8796407a142c5150a220aec8f9801905091e160cf8784a00b463489641e38b46078a0f0c4e92009034e06981e0a46b177493f52118a6248d27dec203242112c62588fbca2e706bc8b951418996450234ec30d0d394a3e21d9284a4cf15449334fd9a1323f62946c035039d46ce18f91b2a21b031488650f382ca43ca8f6c03d23d9462e2ee918aa2ff0c3c8bf50ff835e43fa3a3c1c10e8d4a2e0ca819f01f14a260488573043d4a1e21e8342a50b14dc1a1528389260e3a940c04d025949fe29585291fc6009c1af846ca4fb1c34099527b81a20f528a7c5e5229d49e62a885530ca549de2e882b6a4eb150410c5273844624ea938c09b012e097a937c6610b1a45a43bb526d803a004407980b8a4d70a841528cc2a4d315fc1c852678aee14f4296406580ca069a931d263052a49961568f32a4c738d414b8deea4c3498414b82951c4d49866f682ad1e51497e7c782971e2d497610a8fa2a4b7441c14147c589e603340d347c38f861f14296486d90da11e4440525989ca13a45845257927204944f34fd99fb226747ec84751611495613b82ae9c6338c475282ad1f8d494e18c904ea4a3167429643c7817e0fa42cb83c68d2706ec349524f814a126c1c7513d89de44f2926c1af02fd492e1568299175d492691c807693d713b427884ef13d612bc4f651db807a476a51ec45f232128be27684f3145e28ec1f28a3ca48f088c8be524585ea097a921c3e11461490638486b8a47f08240ea523d8d7a1a0291dc1c1049e1d1a91cc68b0e1d2c662578b18a46f07cc0ea52358c2a172a919c5c715fd09c612782708eeb015c3ba5231855e1b84379522f821a04aa842c547210948b631284dca4570efc90f52078896481a89fd13f0789482e27884ef2415429602790a497b32f648518c3ca453043414152278422010a912c00f003a04aa911c4ef09e640aa8b0c48322c14886323819b0655487e02d854f06a148762418adc8cef19e433b521b8a8642e290cc0a70b0e0e4290bc979242b0fac4bd521389da13cc4c1897507ca26124ccc4f109de40d24c9c99f0b8a2672499c9332426264c2628998a42712cc25c899ea2db0b2413f505da0ba04a237fc4870e561bfa8a9c5fd22da454a908c02b01c246be8d7807ea41f0ac4173520d849e0772905c10f0845481e27884ef240d48260869060a40f043c20e5035867e40d2902c5450085480e27784f30af60e2249dc60f02de0c12499c933127624d28dbd1b72369480602d81dca3ff155c8f951fd8de20bc264dcc9b052e0a6464a4c9b99360ab465946918d2a1a428fdc603094547e628e81eea3ef15ec1c651f58b0e0e3a8f9c2bb03dd47c63028628a3df0aec140515f8bca457a8f6c035005e321a138c1dd04e21b5c36051eb8a7600f40e751e983ea073a8f3c03d22d547961e4809d23c7124c1c551d783f6475a8f0c6bd03b9477e13e91dd8022007405c51db8686407420351d9803a09f28ebc24f04d94756291827ea3a70064006812aa38b055c8e251d1a0660d0a8e7c2410c5543d601e90f5039d47360188343206601e28e5c24b048615f411646a78dce1a9a8e4c51b0b25471e2bd901ea38b016403d51c3813608b28e0c587014e08b28dfc00d068d46f61a9850b080d46ee20391b98cf21c2a8dbc47b090624428dac915114611e449051b389d603140c951b180f646be34191ad8d66073a8d5c15100f546a62b0806b03e1469e56c83eb15b546962bd9012a347005c05c51a182ae01ea8cfc53f217146761e48710a337124c8095199823216fc14251978af6164a8cac53f1fa5464e00e8130844315cc11051918b6a041c203518f863617ec3a5518d8392071c12e518b883211ba883c5bd220d0ad62e8827705a60ad28c4c5fb0c39461e6ff8f5d055a39ca896c027214244b28c2c0b1035a05fa0f1c25f04c2089c0f1852ca307190c236510b818a442a8c0c16f0c1e129a0afc0c70192009a057c0af02be05fa8bfc1610bf60bc28bec31720e545ee0dd84fea2f312bc1bd83df1f6945de0db917585ca459a8b9c4c502fd45c637386f2a2df133486c516d8de21df28b5c53b068545a6806861ea2cf19ac19650d9861e43628abc30f22ad45962418479161d458e7f1846c96272b3458f89f9061e2c4a8b0c47b09022baa8afc14708dd24ee258893a9f7b17e48654f93a0ce1d8c7c983b71f79044e08b8113034d457623b893093eb))) (q (q (ReplayFast.packedGroup 6 0x13144fe4b19924224a426288b6961f09a49b14b0d92322c441348a8c95bb09dc8ac4ab5939e2ad456e8aac960b04842fd82b28db3022c36c4add83564daa553c22901512a86051938a92672a9c55046d98db215dc0db936512652a865508b1e954f2a8458c49ef9e660a3c754496d9cf63c3c14b8f82926715442d346d981b6192c32886450b2a193c82c86d901fa4d2488e80b5209606dc94f933124a60c4c805830921ca1f14064934f267a4de483d827f24f2169c29390e9273613744b6846d08d60d94087840d12664afc96792c108fe2682499c4dd1d5e4e74499865d09061204553496d932625b41f583e116262b344bc46d98c8a4a7c10986d893272c349d59359133525b626e89ef0cba2b344b68933133e264c2c68fcc959b120c23d8ad913da2c2c8618b0293df2c4c33089ef08f24ea24f7cb0513de2c3c8618adc8db3191482c93a707ee4d3c929904b06264cc413f81b71fb20b3499e83dd01b607cc32586510b2a49e41b7937d0b4e02ac05b80ed0a4e4e3456692cf04e6115c36c81130d1243a402a92b5258a01f49d5c48308f62c1a95acb1b13424ad49624acd959a19749d5896d12ca1d5c4cf496d88ee26444b6869d12614eae241847b15561d5c5854acda58a2b3433092b52753269449c869d12e54ad60aa93a8959b2acc58f8b09256a2b329d4c47913de0bbc58753a787ee4cf432586510c8a193c93c836926fa169c23680b7016a149c7f153a58ab20d829d1c39f1c4112c62c684b0a7374e6c255539f9b8e0a6473452fd819a0f5292bd2fd24ad37ce14b8df29dd70f844ee4eafa73e16a47d28eeb1d5e348c9d0c53b0ee94e7e81b8d191d4a1dd4771539d96260fac931539b895210442705399819201b29cbc64b046a0c0c9c5539580b24e4e0178ff6a723019c83d538f89c2137422484aaa71b1944392538b8b0208b29c4c45709b14a860cb92a0a5fb4bf40938986a70f171c2e28988a70b192c3228628a2c74ca48b15349832e4d229c1c12122b14e060e481c5048d4dfe11f80fca6fb192c328864524f2084c2d38581048d2b260b1816115914dee325864f0a5217042098026a67b147c99e507b8c961944322907aa6f315fc1c6530d95622c449868aca8133026404b81a685ef045417b827c9fa3043c7e8507ba0f607c2813c1af204d4dde23b897ea6eb11dc3e1537388ee255a88ec19522394dc619f833908a14dbe087812aa6db43dc22b536b82424d329a3c197268d4da67ed9188a6cf29a49a68a62a6cb0334045929ca69b17e425c816326994d8e2409361890629fa9afc90b157e2b5c2759344939b048409289cc957b13543494aa7954e2b5455e8af30ba213ac8a947578ba21d5a9aec48111c54d6e3b892e923114d6623b898ca6af13d423b92c1268626329aac47912254d4e256845893b707240e381cb13b5333e66782031c954d460e381c504311b7620a85c0856704e492a827705661b729a7c51d0a46169a99ac4eb21e617f499a534d82fa1dee3bd9070a697134c8085349834603ea9a3c1a301f14d1618580dca687102c2355341832a0caa989c4cb26254cfe0f882188eaf19742e2858d0eae17ba09ac19d02690ad613b87410e7a1b9c37782b5049e0bb299ec5250b4d4cee0b0830b20b54ce60e381cb05894cde3c38feca31f463c2fd830f0ee2186a99ac7330ef94cce2a8856ca2b345fc187816122b14cc6170929ea65f0d5c98e52518b42494271cce3908523882996c1bb22e94cae09380b11a7d4ca619f833b08cd43de0e5833f0b7e14b27f5c2e121ee077c7f553278bfa0594247532386de0dd49918456a64b07240e39296a6474004962532184ea170298fc2f504f94c762058466a637171c2e28a40a63307d41018cd4a62f1dc483852f788da4bdc2335315824a26ba6e6c1d91b994c4e30d93118ef605f2867c6e7056d42c686790b0a61f1e1c22b530d8ba24c2e2739152a613299413b8a7085df048481342b38dc61bbc159824f05dd4c1e0d881210162409a982c1470595409e1889026a2d3197c2e29168a2f70fec8bd5169898a43fc1889168a607048409289e4a2a70c748a9509ba13613e2980c48315ed4bfe32f8a5693cf27e423f89e6a4c7498c7548dc30532398a523c479148d4b160c192c48e131c248d652fd8242495a97dc48314a14be60ca84a6a5ef050421052f5827249da339c6830ce54ad632c92b4a4c30f9434e4dbfa4c236fa972c13725c94bce23c8aeca5e31c340a443f987f241028d7c02f235d4bbe1ab85a69e073c0c6bc8d6d073a35c21aac54f06a94bb61fa8502a4031af48d651e1828e0b227f2d1e10d6103a67f280e8a35b153c9004c9b832e3fa236acdcd052e376a0c2c6d52359060e0e68c9b195e0a546724181830206140c146358b8a196434f86a30ece1de483886350bdd4bae01c81cea5d312b434950978b8a43fc84b85ee855f09d415752e7852e35a2972c34908d9409e26290ff204e060a971c5c50242385a970c65b0d394b7e851902f04b52c3658d89a108f22c3296ed2dd05ba0b4c44952dd91da0b4445152dba5b60b741698966a5b72adc16889a0a5b3232c46092d787ca232296aca3307be2942658c20703f632c274bc2991b6936fe74b8dbf0532397a969c4cf0d254b463c382caa59f4b0457e52cd9d1a354c1cf8e9ea5974a4c74683ab1aa5) (ReplayFast.packedGroup 6 0x4c2c45848f3895a06ac0908635269a05f40b088f1099e23ca58cc58d23111ede2e892b711f6133c985891c8693248c47a88b3160a236a15acb0f11da22dc47c89290356048413b9159095a1a4c58c42b3a6d243e2157d053055e425c15981d3038a05e436c8645056a2b24195819722d219141958197049216041a4887f13264b04846932f0b4d0d2632782691026120453f92b508da4cbc2ac85a6856b0abc84b82b303a605e499f83ed0c8a0cac0ca81b50cbe071432587b704660c141a4895d126e259c4b8816106160ad487d47b78c8a0cac0cb864f049216043db82690fa64d5c9ac89928f6f193c3db847708fa255c4aa934326b34234296533f89060abe84b81790db219143278b0f11ca0cac0cb93590492160415750978c8a1b641958197267e1914195819702f21b641248581212d45a656485770c9e4d7c134916913254d7e2bb864f22d24ad21a4c26908ee0d244ab53598aee1b643278b0f267e2394157c47926be4d64157535f91ca11e47ef82aea67f15dc84bc64f212e4cfc9acd08d0b4d0ace0bc824b0aee1b6432285510b4e0cac0cb82b326b2193c9af8ac908f63f7c4c98269150d4d7e327847709063f7c4c6826912ad0ace32286d902f2092c2bb85510a7a0cac0cb85a7161e1b849ac82b311c94d66327933f9fbe425a99ec03f01714cc6188934ca61b0f8c57052bf854e38d28b4d08d1fbe169a86cc4d50c55254e0d5875782422b72370c5770b250d26322892d0c9e130c370904d12c21cf418c87150656065c2368fdf06920f1c4a946e18b1a45a2177c5910a590ace32283190656065c27a864f08f20abc8468fdf0b4e15dc3c542af932609a454540e981d213e20bcd0d90c8a1d5c196819703520c9c18c8313061242dc05586d90c9e0bbc56488e505ba4afc5498acb13ee2c740b081210b8a17ec0bc82b30d3e2ac437082af058d4afe16e8269138a29c454b812102c205e4266863485df43643228757064e0c64189830901560bbc24192618cbe0d7c49b89711346058426285fb0ef645ca1afc26907e224b44a8869d12c10bbe86c86450eae0cb40cb81a9064e0c64189823b216e154405586d90c9e2c3c1af82d124c20b1c13a82ef159e2c844fe8eaf27050bbe13483f113920bbc54e5261a5b6279e1348a6686bf0d7c16387871fda279a1afc35f13cf264c13489e686bf11b41b6835f267d43663228757065a065c1938313216e1b6432790d9257e4b7286cc0ab0c8a42dc193831306320cb40d490d90612498456488db116623d4491812102c217142fd817908f60acc34f891111d21b841578feea4c302ac32290b7064e0c4c18c832d0352436493092baa57f0b1c3c392b39fda425a930c0ab0c8a0c9c1898319065a06a485b90d9032e193c93083e5212e120c7ef8896a4c34984241888ca4c3197c24188a50d3a225286ccb0f124a248445b88f912522c6433082ef0b5243628dac2a91c0d455e8ee8ff0a2730d5c8a74b1782321082574c4d10c4d0d5602d835491d70c6482a48e5952a09a458d478b8c96191480347578f160b3405586d90b2a0b8482981bb0d26140c184824106260c6425683dd06de477413e8ff111ca23ac587875712e2268c49b81610bf606b43bd817e8eaf09a44b08757129d23ae1ee84ad0426085c16686d911d6063c24083f5258a05440a68ae913ca27fc4e889c713b2133c2e2913905652ba6256818126be1a6c35184cf0e2a1de4574913920e12ba654d8ae9221a2c5a475c1b10426083410b855103e609a4475847b06d20fd481092c51b7e05443848dd31baa0e746ec48eb939229d48ab8a9c91cb0f742ca88e5161e22844498757114923961ee836911ca22d446e8925124e23dc4758b058b8a2c12472c5950c9e46d423d88e508da04dc93088ab0eae22e2930c12103021a7c31a86e711de4acc47d48e5922e1d5c47251b5916e23e449481ab22af19648ab478b859a154436c864b0c8a193c3c58241047215dc2d3832b032a065c1828fdf1326425c13489e715924dcc58749e7a56a4afc4f35097a36e46d456484771135279e54389c514e213a409d812126891e2e4f382e104261b645648b0f08ee11f432f85690f16425c134899325821f3c49b87d3267a4cbc189831912f625c44d183e70d39425e32f82cd12ba24b44ab894f07e24cf42e89097063225823c5c8a10f1a22343c5889b11324cf499783130632225c44a92611149454e4b38269129d2c3e4d0895f04d2228a564c95b133609a444f4ab58846115a4f3d3310426085c36c856905c24cf4184831306320c842a880ab23ba007c13e89e707fa408455a83651fe22b24241848126b2242458792c09593403c9314ab587fa477413e864b0ca21654327846d06ee06740d1804b21ce1c9455a818f09062c7432b930c956b0ff49ce84830cba2c3455a9263258a139c2e880e722a623d24f3c64f265249441ab932f08ce138420a89e715924b040c74ac984d24d8c4998ac893cf279c24184811211279e09789e7121a4504494532f8c9e4cbc928535988ae116c20484dca67b1914122832b0136193c0ca8197064211ac1229001272d4cc636c8993236e09a4967d2b5152a4afe23c8a8aa56b120c23d8a869593272456490ad1529468e0878450803f004c00f80b880db0d6c03650e5865a065c164507b801a468a757cb1b1642)) (q (ReplayFast.packedGroup 6 0x2df463c8c55008e02740138241021a30541478bf8a7534ea41d58b7ca753010427183a9072631e462a857b013a407c05c80cd01de1c347f853a787562df41d4939d847e31e29cdc53b01ce1dd29cbc667064d47a629d91e8a71b00ac03c5383805e02e406d8ff6a6fb198427c46af83821aba9b2c1b726c94dde2ed8652a3eb029c8fa4fd79fae07c28c2d185055a0a5c6f54d679aa20a5c6b353758bc211b28c2cdbd05323972895d10704fd05962fe816521e644ac179513182c243e48989184a6e74dcc43185c711154dce2e485c510c14dae71e8e21073638b22dbc073258909be2dd85b70ca506160c2826ea6d3195c2fd90f91fb6186a9b3c5fb21f23f6c83845d78bae175429642ef8b1e0bba9b1c30920a541a60dc9068a6bf135427e535d8bb24d661ab8fdf03460f629abc66b253d4cfe2b1933ea69b0e0c1ed533f8ace17fa74bc6630c4d34a669482991a85394e74b8e5280ff1764236407d80fe000403e531ba6364cfa108c21103a94d0e3348500a67f28fc2e48a5a84c7071c13153378b060e22995c46d236d4c7699b8feea5a3051c8a78fed0ac24b4298bd1c304894c463348fe8a61714f428d8579208615b2984c203256d4bd61bd85970cb2163425a85f90b561d6c37c871b0922062e0c583c4a5e7040c0808f1ca5df150c2c952d596222c7425c89f6a5a7295425c89b4a50f00b49434ab78b162ada963c5dd26850b5e16b92f4a583177498e528f80624a3a95bc53525194ace3349058a3c317948f045618ac24b1a896c57f2259462e0a0918aa27f13ac89f526187620e5c6b84da79b4e36866d083a907620e5c6c45243a486495692a83a9076235b292acd73076e3d0a921cf5b1e920eac6bc5231872e3d0257cc3b5074e35ca479c8f315f121b6918886d0fa948c691887c908f6219a918c48326e947f624b81709f2b03c41254da19b420e641d58f949b4336441c98da0a313294c521847b128d3b464ae847915111dbe3b78ed1087a45a62148e3aa0cf419c57b5161833a129a8a9c39b1b3536362198d8ca1f735341c98d4a962f2c5c6e450cfa5aa0fac92150bf87f603f284cc16302c228922adc55b03d5419e8338985212f11c44c6506788fe4bca357c5750d5e1d1a82fc4492109291e523894b08ee2512523c483148d416e23c8a44a03711d452147438cc21d0c27c500d9fb2250c51f848314753e4e2a093329efb3b9480d8d1a9dbb0f845714ed98d7e01e276bcdf91c0e10bc7004eaf9a220e4c1d48d129d5b0e4c76e4d218ab607b2683cea7073a3a62654cca9088e10c47b14ca99e9610cc7a24b2196423284654842f195d2c86590844708623482590cd0b0866341a58bc4311d592c3e2698ab4961b011c582c44b21552bbe2ce901325f92b461e79020959f2b3c7d4842b1f412b3e214843b1f952b2602c80571db12b1e2df8b16957300e46504ab78a6640ea557c05900ae3b5a550c5810b4d29766bc83991ea9279e1f0910c938720a442687ed107a21d42e884b7266923ce5778479130d239e8b0909926ee260a07bc197034603da472c8e5074e0e547b648e59efa0e4c7b948b18232115a3dbc5fb02c21e06988861c88a704ac2294763821e17023a4d0ff0e9243e23a6cac109b91bde0b4939a8de70fac86e46f1881e1382372c39f1ea11b7e2ac92ee8db333cc0708d7a8d9f130427c469d8ca216041168aa1013e069a31ec31b0ba20b4c13b87810dd61bdc0c4d27703120bc215ac1b5056918d68338f930ec60ee41da8f9486bf403483842b58162130c82f42af82724d120c8cd7301c233b20bcc6d90c961914327817905c20c9c19690b706120c4c18c81a9032a065c16382750f0e4acc0c88b0f1592197c930835f01c624dc4b8869d134506460c882af056a09a424189f6856b120c4e242af8d9e27f20c8c191055e04842418acb163a45649a684ad094e2c32157c26905ba04842418a9714e21714918917e832323940908191159e18f4590419184d219841f88a750d3a2a720c7c4cb217d05e60bc86d90b2a0abc184831306320ad40c7863522a60c742e882d30dbe24dc4b889a304ee17ec32b81908dbf1974134835f125a25444b08ac904ee17ec8bf86930dde12b498b463583621b7c31a89d1157204842e28483269a2ac455792d3025e4cac5544635836209a44de8a5d14d2048416e816126ce120c53292d314be132c31a905a8dbf165418e82d70ba21b7c37989ff13b2195c13b85fb25ea1b9437386f10e9a063417846f3836204841a48ad10902120c9a68abf15964b4c5634349824204e416b83488dbf17442ca865d04d21b7c4df8481090627044e292d32616270a36fc26905ae06c43798481090604842e2934d0dbe1a4c256863502fa058453584cf14dd1b7e16b8a712612495436f92f48de704e416b8a7702420d2613b8161268a4bd431c91fd0dc9063e587818f13ce2ada0c7c1b1069209a44fe818f159e2c8409081bb04ee18f67579158869304e41688a7513922a7413b812122fe4d14379863d219d0ad62ca92dd056a0d244508893111a2254452865d063a174413b85fb032345fc37986f10dce1df40c8927686930ad41a488ab11de06ac241812111d24d3447392d326b90d2615a92dd069222d446e88f7160a249a1a4c595056a174496e865d090612041a486930f6e23cc45788ad099e) (ReplayFast.packedGroup 6 0x102442d871e82d313a427283dd008a0d9c1a6837306ca21cc57584eb02d21c8c9d68b47187201641a7870b0e5a121c0a88b9f089e319c1d683af18d62dcc11f824117820aa4609416989d213941ee804507e603dc1b3834d06ca21cc575872b090a121c2f481690b42154c1ec8b07034603341f7932a82d313a4272886706ca0ce49dd93bd0bd20d1427484e510ce0d94899833907020e0c296816901aa0f640bc856c82d313a427288670672009c0b4934b0b8a2c2a1b3c367069a0fcc07b804506fe0ce41ee836507a64bf41ea864f082e068c7ef84e909ca4ee220bc4e909ca1e9c4888357082a1c7a1b3c34d07e603dc022837f07ba0d9c85c913a86ff10941a3804f086e0dfc2498367887e10ac5cf404589d613941f980f709d22b64425884d008a105c56a834d087e10dc1b3837f0b87013c1a3436789d61394426884b07e613a456c80f7008a0d9c20b8fd321722d541cc8b9686cf011427584e5109a212c2748ad901ee0fcc1b38ad5082f0d141b28918870f05a4013436787e6011421284eb09ca213442584e915b203dc1a68417070e46fc1b3438789ca13ac2b18386882f01141b284eb09ca13a456c84670bb20e1e5b5897886cf105c20a84930a5a0e1c013804f086e0dfa022c04509ca13ac07b83f3069a0f741bb85550b862b541b389dd887610dc2158c270926308a1b3c34d09d613941f980f7008a0f741bb855509d22b642e18ad506ce105c579436789d613941a683f301ee01141ee83770aaa13a456c85c315aa212c42693bb0956067423585d906cd170e27284eb09d22b640c391270812114422b8aa3095a134c08e89dd15ca170c8778aac8b8713ac27284d315ca212c42693bb09d22b644ee811d095a449c5518409030e1c4424d9225071a148c2e1801105020c1c556cadd1575170e27584e5109a212c2748ad91fc611ac2ec85c515c5011627584e5109a212c2748ad901ee0fcc02285c30812115c020836d1231170e1a683f301ee011427584e5109a212c2748ad909c62b541b685c3155a11a423393bf033a065c0a093b509560e1c8904aad89d213942758ad901ee105c56a834d07e601145568041086e0dfc2498af2955b0d341f980f709d6139456a85c309d22b6420a884d10962ab40ce8fe312f22c4425483870a5a158c5b5c48115c5170e27584e5109a212c30193bb15ca158c2e14b1189d213942758ad907e603dc0228417092613ac2728ad515e72dac1a64aad869a13a427284eb15b201fc1b3c5c715c5011627584e5109a212c2748ad906ce011448c83468b87170c571491988124b048ad84690c9217840ce8fe30a5a0e1c255471fa4a20f4c1ec838103464dd429643d1833e0f4425540f789d6139c27484e507ba03dc8648b0315be1c7c439c46908ce068c32783d883b319949af40f787ba140c27284e710e613ac56f84e916060cfc1f983dd0e3e03dc579932f07b2033448c83ef162103de27284e709d62b7c1ee871f22662a342748b03229e2ab41f9834d084a2c441f7891925fa03341ec864f0afe2bbc236838f01ee4e44007808b068e292c0ec843b17a14efe9df8c23088e2e7a9dfc42f277d4f0e0cf84aaa78313a42728b0709d213941ee92fd07de24429dfc433171d44a61e983d50c9644a289dc4a3094a192c89d50ef82de43ba5b5c4e509d62774212897916d6048c60e8b8f073204b40238b62a77b12ac0cf83d496d70e9c21783ab0726111c6268b6b172e31265868c48a777181c305852ca7730fbc58353b7819a0f629d5c5372755464e0079192a76b154c2ee852ca767170c57253b18096027405c53af80921b229d4c437184d4e7606a80268aeb19a427e437f887e2e8a04ac4eb09ce02542ba837e8e3f13ac27384e909ca2c0c1ab8ade8013002405943f38a7e0fca297cc6b161a2e9a1f9c513069a13ac272852f275e14f461583b1072e2d8c60e919b18464e74391871f0a822ed49d485a907e54ea606d809d275202e29d7c52f0a7a30ac1d68c26982b1c043968c148a5f14bc1a653ab885e4ec280ed01d068514be21d852f07560e9c1d4839327564ebc9d8c343203a4eb29d7c5130a7a31cc5bc8c51233631aa9d6c4e709d216bc20153ab807a14f42a08bc6a753011c1568b8ea73b16bc27384e917514e6e04e8026975310ac201434d869a2ea427384e9273630bc01d83ab074e0ea41c98b7d18ee31e462a857b233631b40818431080a19e438083430a7608fc5e5539b869a2ea429f837316a24ea45be939b27394ea61b98b510a7e13ac27484e500960d1c1b2842502a231049d3c48700b21ca4338834ea73b31b45fcc4e909ca0544216848717f21c84394539b87620e641d78c7918aa31dc2bd84492506003c1a35383812e02743624c1582a2121a5fcc4e709d2040c20245478a7e0d1a283c059069d0d365fc8c2f182a2df42838c55069a2f2c2a390b918ee0eb49ce450797f230bc1cb83950a0d0d3660a8b7d17f230bc1b2834c982b2fe461783b1075e141e63c921b18ed0d366208bf9185e027460a804f09d6139c27485070a0a14bc1a683470e1610942268679080631b260acbf9185e30541b98b50982b2fe4617804f00b230525fcd3a7179614ec9d48b5117f2310402c83ab07262df462a8047013a3056101938297f34e9c5e593a916a24e6c5ee806b0676071c1d583a90726)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec0b0865912d209dc8a6917f131e1bd438d819325ca0f1a61cc4c9267530a628a85929827192c322862a930f2604829899c930313d460989a51302261a609c939134216944be83e521da4b844b94989a1da25ca4c3c99d1272268492988a321da25cc0b0830b211242b2176c16105d92606261893892ff16344d0497988b64a0c22b496b934a133449c44b187d612c24b1c96313360f844bc496387be48523dfc4af06f6124627c911709210bc64c28189130e0bc444c87bf130606ec8ba826b12851efe178889904d22554876896b125e0bc444c83f106161efc33089808f7f24bc18c831313124b844b54189930a06244a182f104d622620c4c7bf05c2258c4bf830906320c4c4c4818912d525fe609896b21da0bc44bf88989827414c4c1865f05e22264497816117b30c2c15ac3ed05692606497816120a6260c178889907e20ad23dfc975131242dc17888990f7e25ac876897f92aa09a44c2497586324e5a3dfc92f13060bc444c877787da4b82178c92f036e0bc44c3925313122f643bb832520d20c244c189850b8a49ba3bbc7bf24a626241788987125e0b844b18311031225ac3bb89848f7f26144a187bf04ce25523dfc2f1130e494c4c4865717b2260410d81b7125e1efc3e080cb20524a5c12f90ed0b8a25d42ca865112d60c442758189231e258c2e781e512fe3fb48a7811321d23ffc1b5905085e3304c33581b7125e2f64188904b062640544b5896302c217ec13b82f10dde1dc44c28b198cb22c624c0cc290612494c4c48bd9130206dc4978313202a25ac9b38986985330a44aa8981036e261419282e104ce250a614d25313122f644c081b7125e405418889870b8a4da4876896a93032604609d253131126060db892f130a2604184830f065625ac3358776930326146098bd90cb230a4335904b06262602614c98518262f6432c877713032c644b547778626414c4c18987125e260439e877693030c4c829898309ca43b44aa8599036e0cac4b185d10cb2184c18e874b0bf226042708fd4982724bc3bc87710e8a1bbc87c896b0626414c3bb898297b313344974bc5861a06225e0cca91dad2e961d783ad1b212dde5bb90171d312dde1cc83ab1d092dae2bd838e969b4bc40d346e58dca35b46b983931ae11b963728f4307323d02372c3ab0dc91e061d48780962321cc9c04b09a65211ac0d3810f02bd2bce0e691851e460a547114aad87560edc7534aab885210ec6d54aa38a7a290c2c94a87950e11cc2408990950f2bc423d89889487146c289856c93db148428c856c90e7149c28c859290cf149428b859284c70724131485b9fda3f723c0c3410eda0eac1d38dac8ecb38e421e842d1f411c7e3b2871f2446480c5bb83b118e91c7e627871f18ea0e5c3b2471f8e3e2f1411f876507322dda3b2cc5d06de30a438f8bc50eca313c3c08c75047e0e7c5bb47818eca313c1b7839d18511d961b78c292446480c5bb83b718e91c7e3c08c290e3e1d943c08c292446313c1b78c5d10b60e5c63a485b8f0230a43b2836f18ba488c62784ed09e6448c1b28c3d077e216c22f8c69089a2e940a8921690b713b427884f3234d1e0642d8b4d0f0214ec01e876509da13cc4338c5d07fa036c1018ff690cf13bc279839310cd216e1ba84f30eca13bc42d8867a056313a42dc39318b91d965bb8765189e0e7c614839906de31723c0c4f109e6015c02c8bd88ecb480c63a83b1076e31741b78c288e3f0dcc5a646e387d64df231cc6391bea10bc6f84639888e10c479a46338a86465a2d0c04b017107760ee821e893f1424363821e882f3f940e743f3929204844db418985a609dc2e885fb0cae17140c487650bdd062637186ef03110f460cb832c870f176423343839902324c14b8c7e82db05b41c3437f807e4e6a1b3d1350c350d6e0db8324869b06e427f434582de183c181418f8bb23f7a0c6c8c907de29420c3c4cb225e063a0b4c35710e503de322864326b1011686480f7069a13a427283dd008a05a40c3818d06ae0d142e38b08868b0d5c27484e5160e27741eb8a870ad6099c5214279884a04ba0c6c3dd008a0d3407b8169030e27741e983d50c9e068c7ef93c0830f05a402280f707e60d3427484e507ba0d9c1a2833b06ae0d6c1ac886715d64eec228845707a212b4269811d161627b41bf838107060f3c29681870b82175c2e28b08830f139427488671316047431c84e3031a061c3198275021a45640138ac5008e09e455585c506220b4492c8781208649521bfc4e909ca219c0c390ef0d8a2b143279251264245621a2c367008a03dc27484e507ba21cc5758345070649ea1a2c0f707ba0fcc022816906ee1394274887310d2219c22b837f0c0e01048998a87068a0f643278b070b820fbc086912512210d1627484e5019a0d14488437f808249441e983d90702033406a852d0aca02321b3c169008a03dc1f984e309d213941ee833f06ce0ddc1bf886715d61044207925107a60f641c1849f09260664890845a86cf0cfc02280f707e613a427283dd06ae0d644338aeb081e4944296838107ae1b1454380cd082e0d161348b0682d3011407b83f309d213941ee833906ce05a42d0835706b6219c5758411081e0d1401392510706034436245a1867213a4272837f10ce2bac208840f068a1124928912907b20e0c9ce437f882a) (ReplayFast.packedGroup 6 0x2a9a8a6c9ab13762f144d4513d835e12cc84d513b8832369a89ad0e709b9432e26281af219500d601a8d4b006e3a1201ac035007a362217dc58505f608b2308c4950c2126068c28980a25f06e49885129919209a450551258aee15e43295121941a120c49e5117927a09a44474c6998d20caa887c511239143d629d90f4a1f30fbc1f088c0a15b168c296857d04bd413623e904c9f034c0c093893691cb23947c08f6f076a3602844c94714a6120451d504d9286120c51f42b38cb61314159422187ae088280bc257048d3a7e7fb8e8d07263a7a7fbc3a9072e3a127dec9f326f23ef2519ca3307ce29427f2c9971fbf04647f64fd58332191412f4fd3873a3d427dec71104b93e8611382449e8b11fc5834f2d881a3c760a08c3c9637369c0538246870b03441c24acb87e24b82558cb1b15622c745e28aca94cf0b445334f1993e61c4278bc9b51372120c4954ef1948e462276cca0d04d2233276bc66723e13a667a2842b1e9538e671184371c3d37a621e843b1c8136b691d8efa9ae30ec46ac4ca98926137263ac4e109ba124c22b46f78dee13720e0c523038131ae0d1826098d306641304c67a576247a20cc0cd018e0e321aec33b06ba050423584190a593176125809b04890e161c286c4989f032c1304c3d8bb211aa247c163091d2ea60d784b309f12c3e1f092f4932f1794982498195e63a3a42dc35707ee4eda27dc22b0c1a0c1a0e0c22720dd02b642d80ad076e260472e81c10a6a02b41db84fb19b603847de877502ae3ae41068f049303070405683b71302084c7824981876e02b40e084fb19b6055c4c086810d8e1c3c0e083b7076202b478d83b91e3e0e9478c8369041630f478b498183e6038403e485b815a0edc27d8cdb005607040f983b11e361a2c35d92b71cba0da41098f17238a3c120ffc05703fd13ee1db83b1015a0dd478d422190b6428a0e0c3b7076202b478d83b91e3e0e9478c837506d2336c78b80590382161c053871123ea4a0c1de848b1e3a117c1a7870b0cf2088405683b71e4500ce2168032838302b41db81c11de108862d78ba8838302b41db83b11e360da478b837519b6016401580e1038201e403b820302a2397402f8dea838302b41db83b11e360dd466d83691e2e016448b8eb90aae02440e08333005613ec5f783b91e3e0e9478c86810d8e19bc4cb9289044203fc12682e903da019c03181a7093605c248bc0e10056260227dc3b7076202b478d83b91e3e0e9478c837506d2336c78b802b01c2016462789171de213ec75c898183fa3b643ea44fb876e02b41d28f1907723c7c1d88f1b06ea336c0708c4f122e06642c580ab0aae13ec007801703da097c3c4898089f70edc05683a51e320ee478f83b11e360dd466d80e1189e245c1b48f1700b200ac2c580ab09f62c3c782820700f21a0c359930900be3972587c321049113ee05683b7074a3c641dc8f1f07623c6c1ba8cdb01c2313c48b8ef1012207041b48f170666016401584fb1bd6054403b86810d8e19bc94480ff25e60934249928320ea137426c8523229e2c3a48bc3691e2e0dd466d81970b16161c053871109324a0c1fb8f1d08d2117c48988c50b1a081c48b8f050cce0c843144c4f815a0edc1d88f1b06d23c5c1ba8cdb00b2038401583b91e3e0e9478c81f300f21a0434186c70ce21acc9848e5d041630f675c87d5187a029c7784c3d9ff6487c22f83bd23c63c720ffc1ff2341265e1d283b7015a3c6400b80a703da3bc412692888933160c24c838e931f005c1c5498981420f341c5498789324cda4c0d29b048d14360f7907500c6097a056c0ad07620ee41b78f2f233e37ba056c3b1015a0dbc61e40ad932e10941d889890892261c4c0803382a2040c19b803300b2117c4c7850d0a160d4c38786970d16002c09480ad00ed263e0a881030066016422f8407131e1c9a61ec3651e49265e84283b106de4994731498f8d2e1a2c09480b100ed26261d883b906de3cba4c3c36f1e5926061b9836f19c125fe249842092e70a5c15482ad1bd125ae4b58295054e3c524b5ce17051e37d2353c1390d4e0b5a30fc3110b8a187a0bfc161061e05fa247c1af09664df488b848e8fab093c94447718a7a164a30ec3190655021e30e89a1010e228c8768319127225cc829908902c20c2c4ce84c32159187692980868c3713c488743c7a1f205843a486f507ba1a8c07c80ab22e5021e1e3861b114618744d2899d010e032c12f821b036e437c4b9830d1272131487f90f902c20f7437a80f90d4602ac926461d92721cf437780870c36228c065825f0436269487c89888c3726941e3899d0cb606d487689730bf6187439e873f0dde18043af8939098a0c3c0b0917f02fa0a6430d461d878e267449c89a5098a41344d043c7878e25fc4d243c7878e228c4d289a10cb209ac4a5905306263fac1848973127225a413b917f0dde4d6a1e3c9a120a60c2404380cb04be086c86f8973134a24e44b590f91fb62c62043c7d70faa191432885a512fa26844c0899d130e0c240dd83c701964a7c189831912e6269449c85fb0cb225ac2c690c30c3a265c3b886ef21f245fc10d8277252e25a415f81e5227a1da40d390e9004e021c93f43c7914624e40d685a512fa02fc4c0899d0376261c27589a10c8a1654327826b065a0c4c18c894b059a25cc4d28feb0636)) (q (ReplayFast.packedGroup 6 0x44fa351c33b067e11a40d1833d2652193c1ed819d0c9212ac321923b004a0054240847f10f2214c4419059025a1fc43d7812301620dec69a45b786760cfc234819d067a4ca432484ab0346190c91d915f104621843e08859063a485c273885d20b21f943d081ab02c6202435345b5895a0ce419d833d067e0c243ed85b522be4ca4234923b0c9206742db84ab08ae208c43087c110b20b5c37486a30fca058c4e945b58fb61764410886110ae16d419d833f0f82485c42e92b30fca1e8409080b11a72117c69948218fb6176442b847b0f81207e10181f519891ffe0908dcc8ffb1fcc43881210fbd1fd67418e91073e35223f0c33b067e399422f8e5e8fbf0cec19f8df108be37b23edc425004a0ce400a833f0e2704b43b7469f8bb60b122e9c66b209516de0128015025516d60128015025911663358326878f082c0f743bb8a6e47320c4c33b067a06221a5c37b0e2e1c4c1dd418987ee4bf209ec13d0b6e009400a833b067e06dc876812b0696414c195866b03121fc43f685d322be11dc3f34189836e0cac32290bb043619ac32a905321da0f1c0c4888511064b8c3e543c786220c2c4224189a1da062442184830f7506260d781b70196493419c833f02c20f1c42a888b0fb222241f2818902424d4c84d434b836e006c28f834b22ea40540f79297046a3ffc1ba905086970054012812b0a5243b41418339067e0d2c3f8888b10861f5c0d581210d3e20bc13b87571bd612b422c85b48d3f145c19c80151fd61b244c0908f0b6b0cfc9b9916910c10d2e1848015004a04ac2ec81890fca12043d94189a6e643b40c4883509021eea0c4c529004a43b41418189069649ec3ec434b82c206ac0908df504ee208c41885fb0cae49520c4c529004a43b4141924d049a145c00a833b067e457c7f586c903122a1c0d581610bf6195c92a847b10ad062619c8981067636fc29485170a4a0cbc28f833d067e1f643de81890f86132c0938639162e0d2c9b48e3b1c5e16d429d86ae8bb30054012812b211d174e3f087f3178a1f7a2dbd25302790f063008c3882b7134492c413d91ca04f41e0815a88df25cc4b543c18ba614a4158802505020f043ed8517002a1b2401287b3210204ac2db43c1804a0ce400a833f07820b943f887b30256120422b87e4878342dc3f687b3090615ac3f8415b827a056a0bec2c103dd056e3d98529004a43b414187df23c61fc43ef833b067e457c23d87e6827b23942e984ad249a14a4012801506760cfc0d683c121da04f40ad828302561a7c3fa8821103e13ac05f830d02420c6c0b085fb02fa1a6c351867d0ef204dc09d9071104a20bc2ec846e8feb14a4012828306760cfc8af8feb23c642043fa80730ffa11ec3fb47f58a2e00543648025025614a414192c48d3f145c00a88311fd642043ff86c90b6d056e09e90ed0ba649340ad8855108a13ac8a4415b827206b4256833d067e366c41984eb017e0c4409082d122f2056c0b18839095617dc34f80b103011a7e34f86a30d321de40ac907100e6210c2b587f4a2f304e418e90db13a5366e0d684ad0ead04f62e9924d027a02fc3de413da1da174c256813d0f723fac84087bb02c21f6418785fb035a14a40128517002a0a0c09586c923c61f5c32b85c5258a03841b3413da49a365c876813d02c21eea6cbc4eb0f7904f6876831d035a1f643dd813d03261bd413b917e827b14a428b85250a3e0cec19f8137027a11a43e14837a5c220da1e0c021002a02e4472866706320cac0ca90ed0f36174c256924d06720cec19e833f07fa45e40588da71b02365c6cd858b0c4212ac1e0830b10650f060d6837b078221dc3a188748f370c6482945d38ba61ea482983090f5a49343cf90ed06321e3c3cd87b102c24a4432c92930f4249540d5878ca527133c86187a48ba71eb43c781af249a1e7c25685970cc20f9427c873f0e8a180494987af0cd649343cf84eb06760cfc876879b0f1a0c6c0b092910e9e173494a91f106561e5c0cb85d308de1e8a94ac30913a54a4e33084ad0f1e06bc926879f07ca13e43a2859709d60cec19f90ed0f360c6c948874f0ba2173c3cb915f0f454a4619e833f0bee17ec2fe87b10f4a199c18c934109554a2694488830cc2221a944c65d0cbe21fa93dcbc50f7149961ce8fb491cb008400a80b911c90ace18782b29b5f11e43d94d679ace36ba92cc33d067e47ea8bcc3ed07c62132472d24d06720cf4876863511ca219a8a4c7f30fb204e409082d12689239619e866706321874829819507fa452492c88e5107220cc8bc883c91cb0ce419e830b11c9496619e87e30fda45e43f450798cce0c549a090789a4b36bc0708d24a223431c888873a82ff02c40bf5255824e1724989524d8b4a0cec19e80d707b548ee2ec9328a4470cec19e85950b2e0f6c423480986760cf405e80bf1011485e2418479242e21842ec8856a42b0cec19f81390276485290bc4792652215a318c0d70c614856411915f10ad20264238631101147c61718326a3c70b8c2ed82c7032e405279bce3d1e6e0a647e651c99fba27ca8dfd2952599469e9499290a34316a43a4518f9d1e3d2c1508e22a313004400781709cff385473f82ad1f1146168c282a912d546168c28dc9052636da8c2c291055639aa8b9c6230c42194a3a6c74d09c1456e0db9014a25344a45284aa782d6) (ReplayFast.packedGroup 6 0x9419c833f25021dba099c13d247604ca09ec33b067a0cfc09e88570f824ca423483c3242a190c324864f033a065c0d1831d1fd2416425583db07ba1e8442c885f108e06c4404922306f61c4c89f81630cf904f609e886f0d461f5a09ec5290a2e149428f833b067a0cfc24087c3265211a41e185cd0c861924327819d032e068c18e87d31fd2416425583db0cba0f743c687c70f7a365c1bd80bf0b2e431c38c863f0bf21f642db867d04ea1232061c85d0e1221a491d888309021f2a00dc01b018604ee2ec8708818b092c12383130459030e00d80c18186030495982d507ba0fd4197813b09aa133c43380c50dd22142062c13d0f4a1eb43d8837b0b1a031209ec13d06f603140ad80b10fde16343f9415b86760cf419f8d9508be367209ec13d10ed04ee09d847509d212b419e833f10be0fe43d08847035a02c405f859708022164877815b106a218c18d816121b605fa200c16306f62da489f432f8186030495982d507ea0cf419f878d0f7a0cbc3e0859b02b61ecc3e380b108020dec6ce459b8f82005401287d306720cfc3ec88670b1a04b43b2432f8fa60cf426a84cf0f661f6443387c70162163495c40c386720cf4239847b0f82135426787d90f8e219c3e98da70b1a0fd4062837b0f7903063eb847510c21354267887911160ce419e8867110e369c2c683f5018a0dec4294035a42e217200dc33b0b364ca4327833d067e11a40d183db033a192425583c3063a04dc91d915f003612b4197833901864a2437385b50cee06ac352888310f2214c44383eb17520dec39e80350e620302352c1ab067a0cfc2558275065e0ce42418875109a21fc0b1837b07c2165c01a80c113861ce418186a525291b9e91d86e68187166c061867d2652190c19d833f08d2065c7f483dd0c9e0cf40d183db033a192425583c3063a173482c87e90fc61fbc3f9878f09ce0dec32c85970bf202fc3a7871b218d1c4e19d93290c9e0cf419f846903460f6c0ce864909562164423885f161e218a33ec4d50f6619f43f240c38b36006c13a848d0cfa4ca4321833b067e11a40cb8fe9033a0cf432484ab026e0f0c2568713018621dc82c87a5027b09a409e880e8e270cec994864f067a0cfc23481a307b6190c42890590dd31e7c134813d100d030e0d583dd063a0fec061467d884a1a8a246c33b2652193c19e833f08d2068c1ed819d0c9212ac1e1831d0b9a48ec2568025067200543eb87c70f7a1f4c32e8597266a1eec181830921861f6426a87130f81030e19c833d06f600d40b184e7065e030439a87390e321aac88580bf027a1e4a060c16303861cec2468637020e464489f87270182030c005467783860cbc19c833d0f961f5c3e387bd1b2e197c0d7816307be0dec5d480350e7a1cc433e848d0182030c083867723211b9e21286a30f9611f43eb45b58f6616d424187ec8b6b48ec3f8459b8b3621a42ec88570a52145c292851f0f8612044378133a56604cc3d1459b8bb2215c29485170a4a147c37342b9873e3dfa15bc66b0655006e15b801b05721f9a230cf8508523dda15cc01b057236bc3f642b985720fe43d940c586760cf419f80c487f311d43f242b986760cf419f84d5099e1fa43f987b308f61fc495982d507ea1fbc43387e30b1a0dec062cfbb08be3eaa00dc01b05720fe200dc46100360fe423d8473062204f428183dd07f60fd43e084ad09aa133c40e87b110aa21ec0d681630189118600d83f908ee11ec3e543f980360adc29485170a4a147c1fc886909061f0a1fcc5290a2e149428f83f910e2135442b84810f850fe619c833d0c2604cc3d1886707f6369a099c86b04d204f4406401b856e16d4374813310de19a400d885709aa133c438886506220fe442490c310d50fe692683f9101a1e8c134886a803714a4012801b0a2e149428f8015084a04f4406905705ca0b8c3e1812d0fee07bc41282810ffd04ce37485b5057211842948025002a415c099859b05020b8c3eb847510c1166e3ef82a70fc1118615c86e9056e16d426a9057062214a4012801511160b8c3ec812b05021ff215cc5b50572166c23046e9856e176437487098e12217438bd2170f811c2623884750f951ba629485170a4a147c42b88690dcf11fc3e1459b873e0ce419d833f1ee2117c7b5446186760cfc6bf845f1b0505ee058817a85ab0ce419d83770ad6420215cc33b067a0cfc7bc845f1ef503161bd831f221a166c0628717227e1ccc230848c856f16d419d833d067e4ca4234923b0b9a190c324864f026e06740cb81a309560f6c16a83c3056e1ba415c87d710f2214c3f881ab02c646cc09e8818857316d482984ad05710f0e19d833f2652190c91d915f0f7220bc241882920b220b43cb8269027a200a16ac2cd06510ae615c833b067e11a40d1833d2652193c1ed819d0c9212ac8af84830fda20a443a884d0356058c18e82d709ce1a9c37480bf018a1be43d4881321e6437c41e42b986760cfc23481a3067a4ca432783db033a192425581370b9a48ec8af845d0f8e1ee43eb87bd0f661f2c1ef81af02c6197c1bd84f90f7e1d0439e86370dce1c5493b82b9221a0f0c16a87088b6f0cec19f846903460cf4994864f07b6067432484ab032e04dc321923b22be16dc35187c70f721f5c3de831d08fa1f2c7f490590fa61ecc1ee878d0b2e058c1bd81ad017e))) (q (q (ReplayFast.packedGroup 6 0x2d0c1b787c7188e13dc3e98b990f5e312c22f8ad907c22c1a3ebc39b07420e8c3eb8c2d16ca090411f8c0f176e0aa461847d78f860dbc3e3839507462dc4323819b04820caa3e1d2030f851f4e27684f302a2258a3e7c23f17751ca602c87288f9730944cc8bee8f930ecc1d08c1e8f8f1f1c1d683a1188d1f1e629839518c11f0e27784f320561f0c3e383ad07720dbc5b847c78f862dec1d7836f18c11f0e3e18c2d07722d923e1c3b3076a2dea3e0c4c313d51efe06683f721991ef69cf82ad1be51eee0078ff88f7300fc88f46f389ea1bca3dbc7b712aa120c54147b788fa11fc4af47b5a112413451f847f12951ece3d9897d08ee25da3d9c47924391ca622f81510206121c39486710e4246f23cec5410f391ec60818431080d1ebe22690a48efb1df40a084688f5b35146bd82971ac11eae1568de6803f0c0400f831916211ea6204846880d3239c7ec88f280cb01a403247a78ace158c29647a585060a1a3d1ce810532396a3d0c0d5004d098e2fd8262826b102456084d3026912460b181af09211e7e1f492d68f3b084c81e477d88ce453c2ee82808e6717e41a9834f0a960efc3be873321891e66085812a8f2f133c2808197158104c6027810f089a04c23cac5850a591e4e01691aa802b005485642ef802a0bba3c8c0152295070600a81c086ff00541bf478f802a4eea3c6c01512311e1600a93b482db00540b645d7802a175a3c0c01524a11de600a92668ecb0054802415f802a057a0f1c01503c5168e00a85a28eb300548744757802a41ba39ac0150eb11c9e00a90468bff00542ff4719802a3f8230cc0150f09165e00a8fe2804f0054013452d802a14b2010c4b50b2e163432c85f900421de430c45219a52355228cc52b0a32149c290886c8d9b072c0e281c70d9a394414a8ebe8d9b072c0e281c7055a1b3236ac1cb038a071c36a8db28e2f0e941db8ecc8a2f145428b471386124612384c3dd0f011be601e91e88dd319ac8f843858b3a0e12022c04517351b9e0228c208d4b01145a246a3808a316a33ec04517e519de0228c008ce701145de463f808a2dba31ec04518bd17660228c448b6f011462c45b5808a318a2cdc045186d14a600a824d03424282292c30f0f6d0d2618583488a3f14ac9bd45178a3a4db226ac3411d5d134657793b6891b0fb498341e1863a0782036c0d500d9114e81492de884f3c840568d628803033436243d18cca4402194c04518210b0e16282c30c86065c19443c385ca1162131c16124a906860d081c703924a5c131433f8c8a4452183c25b05d719140cc832c84c70bac0d08263067e0ff2175c1a105d60f4499283c3060e0f9c3d543d18396008c0e280130256498a183c263109d0bae19f81a104c6212c1e887f910fa165c27581cb038e0724992918d04b61e9c1e1864f0c8a192c05d819f0332276c183882710760c74195917506121f2444081b10cba18f413b8ef305d61a9a1e8c1a104c64c9420083d107861eac1f3884e87a3072c0d0918d0c9607240e3825b033e0c1c32789db264a07cc0e2801321520f4413587990f2a09dc40f8e6287a3072c3d5883f10560f443e7440183424c9419f887d04d61e9a1fcc16105690f4613b807319c10f0e19f81a104c60f441e187a687a30cfc0d0826307e20fa442543c387ca1e72131c0d70b4a098a19fc1c9038e068412d918d03321914992801f0a020cfc26a8b10867f068499281c703924634322825b0332140400f833f09a22c4219fc1a1264a071c0e4918d0c8a096c0cc8501003e137c9c081c503921894121433d86f64442197cf871cfa0a5c78842ff898a49ba0d0c81503420cf433081bb102106860d088050fba058417f881b24a61e44197833d03760ad4408433d85fe030c40d42ff8fba1ed40d5833d1002068440282ff0ead0c060e281c90602007c121433d8f6a072c0e3899710160cf4171847b102d0cf60e581c706770b14161864307a10cbe0d0880506161f72180c1c50392494c439824482b306c4039815885ff12b42628693102106863ee81a102421ed20d0c1cb03920c4c18082ff032a067c0d0833b10360cbc3ee83111c2d0cee0098724867307e467f432f8fba0c440e58023038a004c3da812b024225cc6dd431b835613140a9915885ab155c107907c84e3005499f418b813a438a0c4c0590a9e07f4138417f807641741a140e9835e130c1f680b101d1056e1f783e1112d04f6172897482771924315413386b602e2096cfbf21223e5c1d28d92824719cc03d40358cce4a7a012cdb51bba0a5c6f240218e361be41f0837b0316431200dc30f213d00560128339002a0cfc00d80210fb6114c38b402186760cfc0108469032e006c99486430a0248ec0128339002a1f2c441848108a600d2061c6670c39008600d80250672005419f845300421f9c292851f0a2e14a43e1801b004a0ce400a833f10ae04b40918e371c3e109c70e402180364dc434987088037030c00d813b0265006e99486430036008400a80b920b24ca4324833d067e0cec234819d0956009419c84d91fe2115a099c133063204cc333801b0042005482580b88267006c0108015017221c406188690fce0cf419f8189109213741ef90ef106d030e00d8021002a19b482c80b881833a6421d84291ec5006e060801b0bb204f438b40c18bb2030c0608132827b) (ReplayFast.packedGroup 6 0x4143239221001619440d2822f0426150411e823b04be1b2400690a717b62f4c1db8b5a820b075c0d2865104c2191c005837d03d6191c005879d03fa4884184819b02a20414323800b0f3a4884083822f0426250c49e8457049e26645f0437d86fa002c92e864700161e7408384f70e3e13b427884ef166640d49c4437d8c8e002c0f5c21303a90416323800b0f3a041c27884ef020a2fec81a908a820b191c910830900161e740cd81070866111c3e5400b8cf60f9400581eb0fa604145e68bb9165a2e04215815106d20d945df8457242504160f5800b07ca19ec27684f109e604141be90a306d20d94202876f08ae01a42b59213145e05443ee437d972a0ab462141eb8016474c0f587e7177107ae1f2800b23a61f0400584f70e3e04bc227842523a6191c08387e717e2306c3e3837d17a9002e1f2867b0c8e041c27b871f03d6002c5fa87d3169204bc8e9844f084a30943e38bd706fb07e487a410596a60ab4595400b80161f6433d83e503d60414323810709ee1c7c1be812f23a6113c5f787c717a50df600587d90cf60f940f5810508be191c326842906de10141be83bf069e015402c83e686fb191c27784f306fa0ab45c18b99131e1f1a1bec4ef09e60df44c78c56885330c41568b90880b1fc45ce410588be13dc38f84ed09e213bc1a08429020a115c034856b146e419c135890724a6136a082c429007a45ac37e87210fb2117c3238107023a474c1be85af080e03fc7f8810516660f9e3e387da820b117c214803d22d61bf439085af080e001c1a7810508061c0439687510e0a1a2c3ec853b24420c24323810709da13c41f38155080a1f1c59284910b8a120c18c8b0a89230d4c2a6854b09ee138c248440586a615342a584f709c62c8c5ad8405092312142e585f90cb61d2c3999144880b488427b871f09da13c42e28483161618941db8bda87cf117c27684f1131624c403b906d07ce17ac89e437d8c8e041c5fd87c717bd002e0f583e50ce21bf4005812f0b6210948f3400b8e161cb433c870f0d161a5c22f81eb037a0ccc1f284f709da13c4279864d0a922eac5a98103085a0544016812900b2002c2038405131625dc03b906d06fa16cc1f3865f09211526385867908be48843238651034a0ab429c85af08562cac20380ff0a922e0c15d820d04fa491483a4549805e1c3c35d85488b631c3c35d8647020e13dc38f812f23a6113c6188b3b17de14e401787c717a615260fc81ce83d719ec27b871f179a16c45e1845f08561ec45db81eb0e1619e42038103233e2e020f5c3e5165a016433d8bc308be041c5d792210c8e19440d287d906a62eb42a482bb041a1f1c0f58019263e097a3d8c3e5165a19ec5e1845f020e2ebc5e685b10c8e4a3c37e86710e421f643d88bad1702474c3e347c18fce2cfa1f2c7c107ca191c3e7864d0fa62eac5c0842b06da1f245ca8b8300b6153c1b98b91007a4a9c8b547cf8cf6041c27b871f008204bc095922f084a113c07f8bfb175e2fd45f785af0a72476a3e0c67b020e1f04020922f06da1f3a3e0c3e50fa6117c1b68b9487cb19ec08e87c106da0dcc22b83e508be310c1568bb887cb19ec3e0842d09da13c42798ad315d60dd43f883e515d91fc663282ad177d1fb692087d88faf10a487a47c980c21f1a03dc02f00ae07e403d47c7841a47fa33dc4f70e3e0ffc90387d2820f1fb4083829305220a3c3e48baa820f041c14c8c17020e0a643f68c0b0cf6041a3e1d0330f2519ee14c82750cf6084c11d81d5047a2dfc3e183b7186119ee08e82750c990cde44f889b08ee228a083c2750fda1f5c0838b8b033619320e1c20321e9066e32881a503364974109822f165608ec3f8825f170a2d5c07a824f03fa038445d410783861fb427b871f240e1f1c3f98c0317620cdc083925d047a1fa459b823b045e301c5e78b5f17c6015c01580910cf61f523f9c7ed09ee1c7c3e387c9240e1e745e1842b0fe62d64097844f176e14dc01b91d30fce1fe45dc47f38f3a13dc38f87f3179213bc279812f089e2edc1ce902b17751f26605879d17991f1e27b871f240e09d414b87c7025e10942278c310a7600f43fb87c91fe200643f38c430ff3407451e47f789ee1c7c2278c3109da13bc26e8625076e31ea3f9c4f70e3e13b4277922c8faf1fb45fe8b8d0fae1e745d947f18a8219440d28b83171a082c2ab822f0d92097c00681ec8fdf010491747ed859a191e323819b06591fa62a0820b20791f9e27884f30fc50f1e2ab83c68fcb07f495147e38aaa0d823f0c45f0fb246e48c847df808204aa3ebc7d7182e0a3c5fd47dd970607e459547db96622d243ecc45f1ff51f5e14b82a917d11f4e27784f10c9a40d43e08ba08b6316bc2d88bc313322eba3e7cbf508be2fc23e4cb7f052e2d723e3cc6f052e2fd23e1cbf7053231ea3e0cc6f055a2f0a326c64d17562e0414b8b868c9b492c5fd8295179913de27684f30f861f5c27b87c9183e314c1d383b5188e2db41fe836906ea036c61a8b4300b200c421a864d1732054403b868b0e0a45ac3e7464d8f861f5c27b8c1f076a2db43e48c53095a193432387c12416148c8e787708f831f5c3e184f7183e0e9c6238369186a312c22f87c10fae1f0c27684f7183e0e9c6238369186a312c22f84f109de2c0c25b89ea89ef1f5c3e184ed09e213cc1b28373186a)) (q (ReplayFast.packedGroup 6 0x1b3436a4b11a64a007a585c4930892144c1c7801d0a2a10820c3c1ab030d1a9e2bd8978863b0c74353461f8cae187a357c3350d5d15de187913089ef15dc27b49eba28627ac4f14b09854e46d2583cb0707523f4a583cf5507263d6a13dc09b046a470c013816782ce09ea42cc43510b1206640c8e3890b310ec42c4b03874e3cda57dc03f011b41ec0464a3f8f9e461a372ca3f0dc920fe0d5883e95f30aa41498e6695df34641018ea495a70b1c99c8718917712ac254844909c121161ca8fb51b4a0e7c7cd4395872a2112445c247156e08b226ac88b15a622ec0fe84d4911734447be81fd11152bb667682031ce52bae22a834695a73fdc1cb820303ea333255bc24705ea092a559c711048d2a1e1ef87b2940339cc87a8f4290032004270499d88f62c2a399c4ab08921cca4b7c8e714020ebc6b64803933a25bc401899e898f27ac4fd84c713c5299e1ce8f5284f70c0413d830494bb222c7724a3f840223ca040c0810eb128be67483b719e128064738f4693f335dc1cc8f5293d713242668afa93af285c52a8a53178a289a4e7c9fb139e2f144eb4983926a267c8a089828bdf2a5c5328a95178a29c2181c6570b8a17ba13dc22b04f60c0a4edc5230b0a274e44084329387165c2354117816e02d42cb8835273211a408b87589333246489a845a931f262c645839d1921262e1db839f1a25028e051822c86bb008c1ae49438d3a091a422c94320ca21122f0c5e1086525f64b98cb503fa39124bbd2c503fa080c721497383ea080c1008cc692d70be413f40a5814a0e2a3d8c7b10a5921a64348cd103ea32fa3d1c7a31cf5259e17c854892cb180c219449d8c9212724a2c9970ac2457a4a1cf9b20ca363a49ec4af098626ca435c4c110d524c60a481a691e72ddc4798d46872b0ebc1ca83a71b11246622d880188ae125c26e405d80ba200225dc4c3097626ba488ca4b096e26d2435c4cd136905060a0886a91e72ddc87d48e795f23d641d58d7691cb11c4089845691773ab476944d589aa3422445cecf073a3b6a444c38d1b4d221e6a78d430fc23502442c5231101220e9308a5c9103154c2f3487fa6ea07c2401cbc512c91f3e40187cf054638d243dc1b1116521e643c828d054a37ba43cce3505163cca43bc1a31fce098243ac45b00d121c62ef82ca90df08ec10c486d85a22aca421c84305ba299a421c84312bd214e429821890d710342344869840607f472646f1a46a0d748c5460d8de21372304c60d0c121e9a433c08121c121964ad92b51529218e32f8657163921864b389a313422f144b8485f8a6e14ec55b8eb290bb115c3b782f090b3206471f485792b6120454a48559b7e260495492c490a7155c287485180a6057a427c26f08ad21360878ff09093193c32285f4908f3f7c7f7449d8b121e1217ec2fd093a4622422c3931b3d210e169894e8293005c0a4483f82424cc241ec7b714fd20ee4fa92d4907327d44e284cd152d20de03381e8906b03cc07681a69067018c0f748319cee396414c8db8905f0954165482d858210ca415d0010ef9186e2bc86090a59178630d85e10a5920a644f890908ea2442413c47905e12096487890d11c62f144784823a176191494f46dd8f1e1b72218c431088e36aa410cd311a7e10bc69c481fa74638b240ecd311a7a0e7469a4445903a110c2228f4a903b3d1c2238f668883110470144bd940212f44fc481b921a120c4844819887a10fc21c8fa68bbf178c2ef852c866f46dc19b481587d6205240bc583086520561f692c29027186c8434811a60226120a4c01d0291203e9818f8105e1203619283271017066488248098e22369a2afc0a523ed05f62af817c8c53198c31448078e064a1a402c20d212905fe21e8151250e05fc38280070209200e3e78dc2900305240d347ff9e7a0ab46fb427b84f614b23d1c7a31f051ff689990ce8ff3175c24847f78cce31a23f9c3db07f903e60db80f88fe34d3c3bc47e7854a3a023eec10d004d0d9e0b185f906cd04963ee8125024e22323eec899024222ba39ac78f0e69128e3c784a28fb709a420b47d382e2069a3e7c2a1054a3aa23e5c7cb1c02112470147cb889e11347af47c98a6a14e472047c1a30247023dcc59708d11ec680883908f470ab4707479589da0a0239ac58307211cce3c784a88207117c08185af23761f62393c53d232d1c9627f84fd032e460a38fc46f0f4636ea305c3810c164f0c1ed470d85ea1e1a033c06700c6069a2dfc1190b7e47ba379c5371dd11a5e02083e68cf7181418a862a8ca70e341c58583094d194639a87708c9b478c27984ed0f2905ae2f2814725a23f94013815f02d6069a032c06502ae05446dc4065996a054c64a400b80160192323c00b0f7117ae005912a8b67002c89245b1801645ca2a6c00b1699152e0058b088a93002c92d409980160262137c00b04dd143e0058fd689ef002c98544f380164dda278c00b24f913be005927889db002c88341138016044a271c00b22110176005805c89b7002c821449180161c9a238c00b0e1910ce0058652834f002c0d34429885210cc51d8479146d10ce23f901a8853250c4a28471128d10162eb85f487cf002c392406180c2083c85343e58de63b721bec3f11461075e2a7850e834b058c89e419b86ee15542b641078a2a15b2082c68b0f25002e323800b03d6) (ReplayFast.packedGroup 6 0x14b25dbc45708b6118c3a649f993f23d62286c5570a192ece00b801923fa002a5d8c01702e2019a5d7c5df05892eb60188076975700c401d8c9c933b10ec21e8e068777267458f437d80b20eea169c37d12960b4c49f437d85ba0df25d2cf5d052e39ca200c3f708012cce03390a68fff1ffc736496f82220a0a167c2d905b60b3a473c96f11ce3d0a42cc78107a500960128b33052a0ab477a481990b220623b6c2a9257d1c263b683958e120e525c1c3ab0726368a486c3ef26192116483889908f624321cacba51f4a0ec46c74081872a21140408b82974316cc3b84b9d9ac60a5c6c94b919f520a5c7904b8b9b624b9c6a94b878e3e3a2a5bbc3e115a92bee13787a6955b3e7c3ddc2971e351c7e7d382971e3d1c4e751842f1d511b3614b84268d2f1a5c15486a7851e3c8a34bce8f05263972323c43b08563dc2238c7130e3d10a69658aac85ab3db47b783991af902362d293a481030ed48a9405d88b61a9c22b40438086020400f86970102007c021837513da4acc07580ef060209040e58023038a071c1b9860d24a6017427092630342072c0e281c90d9a260412783a9074e3bfa02ec45b08ae246426e840900b90206021803f011a1eec021836d06e6191c57d808108e2044c47283870ede0dd4988842922b6010c01f82d5215208d42e947bb970e0dd42818043007e2ddc3dd836d00d2453c8b1864305ce0cb23ddc0b50f752bee57d804296ef2ddc5c3c043007e0236077808c96ef010c01f83730c8e2394040808c8c8f067c07586468d2f03ac077869696b71e3c25342218442158253ec283269e1522021c375008510a62148a1b04ce0bc453f847914f92d5e3db85ee96771b5c1364ab39566251a599ce531cad2ace559892a964b2cc478b848315672504970894c903b207440fc81f074a0edc70c4a1b9676419a4bfc319049525a68a7833714663bc2431cdc11d420a6473047d3a506148c4bf4115a56201a2088c1150222069a353c49708450e3e40b838e859f0b3c4b4437d85b20b4450d40f986420c4c3e9404386e61a9c07c80c717160df443180430d4e41441be8b5b01f11a9e1be80430f7649741b686a68b0715fc2c184db14852ab67438aad1a991f7e117880c8efb0494135880e8d4f2acc5c8404386fa15ec5ab8b250d4e0b3490280430fbe28fa353c37d0af62d5c9028043164a1a9c73987df1bfe0ab47ae46a78f76007c1be857b240a0db429e8503170e1dc45bb8fbd21660c6417186a704860d14800877d16652e1e16a82e321292ace8998ab280870dcc0214b5b818e2e42021c043173a2e1c9ab8a4316b52e1e5ce837d008649745d0836d0f76140c0c68b8703f6080489991a700c2393a5cec37d00862e725d0d243173b25d43934b9b90924cca5ccd11712912e561f68af69723091c2c380c492cb199c4b2404386e6010c1be8b9125164d1c0db80f90f8a031c20c93790b06136a5c8c04305c619ac281837d003e1eec7d18b87169a42cc2f885670ac6205c296838f12f2181c062877106320cac31581972506063c599c76f16651a9e59287bb0fbe1a9a021c37d17224a2c9a381b701f21f1406384190e2247dc2898043048d2e46173850316d20db48a74b8d8626470240bc57f102d1b963ca827d0dca0a02599c4291666419a5c5c0cd01f12e1e38891f7048d1cde9bc8736883b124c20e4b85884a43d25c1cd8b07463e420c6c18d07da0fac46542eb87aa0bac1e94b8185260aa4731437d86e60df25bdc5f1048e0c4c4cbd38b166d0df66d3837d132e14f49ab84f716a5265e1b9899696a7494c2c9499786fa290c6d388b1a4a61dc23f2c10d116105ae0b581cb132d0df61b9850306f91b96876934e86fb0df46d3461d87aa0f4c899819903461a72306c66b0bb61f92237c60d08ad0df67d1836d16f6159c2378b250fbe0df2237c3d30c8a18721bec66b16fe11bc372884906fa1e54931446f803e2dfc47985670ac613dc5a987710ff20c649a790ed04fa11ba30ec3d507a6066430e86e096ff176c33582e30be92dee7d187bb003e369c29e909516ef290c083900315461de4333831909de090c634860504592dc655b828296df0b641784b6d8bb616ca5b4c33707de264a5b2ced30e2f1c5c6ac4b5f89c2451c26e4b5d8cc610125add13b01f10d167de834496b34bdc0344b57883203e25a9c4f70f4d1cde39b8432969b47248994b49a0ee1dba5a2d379093210ca5a1c3a51c91079e11381e6967f44cc3884b3b9676425c4cd4b3b88ea3d1259bc433189e0bea1a2d1f5068a4702596c64f0c9617043c041078a3a041a4f0c2430afa1dc2497c9e313c211e4497479f965a1e7a501c26914052a6e54d826704d62382599c26704d6235254dc92704ca2a6a598c9b914a6296c3a48a2a965b2cb4133826b11bd2cb654c8265124928ce13589928f3f3b6452b437da5b228cc96c879f06f9079e0f3852c9657148c6144b25802241fa591c45b08ae133c2114b178afa4bba4b5c96b162e3a2c1d18d46962f0e6c1cf8d5092d7352c74283b51d39218e1c6851300851f9617190e48f23015c3f24263861a098a00acb1100290e561ee83948ca315e43284757a31a1e420e0c513038115de26685768a2f148c28b41e39622078a36acb110ead16f62de896a8c171974431459d8b3a182a33dc6670cf50fa61f4909c8d9b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165615c83571029156e43292cf12ae257a1e7c06d079e13da25ec1fd03ea32f21e7c2e500da084c1708771165615f4121831304fe13841e784e1025e450c4f584bd0902260a1e7c12f258a359c07088ec85ab470430e42b9965622045d0422b8be617c45d0418f93c201b618c866706560654036823920e6413c8ee823f033208ac15c82e3031d0ae629e9003266615542a9837712ca301c1fe422b8632199c1958195047241cc82791dd047e0b840c7d15704fa11c2036c22b00da199c18c8c1f0aaa0cac29e8c13031e04ec4b2867b0332413c1bb83fd188e0f6c6188b6a831f14f484a86510df501b611583190cce0cac0cc819703520c04827858f0a7a162c256862109de400c3fc82e30b2a01b41198789001a07bc12d85a7031e0b540c683cf186e0fac15c42d58bc20b541e7c26504d63b4432342d5986e1d0c15cd355114101b629e822b0cce188427790030b1e0c6418087f9048601b41bb8c21045614f4333862109de01b480182e30632090c629858f06021fe417785ad0be217a4256832b0352413c309858b05aa156c1e7907921ee43bc15c84d88ab7090c2d6830113e6089440a855b04d60ae40978a1b00a61bc22adc5ad0ab60ae621282b88ab704bc0928c431c350b561bb8595031a0b5436f85e085ab43b4627406d8456199c31084ef20060b8c18c824318a614f42c783010ff2165417785ad0bd212b41958199032e06a482786130b160f741fe929b13e6063c03683cf20f22a9c0b390f7004e43bc01484d9084a178416a855b0ec20aa481c8cb88ab74c642ad45e1a2522e643a1905a879f472c007801d04fa04ac238422b85ca0834109822b0aca0c643338c1e84570c6418086670c4213bc177853d04860cac0cc8197032a413c2c78c6106ee318c2f08c5723820f3c11545e189de0c0429e87f10bc208ac50187e298c70ddc4f9881518c64b1c3f191d30ed9318e097876c98c30ff41b489f302f20c041158c4698bf468c22d4c5b8fe216c262cd0a7001a1e22623c9f30486472c6258c4698af05e43624c53a0ea095c26d4c4f8eda45444b64c4b9e324702623c09f07b500862e28020963f45344dc48f9965609fc96289810d2612b447680e10a4243d421d843d1a7d23b661c8125163e055445b892911f22b744764c45916e24a497088f891d330e424188e8986b23a44904b1f904a120461c44cb8a52096a148c2911c1e3e0c14c8f0e897f09ac61a44bd897a12fc2658b1e988734dc1cf8e289407005c8e548f594062862474c92311d22f1447a4c399126228c44a8bc5114930de46d8267123d30d64e38265136d30c600786c892af11dc24189568c8f09ac1328a9288c3191c2304c2da05e0982590ccab01c234ea218cb2101c210c2614d02923ea18c2612c03100763252610c3cf0e21301e8d283da97073fc48ab8109021620d258ed029252e0ff206ac3d507a6035469048ff81c23552148c2911bde0aac799429185220a4c71a4815902a23fa486c2ef0bfe17023b1c25d0daa096c327864b0a5204343b140a1814247da186c3110619156e5dc8e8e80c715840f4855b00c60f6a186c30d135523fe48688ff07c24b0a3a7c5990e9d1e8649183ef16390ce606887a085ab0b5473c87611d010b5616a87611d8e07e467a42d586723b2a15cc8f323da0ae447991ed18420aa45c18c0685730b543b082b89843308475487611d0d30861548d1d03f23b9a1accc13183e25941ac83d307b203445b54911927a244209dc64302751e8e7cf8ea90fae3f0a222d24f088911ae3d1846a93df3cac1cf8d6a85730ae46c34761a50a14dc3b0496d93de25b2308c2a70552388a2ddc6210b761842608ce871d9e07e46824c0b8152165a357c54f0d5d2ee65dc8d54886b302c21a832e8eff02c43bf4c0b9822302a60fc3010b22306e2ff862a982f39e478682971eed1c6638c82ca8d4f00648f94435886a10dc3538e8e982310d421b8f76981f3fb40344c0b9f0e10ec7b94c079d1e342c0fc8ed495f344e41fe432f95f20cba563cac724e61e1a601c27f269e17aa5dcc39f1d4113de27b87709703115c800847093df2e044f74af995f23ac41478f388f47192432785e081032dac26c80808edb1e8c3b68ea90556370a410c78f095510c641084311b1a364a271cf43085e3d5a115c4e304562ee2600c03b0062327a5dcc4e317712ff6086854897f73d746bd83ab1e95036600c80d902212fde50b82d1128d11161e681a6868b334c1278cd6814f029c1a24441888a37e42208e0697e728bc6414bb7919a0b744474a6797e6299c1da83b71ec9299e6bc83b31aed26964d28bf70766299a4d2cf491eca0e6c7aa499f835a227a169c1b5035e2232167c2cf05a526464c8899f08ee2692232c45708ca2eda5fbcf4707423d025fac09901712fce7a48f47077235b25f8ccf3055a32725f7ce5d051a3a3a5f4cbe905460a346594be999ca0a246614be39e0a39bc14b8f4a845708ac2964be183f6081c6654bdf8402081c65e4bdb80921e225ebd1d30f052f567f88b7097a70ee46b94bcf9ea23d6c1d08f58960f2c1c7a492311e852ec600c8bb0979b0e947a84bc999da05446ff4bc3a37e0a8c0964bbf82220a025d2cba51e0d2ef67d7845f1f811fce1b487f292fb1e0c4b9c97d12e632c20c8d06303212eee29f90948bbf177c1644bb9a206) (ReplayFast.packedGroup 6 0x1a496491390c3a09a45ab45bb802a21641b78237062642dc22b845b0b7631d41fe8999205217323eecf4b052e3c122c8c4e509d213ac56c430d802a0c640218591216e00542c8830d0fba2a8c29e818d0ee21b8411e83130cd62acc5b685eb174a055c5f447dd861a14f42c88015047a25cc331919701aa2052331cbdf15d90c362c890b7154614f42c88b2b232e0c340cc91668c5713342924591802a0c6427b458f9166130445c44b59a3a03846d4446f83aa01b2235d123210a090a1f7c37504310656435819513750c1623589f513f612d44f842d388de1382051c93522ba24e204fc22d0146027c49841958986295200ac015003e0fbc3ff858f0b22198c13887dd0bae1e9c20285630c5615ac03682d306de134c374832b06ca11240ea81950332170441491f507aa0c12414c24322fa477a3ffc56b09ee11621f7c4590ffe198c3cd806d06564294842836f032e0d9403f8a1b0eda0fbc1f588288fff15ac22c806d2246075458b82428fcf1f8c1bb419d833a11a2394c42d0e51118e83d846288d7130c23547dd8cca436236ac6410da916ee2bc85ba862b0c5476b41c1962207023d2c1cb0fb909ee0e4827a8de31454378464d8cd6193224ec64f09391cce3c787328ef316044ed436789720d9a36ac64b12cd0a1e054922f050d19ee1938fd5064916567ed917e8a5343b43cf419d833a068c60544e390864b6c13492dc861b007c3bc87f282a7054c0ab8ca685a7150c85c8c1a836706cc169430587fa2192148c5290503168c12f41d39402138c7ae40a981520a040e987e71b75074e14f829d1b9102a63ff8b091cee0aac6dc4015802a02a4551413b861a28b418589ba8153414c09d8974802b005410980a882cf27d42ca89328153414c00a813b00da150c2c98b2b221e0b842bc8167028211c200ac325032a0c9c320867b04660c149cb81d3232e074411f80150c8a066482980a90daa1fcc36282908dab2cac88781670506211c2e640a9864a06640ca80a9064e190c00f812b021e270c2e6467ba72e27849cb8b2b064e1904192819523ba08e418287a4802b4e5c595910f064a06642b480148c370da41ed45e7a12a041c36a45b3a12a25ca2d8c5650a59157630d830486b30ff440a8a3e85030a8414d82a31c2d079e23881678502059c13f413b80da07ac0f3881502760b9c89c8b688223044413e413b8cce050417080c3032e06640f383dd102a04ec238835908e242f40bc85b10aba0f621acd0ed0b4a17aa0f3c14100da0dbc3b6413b8276199c1ee8359102905060f3832300da150c18c85930b662cac88785c3009e04ac0a082e1154505062f38365028116564e7846b899a16520f3c06d009e079c8ee812a83cf01b42a1804f245e04ac00e810903ce164c2be879d0485079e036921b0d261ebc00f85430b1e04ec60986670cf62434235832b0a3a06640f3825f0b99079e1958199045a078c63481e705cd23a607380e3110f31fc63e82ad1925220612b90a6852320541484865902a1db242cc36f00d918c64da89b908ee26c2031cfdd0c62018a06ac3d70ac2035241dc83908f620ec1f783e315cd20ee49283e1120520e641c83ef07c62b6a41cc91307c223f2392c80b08921c92405c46708d2190c64d47f98276243227fc10f0f7113f627e880b09fd01b603687f5842e010a3f8c01f1656465c42c88148f4700443d0d1ef0a3a47ca3b3c31302cd0af615e82f908651d563d083eb07da249a3a1c33907b11c7e70482ad1eed1bee05382428dbf2ab4743416d82da2082328c225099515762ae91128b9b156c19b8269132511ce75490f51f3d0dfe19c837f07a9118e00f91dd06fd022e045804288472a6c5078a5904d2233a181c8bd117e2f1446742b988a2317c211422b81c2329a036c06d04560ae412090be8573414c036422b860608ac03682b90482414a15cc06d06062a8c109820d03e60b8482985030d260ae418983690e4e2cac22e827f08e6173447c836913024c8c87a84630a42038461c45cd884a23e2239c45d025e109422584730b9a43d45ce45cd910e1fd2239c4730b9a39743fa8e470fc23a222e6d25f0c1603842e6460b9a160a5c66d45cd80b24e4c9c6854b8a0a4a943404473a1ea0e7c3fa8e611d361f8472444639f9e43d45dc87f5250a1bf43388ffb215d0f3e0fe8ca086071e6c036418f88e6226a036c06d031e0c0c27b82e104821dc48258643036e2cac180910f016e08e411f83cf223a4d241bb9103203209fc2a58470879f090411f80ed17062efc2384303831e01b4181433f84b60cfc12e4303848208fc59591dd09ee455c170828108e1063e0c780fd07ba49fc9508fff00da14f42c582cd06d213dc3b8919703e60b8417282130af215f415c824308da11a418985cd2002439c26e83cf084a118c4fa8839126620ec4e785990c1616ac3aa87670606165625b8b1488c72e1c87a896a879f04bc40c896b21ea2bca0c7c06d045601b40c7821309ed063e036818f09ed0ae63b882b90afa0c8c121418f841a0b840f983cf084a01b40c7823706260c8c231837707ba14f43b88b2b232e1b8415c83fd163a15e413f83db033e439c30e84dd12d643d438f883904d220ea231c18f06d20c8c18982e103e60f3c212806d0a7a2cac8cb8ba10572165413f84630f4623cc87a87ba8c3b23a42f0cc451241)) (q (ReplayFast.packedGroup 6 0x494c2b189f5203218ba2dccf2d128a0b9a2bcc4d1036e0f9c18085a709ea13440db80c70192032c0af87a5021e0cac335857905cd169e15b8693023a06dc4a385a714a619ac19589b50b72494c52a45b983560b8c50b84cd15ba0c4c51345a789a217a417385e9036e04ac1f3922f021e032c2bcc9451de1146602180fa865f0cbc33092fe865f294432e8a52856f13440db812f0086113c8e983e7019a0adc07685790fcd0ade2688ff3160a0adc1718518856f134415b812b025e0b9c02181b711660f9c06680cb02164894227832300da158c3ce85f1065e091a15bc1b7056e13445828fed05c6414c77842b7856e0b9a2bcc4d1160a3fb41738f1d025513460db85790cd60cac0208501008e0b8c45984d11ffe01340078b7a8af314042688041008e3ffc026800f0abb290c06245199fda3bc2280c041014d1346027806c89473b3c6b88ed2892b14e429d8f4a865f08dc19741dd8a9e0772209cf9d1f220e847cd43ef87664992197c24b092a265a13dc3190fed079e29e857b0ee2400c0368b5c82f7133c20487970a02192497c416d805e46c20b3c6bd2419046e0d6817a823327cc2d2882c822f3bc42ad82671325029e2b580a701fa0dbc0368117025e109405380fd06de1e7442f820d03e6036c12383f70e2246fc87a8982814f045c08c811b014e14f43ce8301008e01b4917919f0f5e15941a687f909460cba053c20d022e1e7408c8301008e09147f891d3245e029c08785690aca05b4829904f09ba0c14197411b9706045a08cc117008e07cc06d83091fea04bc7f8922517061094087810b021208ec1208235036e0b84191831324a640943e29041041a15a42b28119089e217c08d816721ea0ea466087911c9d059e4b1885f01b6079c0b3860a83cf3a34824890d257a43720b3c7751daa0a5c75c411b8dbe24cc87a91cd00ae392a08cc02301b6317c1f78365060a1ee428c862e822f15ac08c811710b203f208cc11702ce084c125411782ce083410985690aca169c08b8301016e01b411c836f06ca448c94b911d269215749cc875902320bbc209934b02362bac26885b918b504663b891970af21bdc575811908e1045e929821302ce091405b85650ad20c0408b81b705c20cac805902510ce19040af827b0ece148c13f8470822f084c0b385a703ce0c041068369022e0b8443a8b8109c1079e1098245016e15942b4820d06de0d949a49399036e0b8419590250c8209ec29181e68b4f059c82944fb8eea375a24ac247156e08a411184fb0b4e2cda0b3d25302ce03f41fb821306de01b4123871107f615ac9508323036e0b847ff83130d3a125438f4465a41a093c59d86c082cf08341098241046a4a5c0b3856b0aca3fcc170832324a60c4c9b28c0313a60da480c84652592138493189810b522c0a4e9cc0310be07cc06d8179092a138447cc81910a9059e929820d06de4d241b285650ad6447405b853f068e08d494b8241016a0c2410981f301b60b84191831326ca3fcc601926312c614649628dbf08d21ea40a880590892059c6e287c927251c7e27086348a33258c28c84d913262a1c3998acd1625136626c901e8c5f34647528aaf11f1125622d8457109e137424a840913a511ae38f8e78882727e4317823908d6104c17749f9889227dc8918513262d15662ac8ad093ef11241a349f182e636424f0c75502a220720eec24f00b6077240bc8170831276e56489308fff04b440e84470ffd12f625e8cce939f2b5c1ef8af6933f46fc10187549333158c55084da9307260c5b2498f80ae24c24c1d1bf0eea1d524b5cd071d0d221652184188eab263c3aa43e587ca437226cc8850e6d020626c80810e11259e8fa80628c0b181431449659302498c1d487bd8f7a3cec75982951c81217e42f903a8abb0c042ae46918d2204a24abceeb13ed24e669382ab195924d671082ab1f5124ce68e8cbd052e3382498cbad00624742490c2971a292436723824f1ca9126e5e18f02814b126c052490380da091a47ec2710c5123e69c988f30a6a3f32479c539272523b66718cc1052e349a473c583203d128e8878633094522ce93f8fff106d222e55b91d5111521ae89784dc90cb232c2c688ce905706ac4cf48299452281413488be8fff0a6421347f1a07232e40fa8cca8fdf3bf40488d908947128c18247cf87660e7471547559a12340c1d28c868d2f007420689c28ca7453c41545bb8d2e305a252cd4d08e736a41568d3687df194c252430d860a21a20a0c01506320c342b5814086630cc41998f8a8283050423983650a860fbc2dd90b70fe116ee00a823d028211cc31983ef04821d5418990b70b7636a47dc83a31f8e486c3e74755802a090411e8d731ea20e8c4fc921b147d16ee2dd8a3e88e705041f78015048208dc23990b70eaa205480790290b8a2fec27191390b9911ce0a083ef061a07cc00a8241047a0c4c3f787ff1f3e11cc21e8425226d1ffe5958a3f05460a349148e628fdf461c0e988e70bc3112c09745bb854616ec14687ef1cc516ee15185bb255e17822ddc2dd0546171495788a482830fbc2818015061a0b84189806d0a8608f4595814104fe0d943f8926287df0fbc2dd8141216d0fbe8878b2b002a0c3411e85bb02820fbc11b83fd20520c4c91491d303e23fbc2e645bb90b2005485b83130b760f7411b83fd2052) (ReplayFast.packedGroup 6 0x38fc20f83430e0a1a2c232820b04260d42232c6f9195e0efc5ed8dc88843084c62c441f884a0d4c3b743bf83ce39040ec8e230752080c71a83b721ea34fc1ce84250ede20647178353a336124c2918989084249b408943519bb607fc703420583b2388c01888f483cf07640368e07040a388c0f38dc90a76050406d808b195e0a260ab91ae840b079c6e4820311e9079e0ec806d040a381c37c8caf0a8a07140ec8e23073e0ed47178e3f232e1884311846509de079a0ecc1d911ce1be465783651c4e01641b78e3501ce0a246e4802f0da601e428286810ce20d441de83bf1c5e471c237428986de4dfc0a041d983b2239c1b28e2706de38d437c8caf051207ac6e4428980b21f2436941d986ca389c70388e70df232bc4a28dc9005e4714340867100b20dbc71a86d30a0a1f24144835106a604141de83bf08ba117c7178e3b238e18cc20f80fd03b20d624a2c6f9195e381c0ab88e706de38d4073807d0d0a1b5c4a280fd047e39042d48272928b0dbc71a86f9195e039c703815711ce223c45084650b523902473c6f9195e239c1038e0691cf1be465788e704063722473c1f306de38d437c8caf128a34fc118823f1c8207f46ed839718b238bc81488e6928b0dbc37c80ab128a11bc720494586de0ec471a490d80b20a72102c23f1a7d05b60ab820502d923d637c8cae917b07cc02146f98df249746e446f980860dcc711820f1bb61be435886bd03e622f472088f51a7e08e46f2824f235a0db471348f586e6388c1ba83ab1c6922f61b98e2306ea0ea471a488385120412232c23f0466082c69f8de51bb6038404884648dbb177436e487f83460b1c419486da35221fa416c80305ba21b23fcd09514862eba3b8c8f511790b2e38c82cb016e4a8237dc653083d14660658518895f09641234495895e4b4a1becd450406320a033c36f06d2022c06d84950116036c1b4842506fa03cc4b981c701da0dbc472875900ce0fec05b80ed01e60f9c929891886fb43d465a8e7106fa39da24ace6f19d23cfc1018059092a4e4a379ccf3052e3362359c151131d1a0e4f88e208c73220c7ad8bcd1ae5127e090931488873bb40fc8eb28043233c46588cd118200844634439888e1bca216c703251d0a76101939284f3036c3ac80552725041614e80db04f23c8c08283651e510a76082842d1e5109e614e8e6b04f23afc21c93a119c9041613c8ebf0872339402b829d1cd607e40178105093e3ccc2218f230a7e18e403c86810d0619c4359922b0fb23cac79a844d214a42d479d92b71ad518e621c8ce5093e039c79944438872339424f8f3304f23afc02b829d1cd607e429d86d2885b04141b2842d1e4510e63fc8105011610b624f8f3307260eac795818b1ad504166fa86fb020a33941b9843d1e45041637d84251bea041479584431e4614fc1a3800f002210e42168f390fa63cd2221cdf5093e3ccc31c84431e720ea41d584931e7646946b54105893e3ccc08283931e45041613c8ebf00ae0a7473581f91bea127c79983651e5248ac082870e8df709e475f829d1cd607d437d90f51e451bee1b2829d1cd637d401c849f1e6609e475f8f290a9e016c0fa90f51e461bec29a8f3b06e63394073807908e21a0435e920d046e3bd237dc29d1cd6127c7998f2904f23afc0fa90f51e46016c369837319c91b4e0739392893f127c1ba8ce4893f09e475f849f1e76015c416449f84f23afc24f86d3049e08e477a46d384f23afc14e8e6b06de3c8c37c86b10d7a07d48d68944893f127c6b58279053a27bc1da8f390af61dc431286fa893f0dbc7914279853a39ac13c8d6b0da6339410189831e46243435c92b7093e3cea486c2791ad61b4c67280e1053a39ac1018689121a260c1b28f22930709e46b586d319ca038414e8e6b040647ac35c868907563ccc3d7894586d23ca23d7c059271909e63d78279128a260c794482d853a39ac101802f1059260e02c829d1cd6080c01782411e7620b629a81cf27261ae407387031e660dbc79190f5105a10940978df4928b09e41b483651e663c8c1d482411e7509e614e827908e120b614e8e6b0a764a1a13cc2790f5f3394369c20f008509e63698f3b0f5e3c8c14e8e6b040609e487a47af853a39ac101802f06de1ebc79983651e6a039c794854b88be01649c9854b00f11b4e4a28f2306de14fc85c8f33075a3ce224fc36f08df03f40a0429d853a08f411d882c853b11bc785829d1ad608c477a8bdb04163afc12784590cf60cec421429d853a4974672429d9e2a11bc78580ad1e7608cc77a80e101220a744c18465840e015c8eb824f08ca127c369429d8a8a11bc785903d053a37d24c1c20b1d7d24369c680591e5111be486821308dd251605683a91ad62e0c799490d905a22ce024887584261e22416cf3b015a35aa3fcc3731e451fde04581408f9f019c3c147c58bf60c3c8654797867243023c8c46d00d1186e30d86c48ecf0ff4404471f860223f2353c1410495184668481fd1da511ae308846a8d3b015c0fc816c8c5f4dac3e78e1f074238622dcc4d107cd169e28a85110d4e47ba2bcc81509790fa61bd83e8856f435c02180fc82171344095804302160adc07e812f06de317a085c5790086169c27a82b709a206dc06d8ff11fea08ec09783e70046042c08780cb019a03b42dc8a4705c620dc1208619219e))) (q (q (ReplayFast.packedGroup 6 0x4cc70482cb03124ec2165cd2f0056385416583b11c1d0ce60998e0900a206240158e1506e621d464f8df70596383c2d480e702ae2282165c2cb026704cc64f802b1c2a0dd41c64133867236ec0158e15073a0edc7068d2f013a012443a81328673080c0158e150fae43d41db83b3073a0ea470884251a5e384c70683531c1d062619c81891c1200ac70a8345193e3e541c6c3a91c1d0d1619c802b048a06247048dbb1c2a14cc06d83a90406383c9ca8e0b233a0e747064339805638540c48e0906720d140c48e090056385405a83b3073a384c70684990c524acc63a43458116327c2a081d9005638540c48e090a66036c19e8dd100ae07f41d483b7239a383c1d9839d1a5e10942178e131c1a0d4c708433d8416425219cc3b71a5d06260c481d51b76022c64f802b1c2a14d406d8365121a382a0c4c08b193e036c0158e1506de0d9470782b71c1616a402c81891b7614d414e41898116327c06d820b046237440c48de085970dbc704402b8282022c64f82cb048600ac10381fd1bee374491f806c805705040458c9f0672382c02c82cb1a5e00ac07e80db00f21a2c382836f0282022c64f8e09251e076219cc1410596022c1b480fc859705040458c9f077e036c180823f1b76080c1658e092246150c0ec925311e614e431986e100ae016413c84012176374470590a32352179431042e9805e152a165cdbb04060d0429d806d235e055c6fb417f847e02a20bec04f245d05de487858d121505ce25b833c82cf0c7c3a7412980962fd2075c1c50092057c08680eb01da031c0cc8129014e1b2411d85110a32174c82582e70c860b2a094c19904760c92059c49f05e2049c495409186720f5203bc1751a4500269d78248800f4974109887503aa2f6c0068011005202440038d091b22002411787ef01c23ea403b8f210f42142203bc21303aa001c7d482990121002610981d5000e1e7449a8f74800f49741098bdb000e3244004822f0122059c43a8011001e0034693898b0756346c14c8ce30f420d147de8077079a141203bc21317b6497403b8ffd115101de10984bf134d002692e80070f3a24e467e400790ea001c00482130122059c5ed8d5d03fa05fc29b8db08013024443a800d04262f6c3e380091ad20a646d8400990ea001e0148167012203840a8843d001201dc00280070d2202ca004c6870d0a1a543478009025102461098875001e2f6c0ea879d0a8249746568d3d02ee21d400682130f3a05cc6ec90a7049a2f6c69e81d524ba32b40b38029001e378c048902901c202cc346881f0d8e0e342b7821e82e71e740b981d882ef038471083b505d238f20b9c79d04260754710853724ba32b402b8bdb1a7a37a407081fd2399059e1098bdb0f3a49740b38cad1a7a03843ce816704262f6c69e81731c2a05dc71e81d524ba32b443a800f0a8205f46f182e99c42207c1d58711093238cc1de83cb233a136c71282e9212a3762174c1fd243e48e43d7417d84262f6c0b9821b049105ce1098bdb0f3a059c69e81d51c4249746568875001e00341178de3103e0eac1da8e331c7a0da471281731bb205f4853902906462d120b9c0e103fa1f2491e87ae82cf0ba414c821317b605cc1098bdb1b6208bc109925d10ea00a4007800d17b607546938167214e40a409685058b060e32174c2e9020a084c92e8875005200440068bdb03aa1e840b9822f1b62349c0b3c1511f523bb4780843d00ae03840fe898f00ee14140b3868082e73e240b98db085d3084c43a8011001a2f6c0ea879d24ba0ba418481730d061cec648928f0f421c146ae868b00ae07f43c942e9842621d4008800d17b6075492e82e9087e1cec67e8f751b0a1be43d081511d9203844c742e984262f6c0ea925d05d210fc6718f211ad2054429b80e1075624c4798805906d23c9a174c22f0426497443a8011001a2f6c0ea87a10c2234246488cd719a60d14048843907561bf468d86c70ce20da410e8d0d05d21f643c38d1e8c2321d4006801104261e84117843f00522f6c0ea925d02a21844058882b01221422308cd911aba4a3c02b81fd0f8514260a8843f1056184428486b31ab920ae77e8eb50d6714dc4c7461182a210fc28485370d66276a284ced30c22015c12780750d021b1c35e821f0a124832359c43f0a6e0eac1b486b28fa70f2480f47c980b2153c0fe920c8e773c4c0b98d688d67346c7ce86b31dc91be629885371ee90cce7dc8fc9074a36a20ebc33303ad1bc62a0819a8dbb2b842c6925315c91b4e5858449068e003c00887d28d37317405c46978c821bdc0af46238a46188a28cc5192161193601881fe87df0ea41f7462180221a5a1bdc52b0c410cd6332837a81a303449a64331835e20aa140c335066107a60f7851d038e144414081e88b6707cc2d940cf8afe033a1bfc03f06fd188e29586f083930724326429196220a4225fc1f3097d188628e86dc878b073451f424384960efc121437b8c062ba208dc0bf02c60dec08d869b0e2a1cc41e286370e7516c618989428afb275c23b8a1514922f14511430386062332277c4cd15b911be4e783eb16ed11964ab83eb07be277a20fc5690b610efe2be88b086a3022c0534205a44a1e920f3c425169107660ec8e2303ce390410283b71a7d081637c8caf077e372410281d91c46079c720853307520e741d98e351c5e) (ReplayFast.packedGroup 6 0x1bf43808b470ce21cb4249919b090a40ac2f683c9166a2cf404a8b2f041a160a0fcc045001600c494780eb0dfa4eac33880a503f208dc5cb91e5173d08de0c58c488467002c03c8233006203ac1ce93ab0a5d08ce03c839d169d084621d84e909ca1bfc94741f99866062c5c94001806e002c5b1800116aa03ac03f8b2681d7111c27484e5182a4a3a000c037000217845b9407f86ea0112000c037008a002c1ff8000808b01fc01b863f001603ac3739195089e0114155832904760ab433940ef809614fc4fb40eb801600dc31f80eb0ce60ab402282971fea19f2075c07f006e18fc03c863d001603ac352803101de4eac2db40ef80920e742ec809d092602e481580cd201503ae01b863f001603ac02282ab04760ca2075c0370c7e01248ab80eb01de0f9a03fc0790c7a1a8c03f83b30dcd01fe351807f03f2011427584e909ca0dcc1b286a50b3605449d341f9806e18fc351807f00f218f400584eb09ca465422685b70b5e4eb41d087210bb21d7404e92110bd217b487186770a7e0dcc1a680a7266606dc3df86dc806f00dc03c863d03f20ee435141f9806e002c03c863d03f20edc37341f983f216dc36983a50bb107e627484e5076e1b9c1dc86a308564eb4391872b03f2113c02282ad0ce62fe424286a50bda084433b41f9876e1b9c8428673055a04bc022409589d613a41aa407f886e002a01bc079012a0dbc615803706d230fc03c800b08764a1437e83750ce201fa04ac36f001614c427584e906ea0da41db8b39183201641a7870f0e161aec33c872d074a307404a8425087e10ac21b89dd171e308c61390830a46464c941409589d2139424293ad090e17b4611815117fe2e3c3ce8bb5251a07e414b8bd10b7e2fb203fc0a5169d000627584e916e610bc9d593ad000200c43918b270cea0dac1a78b6680f301e404a819d00fe15ec1b1854306e213ac272814107ee0fec950884b0b221e14236407f812a002c03c819d0a860dc427584e709ca05041fb836307f64a8493f884b15be164484688210e6601fc20a82ef15aa4ecc571409580f202540cec2b70281025604a807909d6139c272814101160fdc1b483fb2542164456a87a915bd0256036800b00f210ec1198b6317fe025414f8c0c812b08f411b8625176a2f940ce86b10e0e02543938c1c8467002c21d93a8833b14e4100928c80f3050403c824106de01b41ad4079848208fc005867305520ca2005c0791796002c63c85b506ea0dbc1b48b51185e3104036853b00b205b46044079801631e42a2814100f215ec5a940798b6a002c63c814107f614dc2c8823f16fa08cc0e28c55073e0e8c6178c7700a20d8c82f819c801701e45e581c50a0e2df4210839d00163152210c4210b69141e2da83b708430dbc6174079884230bc03c83b716f9029627584e90a0d01e62da8421185e0e7462a80a50a6a080c03c8c41079240ac1d98c7709261f5c636451b8406073a210c36f0b6902965a880a516fa0dcc1db8c2e814b16d40528371185d02962da80f1073a118c62a4079807a13ac274820300b2073c920834e801708c4005925d16a1002e2da83b318ee2f9c024809d225a02e406d90bb01e601e462083c90fa6029428d88350016165c1b04079806213ac2748059069e1c3c33f868b0f9201e45ee82070842302229bc3f70281128e29b84a28d0313c40c8924306ca1a0c340868599e233b41d88c828d0739cc6a283b11ce91a063408f4f00b223cc7b446818a6a0a7402c8f4d076235ba278c36f06d2127e24f8d6d1a8a43d421d8d7a893f28bc27780e1093e14ec1db93951e9d13be73783b71ce9127e7a48f3f0a6a24321b3c1ad06cd0abe47888e3121e24242628adc8343048451082af1425034e069856b0196034c4e081a1150a0c440978955024200ac1898a6b11aa281c021807316de2ca464e80dd05c604e452f41a18196034c46a897505ca281c1358a80822701b412540d3950220f406588d5150606ec33690b704d6281c19582e114be030c1898a85178a29aa065c2f10196034c54181130116029c0d041138086032c503849f150206dc08980fb223a03345998a7907c212f2089c0d301962a0c08982f0893f034c0db82f10116150424f81d500be290c5ed856d01ea494c887841913c1127e06980cb15060bc410981a1a16e4d82089c48307f629fa069c0cb0cd606dc80a832b14be032c4e080cb05e204840d5925306262a142778a6a819706dc17881a10196044c06991770cd64054021832b01ea08ec8769253048208d4088929703d20064278880f093e273409089e913aa163413b8ce3040639a2328c65922dd13c602192b313d6138471e8cab1b8a14d41018278822713c4020804701e9034e06581b70342022c07a80d3104608d41ad40d3836e032c07a9023014e0b9c069875902260fec6074633a4662bf2308c8310c220764314c2950209184614b87aa80ef32b403b8c908a97048401545378a6e0eac1db8ee48a6f35741d48d5a8a23022c8494509958210248b04505a69e09ba200c2a303b1036653e801d01b10fbe185802a879b33c40fe8ec283cb003c00e865081a706dc06981e50c8a4a5c11a832a877f09d48f143b585c225d21c6c43b087a07621a2cbc513f90b2e10485a70d9104ce1f78fb707363f12015c1331c120dbc707802b1c2a0b2c1cb8e0c8597)) (q (ReplayFast.packedGroup 6 0x24c5ed805f18ea206422d89eb057a05da065c00703e6018e2b38b9a800f0dbc2b3805325da01cc00f81f300860b8c42c80070f020f2c3c58063013e267c065915705a5027e3ce8bdb05a618d2003c8590be20b8c1b783690ac6159c02992ed00e6007c0f9804309b612443c78c2920ea137418288690f3a001c3b9881902ee0994069407380a607cc02180cd036e4a72029c1bf0be2014c0db8073069a07cc021866b013e03d407e881706de267a04fc1bf0be2158c2b3866b00a606dc19592b305c601cc0f98043013e033c1b7804b068e03ec88e8817063207ec011873310d60c32067c1f3037e0b8c02992b30cd606dc1958563013e17c42b3834d00e607cc02181b706560c6405a873709aa03b406584e111ca07ea065c11d2531027e0db87cf20ea20cc28c824d0b720dbc18c89191002206406540538cd60d340df82e300e607cc02180530d26140c0e2856306de027c140899e813f261c06784da80a706fc1718073069a19ac0e2809f00a60ca204fc09f038a075c039866b037e17c4171834d049631a4325822d23ba1b92116c471109a1702029c09f21da07140f281d703e6010c03981bf0be2158c2b3801f05c60d34190823500a64544097822d0672170439a836b11da0e0c1d2835486d7080c0fe8d411686393a1aaccdf124232ea19cc523021e112c20781710f6218d2029c09f21da07140f281d703e6010c039866b037e0b8c1a680f30efa08b442784570fe2116c02985170a3e103c5d9926906ee4c8c10181fd0672393a116c36f0af1027e1a681c503ae148c33581bf003e0b8c03981f300864d3c28284db0c120d548e1822d0496489419080f3013e1df4960836508ad0d560df80730cd60b8c1a6832883af19ac0df801f05c601cc1a687a70382075c194c247050347740fdc1f300861b947f8897683af16144cc41c5837e19ac17181f30f06006437291d300e611c40df82e303e61e0c00c9075002e158c41992ab0ace007c039834d01f21e3c26d907b202d06fe03981f3008619ac94f90b7102a0ff433140778cd64a7c00f8b7f0bea2e6c83a850d044e175a039c34d03e6010c3358789002201cc62c860d0dca01dc0038093879a07ec1038cd280ef07cc62c8789001e2f6c2b1856703aa01dc0498be119d217c439b8754812707cc02f8bdb01260edc63e409383e62f6c04983b7192504061ce8cea81270a641db8c8080ef07cc62c8789001e017c2b18567038a07f4103807720421cd426d8dcf1d6e0a64762407783e6316402f8bdb03aa01dc19c881c80ef07f438b407383e61e240148011001e0034335805f17b6159c0ea81c5069a010c2f4824d1ffe43b41c7860d06aa0704372864f0c96168c2d68329000e170403984250816103c046839100ee0dac04981fd1d720a6476a40938502332c6808d0b1a06336c64381bf0a9e016c29885710202024c35640778a660d0c37e807706720e6c0df83a1053234540eb8d0e874306fc66f8cdd03af15c40eb439b99aa0a64662433983fa0e7475d82991dbd01de29983430dfa1b1c0ec87610c2e0ce4117807703fa372c3a38dd480ef328c6528c970d5e3262039c1f300861df40ec836b00e60e34178876111c622bc478861512a501ce3be81d903e6010c135838d05e22aa43b08abf13ca01cc03b895286530cb4193819906510e3e0f98789001a2dfc1e3437186e205ec5f84371996a49ac64a436b879e374a079c0f3192a07d464b43638a0620521aac25d045e31a21a6c34d03e6010c0a080fd0482174a1a6c66b10b24a7c0a040a5a2360292194c22f04b50c762608a4a85df137c349426f88a209bc15c4001800226ba15eccef1a4a0a945904237889e189a119c4330f1e0e3a108c3b307523a920bac02f157101de25680770c2a324c0ba81d883f31e5415e8548834313b45b841938b1e130c266892282f70a8420041338266104a0b3cfed0e1a3fba08ec8690fe2080c0fa83b319a503ce10181fd1b65000600081a081e300040b340eb80020c7206ec00101b9029600086a8812b00040c9407f80021aaa03cc0010e9501163d28ad2806f0d5c1ed400b82f6190c3208508800300041b78044800302540008079006e08dc005807f0766062c1cd8c5080ff000401b8237012a002c03c8c73073a062c626400b800200dc03f800b01d601e45d183b3174d00de04a8001006e01e40058b631856309c1d08c1d013a062c05c8b8f009207e203fc095000200dc03c807f16c630ac6138b390742118c60e407f8002029403f8b4a814b011403c83b306ea2d3a04ac001014a0254079804500f203c2079c03701162c9a052c11d0002011401b80a516c62e3c07980ed008e0f9a052c211008a002c94786fd0ce202941d983691875084603c800b251e084438281570d7630140038bc7040647aa078c0f1046508de01b807916f20ecc5ba411d823a000402284eb09ca206422d83fb07ee2b52119cb4b07662d3a04ac045006e2d8c0788b388003000404a8233171e2e0c0224233801602541558c0d012a000400582ad04762ed20fcc2ad1769025603f8001008a07e45c18233001608dc04a8b4101d62e5a11bc03100762ca204ac00b087613a427293ab250a1c0439684850bda02540758b9f1712466c053858283f301fc000823303f22d040c580959652002c21d803b008a13a427284392756) (ReplayFast.packedGroup 6 0x7b407e81bf17d20bec1038bb683bf011c0268095002214742f18b710aae0b12009c3dd008e0134123821b03860254020804f0022003c00681df018a088c009888103da0be44ba90b7060607ba0dfc1bf066d0c0e181820717d10c0e59882dd156507b600681c3008e013412388810446004491481a10cd6041a009c047009a091c11181c3012a004c19d92290a2a177c5cd8c6a83bf091c291822716e207b434f8a42838702540268041009e011c007821903be067412380c50b0e126a0aac5871b4d02560aa90b702aa04bc212801120a60c4c13e8503060602540f9804d009e011c0a083f5048e1c44096d1bf025a43d43664155808e013c0e1804d012a240c0368303041a05544f9876682ab070c023804d009e0254089890300da055418181790652161c31a8da706d20c8c3bc812f089611a40d183db0ecd0ca602781c300da011c026800f01890c0e2808094838702540268041008e003410c855703e23ffc0aa8041009a025402381c325ba010402680950282011c0e1800d0432155c0f882470446004413e804d0082011c17dc0a117d2038447f81cb851a350a0aac56b012b0134020804f008e003404a90b712fa25d40aa824b048e0c4c10d82fb26ae06340e58ab317ee0b4450e8a110e9226a217dc975216e0b3c17d83dd20c603f418142fb964a275a0aac09502aa25d45514155a6ae050204ac04f00da0134023824b0626091c007809505f64e2c26d82e6812b00343c18011009a011c125831304fa091c19084d1009e27cc09782e70be21d9c0038425001a1e0c4f98047009a091c113821b04960c4c184897f0082013c0098011001e140c34984cf06d212b42258fbd02e21e9c1c385c10a9a04b43aa80cb237e033c2fb80bb052e05340aa90f517d6025217cc66b0dd2478c27982f917f90c763f08e4a861b02845d24091a5fa007c04841f983f2498a179c6590b1a18aa00dc5fb0ef6006a16ac94d127e24ac4a084cd04ee165458c42bd8e22161c22242b987a602440868b2c8483090494742a797a63d6a140c20d177509be2d3909484831c14345864c82a7054c5e4423d86b6116440684e2833b02040ce42338a820cf2116d0b70b9907ee1fe87e683df14440ebc24703973c0c921919d093e0df4517820309dd071604e8141160d070e0f981410d0106fe0dc86d901c2358414b8d4483731bcc65a403b807a309201cc03b00721daa0bfc1ab035a30e20bbca6720562692005c4cf00150596981812f0055056e1568cd4820710fc0814129892a0c74527411d854e0aa40ec40a18546220a040c85902820204595808b0a6e04a4042935706b606dc1968241023a190c3208ffd25420284254836f06d211b415c8b58825305049298141011604a404284e10896137488788730a7a1c9c4108b8324fd04a6042814101160fdc42c925306b606dc19684dd10e608f4120811d0c823ff405086f71176214208ec24124fd021608e86690cca0504551808b014e05040459059208a43c41fd81b90c86443c55180fd223a219c04280b5025208fc287821882530904022817e823b41640a040ff809602e40a08c5c81f720ec0ad897b07c6228206ad13305a9033e4d689b302ca26aa04ad099012a029437a80b105e622fa065c92b111e25342bb8940813f2ec40f74093929a16344a4407786d2119a029c053012637e2029c0771c0a014c696839f1bfa1c9c040d2530281014e03b8e05010236e43fb8c9d00a6267487a4081819e01de06a8bab193a01dc6ff83b71a5a02040e18db9013e1bf435e83691bf62f6c1058dcf0f92032a06ac07706ea37fa049c09300ef03546fc80771bfa03fc07d811d0702380c29f83ad1c0a25d42c940fb81fe380c07d8d2d00ee37f48d283ad1c0903fe08e83bd01f634b406a8df900ee37f41b28dfb06e6327402c853f216a109402583dd095a1f2c0ec845f0b5e0d3c3858679147a100c2038de7091603fc0e590130afe1d0a08ec0fb1a5a03546fc80771bfa0d946fd8373193a016429f90b5084a0274025901f0716149c245878d023a12b426787cb03b24ec422f85af08061c8c33a834f26ae0f844c9411d81f634b403b8dfd238e38141d68e0280ef03ec69683971c0a01dc6fb81d9055208fc6dc40fb81560f740ce83b11c09035606a8db9075634b41a083a91c0a1fdc64e805321ea0e4c1d38dfd1c0615ec8cd8bc081ab0eac69683a9019f08fc70240cb8462377a04fc533068602060ec80810856380421b8e030da637f41cb809386de37fa040c4251bf22f0422083b7073a0ea46968dfd06a637fa03bc399048234b2039d31b025e0762031c5c903b1014e10182071b71001e03b8073003e159c02987810282402433585a5000e4bb40f9804300c60b8c83a808101260d9404f84d4812705042d283d506ee06640d181d5065604a42d840818ab20202031c1f300c601da040c14100860ddc0ea93b1048e2e34125407780ee001c039805303e6010c1e980d506ca05046d38bdb09a901de00385630ace01cc00f80530cd607cc03b82e30be2136c5a68141046618248e0800f270621d4123407780a6001c9ae856725da01cc00f81f3008619ac196819907b20d945bf85f5169a41d44ba85d712e60e141c08bdb0102137413740078ace014c976807303e6010c335836f000e0cb40cc814112ea032c30d807712e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2452181c0d70c350bee4528923090624a2179c01307cd0b4696e92db07e220b201cc0391b790b2e11f8244829f34140a78e1a855f25cc86742858e2202261fe8088834b004c9b74159863215a42a0853d049631740ac925321c611c20acc159050a4e5a0acc53d062900060008159125e00041788159034a04bc09082f1055e0b9423c8007146d0abe02982f116fe11e41688aa4834b04bc4f181a505e10566097800105e205644f181a5824206940298b6f0ad628ea0d2c2e5000e28ea0acc159034a0f0c00389ae834b06940b282af04d2034a157c2af02b204bc09e90ed000e02cc1f78a20855f05640d2816505e204bc1e1813304d629020acc1a500020bc407b8313061205941f8812f02b2275418c89e90bf603920acc16505e20564157831915850abe0b2866106120fe20acc3f121fe1d0434c82f315962a7c09082d10272056402982e51441069600082f101ee242445781a5121e04bc09282cb0056209c4838313055e0bce171931c834b04f40d242ef824227a2000d0b70002414a165c311115d00061728001034b001c461400185c60b9416682f1000e0c4c00041658596059417d823f06320f449644165834a27944c2823f063205941858315157d0b2e17e82ca834b2bd44f28aff06220bbc57b865b05e6203c0d242fd86062bf417e8aff0f36204217ec2fd06070bcc4f2813d265a0f0c57f8af706264b8455f42fd8c260bee319812f101e0762179d0c905e62e5448542f39fe64b248bb82cb800e0052162cf911b5a3b3a115d31b016607620fbd2af094a0ab41154141914e232426288ce82670c442a540f7866206cc43d4089902a04ca041c08306ea140a041c08901060dd4021808b007e02e400e8ff1042a085c51f4089808615ac045814106ea010c10b820f042a022c1b98da716363ef492185cd23c2138a041c37501160dcc40a836d226601843fa8083058a05042518089031a07dc92e84288113022c1ba881506da05040419133003e0dcc044856b0ad208542b280f702f21d0a07bc01d102a44cc6d08395093217340bc824701ee204a041c375011620541b6801f0086020c8ee837e858b050492142c1820e1c7c169407382de1ea4307893b21ce0d5c3884015802a296416088cb00e629444db848d1291005616282c10ff60c6400a88fc858b252406792fb00e726dc8298949063201cc0908313145229640dd82c1119606b49a184ad12a645641df8a1880e7048452c80cf00e620fc23d8a4d00162912160c94924a629644db81ab05820b1452892b30d42414c0678a2906120fcc00d42c5858226dc9298a5912920b141898a2912a6120c50c915b019d0b164a485d303d90b064db925314b212b4262917b14a10afe2ea85c0851b2024123428b80264462143c5ff0cce401a11fc0810281080661a85ef04d22ac20cec57d019d0106020925d1d65010602087f51ed101060bd804104020dcc7d490f5084a42ac56740818102022c053925309ed0206045808121d6067411f80b7050d090e165800d0f4508161588fdc82e32e9418692ac82cf18440b382a302e107be8a184c6832b06b40588094810b02149748194810b0214256891124a6180c102408583de12dc2648085157a28e2102c14111d50216042833483df07bc97489b483df12b427a84c3127a12ec30181ef1d2e3c5a0f7c92b0282180c23c89b1081204d425391fb0c9e216c2af41ed8906033a0efc0a70215072e3e091f48387007427f411b87c6046a0dfc5dd0c4505d6017851a807b00f40ba4023804618820d7c51506f5069e4f687f8823712dc08d418981421f720b8c28d054a36da0b3c1d9020a0a2c3084155832e068c4b741198f5a02840e58d5481f340a44b389f2819f03e452980cf141a05547f988cc819f252c4dc81ab019e046452d90ed14ae0bcc515415584d2295a08cc0f90f36294a07cca5707d626e407c8a5b023228ac52b85fb061e06bc07241198232059c085815482cf252c07c8a5b137212344664155862603e452d89b9019e0c440c4411982322334189835a8233252c07c8a5b091a26e207cc0f924a614a207cca2b09ea494c46689b902c20cbc5ec40e58982455206fc65b0d9d033e4a581211371032e8e980130409031629c85351f9102562c68650811b010c0458373267a085c1ba81c480db16042c284da809b090c353402183e625f2009c013012a0b8c009809505c2004c2688141008e01343538095025e1094191897f00da091c111821b06120104027800f018a192432782c10232098405d819f011a12b42258fbd0956267c3aa91bf019e008406580e521ea05340aa408d8026025402384d10282013c349808d0e110316009804d008e13443538321028201b41238223012a013c008800f018a192c36a80f901be0bf40b884a10c6903e60d1882e81bf098415f81a6818b004c2688141008e01343538095064601b41238227009e003c08c84331112004c2688141009a011c03684af0d4e04bc212897f048e088c10d83090082013c008800f018a1a4c267929b095a03e44cf8755237e033c09b802101be039487a815581c242645b080a4818b004c2688095011b0da44b4406d80260254170804f008e0134009800f00da1572009c047033a070c04a804d0082013c023800f001a092c12381df0026055406290b702ce0ddc5bf808d185a) (ReplayFast.packedGroup 6 0x15ac098836502fa0dcc053801f009e21d429f87990aca467c5ad802f0a06007c2e681c3025500be00f823f0ec644cc27e8235243207943dc8333132601bc017406b86e6013c43a823f02620d9400a806b005e01ec0868bd4805f3a8c68b8ee11f5a03140178aaf00e901ee4998aaf00de3aa47738fb1018a00bc03ac54f0fb62432037c933085601bc731831d1d2501be062829702ea3af43f68f2480d701d40988365070e00542f9853f00de14ac03d85c104e2181c098804f0a8e1094227857502523b8c19a806b1f5d01ee11f828b021a1b542278237010a3f145de858d149101d629f806f06e604c4027836508ce077c00f806f020e0c4c18c8503245201d4211912910524b84318407583ca1c640ce406f8aa617c42b6406b8fc23cba030c575177500160019237000622f425e81f3000e2eea001c003047e00141b68d0500c2093403586f11d0e3e7c81b802f0406073c06786b10bda1af47a1806f1d9e015c90781da80df000c002806b1f3e0db468286f11d0e080c06785ed1e8640b43dd406b800a018400185550ace01ac5a690290b4a0722035c5e90006018414e801f00d61f8c037801300f61fa403a407b83ca07040df87a680eb17a47438005000601d47a1902d0dbd01d6001800506da3414101823f1f3a14d401781cf0d6e1bb435c868902ae07fc767820505bd01be22e8003047e3e741b68d051c3605440378e87040614d497586b90e5e0cbc244406f800600141b68d0503ba000c002836d1a0a386c0a8829d1e862f6c103906b1b1501ae7cf800306da34140358ecf03fa018400680190eae19140e084cb0ace015411f8f9d053a007c298840510ea3a1c9c980e11b1608d4036405b80261e92002c05b000601841b68d05000a3d0c11f903704263a1c0ba86b90d1208340e081e51d9e0a7400f841f00f606fc0a880131c35016e03080051e860834767823f206e084c74381f300060db4682805713e6155414e836108a600349c980e11b1608d434d4005800601841b68d05059a01d41058e87069e0014814828901c2362c11a805a800b000c030836d1a0a0b3403a820b1d0e0d3c0ba86b10d8e428c2b4828901c205b46c5800500de04fc0df8013078904fe001806106da34141058e87069e05d435886c7049a155414e801f03c614b412a856f043e3bea03ac00300c20db42aa829d003e08644f981e5038249d40e8852d037e08fc03081c103ca000c2aa845304622222030c0751d0e01847a1813f042e34140f980751d0e08fc81b81750d721a241068ecf00ae1e4c70d877501c2362c009856b0d621c8414e85030b9a3fc4917812f08ba103478d842523223e6209fc23f206e3e7c03a8e8700060a741b685611a0a3b3c608802f02ea015c35b8751027e05443ba80e1002a140c1349129082e269c23f84830a16409c2e5413f8006158476780751d0e0db4682823f206e1a7203ac00306da341403a8f430426077203ac00306da341414e820700ea055c5cc407580060db46828207047e3e741058ecf00ae04fc7b78157047608bc6c590311df603843ea86bf00e904fe14f8f9e8007000c1a6406185463e7a001c3770006085c7a1400386ee000c10a8e8700c20b3414e82a11c36004c917812b0ad604fc27140038006053c109820f00863412107c003029e07767cf879d1c362f6c6c5823f1f3a0a641558f1b1ede090c11782a71df5053e001829d1e8607745ed8d8b041e341410380e11e86017c0a7888e841f07747d1800283bb000c899824d1f1a07cc10582151d9e070468291ad0d821b2c36b81dd0462407c16241dd9b160384136406f849a089404e8efb0e8e3e42001c34d1d0e093411f8f9d0a6a000c7a1821703e63e346828175041a1ac49008ece80073a1c001805b85363dba001ce87047e3e7429a834d03e60a341268f8d046a3bec2b9806f1a0a083c767854f00b60774001841680df01bc1bb434d80860dda146d133047e0a3214ec34d1d0e036c0458d05053a0d4c7a1429d8116029c14e435381020a2429a8f9c853b0d34743829d069f14e47cf429d853a3d0c1a68e870086341406d828984060a2214ec34d1d0e010c68280db047e3e7429a8f9f053a1dd402a8ecf0f8e1eea1a6c08b01fa0d1e11d88b306b50a9e7678057122d00ce31c868500663d346b982a7069a3d642e186d3068d00ce1a986d3006642e40294033805a05440198d751ade1ca422f805907be0fb4924834e86a70d4c1d883af1ec90d4e6bc83ad1aed00ce1d88f4f00663d821a6cf4d1ae60a9c7ac90b908920d1e02980331ead0ce62d9868083af0e346de843f1d1d03467818711248603440f984f10ad608cc0eb935106d20ce40e890b707fa32a427092a11ffa11a4212815f0ab61f941278eef1dee1f8477c41d79aae3b0c1db8ec081a3490c781833903ae034485b83fd1ffa4d5c44240d18a820da41e583f51952137427080d10b3a40f44bc433d88b2173219cc23f14cd0cd61b78fc0865f0e347cf843f1c350ca61c6898080db1164004c66b209608fc2b382e500da0022160c76f08ae0002004c009048901b6194832f066a08fc172830100da1e9c82982c0866b116c40c8000865f0cbc3ce8458865f19ac825823f22ae092a194c3c3047e0754335904b01fe092a115c12f04550c1e183825c831f063c45141cb967e072a186c4750902)) (q (ReplayFast.packedGroup 6 0x1192064c0311fe6433c063c0cd011600d4805406ba0d200c4045803506b606dc9ab9025201603f4063911d065a01ac06680c9016e190c4b1846502420454022805305ba0f9208ad0690062022c4298837055d042e422830d031e226205ac4431a4d01460858051016a32dc01a8cff055a455c015410b8216014205ac051006a02d48ab810b990a0dbc11f810b19e902d608a811700a20da467b823f19fa084c015820b199207cc01a836f19ea300421e853306861bf433886bd0169045e2b5811583aa2f6c67a8c85047e042e1db8cfc81eb41dc01a8b2307f9014607a810b196e014410988b303aa32141db8cf480a3042c65b8115022e339c094810b196e017c0284129841615ac16192da822f33e42d480f4822b042c65b920900a308fc0288cf519fa0ea467c4051821632dc028887519ce00ac1528cfe8217042c67a8cf9047e0ea467e410b847e33f467c83ad19f6467c01582ad19fd03d611f8cfc81db3da414b8f0881b70d7c87e40d1825e018a063c035011608ec07e40c5871a43d2059c0c503e602ca062c0c51a9a010c6468203016702cc0628d4d21ea10ec6d440c5818a031c3ce8d371b5221d400882ab053236046b2831304f903162a080c7244e32340628d5b00ae36a43ce8d3701660ac41558d81045e357c0fe824f03b610b436140c5818e1e7469b8da9018a0a646b240c79b5203440638d3681a335cc6d4925d191a02cc12087e91ab503161048242816703146a680b308e503160598d371b520314063c2a51ae503160f58d8a816b3fec8d6845d049a08b2059c02f1b0236a4059829f1ae502ce0178d810f3a0aa46a640939116091c11491d881034684159407d82420c2c06e40558ede109437d8328806300d4045807b0062015465e823b19f2347401a829319c248241558ca680ab022c018807b006a34740e682ad194e3fd4499403180aa00d4049807d006202cc001808b0102036c1bb80b512d6088429d877514b902d601a808b00fa02d45218419201502d601a808b00aa0ddc2aa803101664d2461e90188167213403d403180fa024c03d803500aa000c01880b5010203140599037071a0d0c38286bb02ea3a9c4b582110b064a0a062c07d012600d4045911d26920154001808101b6409480581b71666032406684bd206e0314521841912d613ec87a40c5987a1f9a059c093016501f606281f3012601ec01a8055000600c404080db206e031c03e91af0d163a9c754870504224a145868712818f022c0538093006a031c0ab8e72818f00d40408055206e022c053935103e6024c03d8279021e055c0e940c58126022c05380b3806a28fa049c34700f5015602a8093006a0d04017835106b5024e01a805506a228fc02a835100f608ec1ad4055806a0154045902480ab00d402a8093016603140ea8dc2818b00d41a0802f06b502ce01a8341000a07540858dc2812701540598151006a0d040029253012502ce040803503aa3a9a02ac0350682001404080db018a4e4c02a90a706ca2aba03dc08b006a03f203bc51d0aae45b203ac3170c09019e893806e80bb00c41a14035806a001c929803522ee0dbc040805d17b6217c5c180ed06d20fdc0db901507f6022c06d8067177e23e4270842510a9019e29182d3203e116c059862e80bb00d49ab866b0be206dc04580f5102e01b48bb808106de0fec1ee800724a60c4c08589e1156500d6045803506d201749508fff00ea0b9c94f864308da019a03ac08b00ba00d47ff8369229e019e1fd811680bb00d41b4807500ce453c07689ed020e06dc1b788e51fe2017441a81430eb1019e5ed82e7059e019a03ac03506d201d45ed812f00ee453c32982e702cd01de1fd806880eb00d41b483fb01164a8408a83fb253e190c3c840358116029c1b783fb006a01d403b807b09ba114203dc07700ea0dbc228929f00ee01d432081b7011601ec950927f0ed212ac03b836f00ea00d422b808b1ffe0d6c1bc81b701ea03242568369253e190c23383090caa0fec189801300b62b4c4c980c70b1a01ba063c3fb13260fdc040836f01160f7406888430b3216ac037875b0ea61c6c3af910b16321ecc55d407b86de2e0c22b407780ea4a7c322864101164d441ad808100ee1044207841f00f6125c24985890e1a08d494f864301164d440db92a101ea3ffc163815f03a2214a03dc1b706de022c22d8b8301ea004c30c407781164d440db836f00ee116c5c1810f01ea004c0af4077806a0fec26e4075a53e190c01a83f701020dbc1fd807500f601a403b841509ae05da03dc0750a4600d494f864306b60da41fb808106de0fec045806900ee11b432984152542028426b838904764a6203ac08b26a2107c94f864306b60da42b283fb00d2453c23692a1028a21bc0f88227104501be4c89165077501ae05a80c71ff900be0018005005e01ac03783730fd208fc03a80fd1fea05c203ad19f06ca0dcc29f9157006617b47e38da907723f22037c06b0bd20a02035c04f047e01bc8cf813100ea01ec3cc817d0aea48fc0e3853f0aae2d6c182806a80f7071c1388e9680eb0834067406f8fd201ba035cfc700d63a92017c005005e000a035c2971e5d00be017806b00be01be027922f02e101ae017806b009e04c415b801f06e60864117806f06ca48943dc406f856e15ac183822c80d70dcc437402f80d6) (ReplayFast.packedGroup 6 0x8fc02c804d042a08cc11691e105be490c1b2803280b308fc03080b903a201641224061847e15ac0bc85692706026c04e8c5d046608b48f082a105be07141b2908508ce1c941538449179d0166026823f0aca020c10c80b9001a012c0f88377272e140c19e8357028e17943a68284807b0d341214031827e00f439c8031038612042818693036e0fd425684cf03b602248798313042d00f63758143027e070c16b831304ee085a01dce9f12d500e601d803d0071015615b8483056100a618c8025846a08ec1558061010a0094007803f06460c4c014832100e2023422e823f10be083412782e104fa07cc4b292c506d201546df90f50686016437e87050ce21a2c7fd87931b65023612782e104fa2602038c24f05c209f44c082e504aa01c40fd9029058501c612782e104fa08fc17281f30ad215947f483f506d2136406e805521e9009618980b901de0b340468085055600f403082e5013a025c04781f3047608d418480ab047e217c0e786b10d6a1b1c36b832105c20264088813700e2036404a817f0049025604a8269139603d44e48bc51379025605380cd014a2f1407e4025829209b4052831f012a00940e184ad024218ba052c14d042d00960b080a504a200920a4c26901ea02545348a9d0692258207ac21d004901c642f803d037a023c0f980ab04e6061418f80bd029203d40bf807081eb12b407a414993a227fc1a289d880e302940b0815d108225c43378071258903d622d881905f903be05c806105c2025c1908111047608fc042809d055603764318981073a1ef2042c061066e021406cc20d03c9021603082e502f20cdc03082e1064202640a48323009609e4155823b049e0dbc281831d054e07e2030c2ab047608d4127825500c2064c06e8279066e012c1b780ef012e0244042825b06420c8c189833101b2498a06ec319049e0c4c184823b0556010c0c980dd020e0a0c11f82e7229e079c07a814d02ca2c8c4c9414d8b1a1ef207ac309049e08ec1558313046a064c021837701ba041c173914f03ce0acc814808b01ea2c8c42e8b0108f62bc206ec23f10be0b3400382c105c6005416a878700aa4b143de88550b1a05440a689bb01ba28b207ac04303260ddc155824f020e4ac407a4193847e0aac021806106ca0da42aa823b046a093c12a819308a60c642818b5e8327429c18c83130a060b4c63a828309aa063493140858a7e012c85387c724e20a4432582bf1775018602182ab0476093c042819304f20184025836506de0244718828100290186025886906ca0dbc0488aef00c20a9a0c9c08500860aac11d823504aa116c40c819310d2429c3c190290d26001c034846f229e0da4577419388b6206418c89af037e2904349831314761ddc5104085810a010c11d869306420c6418981ef03260aac22d8455066e1e1c04c92c51fce0dbc10180e703fa392a018c03105f50d36018881a868f00c434d42c180620b02116c03104590cf6018833c866f00c42d042d180620b42143c0310fe503de01880f6850b00c4142414180620502000c031000108060188200803f007c143433580622be215cc01f057107ee01881fa81ff00c407f40fb806203ea0bfc03102fd071601881c4866700c45b4433180620d8a06cc03101b10cbe00f8870865300c43b8431d803e1e5a186c03106610c160188828860300c443241938062064a16fc03109c50b760188358858f00c441c42c580621872161c0310b990ade0188b98856700c421142b1806244a2157c01f0f090aae0189156836700c40d9410b8062042a153c03110290a9600f87b88547007c57d42a1803e127214fc01f13850a76018879e853700c419b429380622092092c03102490a3600f87a6831700c40c5428b8062438a144c03118cd0a0601890f884f300c49d84271803e1e3a0c6c03103190956018907a849f00c48ee40b9806202e2121c0311131090601888a0846f00c44694027803e009a113c0311189088601888a6843f00c447b4217806223ea108c031117d083e0188894840f00c446c4205806222a20ffc03111a1078e01888e083bf00c446d41dd806223020edc0311209074e0188900838f00c444b41c3806222920dfc031118506de018890e833f00c4489419d8062247a0c7c031119105de018888e82eb00c446b4171806222420b6c03111bd05ae018889e82bf00c444d41578062224a0a7c0311145051601888ce828700c4477413f806224a2094c0311169045e01888ac822b00c444640fd806222aa066c031116d03260188924818f00c449340b780622372053c0311171022e01883fc811300c448e407b8062246a035c031118d019e018889c806b00c4044401f803e00c6035808b014e00d404581b721aa031c064807b006200d40459025036e01ac805819f11662ccc4344031a4a601ec018806d1486407c180807b1fe6022c01a80b720161a5c825403180f6494c7f984e109ba00c423280c7006a022c81281b701920c2488e8867166602dc18980070062258c09081ab00d60f94173848308f6019c0b5801b1589031e92980cd095a01ec7f9808b006a03f408b80c70fd6045208bcff303dd03f67f98304818f03342568ff3018e21f408b40c79fe6033406380fd0061045e03d808b006a045605b8619201503f61f084cd15c9033601a808b036e43547f980310986))) (q (q (ReplayFast.packedGroup 6 0x29c0458115061a01e4120816b0dc61cf439887450cc2020403385fd21a24c9c1bc83ff011a03c402a8170814b01b40e1823f062901b612080a702d60fac08a830d047e01e404080670c26163425884dd0f8a0c24638820f21da029403640a7837619b47f493630f36070c120808100ce045486183f5038d01e60408067022a12cc25c816b0f36070a036c08100ce17e41208661022a2ea4247873d07fe01e4046806d029d02362e885cf02ae3fb40af40818482029c040808c814f02ac0b58081814e070c04081bb012619b40a7832b065a0c4c170820f178a055a040c081000d02ae120808102e202ac13381768157045405381c306220904970820f06260f0c0a785c505fd029e3cd816b008a090c038847d029d020605381c30102083c08a879b061a05ac12084c30dc6011439f83c10485029e053816b0156133c121812501a102ae053869302d5029e12083eb022a43b4970820e814b16640b8409f802a197418885c5016209a40ca8367013b28248768a248137024c3cd822a813317ec187803a812f134c3168134812b43b400340458c06134c0224071863201c2049c1bb0cda0cb41728000808f011c124408182de491a025c7df060d012612682de80332adc00c403f807e1ed200cc2bb003100fe18c803e808f00cc122403f847e00fc30184d320a900fe0248047006602a401f851302b208fc9c28033062a09ec98b403f8092011c025803f0022414c11f807103364e1433382e7066a213c55a4049847e0d1c019c8b304760c9c3218325032e08c45ed80930786010c82980490172025c040803304160a1c164823d038900ce5ed8095009208ec43a836f006502565ed82310476024e19f82090cf50246048810f0571023e1478104811b0fac0b5408984f24e3a042c08300f501f6156805280f701f4676807b06de33a203ec07b19d208fc67883dd072e1a1413c8cea80f701ec11f8cf080f701ec03e818b020101ee1a0807a80fb0d0403e8ce9076e320c024839d19d6020604e80b880fb014c65a82ad19e501ee2c58bf280eb15ac000401d817e0072038c23f0e3d016e157835c803f08fc00f40558b4a0c0a022c23f11d501060208d26808705e4003403b87d6039201acbe9037100761f0817280370f741984017848e0114049400f90f23d74783829900a50036228817d08a9000e06580070006088c09d8015001a08c411a8239000239fc2d4800f0ed9003600b80070006088c0008015001a041c141922900221e240c6808303ee12d200bc003000e088c000800f8f0e041c1b4922906de194c22b900c801b001c111821b031e08840a280810421000e001800d047e001c8148247059600a414582dc801b0004003800d1f260972006c0010465000e000800703ca08fc0068233000e089481490cf001e005c00e876503ca405c04e808b006a00ec0018b8509c1003600381e500022eea003c01b000e09940064007800e000402180cf20a60152021c01b04ce001c000905305120a72012c171090605b200dc01b000e414c012864703bd0096012801b04d62574000848305390096000829d090605c200dc00100364484505401b800e414a006c2690029001e003830906320c4c159800d0036081413381288037000414e86570b8a006c133821f0bf605841208483107e061c0ce807b08f60594005819e803708dc2fd816102e2195c2e28483107e061c0ef820708f6034c0058174801b000414e865704d6099425f81ad14e6098c0b2895d090620fc23d8647151e002c5444007801a0004067830906320c4c1598305056e120c09081ab05624ba400d4001800219ac0038015056e009409081ab008625d419390b705660c4c1588659060a131429285a925c1010e021806d000204bc009812b1e5a001c15b82e3065204e4166802503560c8418982f3060a02ec13b807d02c2078411340438002001c15b82e3065204e411f82cd004a010c18c831305660c1403e8953095a1a4c0a040438002001c15b8025024204cc01582b3061601d418240258002001c006c015134e002613482208003016c038864b0b3e00041608013245e0afc14640018002069403885a50b3e003400483210aa20b8c876809f03ca0e4418c8309000e0054021805b047e0b5401289e0800301c42cf828d00b6003417190ed2332002418c840f035e106c000812f1032107411f80250ffd01c6335800d05c6136c004832121da158c2b38271013e0704151800d0012097411a822f03ca016c33582e321da17ac003823f058204bc2128fbd0259016e00682e300b5018601480fe80b70d041b2836f2266018402d82a70009016e030800d06de17cc1b281d5068208fc02d90ed00120c8401780710052091a038c04524c501861b7850280b70f743fe401984fa09fc00c91f8801b0034335832d033221241304045822209642f5400d808a1e2400683c700da08bc814805f03aa49745ed897521da001c85b91e3219e09d40308787156600042188bc1028a0844110831b031d0116036823f0cd6011412b823500b601c400c81a102cd01c602282570aae1e0c2b381c880b70be45eb4045a16e001c8768975008640a48678ab300b6004c8e992250089016e867808b02a501162ab80450f06016c2ed887e80c31e1c0ea8456808b096c12f81e90c9e011202cc96d1fea1db2019c5690ad6) (ReplayFast.packedGroup 6 0x32c0008029003d00060e6801f000203140f98203002a020c0e681f502b603ca000c01f039a08fc42f8023005a009c106800104dd00b63ba869d01c240fa013ced5055a374a011c08319420ab4685401f803e020c0e680c504060dc200fc1cd02f601f48c7401d855a18a200dc1cd08d50066155804c802b08fc00c4009803600740048b7f03d9002600080090046007c58f4009a1da001400a802300110076011801d1369009687680048047007c0118025145a0c2c00f8023004a28b40b0801d028a005452a86610569009600f8023028a005487682690009008e00a801d003606340118269000a0654876848d144d008e00a858d031e1f1404a8210803b007c00d8093019e1a4c04d84cf0a060fd40118081004a0c0404f8015149e28d400e83e90236058c05f863b0e3a052c03f4025803e1a4c04d84cf0a060fd401183dd095a00540128145149e28d4058834b07d1009600f86930136133c28183f5004600540128b0f002a01ac13481950139009600a81dd04d2065400290ed143d008e00a89bb13662c3c4d6401f8f36063400d8071019e007c78b8ef10f6a120c0908045031e292c058811b016628c419a80f9000d007e038879b007d006e00a801b128e1984005892b21da25040b08bd900a9006e829879b129a015400a8313125606544a0400f8062033407e8bc5022d002e003800500aa002c11f800f0632030c02381a9033209a4038800500aa266c4d0893707da197c23e84c305e2010c27c80450e7a47d44ca8715221a11dc4bd80371319003e02a823f0036266c4d183ed001e0c4c4b892e1126d003e023821b078626844d1805507da06cc06f873f0c021cf4368865b09821f443e680bd126e03a4188800f005a036c057811f0c6e048c02b8252803709a402a400b800a1e6c0498055056e1a8485b82e104d22182002c00b0d420012007c0b1099a0c440c0400d82a20212005c01b000e0f0c006800f0015003600d800d01a6001c1e1885680370c4c002400d800a0c4c003800d0656190c0618a97078608fc023822912b6271409991d30026156c0118026801b001411f8315138a065c003800506260f0c005895b152e20fc54680730ab5002e0068a94800b0014005801f000e2584012800d12be256c85b82e1003500964ae80550126256c565892c803f1e6c4ad80710019006e5e2894e80170014005801b003e009454e8a9703c606c400389cb216e05841708a6904ee03ac05f850307ea29ea012c00b0036007c00280070f3608fc54a83b5063229940238277138a086c16b830b22e20bb200fc007012604f454b401b804a0036007801b003d002e002800b008217ec00380f7009e271400683c3061200ea027c0050016010404c819503bd010605b8a930eee271a005c0050082024c54c8657001501060028093008205b40ca89c880831964002800b800e42dc1708bc503fe26f40d8883f04c611ec53180d300162982002c9bf004a29d4020800514e229dc4a8883f08f629bc2408a6d0016034a020c0250f36006c53840258ad6001a00fc00d1539006e00789c9153219844af801b004a08fc090847915160c643db8097152212cc0b1877e80370fb40124005801a0012007c00d000a197c012823f0632011c10d848312ba24b423e83f101a601144ac8ba90e7a1bbc007831512a1003e18590d2801b009400689c9090624b2006c1b507da037c39f875f001a003c246895e801f1634262861e801b2a64241895c800b120c4b04003801a15ac002830900060d941b783730682140c4ba8313003600bc0a9801f0ca6003a00fc2c30146264c0378feb010e171417f880280370dcc1b7836500060014006856b12ea0c4c281823f00360bac06a8279048e08cc00f807b05a201e4199401f8a06006c09881690665003629f800d0002179c003400d800214fc1b98003000a08bc2b68235047e0ce408382cf034e0bd403b400580ea000c11f8005049608cc1b28327064a2034321819708da08b2002c03301fd000e03a804103d608fc1b2836f0a7e000c2b282e1003e013c1a08503005e0c4c191832124c6194c80082f70b7a005c03480890019000e1b785030682010400281eb00b200bc18c800324c501661b7804103d608fc027c059049501060f580610082013c020813106de0d9429f807503d608fc1238547089e072c04882a7101603ea020c37306de0d9429f8075100a07ac046823f014a221c1d88040814b08fc123824b014a1ef438680a7016a3ecc7e582e91d65029e56480ab014e3a52055c20311e5029e7278dc702063aaa052c23f048e092c2d480c9014e02ac2e280a5018e0c5c06a40ab83b2041414a83b10a41029e2d4823f048e2adc06a81d3014a1c441d88d98814b03242e280c70f360a9a046c8e9026208fc12380e701c632241c18c8f0ca62adc22f80d5058d01ee03d805302a2064402a40778aa6055403b4041808232b41568cc0811709ac02a4063824e018a040c1ad0356015203cc2e123c101b65f1818917dd019e05080ec80ab015403681c3022a029c1868079048205ac371873d0e2a08fc040806700e20c640618199008e47d404581710086279c36281c681170204053823f00da070c18c804723ea015408a830d00f209040b586e30e7a1cc403390ed07ae083c87981c680ab01b40e18071029e0154052820e80ab)) (q (ReplayFast.packedGroup 5 0xc019823324124184002833b244a043c005803f009200ec152835709060da41f281910589000e00380090026000485b81f300ea000c11f885f043204bc8e980cb0256109401a806d0212017438286db001a0a6c1368fef006d003607082ab023100260038013000242dc02f80750012474c0958021108e28cc14d4007800201d4003800d001e08cc0028049000242dc03a8233000a01e4017400f8002000c054816706261e1c013885c801b000400381f300ea003c1198005001a002a007c00100a625d403a80030152059c00e8313261e0102003c0750012001c16d82d901162682003c001002a01d44ba8007004a003c1198004801f014c03a800302ce007414187e50081000604180750002084c2a087891f2608cc5218107000e0044015802505060cbc1734001800204bc000801900020aac189800f0006083411f82471896007a007c3210002004c001823f000e0bcc00482e723a604ac0d281a30036317c7f687e70052091c15e899e8003010c007905308e2000c11f800102ca005c1708569007a01a41348653004a00e402d827c802f041c0038025005a303c13f400f80520c8c19083190626010c11f8031008a0b8400b800f258a03840114045800600040b2831904560b9c1358fed0215010e001804308e2115c5c0878705c20252021c00308ae00a4018c003047e0c4c3c389810f7a0edc011400f801e0a4c03180308083495c2e293870b8e0bba005c24d001500160258004800f093400340018002075a01fc24d045900ee126820080733e840024037849a21b2017c24d058500b65638004805721dc002402780020192011c0010a41007e00091be803b000473b401b81ae0012006c00d00a5000611f801b0012000404181cd0406007415588ed0706000c1db860a803b000404182030305006e00d81f3000600040e680a102ce01b487a823f084a03047e8801e803707cc00081cd003a000c00d85bb08e2004c87a8461160a10d200ec029047e000c0e6885f03e6000404191ed039e1ae4381820d003a2e2c47680e100464a3c9d08eec804700045c8401d8006000404181cd003a182c1db8382803b07cc11f8003003a004c01183b721ea10948558aaa8047073442f80010046109c07083b1052e243401783691f1d008e0008b9c803b00a411f8001039a00743de81d9052e02b4695401f8002073408c8067076e01b200dc0010552023a000c003003e00040e6801b0046020c08e820300a1006e004801f047e00040e681f30036008e0868ff10225006e0e6885f010600e408e801b039e014401588070d71007e0e68001047e02a462e828b0495005603a81068003) (ReplayFast.packedGroup 1 0x83000201d4003801300060c9c00c92250256190c119810f053e00fc0024003800e0024009800112ea42dc0f980750626))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28725 : (runProg 6 (evenMask 217) (s28725,get4 s28725 0) p28725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h76 h78 h86 h88 h90 h96 h100 h102 h108 h116 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z981 24),(R Z5192 u78 78),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2084,Z6467,Z2084,Z2084⟩,⟨(R u127 Z3152 127),Z7112,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u100 Z174 100),Z4714,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1285 u90 90),(R Z5491 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2258 44),Z6718,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3351,(R Z7247 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z414 1),(R Z4880 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1495 u95 95),Z5852,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2503 u108 108),Z6839,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3637,(R Z7488 u122 122),Z3637,Z3637⟩⟩,⟨⟨Z696,(R Z5037 u76 76),Z696,Z696⟩,⟨Z1911,Z6104,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6985,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3882,Z7714,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4440,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),Z5251,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,Z6543,Z2134,Z2134⟩,⟨Z3211,Z7135,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4748 u76 76) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1302 26),Z5596,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2341,Z6738,Z2341,Z2341⟩,⟨Z3455,(R Z7271 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u26 Z471 26),Z4899,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u96 Z1644 96),(R Z5872 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2533 113),(R Z6873 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3697,Z7595,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5054 u76 76) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1932 38),Z6148,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2849 127),Z7014,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z4024,Z7757,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4503 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1122 86),Z5297,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2153,(R Z6599 u122 122),Z2153,Z2153⟩,⟨(R u127 Z3248 127),(R Z7172 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4776,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1376,Z5691,Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6762,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3501,Z7333,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z551 79),(R Z4925 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z5999,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6901,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3760,Z7644,Z3760,Z3760⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z6211,Z1989,Z1989⟩,⟨(R Z2961 u122 122),Z7045,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨(R Z4096 u76 76),Z7819,(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5437,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u44 Z2193 44),Z6648,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3272 63),Z7219,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4812,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u96 Z1425 96),(R Z5832 u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6811,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3566,Z7377,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z621 15),(R Z4965 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z6061,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6959,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3848,Z7676,Z3848,Z3848⟩⟩,⟨⟨Z949,(R Z5172 u78 78),Z949,Z949⟩,⟨(R u38 Z2033 38),Z6300,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3061 127),Z7071,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4344,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,Z5217,Z998,Z998⟩,⟨Z2110,(R Z6491 u122 122),Z2110,Z2110⟩,⟨(R u127 Z3163 127),Z7118,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4728 u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1290 26),(R Z5496 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6722,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3357,Z7251,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z434 65),Z4885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z5858,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6846,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3644,Z7576,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z731 15),(R Z5041 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1918 u102 102),Z6123,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6993,Z2750,Z2750⟩,⟨Z3886,(R Z7732 u122 122),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z35,Z4456,Z35,Z35⟩,⟨(R u86 Z1057 86),(R Z5255 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2138 44),Z6556,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3225 u122 122),Z7145,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z244,(R Z4753 u78 78),Z244,Z244⟩,⟨(R u26 Z1306 26),(R Z5635 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2345,Z6742,Z2345,Z2345⟩,⟨Z3462,(R Z7277 u122 122),Z3462,Z3462⟩⟩,⟨⟨Z481,Z4903,Z481,Z481⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5959,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2537 113),Z6884,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3725,(R Z7604 u122 122),Z3725,Z3725⟩⟩,⟨⟨Z758,(R Z5060 u78 78),Z758,Z758⟩,⟨(R u38 Z1936 38),(R Z6167 u122 122),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u24 Z2875 24),(R Z7021 u122 122),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z4036,(R Z7768 u122 122),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4628,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5302,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2167,Z6607,Z2167,Z2167⟩,⟨(R u127 Z3253 127),Z7180,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4780,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1392 u95 95),Z5700,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2366 38),Z6768,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3519,Z7351,Z3519,Z3519⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4934 u76 76) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨Z2594,Z6908,Z2594,Z2594⟩,⟨Z3764,Z7650,Z3764,Z3764⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2004,Z6228,Z2004,Z2004⟩,⟨(R u26 Z2984 26),(R Z7052 u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R Z4106 u76 76),(R Z7832 u122 122),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1192 24),Z5442,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2237 u108 108),Z6660,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3296 127),Z7225,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z375,Z4834,Z375,Z375⟩,⟨Z1447,(R Z5836 u120 120),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6819,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3578,(R Z7387 u122 122),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z657 79),(R Z4989 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6069,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6969,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3861,(R Z7687 u122 122),Z3861,Z3861⟩⟩,⟨⟨Z964,(R Z5177 u78 78),Z964,Z964⟩,⟨Z2040,Z6408,Z2040,Z2040⟩,⟨Z3071,Z7096,Z3071,Z3071⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4354,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1010,Z5235,Z1010,Z1010⟩,⟨Z2116,Z6507,Z2116,Z2116⟩,⟨Z3175,Z7122,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z200 1),(R Z4736 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1294 26),Z5501,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2319,Z6729,Z2319,Z2319⟩,⟨Z3376,Z7257,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z446 65),Z4890,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1519 26),(R Z5863 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),Z6856,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3661,Z7584,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z737 15),(R Z5046 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,Z6132,Z1923,Z1923⟩,⟨(R u86 Z2797 86),Z6999,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3990,Z7741,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4468,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1108 86),Z5288,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2145,(R Z6568 u122 122),Z2145,Z2145⟩,⟨(R Z3229 u122 122),Z7154,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4763 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1341,(R Z5647 u120 120),Z1341,Z1341⟩,⟨Z2351,Z6748,Z2351,Z2351⟩,⟨Z3488,(R Z7289 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4915 u76 76) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6891,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3733,Z7616,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z763 15),(R Z5067 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1940 38),Z6188,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2921 49),(R Z7036 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z4048,(R Z7781 u122 122),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4640 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1132 24),(R Z5307 u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6623,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3260 127),(R Z7187 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4800,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1397 26),(R Z5706 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2377,Z6775,Z2377,Z2377⟩,⟨Z3536,Z7356,Z3536,Z3536⟩⟩,⟨⟨(R u44 Z580 44),(R Z4954 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1788 u36 36),(R Z6027 u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6913,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3823,Z7660,Z3823,Z3823⟩⟩,⟨⟨(R u86 Z902 86),(R (R Z5124 u78 78) u120 120),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2016,Z6255,Z2016,Z2016⟩,⟨(R u63 Z3025 63),Z7057,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4111 u76 76) u120 120)⟩⟩,⟨⟨⟨Z146,Z4692,Z146,Z146⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5450,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u44 Z2243 44),Z6693,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3318,Z7229,Z3318,Z3318⟩⟩,⟨⟨Z392,Z4842,Z392,Z392⟩,⟨Z1470,Z5842,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6827,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3591,Z7413,Z3591,Z3591⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4999 u76 76) u120 120),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1857 100),Z6076,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2706 49),Z6974,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3873,Z7691,Z3873,Z3873⟩⟩,⟨⟨Z969,(R Z5183 u78 78),Z969,Z969⟩,⟨Z2050,Z6416,Z2050,Z2050⟩,⟨(R u116 Z3106 116),Z7101,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1017 u88 88),(R Z5244 u120 120),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2125,Z6535,Z2125,Z2125⟩,⟨Z3198,Z7129,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z225 65),(R Z4744 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1298 26),(R Z5506 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2329,Z6733,Z2329,Z2329⟩,⟨Z3434,Z7265,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z452 65),Z4894,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5868,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2529 113),Z6865,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3684,Z7589,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z744 79),(R Z5050 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1928 38),Z6140,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),(R Z7008 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z4002,Z7748,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1112 86),Z5293,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2149 44),Z6579,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3239 63),Z7161,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4767 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1367,(R Z5651 u120 120),Z1367,Z1367⟩,⟨Z2358,Z6754,Z2358,Z2358⟩,⟨Z3495,Z7322,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4919 u76 76) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5991,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6895,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3741,(R Z7629 u122 122),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z793 79),(R Z5071 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1944 38),Z6200,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2953 113),Z7041,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4072 u76 76),(R Z7802 u122 122),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4656,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,(R Z5311 u120 120),Z1171,Z1171⟩,⟨(R Z2187 u122 122),Z6631,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3266 63),Z7215,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z349,Z4808,Z349,Z349⟩,⟨(R u26 Z1408 26),Z5824,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6806,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3550,Z7368,Z3550,Z3550⟩⟩,⟨⟨Z586,(R Z4961 u76 76),Z586,Z586⟩,⟨(R u100 Z1797 100),Z6036,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2632 113),Z6922,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3830,Z7669,Z3830,Z3830⟩⟩,⟨⟨Z922,(R (R Z5135 u78 78) u120 120),Z922,Z922⟩,⟨Z2028,Z6280,Z2028,Z2028⟩,⟨(R u127 Z3050 127),Z7066,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4704,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1274,Z5481,Z1274,Z1274⟩,⟨(R u44 Z2249 44),(R Z6711 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3324,Z7238,Z3324,Z3324⟩⟩,⟨⟨(R Z403 u88 88),Z4847,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1480,Z5848,Z1480,Z1480⟩,⟨Z2478,Z6832,Z2478,Z2478⟩,⟨Z3613,Z7428,Z3613,Z3613⟩⟩,⟨⟨Z692,(R Z5032 u76 76),Z692,Z692⟩,⟨Z1871,Z6095,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6980,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3878,Z7697,Z3878,Z3878⟩⟩,⟨⟨Z973,(R Z5188 u78 78),Z973,Z973⟩,⟨Z2065,(R Z6447 u122 122),Z2065,Z2065⟩,⟨(R u63 Z3127 63),Z7108,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z982 24),Z5209,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2104,Z6472,Z2104,Z2104⟩,⟨(R u127 Z3153 127),Z7114,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u100 Z177 100),Z4716,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1286 u90 90),Z5492,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2261 44),Z6719,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3352,Z7248,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z415 1),Z4881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1496 u95 95),Z5853,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2505 u108 108),Z6840,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩,⟨⟨Z697,(R Z5038 u76 76),Z697,Z697⟩,⟨Z1912,Z6108,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6986,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3883,(R Z7717 u122 122),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4444,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1051 86),Z5252,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,Z6547,Z2135,Z2135⟩,⟨Z3217,(R Z7136 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z237 65),(R Z4749 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1303 26),Z5628,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2342,Z6739,Z2342,Z2342⟩,⟨Z3456,Z7272,Z3456,Z3456⟩⟩,⟨⟨Z472,Z4900,Z472,Z472⟩,⟨(R u96 Z1645 96),Z5890,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2534 113),Z6879,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3699,(R Z7596 u122 122),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5055 u76 76) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1933 38),Z6155,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),(R Z7015 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z4028,(R Z7758 u122 122),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5299,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2154,(R Z6600 u122 122),Z2154,Z2154⟩,⟨(R u127 Z3249 127),Z7175,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4777,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1388 u95 95),Z5692,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2363 38),(R Z6763 u122 122),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3505,Z7341,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z555 79),(R Z4930 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1736 u36 36),Z6000,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2573 113),Z6904,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3761,Z7645,Z3761,Z3761⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1998,Z6212,Z1998,Z1998⟩,⟨Z2977,Z7046,Z2977,Z2977⟩,⟨(R Z4098 u76 76),(R Z7822 u122 122),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1181 u95 95),Z5438,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2229,(R Z6651 u122 122),Z2229,Z2229⟩,⟨(R u127 Z3291 127),Z7220,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4831,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u96 Z1427 96),Z5833,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z6816,Z2401,Z2401⟩,⟨Z3572,Z7379,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z622 15),(R Z4984 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1845 100),Z6063,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6961,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3854,(R Z7677 u122 122),Z3854,Z3854⟩⟩,⟨⟨Z950,(R Z5174 u78 78),Z950,Z950⟩,⟨(R u38 Z2034 38),Z6304,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3062 127),Z7080,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4346,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1000 116),Z5218,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2112,(R Z6492 u122 122),Z2112,Z2112⟩,⟨(R u127 Z3164 127),Z7119,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u100 Z186 100),Z4732,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1291 26),Z5497,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨Z3359,Z7253,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z437 65),(R Z4886 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1506 26),Z5859,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2515 49),(R Z6847 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3647,(R Z7577 u122 122),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z732 15),(R Z5043 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1919 u102 102),Z6124,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6994,Z2753,Z2753⟩,⟨(R Z3974 u76 76),Z7733,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4458 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),Z5256,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2139 44),Z6563,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3226 u122 122),Z7148,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z247,(R Z4755 u78 78),Z247,Z247⟩,⟨(R u26 Z1307 26),Z5639,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,Z6744,Z2347,Z2347⟩,⟨Z3463,Z7281,Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4904 u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5960,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z6888,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3726,(R Z7611 u122 122),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z759 15),(R Z5061 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1937 38),(R Z6168 u122 122),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2880 u52 52),(R Z7026 u122 122),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨(R Z4038 u120 120),Z7774,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4634,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 Z1128 86) u88 88),Z5303,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2169,Z6608,Z2169,Z2169⟩,⟨(R u127 Z3254 127),Z7181,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4781 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1393 u95 95),(R Z5702 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2367,Z6769,Z2367,Z2367⟩,⟨Z3521,(R Z7352 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u44 Z569 44),(R Z4935 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1782,Z6015,Z1782,Z1782⟩,⟨(R u49 Z2606 49),Z6909,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3765,(R Z7651 u122 122),Z3765,Z3765⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2006,(R Z6231 u122 122),Z2006,Z2006⟩,⟨Z2986,Z7053,Z2986,Z2986⟩,⟨(R Z4108 u76 76),(R Z7842 u122 122),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4684 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1201 24),Z5447,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2238 u108 108),Z6667,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7226 u122 122),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z380,(R Z4835 u120 120),Z380,Z380⟩,⟨Z1467,Z5839,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6821,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3579,Z7393,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z658 79),(R Z4995 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1851 100),Z6071,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6970 u122 122),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3862,Z7688,Z3862,Z3862⟩⟩,⟨⟨Z965,(R Z5178 u78 78),Z965,Z965⟩,⟨(R u38 Z2044 38),Z6409,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u44 Z3083 44),Z7097,(R u44 Z3083 44),(R u44 Z3083 44)⟩,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4356,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1011 116),Z5240,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2119,Z6511,Z2119,Z2119⟩,⟨Z3177,Z7124,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z201 1),(R Z4738 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1295 26),(R Z5503 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,(R Z6730 u122 122),Z2326,Z2326⟩,⟨Z3395,Z7258,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z447 65),(R Z4891 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5864,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 Z2526 113),Z6861,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3672,Z7586,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z741 15),(R Z5047 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1925 38),Z6135,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7000 u122 122),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3992,Z7744,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4484,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1109 86),(R Z5289 u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2146,Z6571,Z2146,Z2146⟩,⟨(R u63 Z3235 63),Z7156,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4764 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1362,Z5648,Z1362,Z1362⟩,⟨Z2352,Z6751,Z2352,Z2352⟩,⟨Z3489,(R Z7292 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4916 u76 76) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6892,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3735,(R Z7617 u122 122),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z765 15),(R Z5068 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1941 38),Z6192,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2929 49),Z7037,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨(R (R Z4052 u76 76) u78 78),(R Z7796 u122 122),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z87,Z4644,Z87,Z87⟩,⟨Z1155,Z5308,Z1155,Z1155⟩,⟨(R Z2184 u108 108),Z6624,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7189,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4801,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1398 26),Z5817,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2380,Z6777,Z2380,Z2380⟩,⟨Z3545,Z7360,Z3545,Z3545⟩⟩,⟨⟨(R u44 Z581 44),(R Z4958 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1789 u36 36),(R Z6028 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6915,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3827,Z7663,Z3827,Z3827⟩⟩,⟨⟨(R u86 Z903 86),(R Z5125 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2024,Z6256,Z2024,Z2024⟩,⟨(R u63 Z3037 63),Z7058,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨Z158,Z4694,Z158,Z158⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),(R Z5451 u120 120),(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,⟨(R u44 Z2245 44),Z6695,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3319,Z7231,Z3319,Z3319⟩⟩,⟨⟨Z394,Z4844,Z394,Z394⟩,⟨Z1471,Z5843,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6828 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3593,Z7416,Z3593,Z3593⟩⟩,⟨⟨Z688,(R Z5000 u76 76),Z688,Z688⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6079,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2707 49),Z6975,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3874,Z7693,Z3874,Z3874⟩⟩,⟨⟨Z970,(R Z5185 u78 78),Z970,Z970⟩,⟨(R Z2055 u36 36),Z6423,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z3115 116),Z7105,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z2128,Z6536,Z2128,Z2128⟩,⟨Z3200,Z7130,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z226 65),(R Z4745 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1299 26),(R Z5507 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩,⟨⟨Z455,(R Z4895 u120 120),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5869 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6867,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3686,Z7590,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5051 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1929 38),Z6143,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),Z7009,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z4004,Z7750,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1119 86),Z5294,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u44 Z2150 44),Z6587,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3240 63),(R Z7162 u122 122),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z300,Z4769,Z300,Z300⟩,⟨Z1369,Z5683,Z1369,Z1369⟩,⟨(R u38 Z2359 38),Z6756,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3496,Z7324,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4920 u76 76) u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6897,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3756,(R Z7632 u122 122),Z3756,Z3756⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5072 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1948 38),Z6204,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2955 113),Z7042,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4076 u76 76),Z7806,(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4658,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5312,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6639,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3267 63),Z7216,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z353,Z4809,Z353,Z353⟩,⟨(R u26 Z1409 26),(R Z5825 u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2397 u78 78),Z6808,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3551,Z7370,Z3551,Z3551⟩⟩,⟨⟨Z618,(R Z4962 u76 76),Z618,Z618⟩,⟨(R u100 Z1798 100),Z6040,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2633 113),Z6925,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3831,Z7671,Z3831,Z3831⟩⟩,⟨⟨Z938,(R Z5136 u78 78),Z938,Z938⟩,⟨Z2029,Z6288,Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z7067 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4708,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1280,Z5487,Z1280,Z1280⟩,⟨(R u44 Z2252 44),(R Z6712 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3325,Z7241,Z3325,Z3325⟩⟩,⟨⟨(R Z404 u88 88),Z4848,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1482,Z5849,Z1482,Z1482⟩,⟨Z2495,Z6835,Z2495,Z2495⟩,⟨Z3620,Z7446,Z3620,Z3620⟩⟩,⟨⟨Z693,(R (R Z5033 u76 76) u120 120),Z693,Z693⟩,⟨(R u38 Z1873 38),Z6096,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),(R Z6981 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3879,Z7706,Z3879,Z3879⟩⟩,⟨⟨(R u24 Z975 24),(R Z5189 u78 78),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u100 Z2074 100),(R Z6448 u122 122),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3128 63),Z7109,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4242 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4322,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,Z5210,Z984,Z984⟩,⟨Z2105,Z6487,Z2105,Z2105⟩,⟨(R u127 Z3154 127),Z7116,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z179,Z4720,Z179,Z179⟩,⟨Z1287,Z5493,Z1287,Z1287⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6720,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3353,Z7249,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z424 1),Z4882,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1497 u95 95),Z5855,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2509 49),Z6841,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3641,Z7568,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5039 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1913,Z6112,Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6990,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3884,(R Z7722 u122 122),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1052 86),Z5253,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨Z3223,Z7143,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z238 65),(R Z4750 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1304 26),Z5632,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2343,Z6740,Z2343,Z2343⟩,⟨Z3458,Z7274,Z3458,Z3458⟩⟩,⟨⟨(R u26 Z475 26),(R Z4901 u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5902,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2535 113),(R Z6880 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3703,Z7598,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z755 79),(R Z5056 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1934 38),Z6156,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2852 127),Z7018,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z4032,Z7764,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z5300 u120 120),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2155,Z6603,Z2155,Z2155⟩,⟨(R u127 Z3250 127),Z7176,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4778,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1389 u95 95),Z5694,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,Z6766,Z2364,Z2364⟩,⟨Z3506,(R Z7342 u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z556 79),(R Z4931 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1753 100),Z6003,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2574 113),Z6905,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3762,Z7646,Z3762,Z3762⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,Z6220,Z2001,Z2001⟩,⟨(R u26 Z2978 26),Z7049,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4100 u76 76),Z7828,(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4676,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1188 24),Z5439,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2230,(R Z6652 u122 122),Z2230,Z2230⟩,⟨(R u127 Z3293 127),Z7221,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4832,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u96 Z1438 96),Z5834,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6817 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3574,Z7381,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z634 15),(R Z4987 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6064,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6964,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3858,Z7683,Z3858,Z3858⟩⟩,⟨⟨Z960,(R (R Z5175 u78 78) u120 120),Z960,Z960⟩,⟨Z2038,Z6311,Z2038,Z2038⟩,⟨(R u127 Z3063 127),(R Z7081 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1005 116),Z5220,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2113,Z6495,Z2113,Z2113⟩,⟨(R u127 Z3165 127),Z7120,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4733 u76 76) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1292 26),Z5499,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2317,Z6724,Z2317,Z2317⟩,⟨Z3372,Z7255,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z440 65),Z4887,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1507 26),(R Z5860 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2522 49),Z6854,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3649,Z7578,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5044 u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1920 u102 102),Z6128,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),Z6995,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨(R Z3976 u76 76),Z7734,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4460 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5257,Z1075,Z1075⟩,⟨(R u44 Z2140 44),Z6564,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3227,Z7150,Z3227,Z3227⟩⟩,⟨⟨Z249,(R Z4756 u78 78),Z249,Z249⟩,⟨(R u26 Z1308 26),Z5643,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2348,Z6746,Z2348,Z2348⟩,⟨Z3465,(R Z7282 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4906 u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5964,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2540 113),Z6889,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3729,Z7612,Z3729,Z3729⟩⟩,⟨⟨(R u15 Z760 15),(R Z5065 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1938 38),Z6172,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2912,Z7032,Z2912,Z2912⟩,⟨(R Z4040 u120 120),Z7776,(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4636,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5304 u120 120),Z1129,Z1129⟩,⟨Z2171,Z6615,Z2171,Z2171⟩,⟨(R u127 Z3255 127),Z7184,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4782,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,Z5703,Z1394,Z1394⟩,⟨(R u38 Z2368 38),Z6771,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3524,Z7354,Z3524,Z3524⟩⟩,⟨⟨(R u44 Z574 44),(R Z4936 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1786 u36 36),Z6016,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2608 49),Z6910,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3773,Z7653,Z3773,Z3773⟩⟩,⟨⟨Z864,(R Z5120 u78 78),Z864,Z864⟩,⟨Z2007,(R Z6232 u122 122),Z2007,Z2007⟩,⟨Z3018,Z7055,Z3018,Z3018⟩,⟨(R (R Z4109 u76 76) u120 120),(R Z7851 u122 122),(R (R Z4109 u76 76) u120 120),(R (R Z4109 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z4686,Z139,Z139⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),Z5448,(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,⟨(R Z2240 u108 108),(R Z6671 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7227,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z383,Z4836,Z383,Z383⟩,⟨Z1468,(R Z5840 u120 120),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6822,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3585,(R Z7397 u122 122),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z659 79),(R Z4996 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6072,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6972,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3866,Z7689,Z3866,Z3866⟩⟩,⟨⟨Z966,(R Z5179 u78 78),Z966,Z966⟩,⟨(R u38 Z2045 38),Z6411,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u44 Z3087 44),Z7098,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4358 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1012 116),Z5241,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2121,(R Z6531 u122 122),Z2121,Z2121⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z213 1),(R Z4739 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1296 26),Z5504,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,Z6731,Z2327,Z2327⟩,⟨Z3417,Z7263,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z449 65),Z4892,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1530 96),Z5865,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2527 113),(R Z6862 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3680,(R Z7587 u122 122),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5048 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1926 38),Z6136,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2806,Z7001,Z2806,Z2806⟩,⟨Z3998,Z7746,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1110 86),Z5291,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2147 44),Z6572,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3237 63),(R Z7157 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4765 u78 78) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1363,Z5649,Z1363,Z1363⟩,⟨(R u38 Z2356 38),Z6752,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3491,Z7305,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4917 u76 76) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5983,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6893,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3738,(R Z7622 u122 122),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z767 15),(R Z5069 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1942 38),Z6195,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2932 49),Z7038,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4062 u76 76),Z7799,(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4648,Z88,Z88⟩,⟨Z1167,Z5309,Z1167,Z1167⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6627 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3264,Z7192,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z344 79),Z4806,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,Z5819,Z1403,Z1403⟩,⟨Z2386,(R Z6778 u122 122),Z2386,Z2386⟩,⟨Z3546,(R Z7361 u122 122),Z3546,Z3546⟩⟩,⟨⟨(R u44 Z583 44),(R Z4959 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1791,Z6031,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6916 u122 122),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3828,Z7665,Z3828,Z3828⟩⟩,⟨⟨(R Z914 u90 90),(R Z5131 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2025,Z6260,Z2025,Z2025⟩,⟨(R u127 Z3045 127),Z7060,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨Z162,Z4696,Z162,Z162⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨(R u44 Z2246 44),Z6696,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3320,Z7236,Z3320,Z3320⟩⟩,⟨⟨(R Z400 u88 88),Z4845,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1478,(R Z5844 u120 120),Z1478,Z1478⟩,⟨Z2454,Z6829,Z2454,Z2454⟩,⟨Z3595,(R Z7422 u122 122),Z3595,Z3595⟩⟩,⟨⟨Z689,(R Z5029 u76 76),Z689,Z689⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6087,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u49 Z2719 49),Z6976,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3875,Z7695,Z3875,Z3875⟩⟩,⟨⟨(R u24 Z971 24),(R Z5186 u78 78),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u100 Z2061 100),Z6428,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7106 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z5246,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2131,Z6539,Z2131,Z2131⟩,⟨Z3201,Z7131,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z227 65),(R Z4746 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1300 26),Z5508,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2331,Z6736,Z2331,Z2331⟩,⟨Z3452,Z7268,Z3452,Z3452⟩⟩,⟨⟨Z459,Z4897,Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5870 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6868 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3688,Z7591,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z747 79),(R Z5052 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1930 38),Z6144,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2846 127),Z7010,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z4018,Z7752,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1120 86),(R Z5295 u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u44 Z2151 44),Z6588,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3242 63),Z7168,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4771,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,Z5689,Z1371,Z1371⟩,⟨Z2360,Z6757,Z2360,Z2360⟩,⟨Z3498,Z7325,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z531 15),(R Z4922 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5995,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6899,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3758,(R Z7642 u122 122),Z3758,Z3758⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5089 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z6207,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z7043,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4092 u76 76),Z7813,(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4660,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5431,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2189,Z6640,Z2189,Z2189⟩,⟨(R u63 Z3269 63),Z7217,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4810 u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1410 26),Z5826,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6809,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3563,Z7375,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4963 u76 76) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1799 100),Z6052,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2634 113),Z6930,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3842,(R Z7672 u122 122),Z3842,Z3842⟩⟩,⟨⟨Z940,(R Z5168 u78 78),Z940,Z940⟩,⟨Z2030,(R Z6291 u122 122),Z2030,Z2030⟩,⟨(R u127 Z3056 127),Z7069,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4710 u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1282 u90 90),Z5488,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2254 44),Z6713,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3327,Z7244,Z3327,Z3327⟩⟩,⟨⟨(R Z405 u88 88),Z4877,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1483,(R Z5850 u120 120),Z1483,Z1483⟩,⟨(R Z2501 u108 108),Z6837,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3632,Z7451,Z3632,Z3632⟩⟩,⟨⟨Z694,(R Z5034 u76 76),Z694,Z694⟩,⟨Z1886,(R Z6099 u122 122),Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6982,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3880,Z7708,Z3880,Z3880⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z5190 u78 78) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6452,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u63 Z3140 63),Z7110,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4340,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z987 24),Z5215,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2107,Z6488,Z2107,Z2107⟩,⟨(R u127 Z3162 127),(R Z7117 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4724 u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u26 Z1289 26),Z5495,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6721,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3355,Z7250,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z426 1),Z4883,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1499 u95 95),(R Z5857 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2511 49),Z6842,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3642,Z7571,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z730 15),(R Z5040 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1917,Z6120,Z1917,Z1917⟩,⟨(R u113 Z2745 113),(R Z6991 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3885,(R Z7729 u122 122),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1053 86),Z5254,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2137 44),Z6555,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3224 u122 122),(R Z7144 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4751 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1305 26),Z5634,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2344,Z6741,Z2344,Z2344⟩,⟨Z3460,Z7276,Z3460,Z3460⟩⟩,⟨⟨(R u26 Z478 26),(R Z4902 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5955,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2536 113),(R Z6883 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3706,Z7603,Z3706,Z3706⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5058 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1935 38),Z6163,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2855 u120 120),Z7020,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z4034,(R Z7765 u122 122),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4624,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 Z1125 86) u88 88),Z5301,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2156,Z6604,Z2156,Z2156⟩,⟨(R u127 Z3251 127),Z7178,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4779,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1390 u95 95),(R Z5699 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2365 38),Z6767,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3517,Z7343,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z557 79),(R Z4933 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1763 u102 102),Z6007,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),Z6907,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3763,Z7648,Z3763,Z3763⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5099 u78 78) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,Z6227,Z2002,Z2002⟩,⟨(R u26 Z2981 26),Z7051,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R Z4104 u76 76),(R Z7829 u122 122),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4678,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1189 24),Z5441,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2236 u108 108),Z6659,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7223,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4833,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5835 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6818,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3575,(R Z7382 u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4988 u76 76) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1848 100),Z6067,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6967,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3860,(R Z7684 u122 122),Z3860,Z3860⟩⟩,⟨⟨Z961,(R Z5176 u78 78),Z961,Z961⟩,⟨Z2039,(R Z6347 u122 122),Z2039,Z2039⟩,⟨Z3068,Z7095,Z3068,Z3068⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1006 116),Z5221,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2115,Z6496,Z2115,Z2115⟩,⟨(R u127 Z3166 127),Z7121,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z194,(R Z4734 u76 76),Z194,Z194⟩,⟨(R u26 Z1293 26),(R Z5500 u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨Z3375,(R Z7256 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z441 65),Z4888,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z5862,Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z6855 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z735 15),(R Z5045 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),Z6131,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u86 Z2788 86),Z6997,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨(R Z3980 u78 78),(R Z7740 u122 122),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1107 86),Z5285,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2144,(R Z6567 u122 122),Z2144,Z2144⟩,⟨(R Z3228 u122 122),(R Z7151 u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4761 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u26 Z1311 26),(R Z5644 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u38 Z2350 38),(R Z6747 u122 122),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3467,Z7288,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4914 u76 76) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1659,Z5967,Z1659,Z1659⟩,⟨Z2541,Z6890,Z2541,Z2541⟩,⟨Z3730,Z7614,Z3730,Z3730⟩⟩,⟨⟨(R u15 Z762 15),(R Z5066 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1939 38),Z6184,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2920 49),(R Z7033 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4044,Z7778,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4638 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1130 24),Z5306,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2180,Z6616,Z2180,Z2180⟩,⟨(R u127 Z3257 127),Z7186,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4783,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1396 26),(R Z5705 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2375,Z6772,Z2375,Z2375⟩,⟨Z3525,Z7355,Z3525,Z3525⟩⟩,⟨⟨Z579,(R Z4953 u76 76),Z579,Z579⟩,⟨(R Z1787 u36 36),Z6023,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6911,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3774,Z7658,Z3774,Z3774⟩⟩,⟨⟨(R Z887 u22 22),(R Z5123 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2015,Z6248,Z2015,Z2015⟩,⟨(R u63 Z3024 63),Z7056,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),Z5449,(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,⟨Z2241,(R Z6672 u122 122),Z2241,Z2241⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩,⟨⟨Z390,Z4837,Z390,Z390⟩,⟨Z1469,Z5841,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6825,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3589,Z7411,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z660 79),(R Z4998 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6075,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2700,Z6973,Z2700,Z2700⟩,⟨Z3868,Z7690,Z3868,Z3868⟩⟩,⟨⟨Z967,(R Z5181 u78 78),Z967,Z967⟩,⟨(R u38 Z2046 38),Z6412,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3093 u52 52),Z7100,(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4180 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1016 116),Z5243,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2122,(R Z6532 u122 122),Z2122,Z2122⟩,⟨Z3195,(R Z7127 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z221 65),(R Z4743 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1297 26),Z5505,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2328,Z6732,Z2328,Z2328⟩,⟨Z3420,(R Z7264 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z450 65),Z4893,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1535 86),(R Z5867 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),Z6863,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3682,Z7588,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z743 79),(R Z5049 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1927 38),Z6139,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2814 63),Z7002,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z4000,(R Z7747 u122 122),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4492,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1111 86),Z5292,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2148 44),Z6575,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4766 u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1364,(R Z5650 u120 120),Z1364,Z1364⟩,⟨(R u38 Z2357 38),Z6753,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3493,Z7320,Z3493,Z3493⟩⟩,⟨⟨Z512,(R (R (R Z4918 u76 76) u78 78) u120 120),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5984,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6894,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3739,Z7628,Z3739,Z3739⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5070 u78 78) u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1943 38),Z6196,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2952 113),Z7040,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4064 u76 76),Z7801,(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4652,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R Z5310 u120 120),Z1168,Z1168⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6628 u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3265 63),(R Z7201 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4807,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R Z5820 u120 120),Z1404,Z1404⟩,⟨(R Z2395 u102 102),Z6791,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3547,Z7363,Z3547,Z3547⟩⟩,⟨⟨(R u44 Z585 44),(R Z4960 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u100 Z1796 100),Z6032,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6920,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3829,Z7667,Z3829,Z3829⟩⟩,⟨⟨Z917,(R Z5134 u78 78),Z917,Z917⟩,⟨Z2027,Z6272,Z2027,Z2027⟩,⟨(R u127 Z3049 127),Z7062,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4700 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u26 Z1236 26),Z5453,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2248 44),(R Z6699 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3323,(R Z7237 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z401,(R Z4846 u120 120),Z401,Z401⟩,⟨Z1479,(R Z5847 u120 120),Z1479,Z1479⟩,⟨(R u44 Z2465 44),Z6830,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3596,Z7425,Z3596,Z3596⟩⟩,⟨⟨Z691,(R Z5030 u76 76),Z691,Z691⟩,⟨(R (R u100 Z1866 100) u108 108),Z6088,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2727 113),Z6978,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3876,(R Z7696 u122 122),Z3876,Z3876⟩⟩,⟨⟨Z972,(R (R Z5187 u78 78) u120 120),Z972,Z972⟩,⟨(R u100 Z2063 100),Z6444,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3124,Z7107,Z3124,Z3124⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4424,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),Z5250,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,Z6540,Z2133,Z2133⟩,⟨Z3203,Z7133,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z232 65),(R Z4747 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1301 26),Z5591,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2339,Z6737,Z2339,Z2339⟩,⟨Z3454,Z7270,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z465 26),(R Z4898 u120 120),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5871,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6872,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3690,Z7593,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z748 79),(R Z5053 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1931 38),Z6147,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z7012,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z4020,(R Z7753 u122 122),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4502 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1121 86),Z5296,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u44 Z2152 44),Z6595,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3247 63),(R Z7169 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4772,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R Z5690 u120 120),Z1375,Z1375⟩,⟨Z2361,Z6760,Z2361,Z2361⟩,⟨Z3500,(R Z7331 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z550 79),(R Z4924 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6900 u122 122),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3759,Z7643,Z3759,Z3759⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z6208,Z1978,Z1978⟩,⟨(R u113 Z2958 113),Z7044,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4094 u76 76),(R Z7817 u122 122),(R Z4094 u76 76),(R Z4094 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4664 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5436,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u44 Z2191 44),Z6647,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3270 63),Z7218,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4811,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1419 u32 32),Z5828,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6810,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3564,(R Z7376 u122 122),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z620 15),(R Z4964 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1800 100),Z6056,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2635 113),Z6939,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3847,Z7674,Z3847,Z3847⟩⟩,⟨⟨Z948,(R (R Z5169 u78 78) u120 120),Z948,Z948⟩,⟨(R u38 Z2032 38),(R Z6292 u122 122),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3057 127),Z7070,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4712 u120 120),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1283 u90 90),Z5490,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2255 44),Z6714,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3328,Z7246,Z3328,Z3328⟩⟩,⟨⟨Z406,Z4879,Z406,Z406⟩,⟨(R Z1494 u95 95),(R Z5851 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2502 u108 108),(R Z6838 u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3633,Z7484,Z3633,Z3633⟩⟩,⟨⟨Z695,(R Z5036 u76 76),Z695,Z695⟩,⟨Z1897,(R Z6100 u122 122),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6983,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3881,(R Z7711 u122 122),Z3881,Z3881⟩⟩,⟨⟨Z978,(R (R Z5191 u78 78) u120 120),Z978,Z978⟩,⟨Z2083,Z6455,Z2083,Z2083⟩,⟨(R u127 Z3151 127),Z7111,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28725 ok28725)
