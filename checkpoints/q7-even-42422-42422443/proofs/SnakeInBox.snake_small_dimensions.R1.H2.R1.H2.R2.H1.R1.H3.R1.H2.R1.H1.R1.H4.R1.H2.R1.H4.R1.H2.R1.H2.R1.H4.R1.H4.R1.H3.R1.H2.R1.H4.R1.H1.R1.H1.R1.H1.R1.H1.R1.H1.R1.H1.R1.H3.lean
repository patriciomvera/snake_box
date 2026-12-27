import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 83567179038744) (lf 6509830169) (lf 6509830169)) (node (lf 15369543813) (lf 100063611715638) (lf 15369543813) (lf 15369543813)) (node (lf 16040714415) (lf 111062620389426) (lf 16040714415) (lf 16040714415))) (node (node (lf 110511187370117) (lf 89619862323216) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351139265865949196) (lf 1080949679992438812) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8781650092016033906830) (lf 981897976518230094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615723) (lf 884828) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728584) (lf 1080959579020197934) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407855638) (lf 1008908577555300392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 1826924) (lf 999919527894007962) (lf 999919527894007962)) (lf 8658067521)) (node (node (lf 3959660571) (lf 684626311150501904) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 131948912050220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 9395896332) (lf 7047274567) (lf 7047274567)) (lf 3408175))) (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 837753101628162072) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 8043744288718243676218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7718199347) (lf 12348915768) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 11476770955) (lf 11476770955)) (node (lf 1425552) (lf 8264979100320919928860) (lf 1425552) (lf 1425552)) (node (lf 16309248211) (lf 122604674023432) (lf 16309248211) (lf 16309248211)) (node (lf 68727732084845) (lf 9002857885863061717048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 981884785264377910) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 138551887888424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 122609640030288) (lf 1827035) (lf 1827035)) (lf 3285391)) (node (node (lf 51129237069845) (lf 1080943082922639376) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311917) (lf 117655797940268) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 12348489748) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 8043708241229526974488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 1008926169741606976) (lf 14698537163) (lf 14698537163)) (node (lf 13724918087124272316468) (lf 13154058308) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 86321394720907) (lf 113260637044776) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213615283) (lf 1135017067730141212) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215151174) (lf 12819251250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754468946108) (lf 103360267747388) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 5838921751) (lf 119857706909760) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119897) (lf 1135039055815114792) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 101164197019656) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 103364630364300) (lf 927851484065415184) (lf 103364630364300) (lf 103364630364300)) (node (lf 516155) (lf 1080973873409556526) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 6174736404) (lf 7315742763) (lf 7315742763)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 927827290380107804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1080983770759037018) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 127556905664586) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 113260637044780) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 138546786959400) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346977304) (lf 655423) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2105535)) (node (node (lf 48932092846101) (lf 981897979403911246) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 109963377033260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 846751502910849032) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 1269911) (lf 702645112806801432) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 963880283500363828) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 97867943788586) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3260753)))) (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 10805813401) (lf 1008889885857513496) (lf 10805813401) (lf 10805813401)) (node (lf 12027664488512300269574) (lf 109963377573942) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856913489) (lf 127555295051826) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 900803497552822404) (lf 107212584615960) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 900815593455075356) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 8855419057754612645974) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255135803) (lf 16375513196) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956873) (lf 98966985769012) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 117653516058664) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 122607492595762) (lf 68725987057755) (lf 68725987057755)) (lf 8657969249)) (node (node (lf 10537361547) (lf 684626316250775568) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 117661166649388) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 9396125708) (lf 16577798375) (lf 16577798375)) (lf 3162419))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 25841275035655) (lf 1008889885857677336) (lf 25841275035655) (lf 25841275035655)) (node (lf 110514274869385) (lf 117661166649408) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662515) (lf 111063291478076) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 927831143905607708) (lf 11476885643) (lf 11476885643)) (node (lf 16107552912) (lf 109961632284700) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 1564692) (lf 16443400389) (lf 16443400389)) (node (lf 70926889492541) (lf 909828287046959160) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15944596496403) (lf 102265520652346) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136309) (lf 1135020364117164072) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555800657) (lf 122609640112210) (lf 53332555800657) (lf 53332555800657)) (lf 3178761)) (node (node (lf 51131384569869) (lf 927820693310373904) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 119854821228588) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860028456) (lf 13556596756) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440961))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 9298122867041077215256) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504331) (lf 963883583377424462) (lf 14698504331) (lf 14698504331)) (node (lf 16443662517) (lf 134153572876356) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731940485) (lf 123156241842216) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 9298239962830412316700) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 12616982588) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 1044938474891575356) (lf 1056887) (lf 1056887))) (node (node (lf 14429659287) (lf 138549404860480) (lf 14429659287) (lf 14429659287)) (node (lf 66524279021593) (lf 1008901980485435436) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 111059801817096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326229)) (node (node (lf 778273) (lf 1080973871396290576) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 900819993112264756) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 97867675353126) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 22541129293829) (lf 734170311808974864) (lf 22541129293829) (lf 22541129293829)) (node (lf 129205167022219) (lf 85769960357916) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028331806791) (lf 123158725066848) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306077785) (lf 720976) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222795) (lf 123158389325868) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 837768490630152232) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 14094426194) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 84628054252196339615170568) (lf 1135020366734786638) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001394393267) (lf 1135007169977434156) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315726437) (lf 9395404812) (lf 7315726437) (lf 7315726437)) (lf 3424553)) (node (node (lf 1237135) (lf 819738698689347608) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 109963243356212) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584210991) (lf 108863060230186) (lf 7584210991) (lf 7584210991)) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 810731500105793560) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 1008908577555349562) (lf 127007486189767) (lf 127007486189767)) (node (lf 13577380161132323209296) (lf 107764488110136) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1006739467) (lf 89620398735384) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 900818891990007836) (lf 11745452175) (lf 11745452175)) (node (lf 12396716473473078771728) (lf 9298239996915272777818) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980598971) (lf 846767996659007526) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715081) (lf 98966986227764) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 8053588008) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 122608163717180) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17249050849)) (node (node (lf 14698111123) (lf 900805697044971536) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 13422755884) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 846753701128798220) (lf 16040911015) (lf 16040911015)) (lf 3326259))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 927851484602286104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514207752328) (lf 13422755904) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315699) (lf 12617220156) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 85769960554524) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16376283332) (lf 14965997588) (lf 16376283332) (lf 16376283332)) (node (lf 68726792364093) (lf 1098979471933440056) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182728842672787832836) (lf 981886984287633466) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 1008926169741606952) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095471648) (lf 14966161500) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 810727102059282448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 1135030259721961516) (lf 139100906021021) (lf 139100906021021)) (node (lf 131957033582820) (lf 884756) (lf 131957033582820) (lf 131957033582820)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 1008889887468552216) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 113263120416846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135041812513980596) (lf 13288276038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 138549404860456) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 102258474057768) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 13154902084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007711) (lf 127550328864848) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 119860190535770) (lf 14429642887) (lf 14429642887)) (node (lf 101717040857240) (lf 837768490630152236) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (lf 3490073)) (node (node (lf 188431) (lf 963849493148254224) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 9297996781644673400884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722712109) (lf 108862791794726) (lf 62129722712109) (lf 62129722712109)) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 783715955024183312) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944578863022218) (lf 819740897712635932) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 138551887888504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500640313) (lf 16375513168) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 138549404860460) (lf 13892968591) (lf 13892968591)) (node (lf 134702859460787) (lf 1008905279020367912) (lf 134702859460787) (lf 134702859460787)) (node (lf 104575551798932480008470554) (lf 1564764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1958111)) (node (node (lf 101715631349897) (lf 117658683899990) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 1008908577555300396) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 91268860657676) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 1826959) (lf 963853888912687128) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 8855401024664405458996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 11409260586) (lf 16175194347) (lf 16175194347)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 819738699360550936) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 927851486883987514) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 115461069619256) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 1008895936929988632) (lf 2885902347) (lf 2885902347)) (node (lf 16040452239) (lf 819740902141902876) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668770955282) (lf 1826879) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 97863783383090) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 100066497396790) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 119860189937704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 122609103142986) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 79169132494864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 113257751363628) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870068535266164902) (lf 76971988680716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 1080973871933161496) (lf 127005875298439) (lf 127005875298439)) (node (lf 127556839309448) (lf 113257751363648) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727597867061) (lf 108864805060676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887652990688889487364) (lf 100066497314856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619602099) (lf 981894680399265820) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 14966636582) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 882808886426894396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182836931263069331460) (lf 1135009371618508858) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 1080987063388209192) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752589668512) (lf 74774038609928) (lf 140752589668512) (lf 140752589668512)) (lf 3375377)) (node (node (lf 846764701413228684) (lf 900822189719633936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1135011022429913244) (lf 6862999539014284247086) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 131957033566408) (lf 101162317971476) (lf 131957033566408) (lf 131957033566408)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 58827831877675) (lf 810733698323644444) (lf 58827831877675) (lf 58827831877675)) (node (lf 13557596300) (lf 1080981571735781462) (lf 13557596300) (lf 13557596300)) (node (lf 7986667575) (lf 134153707094086) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 102265520603180) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 117653515894824) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 13288333382) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 127550597431376) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301641) (lf 131954818023491) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 1008905279020367916) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 1319063) (lf 900805697581842456) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 1080962874132135988) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 11140825126) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539279))) (node (node (node (lf 110510650499207) (lf 89619861864464) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 927827290380140572) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 963883578008715342) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955258445145505848) (lf 15570108504) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361882121) (lf 109962841055278) (lf 44531361882121) (lf 44531361882121)) (node (lf 134153036538034) (lf 109963377033256) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003407855819) (lf 15570108511) (lf 138003407855819) (lf 138003407855819)) (lf 2105473)) (node (node (lf 101165338640520) (lf 123156242038880) (lf 101165338640520) (lf 101165338640520)) (node (lf 7010609527555859234970) (lf 13422297132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 103363488743436) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 4362346525) (lf 1134990677302902808) (lf 4362346525) (lf 4362346525)) (node (lf 15369576645) (lf 1080962874669400116) (lf 15369576645) (lf 15369576645)) (node (lf 16040943823) (lf 101167015591986) (lf 16040943823) (lf 16040943823)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 109961363685400) (lf 4362346513) (lf 4362346513)) (node (lf 15369543813) (lf 927851486615552054) (lf 15369543813) (lf 15369543813)) (node (lf 8855513644349823500462) (lf 11946033202) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 110511187435657) (lf 1134996725959720976) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 85769960390684) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 9298140911126400680014) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615707) (lf 16375513180) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512712200) (lf 95668451344430) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407757334) (lf 102262634922024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 16376127604) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8658034801)) (node (node (lf 6107144219) (lf 684626312492679184) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 8053588012) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 9395961868) (lf 7047274535) (lf 7047274535)) (lf 3457327))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 109961363849240) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 9298140900131284402234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 134152767569976) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 1966254) (lf 8855274910680699322396) (lf 1966254) (lf 1966254)) (node (lf 14698569875) (lf 12818939916) (lf 14698569875) (lf 14698569875)) (node (lf 68727732019261) (lf 882806687403638840) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 1008906383028650038) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1008919572671741992) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 14965997648) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 33537050976269) (lf 79172890591248) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1135024762163740716) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 12616957972) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 8265069170114444247064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772278987) (lf 1080987063388209216) (lf 15772278987) (lf 15772278987)) (node (lf 13724936101522781798452) (lf 13154091076) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940491) (lf 117658683621416) (lf 9731940491) (lf 9731940491)) (node (lf 133602810945683) (lf 7896134290838605381660) (lf 133602810945683) (lf 133602810945683)) (node (lf 103366625961301253300994070) (lf 14966734898) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105000128700) (lf 1044938474623008828) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10268893331) (lf 123156241842240) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 138546787581992) (lf 35737953443865) (lf 35737953443865)) (node (lf 876647) (lf 103363220307976) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 103364831715468) (lf 963880281084444688) (lf 103364831715468) (lf 103364831715468)) (node (lf 516151) (lf 1135017068938100782) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 7248478228) (lf 7181262891) (lf 7181262891)) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 89620667195420) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816082649227) (lf 981870486713860124) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 119860190183514) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577650871) (lf 13556875338) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 117658683621420) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 109962840096808) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549304248486510616) (lf 1564752) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2056439)) (node (node (lf 48932092846089) (lf 1008919577168183374) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 1008906378532012076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 846751503984590856) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 1269903) (lf 9297861658262689251352) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 981894682009878580) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 101166478721066) (lf 1957999) (lf 1957999)) (lf 3293521)))) (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 1080947480969183256) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 1135017069474971702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722695761) (lf 11946262578) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 900803498022609030) (lf 810737553325326360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142328850567594852366) (lf 783712105122873372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890756686) (lf 981902374564741206) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980599027) (lf 828753596807315494) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520417976457) (lf 927840490224205876) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 119852807749672) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 105015709204536) (lf 53332555816989) (lf 53332555816989)) (lf 8657969217)) (node (node (lf 12550643867) (lf 702640709391581200) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 119860189937708) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863)) (lf 3227955))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 1080947480969347096) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147913) (lf 119860189937728) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880275) (lf 12617121852) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 981874339434151964) (lf 13624369291) (lf 13624369291)) (node (lf 1966224) (lf 927827290380304412) (lf 1966224) (lf 1966224)) (node (lf 16376283332) (lf 778260) (lf 16376283332) (lf 16376283332)) (node (lf 68727329366109) (lf 101160975990840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004497941) (lf 109963646361658) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558569) (lf 981902372551442472) (lf 35737953558569) (lf 35737953558569)) (node (lf 70925010280529) (lf 122609640243282) (lf 70925010280529) (lf 70925010280529)) (lf 3211529)) (node (node (lf 85835946946058649289785356) (lf 1008885487811002384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 1135026961187029036) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789404873) (lf 655380) (lf 132506789404873) (lf 132506789404873)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 8265123213309972791320) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 981897981886939214) (lf 15772246155) (lf 15772246155)) (node (lf 16980549861) (lf 111063962566726) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537279629) (lf 123151745310760) (lf 10537279629) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 95660598984744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 12819333180) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 9003056046445689634876) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 113263120769102) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 95665565057068) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 9127460872) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 221207) (lf 109960827437072) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 819754096281436212) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 101166210285606) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 734172510832263184) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 1134992876326158364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523106831) (lf 1135030264822464608) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528306077753) (lf 753744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 131952334995500) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136882) (lf 98960341893160) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626206978131) (lf 14966997074) (lf 67626206978131) (lf 67626206978131)) (lf 2023663)) (node (node (lf 84628054252200188107210760) (lf 981902377450422358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399583387) (lf 102258876825644) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 828739301008375820) (lf 7852597349) (lf 7852597349)) (lf 3506473)) (node (node (lf 1564823) (lf 83567179005976) (lf 1564823) (lf 1564823)) (node (lf 178125514752004) (lf 1135017069340753972) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449960527) (lf 111062083518506) (lf 7449960527) (lf 7449960527)) (lf 3293523)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 900818891721572376) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986823) (lf 1080966172667019322) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194345) (lf 108863999754296) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885787659) (lf 927831143637172248) (lf 2885787659) (lf 2885787659)) (node (lf 16040452267) (lf 810733702887145500) (lf 16040452267) (lf 16040452267)) (node (lf 1513271053890756624) (lf 1080987063925211232) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315739) (lf 828755796099006506) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 98964100112436) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 138546787123240) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067548) (lf 122608700555332) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 17248952545)) (node (node (lf 12550627467) (lf 8264843985735028801552) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 138551887888428) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 846753701665669132) (lf 16577781959) (lf 16577781959)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 963880281621315608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044945627757707400) (lf 138551887888448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16309182643) (lf 127555966140476) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 10939105320) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 1134992876326354972) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16376283332) (lf 14966161428) (lf 16376283332) (lf 16376283332)) (node (lf 114852675792889672658419772) (lf 945857082992246840) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182836931263069331474) (lf 1008908582051905594) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136297) (lf 1080983764853276712) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471083827036192) (lf 127550597431391) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 900818891184701456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100905971869) (lf 131949449314348) (lf 139100905971869) (lf 139100905971869)) (node (lf 1080992019110461640) (lf 16375513108) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 9298167903037351002136) (lf 32438747504683) (lf 32438747504683)) (node (lf 13624713357) (lf 1135020369217814606) (lf 13624713357) (lf 13624713357)) (node (lf 2023543) (lf 13288308806) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 95668450738220) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 4295327784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 13154115652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974959) (lf 134148203937872) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 123158725419104) (lf 14429905047) (lf 14429905047)) (node (lf 101717040857240) (lf 98960341893164) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876131) (lf 9127690248) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 778263) (lf 1008885489422041104) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 109963242897460) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129722662957) (lf 111061815083046) (lf 62129722662957) (lf 62129722662957)) (lf 3359055))) (node (node (node (lf 9740061028098951421958) (lf 810737552788455440) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633913991695749628042) (lf 837755296490553372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644899552838074382) (lf 8043744299713359953998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 113643749955258445950943288) (lf 14093582418) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7600842263877932630150) (lf 810743601377476654) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859493557) (lf 98964099989544) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608357357961242) (lf 778332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079)) (node (node (lf 828750302635278472) (lf 1008926174237950042) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001260109995) (lf 1080966172666970156) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 93467883945996) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 8191210140627507527822) (lf 1008889885857480728) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646789) (lf 963869284357554228) (lf 1646789) (lf 1646789)) (node (lf 16175194343) (lf 127554758180906) (lf 16175194343) (lf 16175194343)) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 900819991233216536) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 1008916280176803898) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 12348751928) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 89620399194136) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 837755296893321244) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698602707) (lf 9127321608) (lf 14698602707) (lf 14698602707)) (node (lf 16846119099) (lf 846777890921480248) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 109963377926198) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 123158724870184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1004418179181199434) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 1286173) (lf 109960826781712) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 1135020364117164076) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 11140382740) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 109961364307992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 981902372551442496) (lf 1663051) (lf 1663051)) (node (lf 66528306044981) (lf 111063828348996) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9887652997286160605194) (lf 102265520603176) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 100617462112403) (lf 1008916278163537948) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587159) (lf 11409023018) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224719037) (lf 103360267681852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 13423108160) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 123153356161064) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589668512) (lf 91268592222216) (lf 140752589668512) (lf 140752589668512)) (lf 3440913)) (node (node (lf 87971467575436) (lf 109960826978320) (lf 87971467575436) (lf 87971467575436)) (node (lf 138551150198940) (lf 810743598491795502) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 103359462211604) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 819740897712603164) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1654924) (lf 117661166927958) (lf 1654924) (lf 1654924)) (node (lf 16577880279) (lf 13556645962) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 10939269164) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864371) (lf 123151745122344) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 14966898758) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105591) (lf 1099005860212703312) (lf 2105591) (lf 2105591))) (node (node (lf 48929945346057) (lf 13423108216) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064487979) (lf 98964099989548) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 828737103596027912) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 1319055) (lf 7895909108658213191704) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 98964100087860) (lf 614467) (lf 614467)) (node (lf 13429734148749317144620) (lf 127554489745446) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178833))) (node (node (node (lf 110511187370119) (lf 109962102702096) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723149) (lf 963856087935975452) (lf 59927477723149) (lf 59927477723149)) (node (lf 999912930287337614) (lf 9298122896727891165262) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955257345633878072) (lf 884824) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44532435656713) (lf 927837191689322542) (lf 44532435656713) (lf 44532435656713)) (node (lf 134153036562613) (lf 1080963973643681832) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410684874907) (lf 15571083368) (lf 120410684874907) (lf 120410684874907)) (lf 8658067577)) (node (node (lf 828750302635278472) (lf 1135030262339436640) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029098) (lf 113254932676652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134155989721284) (lf 107761535320076) (lf 134155989721284) (lf 134155989721284)) (lf 3457325)) (node (node (lf 6509830173) (lf 783709901133545496) (lf 6509830173) (lf 6509830173)) (node (lf 13490495621) (lf 1135006070466347060) (lf 13490495621) (lf 13490495621)) (node (lf 16040943791) (lf 103366038880306) (lf 16040943791) (lf 16040943791)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 927825091356885016) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1008916279908368438) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 11946098738) (lf 1974385) (lf 1974385))) (node (node (lf 684626317392527492) (lf 89620398538776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 25841409253391) (lf 1134992876326191132) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 8855446074954330406990) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 15570141288) (lf 8389615675) (lf 8389615675))) (node (node (lf 79724190736521) (lf 1135002774548742190) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 13422297128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331803290) (lf 16375513183) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658034785)) (node (node (lf 6107389979) (lf 7895891089861657165840) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 138546787123244) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 9395994636) (lf 6912794663) (lf 6912794663)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 927825091357048856) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 107764756545596) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 11476787339) (lf 11476787339)) (node (lf 16107552912) (lf 837755300651417628) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 14966423564) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926889558125) (lf 882806688208945208) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161436819) (lf 100066497855542) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1080977167783411752) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 14966030416) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 51129237020685) (lf 1134986279256391696) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 1008926169741606956) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282160193960349040680) (lf 13153894420) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 927825094175735832) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 123153356161088) (lf 13893197963) (lf 13893197963)) (node (lf 13724936103172250566708) (lf 127556503011396) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537246859) (lf 119857706909736) (lf 10537246859) (lf 10537246859)) (node (lf 102816619585683) (lf 8043708243428550230044) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 12819300408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468896956) (lf 1098981670956761148) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10268893319) (lf 131952334995520) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023593) (lf 95661806960684) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 270363) (lf 981894679593959440) (lf 270363) (lf 270363)) (node (lf 516143) (lf 6863008549512073887796) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 7248510996) (lf 16040943819) (lf 16040943819)) (lf 3260743))) (node (node (node (lf 22541129293831) (lf 10939293760) (lf 22541129293831) (lf 22541129293831)) (node (lf 129205167055019) (lf 1008892084880736284) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028331806795) (lf 1135026966287581274) (lf 61028331806795) (lf 61028331806795)) (node (lf 1112522164304265398) (lf 134153975529546) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745239183) (lf 119857706909740) (lf 11745239183) (lf 11745239183)) (node (lf 64325524332597) (lf 1008901980485435432) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248956297240) (lf 778320) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 2056431)) (node (node (lf 84626873552489231146975240) (lf 1008919579315667022) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 1080963973643681836) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 74772696924168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 1564827) (lf 83565836828696) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 1008916279774150708) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 103365502009386) (lf 7584211047) (lf 7584211047)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 83570937135128) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 109963645550650) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323242088) (lf 134152364916786) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900803498022609028) (lf 819744752580083736) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594819598) (lf 6862999529118679597084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513262256791076880) (lf 9298140915524447191126) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980599019) (lf 828753598149492774) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940489) (lf 1008905283517022260) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 123151745286184) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 122607895248952) (lf 68725718605853) (lf 68725718605853)) (lf 8657838145)) (node (node (lf 14698127515) (lf 702640709660016656) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 123158724870188) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257831) (lf 6936804511016068513804) (lf 15638257831) (lf 15638257831)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137479) (lf 83570937298968) (lf 56628540137479) (lf 56628540137479)) (node (lf 128106595131529) (lf 123158724870208) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 115461338054716) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 1008895937198424092) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1008892084880932892) (lf 1466419) (lf 1466419)) (node (lf 1720516) (lf 1826836) (lf 1720516) (lf 1720516)) (node (lf 68727329366077) (lf 1044936275599687736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29138736029701) (lf 927843788759089210) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953558553) (lf 1008923970718318632) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287299617) (lf 1098993770618060882) (lf 53332287299617) (lf 53332287299617)) (lf 3227913)) (node (node (lf 85837127537679366701088780) (lf 1080943082922672144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399665309) (lf 1080987063388209196) (lf 103916399665309) (lf 103916399665309)) (node (lf 132506789388489) (lf 720916) (lf 132506789388489) (lf 132506789388489)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 1333122668064743462) (lf 9298140881439586730008) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129207314800843) (lf 1008919579651211342) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549813) (lf 13288210502) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537246853) (lf 131952334995496) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273753084066) (lf 98959536521256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 14966816828) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 107759387934788) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 117661166649379) (lf 14429642899) (lf 14429642899)) (node (lf 101717040857240) (lf 1135002771930857516) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925349) (lf 9127526408) (lf 1925349) (lf 1925349)) (lf 3408153)) (node (node (lf 221199) (lf 1135017066924834832) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 837768491032854580) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 103365233573926) (lf 15772246187) (lf 15772246187)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 89619861667856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 783712100156801052) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100948774286038799349235726) (lf 131954818089072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305946681) (lf 15570108496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222791) (lf 10939727916) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447603) (lf 109963242799144) (lf 103916265447603) (lf 103916265447603)) (node (lf 67626072694811) (lf 1564760) (lf 67626072694811) (lf 67626072694811)) (lf 2023647)) (node (node (lf 84628054252200188107194376) (lf 981902379597906006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393259) (lf 109963645501484) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 76971182817292) (lf 7047258181) (lf 7047258181)) (lf 3522857)) (node (node (lf 1826967) (lf 109961363652632) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 927840487338524724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 11409162282) (lf 7449731119) (lf 7449731119)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 1008894837687255184) (lf 8264952076524132401176) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023060679) (lf 102262634971194) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248952553) (lf 111063023042616) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 963859940656201752) (lf 5033271307) (lf 5033271307)) (node (lf 11745419407) (lf 9297969746852769595420) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 9298240000213807661152) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 846770195682263082) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 107214464286772) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 113263120072744) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 1004418178912763974) (lf 1826911) (lf 1826911)) (lf 141304157569248)) (node (node (lf 14698111115) (lf 79167790317584) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 1008919572671741996) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781927) (lf 846753701934104588) (lf 16577781927) (lf 16577781927)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 981894680130830360) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044945627757707400) (lf 963883575726948416) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 12617351228) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 95668450738216) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031319405306755432466) (lf 927851484870721564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1999044) (lf 134155384815636) (lf 1999044) (lf 1999044)) (node (lf 114852675792889672658288700) (lf 1044936275599753272) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836929063844724740) (lf 1080966176089964602) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 119854821228584) (lf 66524279136281) (lf 66524279136281)) (node (lf 17181712606) (lf 76974940848136) (lf 17181712606) (lf 17181712606)) (lf 3293453)) (node (node (lf 103914386186381) (lf 810727105817378832) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916332548252) (lf 1135039055815114796) (lf 103916332548252) (lf 103916332548252)) (node (lf 128108541542600) (lf 846777889042399252) (lf 128108541542600) (lf 128108541542600)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 25841543503883) (lf 1080947481506611224) (lf 25841543503883) (lf 25841543503883)) (node (lf 1654980) (lf 981902379933450326) (lf 1654980) (lf 1654980)) (node (lf 8121147479) (lf 127556637229126) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 98966985670700) (lf 1140973575) (lf 1140973575)) (node (lf 1482805) (lf 13422133288) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 14966882372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974943) (lf 7248511056) (lf 974943) (lf 974943))) (node (node (lf 1253401) (lf 131954818023459) (lf 1253401) (lf 1253401)) (node (lf 12416630936) (lf 109963242799148) (lf 12416630936) (lf 12416630936)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 702645107706527768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 927840484519837748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930605) (lf 11140726822) (lf 68727060930605) (lf 68727060930605)) (lf 3457359))) (node (node (node (lf 9740061028098951421956) (lf 819744752043212816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538124898317) (lf 85766202294300) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 8265105228598277226574) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950812216) (lf 14093746258) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 837765199141748782) (lf 1187857) (lf 1187857)) (node (lf 103366442524850) (lf 1135006070465789992) (lf 103366442524850) (lf 103366442524850)) (node (lf 104576584825608357357895706) (lf 1826908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1827007)) (node (node (lf 87971199107208) (lf 1008926176385433690) (lf 87971199107208) (lf 87971199107208)) (node (lf 138001260109979) (lf 102262634922028) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 97865930522636) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 2214830105) (lf 1080947480969150488) (lf 2214830105) (lf 2214830105)) (node (lf 15369576645) (lf 981883682867068980) (lf 15369576645) (lf 15369576645)) (node (lf 16175194319) (lf 11409391658) (lf 16175194319) (lf 16175194319)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 819738703118647320) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 1080973874214862906) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679219) (lf 12348784696) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 89620666974236) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 900822190524940316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 12818907144) (lf 16309215443) (lf 16309215443)) (node (lf 9298289549712696230074) (lf 846777891189915704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 927841589735833654) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 131954818023464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 122609103208522) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 15944730714125) (lf 927820693310341136) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311925) (lf 1008923970718318636) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642343) (lf 11408850964) (lf 66528037642343) (lf 66528037642343)) (lf 3391803))) (node (node (node (lf 107761535877253) (lf 3277173) (lf 107761535877253) (lf 107761535877253)) (node (lf 1035927981531652258) (lf 1135017067461705752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 1008923970718318656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 112434676557187077582389300) (lf 13153992772) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887652997285959254020) (lf 10939269160) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133602945179827) (lf 1080973872201596956) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426915254343) (lf 12819185706) (lf 65426915254343) (lf 65426915254343)) (node (lf 140754468946164) (lf 103361341423676) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3691192343) (lf 113260637044800) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 1135030259721961512) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 93467615510536) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 103364831715482) (lf 1008885487811166224) (lf 103364831715482) (lf 103364831715482)) (node (lf 138551150149788) (lf 109962840244270) (lf 138551150149788) (lf 138551150149788)) (node (lf 7449976939) (lf 103359999082516) (lf 7449976939) (lf 7449976939)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 85766202261532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13557596300) (lf 1135024767264325718) (lf 13557596300) (lf 13557596300)) (node (lf 16577880247) (lf 115462277578826) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 13423108140) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834773) (lf 131948911886376) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882073) (lf 13557555274) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 134148204101712) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 138551888207996) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064422427) (lf 1135006070465789996) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990891) (lf 828737104132898824) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 1564833) (lf 8043483061248158040088) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1135006070465888308) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 11140956198) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211601))) (node (node (node (lf 84122371432581) (lf 963859940119330832) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351112876580225036) (lf 981870486713892892) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998050958) (lf 8265123242996786741326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056315) (lf 16375513176) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 981880387217866798) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 100063611633704) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 1564780) (lf 138003407790235) (lf 138003407790235)) (lf 8658067569)) (node (node (lf 101165808427144) (lf 1135039058432458864) (lf 101165808427144) (lf 101165808427144)) (node (lf 9224227824150620029082) (lf 117653516058668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455)) (lf 3506477)) (node (node (lf 2214797329) (lf 810731499300421656) (lf 2214797329) (lf 2214797329)) (node (lf 1876165) (lf 837769590544482358) (lf 1876165) (lf 1876165)) (node (lf 16040911055) (lf 107764085456946) (lf 16040911055) (lf 16040911055)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 6510092321) (lf 963853888912719896) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 1080973873946427446) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 11946131506) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900799099506311300) (lf 89620398571544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810471) (lf 783712101364776988) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 8265123247394833252438) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332443) (lf 134155988795496) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956877) (lf 819754099167117364) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 113254932676648) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 16376389748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753)) (node (node (lf 10537361555) (lf 8264825971336519286800) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 113263120072748) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 963853888912883736) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 113263120072768) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662547) (lf 108864268189756) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 89620667170844) (lf 13624270987) (lf 13624270987)) (node (lf 16107552912) (lf 9297996768450533867548) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 122604942458892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889492573) (lf 891813887195267128) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 945853788618670227) (lf 1135007172595253302) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813353) (lf 113257751363624) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 122609640079442) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 51131384569877) (lf 109960826814480) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 1080983764853276716) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196226605860044840) (lf 13288128532) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 8043744270026546003992) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772377291) (lf 131949449314368) (lf 15772377291) (lf 15772377291)) (node (lf 16980549875) (lf 13154222148) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720901) (lf 123151745089571) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 8043744272225569259548) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 14966784056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056891) (lf 103361341521980) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 10939727936) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 109962840096812) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 108860778528776) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 270359) (lf 1008916277358231568) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 819754092523339828) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 93469628776486) (lf 16040943787) (lf 16040943787)) (lf 3293511))) (node (node (node (lf 22541666164743) (lf 119857706909763) (lf 22541666164743) (lf 22541666164743)) (node (lf 129204361715851) (lf 1080949679992406044) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139599) (lf 1080987069293920352) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528440295513) (lf 14093533264) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892722831) (lf 123156241842220) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 819754091852234792) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1826896) (lf 1794139) (lf 1794139)) (lf 2056415)) (node (node (lf 84628054252200188107210772) (lf 113260637388878) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648923) (lf 100063611633708) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 74774039166984) (lf 1876069) (lf 1876069)) (lf 3375401)) (node (node (lf 1826971) (lf 810731499300388888) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 1080973873812209716) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 107763548586026) (lf 7584211023) (lf 7584211023)) (lf 3162451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 1134990677302935576) (lf 10805780625) (lf 10805780625)) (node (lf 118211393167559) (lf 927843783054721082) (lf 118211393167559) (lf 118211393167559)) (node (lf 13577380161132323242064) (lf 103366441533496) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1138699) (lf 837759151089598488) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 810733699129049116) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052884099088) (lf 8855446081551400173658) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980599003) (lf 846767995316830246) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715085) (lf 98964099989539) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 131948912050216) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 105015977672764) (lf 68725987057693) (lf 68725987057693)) (lf 17249050865)) (node (node (lf 12550627475) (lf 702640711002193936) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 131954818023468) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 828739303424589836) (lf 16040911047) (lf 16040911047)) (lf 3309875))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1134990677303099416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556839325892) (lf 131954818023488) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846315731) (lf 12617187388) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 1080953531236483100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 1080949679992602652) (lf 32439284441139) (lf 32439284441139)) (node (lf 1999058) (lf 14965932052) (lf 1999058) (lf 1999058)) (node (lf 68727329235005) (lf 101162318168120) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83417800140907063963435012) (lf 963872585778118714) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 117655797940264) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095537184) (lf 14966030424) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 79172890624016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 123153356161068) (lf 139100906021045) (lf 139100906021045)) (node (lf 1080992019110461640) (lf 15570108436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064743432) (lf 8855446045267516456984) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 129207314768011) (lf 1080977173689270350) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443547829) (lf 115462009143366) (lf 16443547829) (lf 16443547829))) (node (node (lf 702640716170477700) (lf 10939727912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929043885775664726162) (lf 100059182366760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 13153894463) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 1098986069003206724) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 117661167280214) (lf 12282159239) (lf 12282159239)) (node (lf 12416630964) (lf 819754091852234796) (lf 12416630964) (lf 12416630964)) (node (lf 1990885) (lf 9127559176) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 778267) (lf 8265105194513416765456) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 837768494790950964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1126030764498567338) (lf 107763280150566) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 89619861700624) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981793255562) (lf 810733698323677212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 1135039060915486832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621024345) (lf 884816) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13892706439) (lf 13087211564) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025331) (lf 927840484519739432) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961290) (lf 1826904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2023615)) (node (node (lf 101715094462601) (lf 1008923975214694486) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393243) (lf 927843783054671916) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852630117) (lf 76971719688204) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1564815) (lf 927825091356852248) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 8043744285419708792884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110620845065368920025317422) (lf 11409227818) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 810731503863889944) (lf 1335331) (lf 1335331)) (node (lf 118210990497927) (lf 1135009369000771642) (lf 118210990497927) (lf 118210990497927)) (node (lf 140753663541480) (lf 12348686392) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885804043) (lf 963877532842246168) (lf 2885804043) (lf 2885804043)) (node (lf 16040452263) (lf 819740898383806492) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 1135030259722158176) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 828760194145517618) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 117661166649384) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 122608834773062) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 14698373275) (lf 810727101253877776) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1080977167783411756) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 76971988615180) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 1008916277895102488) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325832) (lf 981897974504865856) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727597867123) (lf 134153036005436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 80999653353768227677749252) (lf 98966985670696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92487031319406406267060242) (lf 963880281889751068) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 12819152934) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 101162318266424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836931262867980292) (lf 102265521111098) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 1135026961187029032) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101313184) (lf 9126969352) (lf 15101313184) (lf 15101313184)) (lf 3326221)) (node (node (lf 103914654638221) (lf 900819990696345616) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198964) (lf 138546787581996) (lf 138551150198964) (lf 138551150198964)) (node (lf 131957033582792) (lf 101161244229652) (lf 131957033582792) (lf 131957033582792)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 58827026571307) (lf 85764860084252) (lf 58827026571307) (lf 58827026571307)) (node (lf 13557596300) (lf 1008923977697722454) (lf 13557596300) (lf 13557596300)) (node (lf 8121147447) (lf 13288439878) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 100066497314860) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 113254932512808) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 13289119814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 134148203970640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 131954818441328) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416614552) (lf 981883680853491756) (lf 12416614552) (lf 12416614552)) (node (lf 1990887) (lf 6789149491433807593480) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 1319067) (lf 702645109048705048) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 1008905279020466228) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 11140792358) (lf 68726792429613) (lf 68726792429613)) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 837759150552727568) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 109961632120860) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 8855401038958056620110) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643491687329514818043960) (lf 753752) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 44531361898509) (lf 95668450885678) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152768102578) (lf 100059853537320) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825607806998102042) (lf 15570821224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445859000902036996286)) (node (node (lf 101165808427158) (lf 1080987066810892384) (lf 101165808427158) (lf 101165808427158)) (node (lf 138001260044443) (lf 1135009369000722476) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 2214830097) (lf 83570937102360) (lf 2214830097) (lf 2214830097)) (node (lf 13490495621) (lf 1008905280631341108) (lf 13490495621) (lf 13490495621)) (node (lf 16175194287) (lf 134151828045866) (lf 16175194287) (lf 16175194287)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 837753097870065688) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 1135017069743407162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255332435) (lf 127555697705016) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403029131) (lf 89620667007004) (lf 10403029131) (lf 10403029131)) (node (lf 16174669969) (lf 7600896313666168111132) (lf 16174669969) (lf 16174669969)) (node (lf 14430134419) (lf 14966390792) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 8560136028093227171896) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 963870386754863158) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 13422755880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 122609103241290) (lf 1843423) (lf 1843423)) (lf 3260675)) (node (node (lf 33537051025429) (lf 1008885487810969616) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221912093) (lf 1080981565829988396) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500738601) (lf 11945787412) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 7896134288639582126104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 117655797940288) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681396) (lf 115461874925636) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9887652997286160605188) (lf 13423108136) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816485367955) (lf 109961632743452) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106488855) (lf 14966669354) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975676) (lf 1098981670956695612) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838675991) (lf 117658683621440) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 131949449314344) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 97865662087176) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 846764701413228684) (lf 79172890787856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 532543) (lf 1008916279371497518) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 6174670868) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 109961632088092) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1605772) (lf 1008926176720978010) (lf 1605772) (lf 1605772)) (node (lf 16577781975) (lf 13556744266) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 13423370284) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 8053424168) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769369) (lf 14966931530) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105567) (lf 134148204101724) (lf 2105567) (lf 2105567))) (node (node (lf 48929945329673) (lf 963883580894396494) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924949035) (lf 100059853537324) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 828737105475076104) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 1826977) (lf 8264843990133075312664) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 927851486481334324) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 134151559610406) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244369))) (node (node (node (lf 110510650499205) (lf 1008895936393117712) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532865973856059404) (lf 1008892084880769052) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998018190) (lf 8855419053356566134862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615731) (lf 15570108508) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389081661512728588) (lf 1008901984982138926) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 30239992635415) (lf 109963645501480) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 884831) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8658067553)) (node (node (lf 1269787) (lf 684626310882066448) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 123151745286188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 111060070252556) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 4362346521) (lf 819738698689380376) (lf 4362346521) (lf 4362346521)) (node (lf 1613957) (lf 109963377115190) (lf 1613957) (lf 1613957)) (node (lf 16040911023) (lf 108863597101106) (lf 16040911023) (lf 16040911023)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p33790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc821c0c3c707010dee1e3837a86f30f1c1bc4241843e090211ec21f0479090e10f824284e3088413842cb84460b2a167c223059d129e1f284a68477087c11d442387c2108a26bc52309ad135629184d489a7148c269431987920c6218ec3c906390b4e11182d2859b088c16642d184460b42139c22104e510961f0842488430f84210441d87c2107220fc3e1083d133e29184ce89a3148c2684fef8bea3bca283c5210a0d140e29085028a03148428045058a42141229bc51f0a6d14d628f85348ab30f842ac4f9784423e5a78fc5231e3d070e11181c29e4f0f2479345dd843e17727f6c1671fd7201c3a7c8470e9d3fa62948e169fcf051c0ba4fe583062fd27f1c03507e13f8609b8fdf9f060fc27eec11907dd3f6e2ab86508ed3211c3b44fd980d635027dbc1491f6e05d23f8c80d0fe11e5e42387969faf1a6c5fa4f0f9e1e0aca7eac6411fa70fc47e8c7bb107d3f3e08b83ee9f9b0a44052826e9f971d1c41f455980ba165c21240ed81da03a4013401f8ab2007c11f4fc98a2e1c342974a1b9f92286c4f6832d15f1286e1a18a1a9f93288c5ff833116093f1e0a48fb89f8b065407081f28eaf1ec43ab4fa5840e3e927e1c0831f413f06348837a9f7f09941bd45338a2e14ca7dec58d0b693eee2f985f10ac92bde1e48147063128664038845908e21124f4ca1915ee27ac19789e895ef0d1c19a8af694330d24199834514312dd62c685b093c32784510839314192bf636d86e30d790fbe1eb8035026a3e0c1f74a1d95fa2872552cb7515622a941c38a829f73148c32f841509a93ede2918ef51f56197c26a4fb5842205da7d9c70f1e8a3ea42b24fa58a2e1c342978f4f1de130061f185cd0ac92dd67d28b8307122dd21bec3c706f914e610885388eeb1e8c3ba4afd98020d0c1968afc98032c441988c00943b28744fb832b14593ec67d48faa9f5f006c0424fad8dba1b027d5c05104813ea62ca85910ded0ace10e82b29f4f08240b94fa587260e7c60a4fa38d220df27a2c70f1e89286e50d832b144501c6038882390461cbe400872e9f43083c0bd4f9f863e051c0a780889f3b087c2c6823c9f37035c146437f878e0dfa7ccc3c70d220dfa7cbc5cd015a09c27cac219008a08ca7c9c5ff0bf61592271c4b909c5097e10d809304bd14ee389853a9f23137426d8c688e673c2c3994f8f8292134a7c6c3c70c4a18a41c043ed80660fb27c5c1d703c205d23ddc8010f753e260eb81e102f51d1e40087469f0f185430986f69f0b0f5c0d28f231e823e0e3de87498f461d227c0c5550aae1a7277ac5971de93dfe37486e50dc608dc19081e905390f4e37f83bf040e0e841e94f7d8e020f427bdc3d707db15c41f64f798c3a045c09a82b31eef1e243a14f7582be04d27b9c09b04b91e2642687889ee3083c7b7c0e702253b3e70882451b9d3b36723856f1c9105f60be8ecd0ae63b720bec56f0ae23b3a0bcc17903b205f27b6c125094d0c061e183009ed700bc1f6806d0e571cac3da4f4b877e3d2a7b4c02f07d93d9e1f0805701e210927b2c3051de93d8e2918151004e061c0f94f618f4a1dfe42c877e83df07740f781129ebf20143a9c8530ea53d760a4817a8d171a3434585648c071714301423f843e08fa77ac21f1de93d6e2ba85b09eb3073407f4f57830613d27aac5e90c2111f629280f108f93d4e34984a10a053d4628b82071e9614c47a7c7ad101720344054f4d87860cac7a5c20707a93d2610781749e8f0f1c34c8f458be21bda7a1c521078e1a6c37b41c38c66049416741c18382075c0e14f338a923ccc2ef4f4185c2045c09b4f3f8b0a012c206472b909e1caa79ec0f505493cee34886f69e731c3c35e4f378fda21643a54f358d56177a1f4c3d707d13cce412884d10213cc635586429e5f16fc2ed43f187ae0fc2796c20902ed3cae1b581f29e531edc414c8411051042e0db810b019d3c9635686428edf3c943b747218e4220f43214f278cc6054c18e4f25909a1eca791c573006a0fc2790c119026d3c7e331815309a51d1641887448f971f2c42687329e3b04fc32a816b0cf23c6e3a8880d10913c661e1813d0cae0c0c33c879510b2210a78bc68f0a053c5605080ce811b088469e408b811a004404545e18a3e14ea2eec58d06160164120453f8bc214fc2ee4f1381420a3c1374f0f8f12213441d47619e1e1d8223ec60108f91b166f582771c511b0e36186d90d893c1602d8026801300240018f048ecb149423e400784ee001a393c7270ec91f1e40087c69e033c043b747bf909a1f2a38cc7190f7d3c463df8f0f909a2072786c5c10b7e37aa785c84d0edd1f063e087cc800f001c00185c104b93c260a481f28fd31c843f44f078012000440fc58108151c6e38d881e8f1b1c843c647c18e361f02782c5bf08793c0e39287729e03213441247d18aea15dc72447258e4a1f4277fc84d0ec11dc63c588410ee13bf6404873d906a1cf20a8c14d02a2009a77dc14f0296009a77cc1450286009a77bc68f031a140a77ac05d04813bce290844108f93bc61df83d29ddf02d407e4eed9dda0cec192833715f93bb67768c01064e2c42776c329067e2bda775c1d903c206fa774c14702f53b9e37086d903160df2772c6e10dbe015402c81f287d70f5c1f54ee39dc63b940158d689dcb34dc771c02d006234d2770c20707a1) (ReplayFast.packedGroup 6 0x18d4836c3f3095513d60c284f4a0d70ef4834c0cb205e2fa2833c44117e9405e80b8174a0cb0fcc22c4f6b887611047b58bf4a0c7076c0f48174a0c3051c18f505f8b1a415a82ec3f320b7110422a50598822159282bc051047d3d667ac81b0838b07141b150558e26402a829c5f70c2d41462c6823ea09f04fc0b5504d8e023bc2825c18d0a0941268208af30e2a1aec5f4904787e612d2822c5970845410681e9040a087078c089504195e61c441de503f8306143434184f4a07b083429b503b888214127b8c0831ee140e610481baa06f110423e5035888240ce0cb869b0a0940b6207847f0dd61352815c1fb0a613f960fc8bcb8e163bc2579cbe9179640ac57989b51fca2f6c1c18ff117ee081c3868ef10f5a1cfc48a8911054217dc30b85ad0b561a2c35e902d17da121406c80ff206302c4817c3f308bd40b61e5852508fa1bdc22186230ac940ae57982aaa0531cfc3d64ef78a46126c77b50279de20a04811c77b0f553f965e5891512222a4c29a8bf71fca142c5fa868f203e2bcc15586bd0c8e408c5f450258e1a3bc2811cfbb07e6115430b84470b56159280fc64b0d793f96549853517ee07ec1c18fe5203d40867af81b09fcb2a4c29a8bf715e626d40fd8383090a12245f68bf917b61c3477887ad0eaa2d6c15080b501e206c47f78fe495e72fa480d8af2a03f2f6c80ec70d202a3bc280dc0831e9240660bc9017828e0d3a80acf4f0a61404e06c846ea023039c7f7500f8aea16d27fcc8330c213fa60c081b095e714d45fb8ff915e6285c5ed83571fd120e63d78838a01b1c5c3d9474d8ea61d327fcca1715e62f6c1ab8ff8a017084c2f05009906e14ca3a8c7510f59401e7f98086a00b179c3084837901620da801c7d30e7140062f6828c9fff16347d54ffb8d0613ca7fac605055521065fa843b108105ee0f4817a9ef320f44024bcb97d22fec48a89111ef22f6c1de8ffb142e08242f08bf71fea2bcc1048e1d06562f2c7fec14702ed3fee1de8bdb1ef22bcc7f88bf71ff63fa61a18fe91c353fee5798ff9868638727fbc18d17e93fd62848bf5031a05e40bb81bb0102031477c4ff3809a013c0f94fd5831a032c0dd4fc5801e1d727dfc1d510311d0607f860f0e8220e27dbc5f508fd3ece01b80cf1f6300640424f9f8baa38827cdc5731fa93df610481749ef32fa45798bdb06ae0e0c1918bfb0e020f3c3d48769069e245448883bd04123df4030807b0106020412789b50b3617845fb8f790a122fd41f9818d095a06ec2518f85818a009a7bcc7011fe23de45fb4f7d84123f9a7bcc861090a12245f68bf91eeb17d430b4f73881e13527b5c68310813da606c81009eaf1bfc7a8c50f0a5d3d36092863305a13d1610f8fb29e83087c7db4f3587923e7a798c21f1f613c7610e8f789e330f5c7b54f1389ba3c72777c02d1ee93b8619a8f18943b15bc79849e98ade3cd2430c3bf1ea1217e0fb8eee90bb14847e2485b87963efa42cc68d1e89215e1e28f9a90a727a450e4851877e3df2427c3d71ed1213601a8f84908f170c7b948418a323d5a40fc3d9103d20d63868f4c821700dc085480d806a3d02400c2211e250f561df83d485170f14145425b8436096a130c21b04c1097610d825c8a63145c298440787b2101a206c3d908190c0e1e1830284630864118422f843208ba119c21904650a361e2828c887b0f6c21e42b7843a0ada15ac21d05690ac610e82b08ffb0efc77043d1877e0f421e7c3bf079d0f361df83cc8f6300d41f5449787ba125a204c3d90811102e1ec840a89e3146427844f58a3213d2237c51d08dd13be28c84ee8eb31ec43ac47af8f621eba3c3c7b10f0d1db63d8876c8e831ec43a041d5901a07523aac80d0ea91f5e40687d68f4720343fe473f901a1cfa3a8c80d0ea11cde3d187368e631e8c39847918f461e42007c801001d1f8e40087e28e6b200439a47eb90021faa419c83510651f5641a87d48f0720d43c1477b906a1dea3f7c8470fdd20f642988508ff7214c3fd479d90a61e723bcc8530ef1205e42c88168e47216439147f990b21fe23f6c8590fd91f4e42c87d28f3721643cd479590b21e52418c83110791ffe41887fe8fef20c43fb47df90821f7a3e7c8410f9d17be42785ee8feb213c3fa47dd909e1f72408c84d10211c5e42687168fcf21343f346d790ba1b5a417c8610dad206e42d86d69033217c36b481790ae1b5a2f7c82f0bdd152640b8548902b20542a4481390261522408c8110a911d7e40d85488ebb20642a441d58eba07523adc75b03a91d663af81d48e471d640ea400f8e46003a38fc71f001d1c7638e800e8e2f1c5c007436187820d821b1c3c106c513de28c84f689e7146427944c18a361302262c51b0989130e28d84c2898f146c263446d8a3a11b2239c51d08e511c628e8470887f0f6c21f449987ba1262297c5170a5d3f361108fcc9f93081c7e44fc1878e3f0278bc5211e2d14ee28f853a8a73147c29c4fad8dca3eb27d5c21f1f553e3e2918f8e980308846004fa3878e3e8a7b2c5971ec93d2e3868f4a9edb18cc7b64f2387ae3c8a7f8c20d0bc13cfe1ec8f3e9ea714847a9429d87960a72240c525090109ae110826a84df0884137426d844209b227fc52109fd11461f1845088f7149423d44798a4a11e223fc52508fd0c6e1e4831a863f0f2418f43218792)) (q (ReplayFast.packedGroup 6 0x6c24dac1491ee524560f185049083126c78f44efa01a0fc20e6c00f0ee5035638d87b481a72bcc42080d301aa26d41058bdb20ce2d6a06ac1cd17f62454069ca931082035486a8bf7136a034c85f8bfa81a726d427781db01a62f6a277c841136a2bcc5ed8bbb01a7034c42080d521aa2fdc10290250f4e20f43d687a30dfe12145f685f517d23fbc3b28bf50a1213ba5ddc1e3037903565fc80d5136a2a4e834884081ab2104069848901a9285e84083d4922b2f6c1d08b5a92270f1c85b49119fe60212420cfd7122624445fd8a9317b607e4579884101622d6c1cf90250f5a1d5448a8bf90e1e1b04852869121562f3a48acbdb15263f5c4208b5b073e02c44888bfb0e1a07e4069848317da039c82490d30a162fd422087650dba4292420cbdb1526429c4888bfb15262f6c0fc8af3204a1eb43d1891517f21c3c360845b214a19f43478840922b2a4c069848317d22fb448a850b21ad2456069848317da2fa45ed8a9303f240943d687a307e6115c21d844117ea060c2788495095924465498bdb03f241343d6875515e60e8c2878d0f1f4a34443868fd7122a24445dd80b1021a043c08380c90186434c0d98d6102fe057c0f98ef9142d2eee5498bdb03f241343d2877f15e6143c1d18fd701a636547b58bed09062fe414f8bbb16b6037c85982791d8d3dae5498bdb03f241343d687a317d2143c7b59064a1bb0e7c86950db8e9e1ea41ea50598b9a1d927ebcfd7136a073686d8bf90e1e41640e650db81a612245fb90d98e2214d285fc70f20b13f5e5fd89b5217e2fdc7eb8bf9219b1c4c29a4fd7a17e2fdc5498bdb03f241343d687550f46034c2438bed219a02c47eb850d17ea424622085370a6a075c36c85049faf0e8c0fc8f6b036242ac0c190911fae2f3a866c0d3090e2fb45f48a93219a143486bcbf508824192866c0d3090e2fb45498bdb03f241343d687a31ed6116a85fca9317b607e482687ad0f46034c242850f17d22fb47b5909ca1771e8c0c1868303aa12ec279505981a62bcc48a8911090a2fa45f685f50c2e16ac2d6868b0d81407677a843681a7034c80e80cb20b1419e1c390cb179d416680e8af3038141060c681bea03b2a4c5ad901d073e2f6a80ecaf31c553d66137826b0b9a4102489cbf7121f084c29b44c389b604fc29984c30fde201a069cbdb121e2d6c0698387179e1a4485d8ff517f1034e7ac80d3121e423c5fb8bdb0e1a244c05889b5040a2bcc48a891120ea034406c8bed08fa180423f84430d862fa4325864720b13d66069890f211e2fdc5ed870d122602c44da8205217e0a9a75cc41308fd2fce38786c092272bcc0e080d2921f034c5ad89b515e62fec5ed82030e020e8448780b120ee41d45dd80d917da11f44898bf7041a178438990d717f1244e80e850920cd243e5ad8bfb17b626d410180d317e6035681e8bf681a72d6c4da8a9303ee3d645fd80d317f21c3c5ed839f01aa073629a8bf682073e5c22a40d5a14a4072069cf5917f62d6c4da8a93016a07dc5798913121e18145ed82a7073e1c2c7f28d9120ea1eb40e680d501a6036439f8755219a06ac5f6810317ee00b423e87110bc2114c1088ebd1d72285c7bd812920193d665ad89b5152602d47ac8bdaa1af175475e50d5841a14ea869cef121a306c4867c7550f5943364da81f720ea407406c850b219942a606c80fe9b7706946dd4f59936a07dc82687ad0eaa1cfc1d190a901fe3d645dd80d90a1a43365f6903717e91d062f380d90e8118b63168664a197062c0de4f63818e3d8a850c181214143260c38189004d42861cb90a0a12305fc0c19090a18f04f40b54f9983163e62862c1870379430e36d86e30d8143062ef882d8e6e20b285fc70f16b62bcc5dd9077070e2f3c85ec6910d8142ee3878af30d812fce3868bf2a173196c37b50b78d2a0df485ac62d0ded42ce2f6828a97e70e841e9901d17e63fde3d6880b0a653bae34c837e97e72bcc7758ff70a12075c1048bf5142e136c5f990b18936140c37184d29fef2bcc2848ff7037d42be34786c0a15b1c442f050ab83020e240d8504d87464132854c0d701fd3d56375829c90af143c37f85308bd32024419873d10061dfc06b85e91eaa215c1248100a14f0e7c5ad507d874641f2852caf30a161b043478bf4a1470604850c68506c53c262918f08a13f1c0484d509d87e6115284dcef121331adc84bc83d0f4d42561f98438a1273fbc22080ef01d614042518026a12314145fa508f8e223fc2846c68f2077063481d508b840e4072844c5331fd605aa843c0cd037541260c1818117ea2f3c347904888df10ec23750858e22402a77ecefd0a65420e1e890818ea205aa83fcefb063d41f60fc850f20f7122480e5079828e0c72809c5e7202541de06b90759de240a407f42c98d2a063c1648380a0931104820c1970a091d5e3ab885495e74124820870f15e541be0c2868906c541ae32386bca08341045fb838317f62f6c103906f077a409480e87ad0a121cfc3eb8bf5031a41ac4da83b70d36141421d844117da03642368101080a2fa4030907387e610c2838c20b1fa941be5fd904117ee412483589b5090a2fb4837850917ea3fbc07882a0a0df41045fb906b136a12145f68be907062f6c10390250f4e20f43d687a317f61bfc277847d054113be21d844117ea1a0c27786b5092a) (ReplayFast.packedGroup 6 0x20dc30851b38e160f3a7fccff90f55449e103870d0d0614241ce9127212e1ad2410c83110413db61f28f6ca363014c20f517b8d36065c1bf509b8e021a0c84d50fb8ae245ea822c05d2089278e87d8ab493bb27744f189de9e771c3c79d4f77822e187417081351eee0ad2821c0d50b4927460eb9042939f273c4e846418ad619028d7c35904e146b6147823e8ee30ad43b8825e9a7f34fc1708d36a357162c21051a98aba09c28d3c6e509fd46963f5878ea3471bac30b51a18d1e13fa8cfc28f233b09bc8cdc555047d466604a80b8a32f02542df843ca32b1604023840aa32712648ac881e84bf170413c825ea2ff0c14120475f8b063b1a393c7270ebd43c618282cea1a71d2409a4fd38cc643c2674c3c9069d334682687230f4933060fc90d2984b046c3108498978b455c40c4bb987162d4a574c7af10950d6e6748cc119a2328c7e9917f1952332c16e8cb7078e0f241e5913d197a0d6c5dc8ae91789308e6118c250a162a9a574c22715d145fe65482d51996330417c917f033600d408b81370e861d143c487b9227a32f41ad82b50a820fc28c8c2b50f231e443af518f8e0e19d48c6c84b0f5e0f528c4c70707a945fe665913d197a0d6c8bf864d078e462455383a1153546261e3839f0756305a8bfc3c714e62dac326916787462dda7e9cce9198233448bf8cc519523f4c01a8117078e0f241da918903361ef43a49167026146267bd8cfc9fa70f1c16a82f31952340c08b80350c3a462441f8747026e066c7e983baa31315cc01a83c70c861a7c1dd819b1fc13f4e681861d0ae600d416a869f1fa6190a8bfd17f2311462e2748498a31332a4660811705b20fbc0b08ceca3031c9c3de4d2d8c9a0eea674d18119a2462c16a8ce91a060bc46548d2d1952332c01a83f10f7a1d2409b81a719e133a667e914519d2186c8c582d519a232a48c48a1d19e1462e8a283c707920b3431484b2a31320fc3dd8f22a30f05741f751859dfe08ba8c1cfcb026d4606668917f8ae233f28bec5c10bb545ee1f88f290bb534b608a8d2ca2f301148b74f258c363c92896c4c7080a11fa4f4c5c113d132de37986e1196e44b28bbc06f22eb208c2d24f078e32102a3e0c46300121f0478351738b0216928b8c7c1087934b608c83c70792451416986291a5945be01783f10e5601ba3e2c7210f8945b619a834716bd453e136914f04d545ae1e582a0a2d31574328516782aa0d428b2c0930171458e1e383cb04e717340568272a2a317044084cb7a2a232da8b0c5c30879457e7e58eeea2ab15ac1709154a2bb10342a28496a2b7125c8acc7e90f89273e26e84df139d27464e8898909b6274a8abc51d01be07528aac61d0c81454e37481e50952140a121c59700ba090a8a8c3c907963e728a7c5550032090a8a6d0cf035d452e0298422a293026c2e1843e8c8319a43205147872e2daa896c3cb225945161e383c92287049431982d2a2831a7c1dd47878f0e20ba89fc7830eb544f61e383cb226944ee5c1832d16cd44e631482cc817b024c05e4a8d951e2a341c58a94a26f19a40695135814209aa899c581008e1032898c6210236125a897c61d0c8144b630b82a283bb07ac0ee8174a2570f241e5912980a208ea87fc4dd21fd449e1ce8850a24b0f043428816a16b1e543d25075840641d24e0d0b51382313424389c69383122424189c0a16b2724627848518cd18c631890b485870b0c093862705ed448e323864b1f2544860ed87649777166c5dd8434a23f0784283511d8106446e0a4817497ef142434186ff03f6215c1d48bf6a233032c0dfc20b037d3c160f9811f1e09445e0cb869b0a05445607080e3004d444e0c48187222301f403b8026a21f0844856510d90be442e81483d4a21306043428360a20f198419051058dfe142429850a9840a121485451038cb2050418150a38756094c85151018a1e06c287fc13f0caa13126dccefb004e0aec18e4d5f9abe057c6dc50fd98da120c62850fb89062af2810c1fb0306142c810852ea1f30cd409e8657060543de51b8f9118ad35be0d381a91add2eae87a8bab0a162a1287ac5090a1e29f2802c5a1200943ce87984d918c6142463850f3956e143c62e50f182a6135a844c2012111278e28489e2a1df08040b550eda1d6316c26f8a32a1d7136426d8a3aa1d3195433a411f8246047c0f950e78936133a872c18b075a06e2871c1ff073a1c0419c83d0a1c30f1c0c581f29d7303bc2fa8eb8a1bf062c1bf50d7831a42fe2238504a16f03341ff845ea14f08245f68174a14b421c6878026a0b309bc2fc9058a1031804078847ea0d30e1c129906ea0cf12246345025840e094c1c38689030a40941b190498f3a1e9a811d02304fd40367b0828a9f330ec47cc4fd7840e409227ac68909e91dde129838704fe1ddc3bd877f0f560a2c3658ef09f0b31a44e5848518a13d660c58fa28b732f6c0cb8f5906fd16de2db854b0b711d0638482050e813de601b80ce9ed7126c26941658e9e0592763c0450461365625184ac9ac3172c1384d118d061ada3eac7d51011343e0c381ba97f7054c26a4bf9829213525fbcf790d692fd61f283e30a012fb60f08145028640e48438f8497d307440804bdb889206542824b5b88822d6a3a6c74d03552f3e0c881f2977701840804b5b8db21b74579c5051527078c3b247578eae))) (q (q (ReplayFast.packedGroup 6 0x48de194833b16bd48d60b381cb03553f267e48f4f0ff93fde3868ff70ff9208e411806ea467047c2535231943214ca05fcadb13ca136c56c40bb8cae19e2001c0bf000602ea917c42b00a646aa5cbc485172d48b60c5837c96ef48b41ce838516ed48b65b58391170948ae08e82cea45304fc844522780a61082912c61d022e0ad2821d04307e1488e58983ab14b9488608b8514a43f2b8452b83a315a5473600c826ea30f08748e6512b8ada461a886c20322193c961748f248e83121c3a0510183f644027fec34b1ff916e634d85b897db07645f65077840641da798d12b1e613c761708f1c912f07ec44b4a338a1628ca90ec10d1ef13f8e2b68fe29e1f0b847874f3b878e3cea8abc03307e144261e29156a0f7081483d425d84f20972826c39f1fc91d7e124875ea0830e5c884485b83f24132106c20d2081215e0fd88568d331a6442d43ed87ae0fb2423c21b108d1ff638687fca437039c7db5219a432486c49c83891161486e1c583a3114948664948949072e229a90bc223044248561db9213877a48460c58380a3db15b4427425d8126170412e51eb8ae60fc28ecc44501d611ea5fdc66317f546b62c385890ded1f562c691ac8603195c18045318a621f5423851d18936462a8e0cc5f138a1214625518b831a140a882c45108a9437602d841ea15717142284d318b1e1082697c05703e511b606c848508d934ae06f85ed08e534a66d682dd1c09349e10580e303e5349631882d09a47149407381f29a4307fc0b348978a1614ba44ac895112e159240cc4d9103125c64b884db12f1347e2fc85649a3b07ec38690dc90c31c344304d1981b2121c2f384709a2f02841384d158dba1b9435e4bcf841e21748888521179d326610580cb1edd28ce0c18a32991f07ec0d74c5b840a12148824a3383f606c24a6c1f92155206638290e88d0f203c3d78f4a8a2b187415944e385c2330a024c1df03ce01242718515194e06ec6568d2f034a166c8e08d228a2b33d48f584e30092145425c852303be079c40c81bb0d0d206625c851f0a4614841f98c550a16315a343c3f3156d145602484a919d5138e02484a923d6138c22986f10dbe148c292859b0c2e14546928d291a3e34c43058463097231da28ac51507e61bc436f859b0c2e101429185251a2a12e42748c4923b2346228ac5230a42145425c866787e6315228ac6f10dbe166c30b851f0a4234ac690860b0a52323a271c0491a5e114c68e84a91a4e13a48f5840508a634741f98d16892f04648c54049995a33548f584050b36316c677842f146646f4024811919d5103617782ce809346f42b6803507e21ee43fb87bd0e921ecc02491ea880f120c5c340498fce1c641ec91ed0a4614542908ce7193233ac25c84e3080e10342708c55129a125c33380db009214a43438818946747ac202859b19de10bc62d8cb91466014466a856d006a0fc43da87dd0f721fdc3d987e70a3e339c661811723a243ac67a80150a52021c2728b1b01ea168424951d199d612e48e850eb8a46148464fc627094d316e67791eb080a147c2cd8c5b085e3e4262dd1eb080a147c291859b18b610bc62b4c5b8a46166c26f8c5b080a10ba519ca3319de057c64f4a3383be07b40ba91eb080a166c21a8cd50ada00d41f887bd0e92147c2908a35146e48440ef81ed02ea147c51b8523146643ac69752118a46148428584ad0262189c08a84a6a41f18a4328520d994a069467a520b851e0d9482b855504d94826530848314c91fb63f68842a40b00dc902520785e60d5a666ccf5034e3332902c05123e9470637886df0a3e14941f991c11575206609884e30cde060c0fd81d50e46206440184690a61480e0108015019d480625c8ab69e1f045c30e8f0f22a947ae291852523d527c64f884d913ed46be3c4821d10220ad42dd91aea3ff00dc0868086a3fb00e48ef51fb806a0fc43d98789022e0acc87c83eea3f31edc41485d8a3ef0c141a74eff9dfe1ca28f6c5230a4a47b28f1c0a104dd345e69191e31a2d46c62918525236147d60868084a3e70c141664d1b8146114268ac5251a56348468d8d150c16118c6275151843615a48a84c95867232460b3875107a12b266488ac88e6f1ef439b9164992332442858c94a3a7118c8e951f181aa0fc28f7c583008a092411751ed8b0616048f5ccb90ab2336a8f4cad323cf081c38683d51e9e3f228f2cabf0a1631a28f1c5210a4a118c6254efd890a03641028efd0201478677f8230a39b0f6c8ee811b2399477e0288088a3bb13a461251db83360ef27d7c0151f5d476628f852323af315c8eac48318b1474e02585850815474631084969e43186c5258f20a39f137c63c51cd8fd21c7a38ec71d0f9e465a8e5c2010e0a14bc50cca190cf13fb609f820109b61bfc7f6852e9e270d2478951c98ae20fa2390c7210f7127a613c89e8a1a7434c3de51c78a4214948e2c0ad0b9a11428e1c62905a1470630b89e29fb7152c7ed51bfa1fa31a23a2c019019d037601a81310e8a1ee43d840db81b6037438b5097908a19e2359d0970d6546f629185211ed946ee29185210a4a107420f855500321142529c3650769293609a8a4b9f96190a4eec9dd14a6292c2878a4c94a7142c2868a52a167037c85951b99f0604c23fac7f50f6946de62b84851891403606f85ed201946d67fc83d4906f) (ReplayFast.packedGroup 6 0x9246ea53599b5a057470d472b909e00bc395532784464c9a860c0351f3502e601885c104f2024c86080b8a6af15c47665351a6a22ab29aac6e50dba4b7e32686bc953b2a745548b79072630324efc9df25bd44ee89d8a00906f1c2441b4ff98e163fe47f253538efe42ca9a8cc1107262dfa0b9c20f267205ca54eca9d073e0e245b64a9d94ee0e1c54e534f830233028b2d13b22ca28329a6c3af06fd1e0e3c190b2a5bf275c96f46778e0e19dc1ea534b8dba402a5b9c65524b12a8e5b98a81070e2a8a9a4c20703fe22629a1cc2d268630ba9a3c70b07a930f661e84dd14514d16385860ea687120c613427f8ef209fa99ec2070e1a14cc7a78fd695434cf4550838714fd4d06385860ca67f110423d4b73873e0e245b9533d873e0e245b8533b8186032477d52d59896120c6304fa39f824b547d1533983b207a408950699836317c8348bbe8983195426053379576137c4ec5335971a137c50149df93ae07fc0fc89de89e71a0c0c1850d09e549d6372818f24ea0e02999c21126631b742f052bd8cf64af2180c30103960d82997c18d20714cb62428c268cef2ba433b416580c20592995c04b04613d4637d84df1ea1324626e8c90a4d30d0426f92689da70e3c1c88ab28f331e0c3cc4ed18d9243b20d9c12b03653ac657490e89d5b3ab43348eb09d573aac769866b1da14ca61038532a64f49d401352318e0a195426c9230a64b06dc10a52f985724be41be53238cae0cbc92c523583ea04ac91a52bf8dd64afc68f49cf82aa273a990cf4d095941ae37286dd20d54bb69768a36a4ab1bcc37886eb064207cc92a92758de61bc408e9274a63f1c1c1e8531d87162a7298dc58f08494c6631482cea62f039c23d4a19943214ba621c7050e0e310a92cc70724b1038e071805ea2f315c48bc525b8e0e496a98acc2f18da0d1c51c49d7840e07ec10089d6a6272fec876530b81c6053c02f50f782564c2a876d0ed21ed1b268b686c8a6230e141cd839d154d4b7e51481f51559324609f8c90a19f0cec60441b387364b7c86781b2a61f192c68a530d8ae245ba985c1f907364b7c86781aaa1a307e41cd90d125bd4c2604f809d03e54c1e01d80ce9e571bcc37892f1254a3caa982c05708414c0e1dd82f4a603171c13752ff815207ca97ecc6d09b2316297dcef902e54be60f0831ca5ef054c95a8320a5eb078c1c052f380321082880c13b06413d7e2878f5f22014bc62e3826ca5df1fc43d652ed890628c2916c3ad058248b2928c13d0cae494250cc6551431237e46f88dd0ac94bae7cc8ad0a5d3089c88152e7870a2b42972c7d70f594b8e2c385b2a5c3007421052df83f20e6c1e852b186964ac296ec205090a14ca96dc3b50d814b6619c80d2a5971bcc37286f10dd63eec7a2822104464b2a96bc31d0636053c11f52d5832609ba934c6ff0256143c93452d38dca1bac16392cba5960c82968c84510314b3e24e84d2a59b078478b4feb9fd614ba965c1e107014b26250844109fd4b1e0c583ad05720df2962c21f04460c6a961c5c723c549a60fa852f100e20143a7875324d2059a3fdc7fb10354b062c385b0a57f103c9554d1f8bfa347a95ed16d0ac94aee19c8c90a5730ea453a52b7832e0eea648c1ff02560e6c648516d87ca0f84267513ba2da44ea95ac22307ca18cc2b24889910e22242b248ef91da23bc2b248e991ce23a42b252b3865e02ea958c2bd20f14abe1708e04a55b016c19046c982a2135233dc49d1f1d19de33d86c90ced4aae24e84cea553127478f453b842214ea953c18d0375263e0fd898ea54b02941374f379e6e43ba951c13f210527f69518347067627f2951ca0106822d4a950c3a314fd4a7e1b2826ca53b1c14299529b85723c9a94cc15306413b861138ee09353122424189a89ebf3d7c29752978e0a2cfa947cdaf251e3a1a94ace711b560b84701529389b62cba3a6c13f0e994a46029847aa51f0b84704528d813e0662945c1d70a05494e9298c66a513143c1d18fc8a50f07841905015827a0c027f4c3931fd11ff638690150ff91d36095874ca50b1954263526f8e1214ca3a6c1f50e9a059a3a5d26f0e954a0e3cb83029047011c4119172a5030dc40f9527f89be30c293ec657066a19e293dc3f924f3193c2bd52778c9e0ff42bd5275824207ca78dc4df0e0a05ac78d8674a4e7054c18f527187621b02921d243174149be3ca8302a4db048492a526b83f20e8c4284d118ff61e9a3abc48315b5071e0c187571a2105b61b282f682d305b40e38168a4d3072c0d740d581aa0fa2933c365077526863839082933b26844ce92658906267a515c3491455498e02c8240a10707fc8415241813e4902930cf4d0641497e0cb8380a4bb017411f472b8e5601d291ec059247947be2c191ef0ec31d842d24d3f9a7e355285ac70703fe42d292dc1ff24b30f4492bcae90cf149561b382d0a4a7137c63652518e9e1e5c422830102ce0b8433a524f8df618e433a524d89be2eb2925c01300320222924c657027a3efa923c051009e0c82922c7050402137c299474580221d1291bd23716ce0c945c14a0794121364503524389be13745ce4ba1941a2ebc26d8ba0a48306d4067523f9e523dea3e3c7630f8e3cfa91ec30b048148ee26e904e9fef081c7fb50b5a1f242d41e85165865e27fa399c25d0e66459291cc36b04e1)) (q (ReplayFast.packedGroup 6 0x4266a1b943c87a342641e8543da86a50ee269943983b214daa1ad047286950de36d853498e7147428c851b03b2076c7dc8c73082217f423f5435a86a32aca1b85350a6e1b6c36e81d907ca147428c851b18aa312c4a8849d09aa1d9420c8a92a86f076c29b54358a32145c62f85170a3225cc28e8c7d0a36321c1f28cab19e64afca19c47f03d250647b986eb0cb611e4549c4430ac9135e0f484d6922b11e423d86e512291a5e27f85010dca2a4a349c6930d2e1592a18c5f50ec950be073847ea85b146c28b8c569a0b162432d856498f30a3c8c847df8a3a146c63c47c38fbe1f0a679c51d0a32146c28b8c87081e31f2655cd0519e632aa3e6c7dd0f9950a60298429011133ce28e851719fe182c2458cf30fc132ae655857719f1334e207921a9957334c6828cff19563c8c3dc8cf38ffe33cc28c8517285150ae0518026a8531aac2885427813a028c3b2542580de1cc43f254238e263dd2159c6210565508603b8fa0887f16fc21f4f13805601ba3fec2070ff909ce97882730ec9348e0fe806b1e25132e2658d22a8370174a0d5121a24214daa0fc2110a6d50761d986c2a837165c21054198cbe13526b0c36d1ac1505e2aa854d0b69505631882cc8c5f18bc31586f6a827163412054118926503e3ef87b6a81b189431186f69d63080c3838eb107a94b2634992c8a3271a441c05001840634361d08ef09a17080c1c38ef08ea3037c800461f9a1a342c0f946098e1a081c1ea87a9108a195433c87ad101614cc09f8751068e195438682070a2e0efc241860923ce0f543d487a50e9e1fbc40b8d21250a43fc30f84eb0232011c8c94751868e1d42788c7a90f5a1fbc405928525ba45cc788881ea8070d0ca01460f8bce121c307540584065012a05c65509ba19e2a04c40f1ee646660f4847e8f9746643e59196a80f080c0359405a2160402a01c06b0ea343bc3a88f4aa50b04fc26e9284a7f71c249fd518d8e0a0cec8c68818a803103c84053ff8da618429fdc205091214ca276c3471e9513162f683c50a321ea43d687a50fde442440b84ed098901d638785f5243601d49fd861708be162c9fec5770b694fee0868c9880eb486c2fa870f0c2e10ac64c400180ea000403953f996f20d145c853f78b261bda9facf8b03754fce10f829ca7e33e5c14e53ef9eaa0c8264fc4b5193e12b2972c2031de11e1e9728ef08ac314741e285ed0f0e0a321f1d10b01fd0b0e2b085630586009a1efc3e307be11529f6cbb908f14b862ad92e0a7d74fa45aa8b79073a2e4a9f4d3e917a60e845f553e987320e9c61953e7810e0134029847ea7cb09dc71953e384e20a725dcc42300ae1d925a8cb5117722d729f0c053010d495e92b83d4a7bf1b9436c8616a7bb16ac2d6868aa4c3054c5fd8f1f232249829edc64d0d8540360a38356827340347eb4049809233ea099c139000a04ca9e9c3e127a54f6659e850d14c94f5e77c8bcea73f083c88981b8a69b05240bb4f258ade3c92967c69126994ac632d92ce98871c0c6215015866a4052955c65b255549ce32e92b0a45b1a54916467b8cb619ea92ec66324e546462cb925ca1af1a5c86b4f5987623d625ddc60b17753c161f08f04a177146485d5093843a46425facbf5212549be30085f5054520de41b926e98134e7c6048333068a2ffa604cc09065630c29eac5a12487319c630850b15792e8673c82471bad281e5d09243140d4f4e2c78564a7a34ee471053cf806635da9e6c7050a5d4f2e2ec8f299e520fa29e4c5d90fba209a39bc73707e14f1e0c69118a78b091c6ec53c3802a006c044496f912a25c444d4895912a226426e896e912b137c26c8894a7834ee471a53bfa71639ba9ddc565111223a426d88e2a7734eec9dc53bd84f237ca9ddc27b04ee35ca9dcd3911af14bde97b8f1ea76f005c00e8088a76b120c4ab53b380a634c2596cb3b165a13744f953b1881e2fea9d7c50b18554eb60b5875107994eae028936aa75307842814add815613ec0cc47578eae2b72119c04b04654e369c68e7aa74f2b6c4f284df15bd4e6e9cd8e20a74b0d1452853a3a71e4dd29d0c2131edd4dee9bd8d4e8b23164411e5385a70a4d1a61ecc3d18894e7e5828b1f065e2be29cecb05163e0d1c4f649f193e24a4e26f9292a737378c13c8d76880f2e3c2038b8ca71f4e249c7935ca7330bbc190539795a62b7c1978acea72b2b4c4f2834715bd4e4e7108d53048a37729c8c27904f637929c7c27926f94e269c48d34a71b37bc13c8d82a717360413c8deca71309e469e47578eae2b5a9bad3751aa54d4658a8b1b09062c72550caa126a14e1e533839f15b94e1641c9340a68b2c34532839f15b52f2e9a28bcaa5db4bb451c534590724d128b0c09b22c14e0e5518b80a7032a042418a78a6ff0d549b74fc580963f129becd87049235c29bdce7f049237629bccef91f410fbe2b983ee9187221446184db11914dde73082491ba54dd66ee82491d094dce02280471ba14dc61a2833316bd4dbe9b78d511a76091c6a0536fa6de092c1228ddaa6df372c1248e1ea6db15c42b68e84a6d7164411f5369863e214a7a2cd431c6609246e6401f8de61b9437886eb003e3d129a7c389269d4d9e58f8b1b09b22c5a9b2ce171a9609146ea536386aa0bb494c5361a6b6352a9afcb1f1636137c4f6535d9be609246e3535b9cda) (q (ReplayFast.packedGroup 6 0x3f8279bc4d9069204fc79b92849f8b17d498d4fb981ce50c25e3c333178d3d3e102929c9e23051c9314ed39fbe04ca699cad5134e01ac5014cff8cc64a6267cc40f285d25ae4b5855899b302b42e6826e995707a40ed808102e932360c083970361071e28681c6991717d420d847e84e709ac075827299130cb48634a8d951a4c447698a9a845b1e2410c861d022e204438b822d0a29321e2ab854f0b6911be3d687d7090e179c06c846f01b2121c3d6873f01fe02c422d4c858a4642e2641c63105a532061ab8f2683230644251850098ff0a5411f44cd899a109263ec36705a531ee073902d081e4ce42188453262d2006147919b100131de38187a90f56211441993ff0cf131d61e1813d0eb131ce0f0837c988f1c040c1850d198130ee32e831f06420af41ab4c37848a092433c4391847a08ec2aa91cc855f0e441574c2184d6029497f4bef868a3d2a595c6e50de21b748d68f5a82d305a4563c1ff21b50ace08d82b2958b1bac9d5831e9587459489d4a2b868a28aa52aca550686311a549c5550a9a16c2523c55b0aa616c2520c22127e525ae78f8ef492cb2fec8c8925c8fbf0aec18c47958aee162c21385b48f2743240dc46d58b061692368c1ff0406261a366c4df0f5221143f7874f068e081c2048705250a04fca058819280643bc2b580471e21177e2e085de8bff086c04987168aa308647e245378a46149421381c889af055478c4499890e2e52226c48916450c0630d849885d7064409342af86520abc342863906021e4c17543018f2a1e6c1804409a7f63d3c9a343e5879617fc37b41d385e605da0e7c2f11e4d07262c5841c82cb102422681c902ca14dc0eb84a909ad07260e781658a3a059428c8409186e113431a86d103921b34a0f903d0a6a290456287130e22320463f81d31905073e20483e50aa2075c10881cf09ad154629b840887cb102429b840903ae135c28d8409207a059428e8ac3094a11341f2857502ca1474204903d156a10bc21c80530aa6154429a86d90a0a25b422f43e5881240f40b2851d0a360f9429b86d503b208440e78ac31f722ad20e7c49b081243640b2844d0c6a1b4428e81c90d9a146c61a8c7b147e0e8c29a87df0e260d1c0e78c7687cb102422683e50c4a189c945853687cb10240b2851d0a361b541f2849b12bd0f9620486d507ca14dc0eb8693217e159236ac53703ae135e28186d90a69102620481650a3a146428b8c7d12ca258c28d8c7512d6135c20a8693082e126c36a83fb0a0625d60ca911e92db00dca15496b8a3a145c0b28c4d0a2e059428e840912ca258c28d8c750a3231f436a83fb19551b560b2851d0a32145c63e851b18ea126c25646b382923df234bc49b0a01102667f844d0aea10243058cf888131a5c0b2851d0a32145c63e844d0af2112422f84d712ca258c28d8c75190a122c3ed87190d66033436a918b094a009c01f84170812336236ac6d90dca50d2359c5750af2117c90e84388d2f11342bc845489af059428e851718990596a1f816483a70d1c1d181cf8daa1acc98f41658d2e14640e98165039e135ca0f943c89af0c8c26b9409146a0d1c61541cf8a2e146434b8c5f0a32145c28d9409190d059634b85190a36145c0b28c872812317a0b2c5190a36073c62a81d30a361a5c3898519039e322461d86d5089a05942ba8d330b422caa0b2c51b0a3225ac4b6869702ca1b7429b8c73152644820e7c697089a14640e786cd281230ac52389748dab113431a86d503921b34305942c948f15e43278be3207a507c22f8ab9146a02c487b49758d2e502428c89510db645b40b286dd224214dc22181db0cce159226bc1491f69074e0e985190a36322a0e9c6970a32502463141658d2e135c38889752332507c28d8519191630ec646844d0c6a1b540e486cd148e50f4a1981650b3619cc42587af21c621445f783a307162b1c9168c2082cb146c28c8c8d089a07240e98649207a2fbc1f98ac721c610e409581650f5150ce28d851918a9466634b84d7089a189c36d943a89af25d422686270d2e1b7436d85190a36145c643944309ad25d622686270d2e1b7436c844112e933ce55d8a3702562f924bac47923321d9226bc4d708fd1a5ea2085350a32145c34b9443288211344ba862719e525d629a86970a32145c62f85190a6a145c34b897512e65104a228d1f2865511622685190a2e15e42ba842f18bd510e2078c5e8d2f5104220849b0d2d510629a85170a361464643943f889a110434b84a908a950f628c851b18760d1c5235439832e1a6c1be41b3867206caa1bc58b229550d62ba8616a85b0f54574cae90ce5199e2fe841908fd113622686670a694afe2078fb68ccf4afc22686670db650e47b554098dba1b6ca0452bf8a3a146c95f904718914afe22690910ccd113625a83f30899447e0c880269957126c95590e709a21b8c32f81e102a215942278506889b147428b8c4d0cce113424d942c88eb17d4971444d8a36145c62b866719e6113437586e508ea447c269444d889a199c0f48ef2889b33cc20c83e10cce32ac28b84d30dc6196c8cc8765089a254c2b2519983c611dc2834cf389a2133c0f486eb08fd199e28b85190cce25cc28e8c7d0a36321c4ba9435195650dc67992bf23321342a1bc6670a32145c62f509984163dba333c51b0a324264a1a86670955) (ReplayFast.packedGroup 6 0x22d44a2821f053e17dc110829d01a2078c0ed81e9106a23e442f89430406239c3d6873f280e226403580fd01624d3aa03c871116a251410f829f0bee088414e80d103c6076c0f4883510be05d2886d1930769217e4a28871043e088447c8943040617dc14e81e903b6078c068829f003a005c030808510be40e40de817701620e0c191945101f9217e438821f044223e44a1820311ce17dc14e80d1280e22b442f873d0f563bc43838978a0031c048004835803a005c24288e1127a252c41a808512ce01843868205068a2fbc88687ad11521cfc07e9405816240e24afc70f0c2d20d649e870d0446087c41a8cff06320c844af83230ca63d2c4b387a909b2211433c859b212920d649e891d106a05d44494835906a1ea43a7806b22da259a9e3ce6d043e385c1238dd4a777250c44884db127d4d0606c9404a3670fcc2174ff99c06385c16c8daa928b2514155497d890a422a4a2c8f910e24eeca2c948126823fe44bb9071115f2514386897d126a23ac11083bb115e4f04287947e9ff321c49a0945911f222d48d9907107763fe447088db113e23c447384830a1e422a7fcc87101ca29042f188f9116a087c11093b90baa04344a4896912f622c47a284830b363fe29a0c383268146ce8d98e3526834f1ca0351b3a8b241c41dd4839a68220e48d95481a77621c40728a4126aa516437286dd0d8241c41da52118446088490853bb90e24eec011855f116a114422a80cb280e04340728a410446154c10f855b04420fcc2d9936f1e8a52049aa83b5069e23fc8c954818dca1bac2b18223004a087c11083bd07760bcc1c084af1f164d8c25353bb90e2008c2af88b508a2116a9a5d3bb1c5d23e643888f901ca4d2c520547d83063302a16c1ff068646d2a03c38311f6500c46d88a7072624a2a01d403113e0e2446c5403870e0e7c452534f84424e22482c22111f648649e0490184064d1a47fc223043e08840f081e327dd23f646d8949072a24a247cc87111f20aaa47dc22304420de41bd81e30dca290247cc21f044217dc389829d03b6178247bc223043e088436d86dd064223d60f4829c91a70d0ca0348b581e2180452048a184424e32438d47d11a622d447a88a110e223cea2c83ba9143005c01188f5019e23cc47b908511fe50b400b802311ea033c84288ff114202c445a88f311ee088c51988fd0d1e51641da864d0d7a0bdc19188fa91eb032c15048d391ee081c0fc88ff207a2282438c90511fa23dc05888f311a623d42ea890110e2311c450487191fa23dc38088f30196435443888ff25ca14243d3883d280623e4481c635208d23d647b8701016223cc0e388a10196426c28488ff21aa0a9a45ac2a1116a23cc11088d301964f0245ac2a311e6088446993c1002e008c06780b1114223d4482908511fe04346a188f703f2087c6e688b51e8a091430a83cd0f5a1d54519948091eb23cc47b8701188e23f4a2c88f5269e243c28788fe91e7234c47b838707420e6447a8905120623caa40c6c10d1e23f2a3fc0b1269d51f681788f8a8f7088c17b5459832e516247dd08511fe1c3c48088fb1169240e1118221075e3f0247dc68f0dba240ca3b88fb15e7110457954798bf60a72a3bc5a128d551d60fd850f279951ce1628380a8e30f7c4e880c7219151be38280baa73f0f7c086939ea8db0df41bc85cb23c551ae10384830bce46d23f6d40b0fda4a12a23c4db288d51a614782a2a8cf150c8fc546598d62aec2868c5ea8c74114a30d24d20c146e601a91b8a8bf00d408c91b9a3720fc2a2ec039010d36ee38694048aa316142a84d919b2236ec75d545b83f607e40fb89bca8b3088c110869b0701515e28786b6a8ab03c407382a0a8a750247ba51b58e1646d2a28c73d0f560f32343c70d0d0d33461df818319a1204e37f852e8d031a0433f8812978b0f145e2544f8cae0cbc33a544d83fe4d1a343c687265151261d89448a8971c1444b47c58ad61f1440f54498e1e42f29c4d3891aa5511e09f8d20a88b0cf41a480d2a887143c7d25441868a4a22865c3ad219550fe2d0940a978b17b45e252e9864e4ba2a1ec3a3188d50ee10481b9286707840bb47f589ca1fd41f5542d8ea61e9c7eb514da29a4b9285dc3bf21761eb442d542b8e020f3aa07c1f9030606baa01c6830e021ad29ffcf8307d54fce0f386f69a5334a471753d7821a3cb47bc536d83160de27afc6ff1ebd4cae15c831b06321b8c639531f8492375a988c1ff06864d1a741c5852655381e18682408c7318e471b42db9d06381c16d8e1ca5ff052426852f783c207640de52a98bea11e276fc20903793a668e18f4d02423c5a6e2cdc51d320b8476f416d82da0bea706c20921c10b7e7068db305be367a706c2dd05d2383294ecbe509be284a94cd40f091d4a069448a5ea4d30ae41ab524d8b26198c8a5522d89062c528e6c07d27ad466e0558450a33313e4259518b8bea4eca8b6c4df027a0cd48775169a512262a1a0c34115d545961d49268a277198c97b5121890a39a25cbc311250125ae23e896a935b26b45cb8baca23f15348b44b25964a121459c50f799fe049478f50e3893e12b2053c0a5014e173a86dd36d1c8e15a472250c7a49a282a596c49f096127c64f88b2c882b10942aa845087c30f8420a92a90ac942fe26f89f4a173187415a4fe18ada160c8214fdf806a))))) (q (q (q (ReplayFast.packedGroup 6 0x215611182210d6a3f0442a892910d7500c43d485590aa0e4c43d48558446088435a8fc1114e500c6f2483d885616d235bc22107264f0235ac2af05060a84487886b10aa1adc45886b5055e22044548253107a2262454c8a50a1e24ca440c8a70a1e250a41ec8b110d6215441e86b71182220435a489990d61adc46088b10d6a088474a85d5115e25da440c2af0e0221d43d2877f0f3642cc808892d214622a2435c86b0d6a0abc35b892911621c0442a88c1050608849e080b1019621dc153907721aa24cc44c8485125a4174495486b8d6a23044a082ae90ab230471846b7918222c435a8223044251641bc8881031623f435b8921114607e42868c472722426a35bc86b044608841bd86d906f2062ca2c88b10d6e402c41ec8ab0a1e24e235bc22304420de40c586b701620abc47e88b10e0205fc460821f198222741138dcc8d6f1ad447e88b10e02088c110837903ae0dec36c867d0316516446093b9107a427c35b81f910aa22743d7832b285520f638085e110ea1e9c41e88ac90d71ad447e88b10e02088c110837903ae0dec36c867d031651644608023002e033c43593b90f4e20f435b85e1115b2514455c8ab0a1222b24a2c6b728ae24e6286897291fb220448c88c1043e373415782271179230645886b5044608841d083ab11fa4db445348b18d6a088c110894911820e1c1cf893926da22c2460c6b5055e23444608227124e220449c894184a621ea435c70125ca216c435493fa692250c100889091f70abc14182a08d6b23ec35a48d3855e0a0c82a82a28d6b1ad446982af0506158c2a9855f0ab6236c47888b3113e2364473870107163f5c3d2877f11f20a8449f875111c2486c4a0840f11bd250664c83df003a156c21185630aa6157c041934a927f08846f28223043e0abc11388d719fe238c47385170ac6154c2af855b050e449432a88ee920b194c88048999272142449848758446087c77883cf1fae07fc19188c910ea226235ac8d30336486447888fb0446236c46c88e70e02216c34281810a1e1eb43d287a70eaa1e6c41e8c8f0d6a410247dc2af050623e482a82a08d6b1ad4170863505f2235247cc2af05060a8a469c8f1044608841bc818b113e234c1d188da91a70abc46988c111ef089c45948d39102235a460c21f1b99220e13b935c9103088c10f822106f60de4371928690ff094c476487d827e1bfc1a486551e3643bc3578fea90f708846f2487984424f0243ac32b15ee248a439cba11c3521c61228dd690db158c11185530abe087c2ad8cff10d20d2c4b748698446087c67f85630aa6157c2ad8af712dd20d61238ddc8e831934a0e42af90e20abc41a874110e621a4242886c90e722d414f88c1090623323a0c835055e21c4110874110da0a7c0728a41116622f446685e30dba1b94103887311760e1c5e5938b0baa032c468935525b521cea2c88fb242223141c1889d0a16422a3a0c741055e22f23a0c74110e20abc41a886901b21c3411088b3070e21cc83a4741855e21c43a0838311f622ea3a0c871055e20d43a0886901b21c34111821f04423f5c83a87ad0162202c43a85f711760a74a2c81e3118a464c62d88d090eb08849df88ea90d322d44604741840a22d4111874121163f5c237892d28b22584285850911523d644b44741916a0e0c47d892d11b20884434874104ee37b2434c22104ea37b241ac2af11f22322157c8f910e2088c10f8221128a17dc14e80d103c607a441a82af10d2239c4a1820310ea1cf43d5900112f6464c4998387079a0c8c1958319124521d611080ff10e702c49df4869855e20d4438894510d20a7c11085630aa6008c2af855b002e21cc06793bf205e237a439c21f044217dc14e870d01a2234c0ed81e30ac6154c2af855b10e6222443a940520e921d61c18ede90e708849df80b120ea0e0c0de486990e2251410f829f044217dc14e81e303b620d415781e911f222d40118017127a236c9df80b1019e42a439e880910d221cc4a4893d21521cf44048875003a008c2af8017010e10b422a894708a23d3c26c8ef7127d21d67be8891248a251a439c69f0dfe316c96e894128b221cc7be93bb23a21b8c7b54873803a005c0438085085a06f425a81d3076d21a610f8221002e008c14f88db277e033c2fb829d03c600749b093c70c2e021c04288f7069e3b7c42fc2f3208d0abe41a8871128a17dc14f88f9116a21fc43c82af11061c3c103886f0046157c1108017277e185c067859b10f622041a2923110fa3bdc1f99104855f0a7c43c886f0742422c287886b055e21ea41ac871128a0a7c47c883510fe087c14f887b044217dc14e81e903b6501c4418873055f087c14f8221110217dc14e81e9055e3df410f829f10f222041a28f4b0f5221142fb886910be166c9b7861711ee0d52439c29f10de22d4011855f002e033c48283bb28b2114483242af843e0a7c00e8017010a088443c85f7053a07a40ed81e30446514430b86d911ee0e0443a8877055e21caa28c061068a3d2c3d487690b36093a439c8731dbe074c823540790f222041a28f4b0f5221143b4895f0b36217c434817512f30184127485f8e1a088c10f940b09be21f49598cff10e920d610f822110e225142fb829d03d2076c0f180d1053e23e445a8223106a239c4a1885f200225ec8c9893312f21c1c685485f90e2) (ReplayFast.packedGroup 6 0x275c409488b855e087c110888b1b96371c12989050cb222441a1888c91170abc14182a105460504142822711160ebca2c888f0cb22234451892712420d0ca1e80b111f9223e15782830446087c2ad822111bd222e1578227051a0a0c15182a10282166c14283830446087c2ad83bb11ee33fc96b865311164214436808d04a6223c494886b126d02361108de3048a0232445c2af05060a84151810d20aa222a47bc2af0442196448b888d04a60d0c6f1488b84424e3443693bb123e0d54448428d855e0a0c14682a105464154445821f11ee04341aa886d126339e498f8d4c91ef22844368354851b222c15788f704a60a3400b801d043e4dbc04282af05060a8c82a8931174224149dd832b123d24c6157821f1c36372c4368227123d222e1ab82af11ee094c498890506630cc4446833d120d0cc619883271115247e446891f09b6248a498c017003a087c9b78085021a23f247bc22112620d5c47b8de292630a141578223043e08846e38df31bc237bc47b82271bc60bcc6ce8f0f1bed24b69ae8d3c92574d544af490d83f21434a1e82792135242e0ff93ac920b0abc1418223043e156c110831925ae07843718381126e0d2444748f7843e0884482428d843e088c67f82af0506007400b88f726de0214151905510a6386c6e58227051a248a482cdc7048e37ca47ec221273523de10f8223118123be17984b491bf0c6496b81e10dc60e02448c2af043e089c1958dca8cb30abc10f89191122089c1988dca8997132c8d541418196005c00e86590282234e8178088918333fc1aa48af996e33dc1238cc4828319640418223043e050457b88ae9163361c6f982791d0922be157821f1812246c1138dca82830a1409c81410cb205bc36383ad20aa020c0659039031a24ac157893b12a640944a8489b83ca4fca363c223043e0d3c363889a8cb3032c39188af0cb2326410f936f04460d5467f801d0ab6109421b48af8282087c110877701964e8a456c1fb1ebd22ae1a2947691530e84a1548a78de62caa452c68f0d791026103840890ef1c1c43b489ba42e0a1244cc18f28e522563869328899b164c266489381de322a440c12118f905160a294208da3081c36847df82961f7a43fc16519c903b61ef8283055e03b243dc3c3249121e61949250803f17dc00f4877868e32420d9c1ff036521d62e38f2a90d70d1c92d4855868e268241ec1f51ea11e1619690b48f031c1c95947778aa6156c2da472393a240e232cc6590e23082c06586cba67205d2363c6e30641196632c8141050a0e0c3638fd70f4a1dfc29382af0446087c11080cb19324e343658967113625c43a88cff044e2492365c527055e158c11185530abe087c2ad84df112a224c67f8751044e2232363c2210196251c44884df2719196686a80cb0b3605041058139050a0abc111821f12f6250c32c87a90f4a1da43bf86c712c642cc3a88253044e24cc4919211075a1b8c4868321066e25e499c46c78aa6156c90d883d1edd196614283830e0221d21afc02d1eed05060a090d511cd0506142838302820d7c7eb88da86bf0abc111821f19fe235c11385630aa6157c2ad87a50efe1d4447085f519f2237a0a0c35f050a0e0c15788e311ae089c0a0865911b63f5c19592830f510d7e46d852702721ad414283831f4a082c47885091faa239209cc2af027223ec1af825311ba1ade065902e8d6b088c10f8cff11c6239c2b185530abe156c26c88ee86bf23ec1118f59019640bc49541c58ae2176209cc2af05060a841118f59050a0ecc1c182af20aa01d41af81c50d6a236c09c88e08d6b0a141118f5920aa01d41d9835f0d6a07161428383055e24cc4a18963066e42cc3c0877f0f3a1e9443a83cd0d8e071235ac07504160a141c182af0d6a24f485987810ef209f4818893a8d6b088c7ac828507060abc7eb87a50f4e1dfc3bc90b304fa24b40589025254e25821afc28507060abc48689090272242a142c28511f6032c0e082848517039c3b242858516229c1af86b5050a42141458023002e227c067887886bf088c11086b51f82500a145c28511a60a2c11182210d6a3f04011801710de21dc06786b685170d7c07a822304421ad47e08023002e033c14593c111b10a2e388885506be0a1436581830a3207dc11182210d6a3f041458223043e1ddc46b8cff11c604fc3914777827a1c8e88788868e230a1439186b5044608847e0871112611c8e42a86cb050a1ad438888e48d9703d40118017019e07dc15780d7044202d49dc877685170abc06b83c50e4607543d2878525ca1b2c383828b10fe24da388c711215d215607a822304421ad47e089290046005c06786b711b50d7e1af83890726236a1afc22304421ad47e0940312510a3649284df11190a1e7eb8f6105190a1643582850446088435a8fc12806236a142c86b11ce227c0fd822304421ad47e088d90302215411182210d6a3f0446c8dfb06be0abc10f8dcd050a0a1c43d88d711b6145c15783c50446087c3868fd70f5a1e940ea8905102d21ee47b82ae90d7215411182210d6a3f041578253126621ac11182210d6a3f041578253114a21e4058887b1fae24a243dce2b0446088435a8fc10f5a1d5451989310d1e1b043878b5b126a120c496486b8446088435a8fc1055e094c452839f1251215642a822304421ad47e0886b11b5)) (q (ReplayFast.packedGroup 6 0x7840dc88dd8182031c0d748db8a122c6246cc18d1dbd235e24d92cd1ed523560c18ffb1a2249aa451d19108fa506a450c48724c922462678bfb0cb60b3a447c017117922362ad858d0b16017c01347c78bc207647b545a98f8e3a0a2d3c5a90a7a169a2c7c58f27ed222e0c68bf50882033422b43df87be4732444c3df12d91a4e1ef8692910f0f7c682486f87be25d23c9c3df0f2521b61ef8f6290d70f7c864486987be41fa433c3df27b921961ef93788f970f7c99347c587be4cea3bcc3df25f51d9e1ef8d1e8d8f0f7c5e7468b87be448a2b2c3df2221157e1ef91128aa70f7c88a451587be36e2262c3df214d12461ef90a486630f7c7c9432787be2fb212ac3df1f7508ae1ef868a842f0f7c77d41af87be3be20a8c3df02a1009e1ef802682730f7c2b24017855e0a0c1508017011a04e419588da828311041454139811a04e410b80f5035e005c1428383055e0a0c15188db02821b1c44f935503f20f343d487a50f2e1dfc881875111c6238467c88dc835f0a141c182af075a0ebca2c889f11e2239446d81f910b61434a1e909b03061eb43d287550f461dfc0d7903f0ea200c43e54217802e04e4046828507060abc14188d5064e0a8c15088db0282227c0fc83cd0f521e943cb877f25d21d4447188e12436103c46e401782720234111801d043e005c46b821711aa09544478af7110e0cf447c833110de02142484217811a087c11188d719fe238c1578283042e23b447c822b054112460358d56845702341a4822b11b2137432a813f05aa04e41428383055e088c10f81410d8e227c46d869f03ea0604383886b10aa0f3c03387a90f5a19346e48ddf0fde442430e87c5250908ae26e8655027e0a141c182af0506158c2a9855f0ab60eb41d79459113e23c447282a111b607d442d86fb251250f4262885511d202c44708061274104e647c849102720abc113808d050a0e0c111821f042e23ec46b822b11b6145418c88ed02764ce40308854842f158c2a9855f0ab6235c10b88888d8f0a140a083ba8d6b256c4a984d9129d19664a593b512a512461578227011a088c10f88d719fe238c12a8af7110e23b4a2284dd1c350cc60a0833086bf168470f4331876a0a1212ac08d050a0e0c157828306460a8c15088db11da050438383b5113e0f3ca2c81f90f5a2394405905511ce1ad428593cc82730abc113808d050a0e0c14185630446087c46b8cff11c60cc409c832306ae0a8c15088db028e23b40a0820f020e1b1c92a8655113e443c4af81f90d6a166c92c4139811a235410f822319fe238c15782830ac600742a980230ab6005c57b92d7110e23b432984dd04aa021443782a5019e01ac09c86511a7d0cc6046821f04460abc11388d719fe238c141855b042e221c11592d711da194c26e82a104ab0a1404688ed0706087c086936f0b3621ac46d422b811a087c11182af044e235c67f88e3042e221c09f828507060a0c19182a30542236c476851503fe215432a824924b1085e111821f06962bda046c28507060abc10b822b11f6023419182f306960cc4058810d06be089c12a892512321c1c1e787a70ef209f21afc155055e087c110835f04a6371a1afc223043e37246cd8ddf06be34ea198c2af011a23ec1158217043e08842488227066112461a58323050a0e0c1578255124a246438383cf0f4a1dfc859891d1ee2246a046c21f055e02341138dcb06560ccc4a3408d842e088c10f8af711f608ac11082551b8e0234041891a84ab0a141c182af04a6245c12a83ad28b2228c490890d123108ae15782830542085c111821f04562bdc14282af0506088424886590ece094c4328917054605041de8f8923252196157821f044e0c9c6e546598922085c111821f04562bdc08688fd066e0c9c48c4491842e088c10f822b15ee241c4488908866335c42488ddc845708841118285055e0a0c15082a302820ed41de919303c2085c10785530ab608ac2da808302e90a362b88f1884570f7c14282af05060a841518141076a0ef438785630aa6185c965834e842f23ec146821706ae0abc14182230ab608ac086811106624b5c43486db0bc10cc619888fc845723ec10b8357045619623b3c21f044202346e34659843e4e4c110934f11fa09146b8849184f2371a146c8a1045702c410b8357055e0a0c142822304420a8c0a083b5077a51644479193210a19640bf88911242228c49182298a16347210bc2af0506088415182a1111608a445082171bdd08a628a8354842f0abc12984910452089c115828511160bcc191828d05060a8c30a82a10282166c1c182230aa6087c2ad810f042e095467f85b50a2a178449f876728b224a44978b73126d1d9e2b18025094e41b228ad05510d909561428917075e249a10bc2af05060a8408680b104aa0a1417982a305aa1a7c1dd94590ece085c432905510da2464451943d1241085e11182171c163a246d881170a2a1e346a9802d0e3d2196157825304ae0b542eb886710ca36b2433c28505e639f2432c2231c0a218e08b861d21251d9e4318865287a219a248c28511160bcc19182af05060a8407a828d0546050430282d50b36088c10f8221049a371c6e48ddd1baa366c6ef876b0ece095c1298279022e18742b7880b0efe35c415a8751021a1e3c3c587891a761d1c3f1882910763bbc24885d9143a) (q (ReplayFast.packedGroup 6 0x83c084896f03e61b1c7c08cb3832632c60c78026995f1c3c45284af0212251a653c42d0dc21ba435e83c70776329a656c42d28ba00e45f680890b1216342ab820f1e6a05dc0f5814312de0bdc17d836905a5329e54e8cca994b15dc21684750072320a650c14b024d0416104855f03e604140dd4c95870e4cf20bdc1db02f532461e4814703e5323e909837a91db23b49224c8b841e03940f948e791ce368a641d42f27cd0f7e0888109015a47141ef808912c6065c7cb4c7d963a266c58d942f2459316e44386c8988f0d2c7d34c3f98021162610c49b222d2fb62bb842d0b692f86076829c979f0a3c66c4bcb80b201540f94633824a18cc8784bbb822207ca5cbc2e1244120364068f8323d52dce0788fb69657198c0a9926121ee009c2a9819303e52b9e375859305161082520ca4115932b240b1815f1b412b266a081611a6d29069ac8d4c8c23121406c82050e7a20cc5dd8610920b3bb457380d3065e2baa024c0491209244602489108b1f01242c74a3f80925052518c0491c19275e0248b969343012461049858092320a1f2c04907c925ee0248d2492f30124984462f809218ba4bbc049281925d6024900692e701246934971809246b24b7c0491f0d25b60248f3a8c630124318496980923c124b3c04921c1047e024811e92270124489496380923fca42cc04910b125860248fa892b70124798494b80923d1a37bc0490ded07ce02481f2928f0124317923291d300dc8fa47eb88fa41623d8c463008e5094247476f80922414210400b8a8e151421e800b08151bd617983bc8c130d1c30446ed84ba1dbc1f646e789be30fa36fcb531f922d6230fc4310b1616c22a7c54f0b6114965f08be509b2034a0f3c57303cd148e34f83bc8a43023c137433d804209c20f6c987130a13644c4404999ea012466a83f30679079e1708fce8093187c8de8cc30a4a012416c8cac80930124291833d07e6148464f81150a4a32b40efc161026b00d486987b08093148c19e83f30a42327c00d8115002a01240ef81ed02ee187c8de85251a26342465882d9006a252c1f581a50f7a329c3a4813523ea079a30fc33d07e612b229bc58b084914960248cc68a3f12e44a491592261138e51a8a370a1228f219eccef009207b428f852303be05dc87641f183e20cf419b8a2283e327b419c8b0483cf07c40f681df03ce187a024c0491a0e34043558049096a33bc1f986e70dbe1af429b40498dda138c11286f50dce1b7c47480490aea16d41f984ad19aa43ac2928cad022a0bcc666894a8ddb138c11286f50dce1b7c37687eb0c6a23a402487d119aa25161f985b48fd712bc24a87ea8ddb0b541f384b50a4b0f9c25684e3044a087c37a86e70dbe23a402486270aea32b409c865116ea1ec42dd869f0c0a1edc68088290389138e65c86ed128e138c677894519aa149467d91b119b615b41f487b30e32252467590eb004204546568f3f0a3e3e448dc819b243a4832292c6ed19de14944a2c6ed128e46c466d84e3095233ac25c851f0a46251462b494799de1bb40f6851f0a46077c0ba90ec8a4b148c2908525282e251c64f4953a3ca318a4a8c50914c5253e01a8ed2929700d49ff81368ddb0fcc27185230a42327c08a8cad19aa00d43d887bd0e921bb416a82f3199a04da376c6ed03da0fcc25691bd06420d3a4a4c4b91e7d250687994648fd7148429189411eda33aa180c43f001a0c02271c4e3096a32cc36f86e70d7a32d43558cb10a3e24a42948cae8a6f31c429185370de3136462e45378a3e31aa271c6f11a0e32e4680856f04321aac4a587eb09c6337c8e38cbf0a6e336c1ec85850eba3ccc3dd82791e4632942298cd48a6f411c8dd44e39a0e1fac10c8d01087614dc27147eb8c3618744a48cea8a6f161466d853708a9138e1ed894b1a0e15bc3ae88110fd620ec24b8a1d09c633aa4a5c5bf0b82337c8e38cbe927f1254257484d8bb218142db46f1909a33ec3788cad19aa341c49f84b31fc646f43d987bd0f72330c4a087890e9220c408b861d101a0ad4321819b199a0d648a046f19a0e33ec37886e70dbe147c290852507e6339c35e86171a022704355860b01962b22426c1df03ce21341f98ca5195a06940dd86f10a3e14842928ce715722aec28489e312be2b02426cd0719aa3294656884d096625268de8cc2927724ec56049478042441230fc61f19420574658491d83fe24723fdc0df0bda0a1a25ec4b908c612f423487fb09ed25162948ce69287006404344e3a37a138a4a0ccad09c7138c68347f3808e1fca49fc56b1a0d24f618f832106960b4249dd31d1551073e17981ce911706345fa83ff1115244601b8910927344ec49bd19117f524d662884df146124ce4998a4509b228fa499c4db239d24be0db8f1492530fcc63547f38972057c08c84e10fe61c643f3915c924f15cc35587211ef5249616982cf05e245ea448c891029a1342491c575241d248624d8422923f4034190491d827e325248dc4dd25452466104943320711846384861091ab143446a4917893613422d4c13d027e16a2486c0171165242600b88c8916f005c45b4907835e05d2482c05b1a5d23f6384902a91f3082c06588f790d606ea478d0191ef923b640787af09d923a61128fa90b1a0122473ce3705c237ea472c0ef004d238e11a93ee91c30e7c84548df8412) (ReplayFast.packedGroup 6 0xe1c1d08aa6a2830e7c1d58393182d44ee0df8a9ca26309b4135855525e5448e8918c33072a3032892c70f0d7d448e1d08387183d0afe9f48e19057e082c063855312cd44561cc83a5074e2aca889d1750001444610583ad134144160f481db02ed440e2ee8174a20302a491c50f38ca6472a878c365059a157468b50eb8b9e04e2806c3bd201a0eea870c20b0775434e0548270a193127c2684b0993d6136c58450b5841606d406389731e3542be7dd8898a14f3ef488350a58e0619e284fc0c90186219283fc57326ae3a2283bc9770c5e12c2836c2b90775410e18c831b042e1b8c32e80a30b9d12460708490a0633e9c9619274a057162ca0c4695878e1bdc4a58694a033173c44350078dc6401a5ffcbff1341403617683809fd7172c7f550078b9e1972800d25314713fde34d925e9fe700dc92089109ec7030c06580270776063c7b14fed83e60c3e18786f69fd70db41364fe3888a1d927eac899076d3f3e02484229f932f2c11d4fc1841606ea7ddc6e306d20c827d4c65d0ded323e1db82c7191d3e9e1dd935507693e4e18f832105da0d5a7c8d367160a2c849408b1a9f132c147fb8b1a98270a0c15781b5018e304a7c3c50f1fd93e0e1a5907892c325841204f71861a1bda10ac21506aa0c2c0f94f6f9c2e384c2318e149123070c4484f63857e0e0234ac69502713216642865f02713d7e6d692af1cf90b0e0d782c29b8708044c14d679b8634e40b08d669ea742048e24f5186d606d41dd465d8cc2197409c49cf85060abc1e5826306d606bc0f941ed939e07b2765c69310df21bc2824ec58b921bda761c26502713a6e37b83810c6219925ffc36b03e50ca65ff83291861304e1e581af19152abe5578393182519ae74d866b1d9619b4761466b8cd619c47624a4b841206e209bca4b026d3a860a890dc9d3f00bc2b688229d373a8474f86691d353d1e04791ae9e77027c0674e078b2a381a6e1c16302ba370a799d4270ab13cc6331815312f21452795ce0d283616047134f1b848221ac10b81f283671c340d94f058ae23bee94c884e9df3078c0ed81bc9c333be470c8aa89df30e841cf8ac09d6700bc0228eb28a8b15142d24cf599ea36aa76ed3af15513b4e55e839f185d3ade911839f074229aa759c06f22de1ca429e91849d2f118c74ad1950f871f0c2474e9384123c22741c1af146130ee61d83549ca338a42318e269c330eac6194e0d8ada410a6f8c17102de25e26e4c1711b7305bc0f94d9b808a160c8bb42e785ce38da6c2c86b03e5355e087810703e534fe02692909a5f36242b48d86996b384c65a8e1b24023862693c20b1a4b062c0dd4d1f83c607a40934d1384561af2684c6931951341e4bc80269a0b06bc7964b4fa46e2d3c5a9832f01a5339667289a69a070ef493382f69a034a740694cfb90de140a67bcbf919711fa63f4914299eb0b9c7384cef8d621abc76e4ce599ca2e1a675c5b506ae0d542c4939899cf1ba42824ce5890a2e3266fc15109a1336e061802699ab3d4c228492992e216d21bbc631059d02e605c801d003248bc216803906ee01dc088892912c61bbc370900b1da233b25f6c9b712dd13f627e8ca8925315dc2168ccd125216245f64ccd8c264b8a494c42d125218542db492983ca0ddc08680b900321bdc494845b19531724228492983ca1bdc27e845a86ef02e4216808b125205c415586130c2a15dc01c85b5282e16241bb82a098330bcc1a749b9937230642428c1a86ef0144026801907960a741f2897506ee09c2651d16b12e924a621680b900a200e42bb85b50b123cd4a0b8c870556184c30a804f003600648b5897101164f5c48c845b08a224a43478f430ca20b4c98149b789fa1142494c45109f212ba426ce6f1cd61ac47154815936e121460147cfa65a26ea1efc9cd18a61214494425f87b218743e740b997da162401c842d011248bc40a8bf928ba156c12f8557021a03d422d83df1a06328c6788cfd22c632f465486ab0ade02e21efc1090112083c08f83df015d205612f84ae8fd340cc7b647cf8ade1aac40a882910990c062b785bf07b613a430d88150a921f3c3f48300998f12e408c861b22b62522661cb5d14de2d4c5ac9441159902be2a98027094e030c4378449015d1dc61da896d0779097e12f8bed0ab610b4a2e8039011215dc47c87710b6d32fe73581a51b0132d66bb8e1d034a3682657c4490a0132b66be8e5704f237a2653cdf11b0a09e4740494197ce2f7c2418be48ee316249178bf90b0e155c2aa829f20aa19444b6810d076a09b43b88cb9153a4f023b8c3b5153a38ba12fc42d28ba00e46538bed0c9a12a42ad88f9021a16dc82a858d053e1624044922f17f2156c2ab877104be05bc65a845b19da336465c93c1196a0f1c54e425f8b6e41541078ffd17f205dc17a81eb028606bc169808f12de0d641b9825f18124f4465c425f9cf639447398def1bae36b46c183d90096046410d825f006207323b8c5b720aa083c7fe8bf905aa0bcc0e982f103d60eec4b783590d360db44a08e7b1ce637bc7028dad1b0604643b84941981232b44a08e97022e36da656cc0912823a5c7498eb71b1e3acc3b8c6210ee1329e21685b7085a517401c8089195a2fb42c4922f17f205bc2ad88f90b0e083c6538caf196932e65c88b8909b22e3255cc50f0a122ae265ac5890ab6)))) (q (q (ReplayFast.packedGroup 6 0x97e7f680f5021a352c8fa8e3c82b304342184049821e25bc004cd5700921332000cfed228200043ca857708a63ef40048e6f1bea377472b85c31cc500263bb80010aee16d42c48fbd1fda41543ca921b08a6030c06591cd007645043028f0d02b24dcc396875b0b72038c01381910fa2086c0048cb719ba45c466b4009821e041c0c893730b1215f430280f512de355c08f818f02423e041908355069e055432680091c963804732825f1cbd00260048e531cb20c0472747d1816203d465e8de91bd6355c2318009031e309c6288ab5189a312c26f8a9d0e0e40823adc8691812378c6e58e1322e23852396c0010f2a45047f691cd08a615dc7de87771e1a05649b985b50b1200ec0618e6b10ca396c6f68ce3020e026c2dc888d1aae048c0908e671b56380c01691868b73030c0d787c506a905666a38d4b1a7a34ec8b88d4880030a7ca0b8fed0162181407a920106b6000482f8fbd1f3a46448288567243600fc00c805902b2391c6a98e571aae3bec26b84631c42398c1868bec89af45bc21f8f1882b3450414f80010b1a414402a80590032464490d8fbd0aea3fb4058835b0eee505c0ac8de71aae09dc71290b5242211520acc29f00023e74a0b8159061a0a7c82880590032464490d8fed01620d6c6ab896f136e11520acd2010002450414f905100aa016400c803f1f7a15d42b38f9d20be16347f680b106b61ddc30280f5246e3c14986828d109e1ed43db87dd1052124c6ab817f02b248cc21fc349068630c20acd19102aa149c98982010ace08940588383216a05642e085d9115a2a243fd8aa882b305540b28cbb1bd2484c13e846b02b21dec3ad40019fda480407a80011c8e37740868d53008a10fc2c585b50ace15d42dc87d1083a1cb471a84d706aa0d5c67f82b9153a507489147d1821a354c30280f508c23bea396c58b0b6a159c07a84d7241916e66ee8d53008a4e4c8b7443f9fda0004723810d1aa600bc30a8ddd228237d4058835b24020a7ca0b80f52436395c2c2843f0b86398c05184511102032c2dc8a9d1c69170e2e19170887f37746a980452726388458f8b0500de0cbc8f0872880033fb4058835b2402450414f860501ea0434087843f1bce35142e082771c4a00042c585b50ace1f44494872d08c227b457bd3c9091d27b63558e428e5b162c2da87d10ace38946e78045021e02c41ad80f50ede06d490681551b4a00b4396806c925338447678c09163e2b8c582925d068e094c7e789ed15fe0d9c57b40019fda4504900843f1bce09dc71285c11b9e04346a2861501620d6c07a921b1c721614000888122e238ea440d417014611440658231114a1ae42ba892884630ef41dd82ed1fed00066e780451c223b3c6048b1f160a0bf41a382311dfe000221fc10f01620d6ca0b8c870c0a03d42b892230b1616d42ba92491e0a00bc42784610f661ef43db91ab083a1dbc3df8731105200fc00c806d02aa22041aa835719fe198c17682b912de26dc78685d90d3e448c34e8de51c52139c04d843e910315c492e8c091bc6032c2e082770bb2383c34f888105ee0ef2924c58b0b6a15d40868605246f34f46aa85c12432353a911c5710c2a184c08687770c0a03d490d9223109e4dcc78c87b30f6a1edc0aa87890fba20a4249852714820d541ab93131bde170413b85d9246e15d43e28ceaa46f4c4c91b92399c6e1aac718523785aa0bf41768e7d1b5a488470252339bc609dc707522d9b8e09dc6e65223a82e351c69e8d3b0b8209dc8b88d431a92028c22880cb1a9e48646aa85750b6a16244b88f430d720eea90cc5710d564f2a8b8c09b08c645c48e95217a496085c7c95213a626386a908c451136e3ce495b520d883a0d5c1aa82ed13ed48068a0829f0eee3fb40588605021a041c087835b1a9637b47378e3d0b8209dc2b88e2b240216347de8f9d20a215d417e8019029e2f2c73890b5109e1ecc3db87891052176434f83bb077a0d641b382d51c0618741585201821a352c07a91f59baa01141468e6902be36aa432c8691c2e2194429472d8e521cb43c488290bb21a7c1de83bb05aa0bb41ac92251bf945760868feca283505c7f6829f23c544ee2e4869c9567023445f4aa7835e05da54dd141154e2a6c1ca8ab29fdb473c99c8f491fda473c8f2905513a24ce414f902f271a43b48ae93130cc60d5c8c88f9306420ae489d93c0a3cb4ce47a491c6a39f117c8e6c0b90f2a32928e3c85306aa4e6a8c9ce3b001238e27f6d1931fda46f610786ca8013118c24787db0fca1efc398800900d946b630e8e709fdb0a7c66c91ad232641947f651bb88c6465c3e6848ea3734e945144feda6723364110941704da09bc00c87d5282e46e41ab82b91fda0c828dcc31f1fdb19742bb8458861f08847f68357061e0ae434a86e30cba0df41348cb0a35b46b414f91b199b241928d7cd7704f6383a8d6c29f19b2505c95291932672044c109820f10a60d5422c85770b6a40ac8cad0ed1c35464e14f8cd91f7202e422c5185849622c28bbd3bd1b0d45d6044924b12c60dac135516b86de1af41de515da71a25948764fed861e0f247f5836b1fd92f1ea0d841d21ba441a4fbccff28362fea4f5d0ed2626506c67f430f879209b44d085cb061d279e4f389eb067627da482c90501a60d145e3515ba5a64952546d141151945662c48664954f) (ReplayFast.packedGroup 6 0x1cc613d8e268a7b00e429e8bfe8daf181414f921b08be119c01c93b907e61ac608481110dc21aa44b181f302de02222e1c605053e486c387871308be119c08481110dc203d42e186b107e61b5c6c1931306964fa46bc46d7850a0d549cf8e191af11ac6302829f0dc2486c22f81110212119c01c85b903e62ffc1f986a98e1e1b6c5598623238e1a8e8ef92168c4701dc2af85d799660eea2e1c279081616e45ff93bf237637aa2dcc0390a7b013c0b783f3011114b61ec8e6d1cb636ac7018e710ad216042df80950062187408b88630aa20d646ea89a10616453a233c10902221b6c21e808f195a384c0248d7d0072044413d8e2707e60d6a21ec03919b24e6c02483f30db64b143708f3523be415c0a38c910d8e15548cd408f81ea023c70b8d7707a746ec70a408f81ea0f4c9dc840b1b0235fc2df84630602123c6b887db00a246743df808f0879102e13d8e2b237638a21e9c04900720fcc79a905723be155c83c8c911ffa49b21adc6e10db63cd48ba920b20f10c3e7578ea906023a3217fc24b1d3d0ade1258822856b32b4143ccd908b1035606a85a284bf42cc7b083d2809330240418852801b03d46a58d471a920c0415a4009a5323dea000c009000201243ca8e471cde10ac6a9802f1cf6181407a83eb001a3a02129c0c30192009c87b890706a9003629494108017118c17e8cfd091e1f6c38c87890f7e102c00591610a8637d421e913513ae00341ac82b71c1508be231848f0f9a4582004c00900920a7c8c8415b9bda09dc7154159851a464a036cd431c4a3944782404980020fcc0ac400980020fcc187806102b6097c000860501ea119c82a80091bce373c72085c104ee0114712804908c2103c24787e50fba1cc4413806d1d9e08bc9ab8e4913da1762117d207183201ce0a38f4880db27c40aa807280933fb40ad80b106b60c3c07a86050002097c23380091c82379c13b8e2520aa094c11780a30876373c02285c1080a1854309829f0b5a16ac0248d09113606d4721852909261f6c3f287dd0f121cc441382871d9e0bfc2ec85411d9a188c179920718320ed4936815505fa0d646fe806d000b001415b42ff8d3e1aac1de82f31c910a1e5868a6516462cec572870703f21e1c695425381620abc447808d119e094c38388c91176032c2949459113a51f4462422f80023fb430a86130b5a16ac117896f0d2a219c06583ba8013000423380f50c0a3fb412f815b061e185430980b106b616b42d585711e0a213c23087b50f6e1f7441484930012028c29685c104ee1764143869f0092342444d82ff014606d41dd83bd032e0d9c228855d01923d8c20b915911de410a296c0f50a59002612f80f50c0a15c4187884f0f6a1f742498f0502b614b413b828700120bfe9168e2f008a3c640af8da2850f0abc447808d01be17b48bc8286801303d47f680010b5616b412f815b061e1814309861508ce15c442787b710523c342ec869f0f6a1f742498f0508c200bc03080b106b614f4022930d1e3209140aa80090d2a0bfc1dd80c7036a29046ab821706a900260aa86e30012401c2e781b506aa04e41de8e1b0c3225dc16a84df1f36388a29ecdd70a523762296c5711b8e37bc0228f1902be3672295c8631bf9119e000830f00c210c2187cfed061e04346a2430f9fda097c30280f5021a0c3c6a64049814616b42d58d0900910c3e8e487b50fba124c2948d4e85ff043c00c8023018225e41dd84cd10ce25ba15ac10d1a7508be37185cf20ee04e20accfed02b200020b2c0c90b71056e12f82211fda44f4050829f226a33648ae8fb906b2478c2e5855d0b76094400085ad0b56166c30280f50b860c3c82a815b1c82333c6e78e3b12de194c004817f06d6063c1b8818b1c4a37f435185410a7a3b342eb856f02ca091417f822f091e1f6c6d2878905ba0ad217fc4930fb61e2415a8399074a2ab2117ce410a5608bc6d28f8b05ba057c508864d145d0ad615882b505fa046c8ac84c91c7d08be1cf8f4b0f521e94422877f0ce642cc5454165845e0594583839f14c105962338164845f2c341cf8a6482cb01140b2852d045e1d8c397806f0d6201ca117c0451d8e08bc17f913f21651a8e6e7804519b238ec72082210dae0914351846515ee0e841d58aaa8d47194c66781650b361d6c24987dd104e176435486a28eb7194c6678e4102ca166c29586a30bb21d6c0af8da48d471ab435183a10756205c55888430ce51d6e415872f00da1cb60168da48daf3adc34f85d910561cbc3f1806f00e6124c358c0292526158620b802682b73fb489e829f226a33647dc91e30b9616ec12880b10b36181407a85711e0a213c3da87b70fba20a424985d90dfe25bc329800902fe0dac0c58561008a4c3478c82450402056c35883a107562ac413ec4df2395056e0b2827d1c523324717877d08ce056c0ea45619ba6373423386a307420eac2b08a86861f0a7c66c860501ea041c30a810f061e38e46e783011c750c3e9b9829f19b24b0c30280f50ae23c149868f1902aa1b5c1228f6f06aa4c2c064830e8daf37442318dd28b870a7c66c8fb923c6172c2dd9135227a09440b2860501ea351469d8c9b1a9215c44b786530602351c004836b0316350c1f487b50f6e1f74414848f0926176423286ff0d460e841d586d70f062a1a180d1d308c61f0a004c10f0011)) (q (ReplayFast.packedGroup 6 0x380a014c60500020a7c90d86d90e1e1c4c052810d0db61b8403682bf091e10cc07a90db0a421f9429586c5014600a4432888d808e3894146815506aa4c4c7174801a7ca37ca014cab301ea355c1bf84d70afa448c6e680290a5a38ca295c0f50c0a000414f86db0dc21c3c38980a5021a486c36c806d057e10cc24790db0a421f9455983d9021e1e1c4bc8d57036a056411883bd07760b541798359031e20042c0888d242216ec45691ed1c9214ac6d248ad8f661c6489984b7193d22367868e651c02218c6d448019be6391474385c1243239fa3c3c1e1201a0304063857c8a430f6407a8e6d1bda056c71e85811d3e17049ad8dab09ae355c0da8159077a0eec70182d505e60d644318e7089af07841858520891f0f646a290db1a7a35442e082770b02350c69b80351ef61ecc3da87b722a21c6c41485a30bb218dc6aa82f301960ef215fc06d01ea123c26b87870f22355c1f982be8fcb08bc2318e951be50afe07a8ab3057e387c2298f6f1d290afe604831d08a605643f282bf22451f967198e5104962c523c8c43703c2043c55987910fca2c542298f6e8f0f39b470b85690b02092c88981631cd1135e036848f08662acc02380f5021e436c3c388011aae135c432ce190316448a26bc4d71c22378c707884f0b8206d43da87b707761f7441481971c3a124c55c85d889af302418e84d702b23892400c0f5086607843c88e111c3e3a7c3f2d36f0fc71f147e447918f8a30223c3ce6d1c2e0bfc71e448f891e09dc69e448f81ea123c69e8d4b08a61e0e1178d488ef3223c04688cf258a0cbc45c448f8866350c5598d41081730243e28d57063a05660da8367077501b6087810701ea088405091e3226a1554205806d1caa351c2b4815917fe259c71387831c31056691e857d1ba200a4296406da26a33640508221021e041c07a848f008e1de4036803b0afa2ffc4b387871d2a056472847879c6605661f98e1880db44d466c822101ea10cc0ac815506ae0d549638e1900da1f145ff4779821e041c3bc878387e610ca3bcd1e30aaa094412f935b247a032c5ff8e191c55123e07a8d511a92352c006858108c62004247803f1e0e1f6a2bec217035e0d52205d1e30aaa44d4050825104420d6c9b7825f086600ec07082b71c2644d48f1855506b64dbc66c80f5001a385c70a87871c3d097e58a8ae3160a2c6c12f8b2086b708f44eb92d6856f1de442940e184424b5c4eb8868814b1c3c37086d92436000414f860501ea0d6c99c89d1056e02942be8e85195a4efc9c48d891bea09d4015822f1c6a398c806820b12e6044c070877d10464dd4205823e8efb159c2b58e8905e6483c90a457d9cae336407a8e851cde354c74b8e62814b0adc1ad89d12672000414f921b0db21b84387860501ea029465693bf27124ee480683d9041625cc089857d1a5e35cc6c3821b0b8216043be82fd0f064e3c18283811aea0edc16a82f31ad2362c910861d0f211e0e77188228efb4e244e886e100020a7c30280f5238e14840aa93a3222515f607a80e12772403413c8783271e46ec11f8deb081715548388450814b274499c86e101ea33642058d7d1caa351c72587310ad200ac1ed85bf012a1df46ff821d0a5a374429082fd014a0d5c90382d5222239646d383bb0c3a488408b83590f1e424c007857d007e08fa296c2491b3514861aa820f1f91102e66c89d126721b8407a852d081635fc69a8d811d2e361a205c2fd07b2336437086db01ea102c3e187cd0efa011c01585690b020c840528357240e0b5488883bb06b21f8c8dd8e011b52399410e9221022e218c3c785bb0a42003a3f1ccd91cb616fc3be8e0306ae481c16a91111ce236ac1dd835910c51f463e187cd00561dda3e6ce6d237639823e1cd492376352a052c20f19223b94052919c8a5b33644e880f506aa0d3c0aa820f1f9214b49b087b123760c046b847b1a6ee3522296c0f50a5a34bc6b88d351b0e1614889452d85aa336499c80f508161df41798ee30a5a46ec6a48dd31cc215a46cd42b786b64ce4000829f0db61c3c30280f5056e38843d88e85195a4e248c291e5063a362413a802b1c6a208c2b3856b1d121f06178920e8f6303d47108cd91cde395c7318e851b12354c015824b0f610ade1ad8001053e1b6c370870f0c0a03d415b8cad27124e6c8c287831a5e361c2c0911302c64e323c1c279005637cc3bbc56910450ade99c80f519b21ddc15b877d063a30247e18852856f1e0c6978d811afa35fc69a8d870f820ada3c3c7c10f611e0e20587308efb0d9487089a08eef385c6bb83d387a6384a233c4670eb74f046c4827584ea37d2233d20705da36c47448f0f1c150d6e1ad846708be0a7c37087130b860d6c22f803907e61aa638786d90d624f0489190df1c31170e01c8109022210f41aa83f3262639ea21ec22100ee05bc0f989a1015232c21adc46708be0424088829f243610f472b84670212044422f829f0db61b64370870f0e2618141ad83f30b864e6c9e0804927d24be489145c3850a00e407a8e7b0d522a9c0548c911812170a354d24b1da10d6e233845f00720a7c36d835b2736012496283f30212044436d86a919221a8a1adc11107e60d6a36bc9ef164e0d1c58345c39f920c3a1adc03906b6302471044678212044422f86e124360a7c30284670dae33642e1853d1afa) (q (ReplayFast.packedGroup 6 0xd643c487170562046c16a8e4f095245aa015c6190c3a09542bc8e588053000400f800d1caa15a40868d470c0a03d46e8852d005a369a006c001003e04340058617053e4b0c08781070be61bcc37286eb2436181407a800d043e16449b5814f0032006c5e580290ad200ac025852b08a642d47d38f0d06ce065c96b80491d2e37ac72f8e01014a05663ed8825092617641f98ab8814b16041ec871922a244cc30c8621096e129c72e40498b020f646f68e0300923c342b488250bb21a7c247404b81ea1814000801f021a002c30b829f258600a490d85f3020e00349b58591029e0064379810f179600ac21984552156415406581971f4e2a747128e9f0496223470740498e32454489986190c4212dc2538e668057087c37980f50a42352c85a8fa7032e42ac36240298c0a000414f921b0016185c00f810d001a1bcc087936b179600642c8814f2586041c2f98d511cda087c37980f5100200ac85a90ab032e3e9a006c0f5005215a40248453001a012c296802d1b563a5c6d4404b9baa3a5c6e94049805215a4961810f020e03d42198ab30092012c124852d1d3e1cb2025c0f50ad237546e7922d1b8e3a5c74f884f0b82374c9b787b7014642ac41480cb0bb21a7c1184049a5861b946a28521001a34f405190ab0b82353c06580c9243240c47d380271aaa065c1c0930b1f1a2492014d2c301ea3544736802908a600ae3f28e6080534b0c6a880471cda043c08380f508662acc6f9822f10023914730930d051a028c855936f02aa032c06482312062009c9aa930b0699007e0248e57000200a402489d12672002c30b86f30dca0a7c30280f5009616449b5801912e64c049c48e851b1200ac13a93c11f4e0e0418282b9058e38841de801f230a159c411404b87b24dd40258e85014a4e240238d891bba37d40158f130a5a1ca42b585ff1d1212a473a81191b61029666c81591cdd012e7428d531d3e391a024c0290002002c30b829f0c0a03d40258cad260200649b58e551afa15a46a380491ba1012e3028001053e002c30b802913a24ce437986e501ea012c2c8936b003225cc9809389277245dc7d38381060a4e6c77191850eed012e3028001053e00a407a804b19b24e248bb938f1dc61dda025c04b1ae236041808d7e80971f443e687c326c23a5c3d84049805614b2014c0291cae00a46c4860500020a7c0058617275600a422f8049277e03d40ac827527823a141ec80390212044437286eb1bba37d410c804b0126029411e82d526aa0bcc176877d1d1236c4705861d0062045c38f85510f1a096485c423d8dd60d5c1a7807702de324419080ab0f95029601c80a482b337741808e628093000414f800b0c2e00a422f8cd925e208840248001053e002c30b86f30052117c82a85c2809300e49d585f30dd6181407a830f00924b5c79a82c707ea0952070d41122ad00a600081090016185c379811100520384656829f260202a40f992f11c9a17c401c85f30dca1bac3028159087a0d54183853d06f905666be8cd901ea1cc41e9929f25ae0122070c29f00520ad2047d39b1e6a0122014c0e107b2000414f800b0c2e4eac2f985f10dca1bac302845f011e4ee40ac802905aa0bcc17691770b0208f46b98d8b1aea18748a8883b0c824e3211ec2791bee37846ce81170c3a00c465381a5230628720acc039273601243bc92d71e6a0fe409c82bd191d023e08481110de61bac66c9301011e02a42dc81f281c3000414f800b0c2e18149aa93ab02120444375802908be00e40478cd9014b4e6c024806d87e63cd2014d3ab0212044437986eb06ae0d3c03e808302de324421e8ab306424ee42af83671f4d002e90d8001053e181437c86db0dc21c3c38980a5021a00a472b800b1aa601b411e8e851cde37d421b858107b202c40ac937508a6135c7318d5708c603842cf8c50847b02c47428e21049610dc0accb0516362c8410380e38742409a036c0f5086601b41ec80f521b63a142c08e471bea3a7c9ba84d71aae038607088651c69038619180b1070606d40ac82811b620ef41dd8e0b0ef60b5417983590f563a2443183cf04ae2ef2036ce851c420bfc723400b821e041c07a8221014233648f191350aaa354c023806d01c200ec2be8d57031e009c071823d1cde002c73140e1a26a0944219825f26ea135c5ff89671c3238d2036d1e30aaa44d4050825104420d6c9ba825f086600ec07082b71c4100a600080a5021a1c4c38786e10db21b6c90d829f0c0a00a403680f51a8e0afc01d8de91caa086c13b85691c4e0c742298da71c9600b41ed809b0a5a374410f84d71aae06d40ac83bd077637fc7b182d505e60d6408b803f1cb21c7c3c690b8863b00ec0878e130ef21e444bc8d5702b20c7415b42bf9a8e10cc86d8ab31bd238e413b884f1c4e1ecc3c482bf0f0e369c6ab81b502b20ef41dd8dff05aa0bcc1ac81172172396215fc40b1c2500a63028001053e486c36d86d90dc21c3c38980a5021a01b407a83d9057e00a429584530f063c3424787e51cc236a42b48581005a208c04687871aae06d40ac83bd0776380416a82f306b2218c732448f81ea39b46d58569005a208c04687871aae06d40ac83bd07760b541798359091d1e0e6a586c58f0634f2295c4530a421b143f2815a8a4334f413b8d42891f0f6473685690b023c346d58e7110c6) (ReplayFast.packedGroup 6 0xc045bc91e7171912461dd8231032e1a6c66c850488cf119c000890d03dd123e69383b688cf0fd4000890d06aa118c01c91cd00961a8a231c10d08bd10fe37b862f233244ea20fc9d1083e116a21ec93719fd107e66c83808817000482a8a0687eb217c1ab834f07a7020c039435b8156009a1a6c43f14460d1451d431d8ad614b2187c225196e043c3f18d568603519455c8ac10a16319217fcb211636143c52f42138426044a163c65d003d07960f28ce6857f445454783a11529035633480d4857b0a14a3881bc856f160c06a42b58792085c01381f302420c82158c28500ee01f43c94173a13e05ca0f7c0cb041607bc99c89d1022625cc2484287819627447e042818ada47c42d14275827a242a137cb09161909b6113875084bf0ef41dd825985723e0a12bc7c5267103562b680d4847b00d46b4406fa88a01bc19b833f145901be03780d2845f00e4a1441598cbe16620a6c14d219101be1a483451421012611387fa805317dc9d5400d8c463242005c2bb19410016776890480030034000800b021e043414f800523220124142806f0076046c01493751c6a3adc06089068053012400681550002002c086829f000a464430280f5005248b429088010ad2056208dc70f0c2e1b94360406f80920a1400681550002002c0878107021a0a7c00291910c0a03d486d806f0182031c0d78967226a08bc08d415984920562037c00121b6012400681550016043414f80052322181407a806f047a4dd475b8d631d920564748423d8002436c024800d02aa002c086829f000a464430280f5005208be9168521045e220c7a2422f900205662c1911280df000486d8049001a0554015800b021a012c14f80052322181407a885923c601bc08dd3751d0a37742c191131aa501be9168521008a01ba047c10d02f102365348a5b065e2972024c00d0016043c086804902e901be1468da5005a373c2968e4480930124014800d0002002c086800503c2016c7e286170db21c3c046817880930034005810f021a446a015c6e10de6185a014c00d0016043c083810d053e001405091e320b215540ba805b02921092006c00100520d5417e800b021a0a7c002919101ea00349ba8d531d0a3774022875f0ec61cbc037802d1b610036014835505fa003414f80052322181401580490ad2023c91680a58492160c3b0875e811f0004014835706aa0034005804b053e00148c893631f26078402d8fc50c2e1b64387808d81964032024c02b000200a41ab82d506aa0bf4006800b00960a7c002919101ea376c022880126c63e4c90382ed00b63a1c7048daf1f8a488401686170f1e1b64387872f0f0e0234037402b800200a41ab835506460034005810d00960a7c00291910a420e0c9b18f930276016c7e286170df21b6438787130f0e223c04688c321062212014c00100160434025829f000a46449b780291c42214c92e831f00b63f1430b871313e239ea014c00100160a7c0029191009600a43bc88530f8a0c7a014c0010016043414f80052322181407a8d411c3e15a46e5852d005a3682006c0010016043c083810d00960a7c0029191227a478c89a8859001a016c0148bff12ce0d54024400d801a002c000829f23c6155408380a120b244f4110810f021a012c0029191084a00ac047802906a9023e000829f001644f40868221014200348f18555020e416400284250056043c5ff886d009621648c8925d00934dbc4298eb71c1d00ae0a8803b087100360058001053e478c025913512961c4c89e88590aaa041c050905904a2043c08680052322108402d802906aa4dbc12f400b801a46f4000800d0016012c14f8005232201f4041808f00020014041918b0c2e01f4354800b841e1b2c14f8cd91f720014041800b078e44c2006c00d000201241aa835705fa00ac7428467271900ae000804906aa0034025829f000a464401593391f260292015c29f19b201241aa83c900560012052c001053e00148c8804b003e0f24014826d0416216454d8e3480930034000804b053e00148c880a524ba0c7c02d8fc50c2e1c4c0248e8527364e3441a89f080930004025829f000a4644052831f26720f2402440a5801a214c710404b8db6468a006c00d009602949dc93390dd6046a052c29f001a17d40029301003246c4698404b801a17d4375829f000a462c029808308524c6c14393b9238e054c052400d8002185c36d804b267200349dc811b9e92029614f800523223e4c8e3400d80020a7c00286170db61b843878713009633647dc909504a24ce48c8800d2262097c107801f26fd012e00086170db60a7c002919100964ee422f842900721ac4047404b800a000430b86e1053e012666c802b801610a422c40299342007e18f9269064100364e881130ede15547e6400b800a014c0848111053e33647dc9227083e155413780a91e12492a002c0051cae000400f80050016185c14f92c30c0a03d400684531bea39bc1178e62801b000400f810d000a181407a90db1aa6011c7428e6f1c8e47b478c87b30f6a1c643ee91330926136c73d40058002002c30b829f003e4b0c08781070be61bcc90d860501ea003472a85690052087c2c8936b05fa053c01f8019179639346f4821b0b8209dc71390b51f4e0d641b381971bfe42ac72583db01361154729802b02b21e2400283671bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4440018001121a41540b9807d061e0d3c1e48b2a861f0be42588053286e451426581230dc105ce2f88e2e81ab000c041842b02e5012606a921b0006000414f9055061e01245fd8cb91c5d0c3e06a8003010605ce1aa8bfb081638ba06ac053053e464408880030002243482a80d506ae0d3c041807d079238bc5958cb881ab035482a829f021204440018001121a332c71785f119720d2c78480491f7202ac2b2812300963e3a06ac08306aa10a414f9191000618147178e25081610f41778e371b9a38cc2c180d480932de45a38b61171a01245c3406d94062e3426d8b88805710dc8c88f4480070f4c000802b00062b4c566806d15be1c1c19d83cf0f521e94422877f025a05cc187859b017619e4567865320c10c3e1e9800300da000456f817315a600ac566833b0e0e0f3c3d2877f025a0c3c567804b20c10c3e0008ad306761c1c1e787a9108a195ca27924f0c6a2b840cbcd1512bd05ce107800120aa2b6c26c8ad915aa020c7ae406d800200ac0018acd15a60f4c30280f513ca07fc19c83cd0f521e943bf812d15be1c1c006887900da1902096c001053e1c7c565406d8e0e0ce40ff83cd0f5221143f7891d21d24a14a05891b025a18ec411400d8002137c82a8ada8007000c1e9806d02f1000e00686130b3600ac1e98001121a0a7c311800302e6107c058830f019605fc1de83b5210a25b40cb89df0ca6198c2058551099a496429e8bae899b2df4500874d14e9107e14f800d07a600ac036800302e64144000890d04ae16a430989d112e60ef41da896d0d220c4c20f400387a600ac006806d0c26000400180cb077a0ed4842896d0d6217c450383f3095a13242184003801a00ac03683d3053e3e749c980010c46184c30280f51aee133434f853f10561cd43dd800303360ed44b685890a5615dc4a2452b9aee4e4c1f686de899b00ac03684cc82e7000431186ca80db16e4006c3d300022434036817300da00ac1e98001010600345a7852b12be4214375918b19ee386a006c109041e0004486829f028e0034562895e8a5700045a788af00fa01dc0418109041e24342638f0920aa32e470d406d805601b4000890d099a1c3c4af86e50a55175e88683bc80db0f4c14f810d0bae18644af86eb2756117c01c806c8c330434088802b077a34941db45d7821a018400086230c32421422f83f30be2175a30cc02b07a604344578111077a0edc0c5896308be00e446945a9996e33141228c9c899b000448681ef077900ae1e9802b099a16a4000859b0c2618640bc89e48c33000456f8ad30e0e0d1c1e787a90f4a21143bf861915a91c7e11291910ea2486c56b461980022b7c56983470e0e502c56c829f1596415467c8adb15ae137c3a8946f044a18622d4c0010b522b52320cad90c33497456745a9853e417c030800115be2b4c3839055010610ac56d89e5068e137c8418e8b0b523a9a266c3d30002190426681790c45133632084cd07a605e400090550c311bce64886e181561592362d37117060cac5b344cd87e613322edc5711e52176a32dc20f1dd1133632083d302f200ac30a8001121a133443392de899b00ac32083d30d8a10c420b861319f2000431185ab0b5a18544868cc503de0eec34a86e3099a196c26486e10de603242638d568de7274461f83808dc30bc425846c58002188c36246df9d9e3562365d25d0d8b102c70d46418b7200ae000864115aa190449583d300022434015905502f217c45bc8b9117262e34a2081ef14ed00ae015892b000224340888109001a188c82a864100022434015892b0222042400683d30c31003603e800c8c830fcc21c802b07920f4c000890d00c20444084808300f201fc49584c703e604ec0a9840b0c821ac63118e1a8c832b4c56f885513c9188e3118b8306862832311c34506922802310cb4b0ea22e622ebcb7916c209d450144c790d6175a015c3d300020a7c82a86b1005605e42638620805724ac82a8001121a0a7c0888109225200e41f986410c4600ac65c8e1b17424e5a263c437080a46449b78adb15a62b7c5678fd70cae1ea43f786c513ca083c7ae8fa115b204ec26c84c68d8b0cbc26f8e1a8d6341541e980010d6210e40bc88530be2357475a8b7915aa2e445b08a0304921e12358c5ff02120444495905500022434320807d0c4600ac65c86a99812386a015c02b1e11190682a80010c43214c30cc5f11c3517fe086902e8be34cd45c845c38f321d421fad30f07e915465ac8b5714de142c36f453d97062a0c5d4870d0a164342295d01f07eb41ac12a43d38a7a0fd42958551069e0ed434883c70e1e170c4b883d30b6a15d435e45c38a7a0fd42958551069e051c1da820f0e1e0a7c30b887502ea04249d5915a8aa30004486853d041e15440b285b9821a473a2b3c459233607ca0eec6ef03ba33b49178cf68aa324ac1fa453d87ea1c3c000890d053e0d5c1aa920726aa0bb41e4843d0c2e1af437188671fd614f490d855108aa220422f455186aa47342bb82571f7a3e4a29ed1910b164ab4211452b87ea0ecc248835687eb0fd4107852b000224341dd83c70a5a05960ba8165267114b6107810900fa188c6dc452b87ea1246000890d0922083c000890d021a01dc03e88f689233df446e933888cf163c7e743f5a0aa00041aa8467077a0bb41fa8323053e10f4205849109af) (ReplayFast.packedGroup 6 0xe0c000890d0a2e32e40a4902b0b6a3ff40ba85770aea042425882f9093e450c8a285650aa3064c78445178996000c1c18001121a145c29ec8670a5719348924517801a020c000890d00060e0c036820f0d9610fc26c911b0c81132e2b384ca89af003414f80830aa210da266c25126a5132e001800104da09d4006808321290cde19b834501a512466ab90e483bb0e0c0ee443f95060e8c5db440b8712459a158d39f1ef909b6248800c83bb243403640df874629ba036c06d11be3df2036c20f021a0ac2015cb93073a2d52006d0550056185400183830002243400680df170a01b45bc40df800200345bf802b0c2a184c001890d0d7e29d4287839716d62de4500859b0b5a16ac3118b830d2a137c879400d805618542cd80030002003406f862304da277c0ee82bc879b1a4489242bd87061b0436186910c6a19dc552426d8056000c1c1819f8b720f3206fc00d0006000435f8274801b00ac30a800307060004486800d00db219c360400d800200ac31185ab0b5a18543098003121a186435b89df0d960f543d4874f108a037c006826d23ce0d541e486630d2a25bc34990f50996308a006c0010c461adc00186cb0c32277c1ea87a90e9e211406f843f00da0a7c15e800d0d620d5a06fc001000610fc20586410a2e479a036c0010056188c309800319f214f42058f4b23ce1ea43a788450d7e10fc28b86408057000406f8b7920aa000c1c1811b0d7e277c06f81dd0002188c0158003053e1864365806d07aa479c3d487a5108a1dfc0cf80df03ba0004311901109ad01b621f83430d963d2c3d6880b00da2e4c7ab8a7681bf415401580030706000431184cd170628045bf86bf14ea037c08d8b8481bf137c14f8001168a000c8b29475072e037c5a9880716d62df43cb929b0a5643e45af456780060e0c08d452b844a089c92e8b5e899b00ac15e84cc84db00043118f4b0f4a1dfc3d488450e9e479c3868003053e10fc28b864119a6067e4b2819f0a562d345cd826d16d114ae1d186af289e29c228bc70d288e069c5418a850d5e43a2266c0010c4600ac70d42bd8002188c14f8a0712ca334c0068baf169228245b18b95044e170c87c400d9e961e943bf819f09be00344fd419f96962d9c1138620805700040158b79000200ac2958001005628045c1835506ae0c8c15e8a75033e2df43318153099a0a7c0008b4514022e0c001883d072e200c5b5877f003e08948c887510acd067e00084cd01bf04fc1008517053e00045a283c5000620f47c38807101e067c3f78759250a037c2028567a4362dea15ec001005628041ab865b16fa0af4266c92b17090af60008b830caa04fc105820109be1c1428b829f168a000c1c1887d00c20af486591191d722dac0bf8b7b0d0a2f12015d0550ace077401583570006000414f86bf12560c8c266863a8d974a845d8463b8d960d52266c43f0c320184088810d02d2133431d91e68d7f000c1c186bf07991b2e2a88bfa8d7f0e0c08681c0899b13345d84567a0aa0d5c495802b0cb60d541ab8003053e000421f86b10d7e159c21b46bf853e0d54000890d02220434084807900fe2fec1aa8153079207cc3319191045e0ad405584588d6310f415c8aa109be2a9232dc35502a60f24001838300022434105865b0382041c060886d082e10da32dc20b021201e403f8d848c8329ec1d18ba28057415401546198e0e1c045db402b88160d5c191800307060004015853d1e96479c30c87a90e9e280c5c483cd288e18ee0d38a768a7b102c14f8001175e2d245048b9d0a7a1c1c0ff865507aa1ea43d287ef108a1dfc9428c37080a1d4490d8b948c330c8c1ab802b086e0c8c1ab802b0816159e14f8551a32224c2015c40b00060e0c0008061021a14f40e0802b125610fa29ecbaf14122e7438381ff027e285a015cf4b0f521d3c8f3870d02d200ac877452ba0aa2dfa266c39d07460e2c5ac8a7f21ca2dc2265c389150910fe50783a313a9107e10580cb02250f3688c80cb13a109d65c983a314ed094e1ce839b150904ee9ef86be825b3f1430b402b827e069c53d400d940a09b44ff400380560004006812d0006415456d8e2f15be083c26c911b15b10036015800113ca2b7c0068252825b000401583cd000200ac4f28adf02760184000802b15a60d1c006870702e6246c13a87a515b22b3c3bf812d24b904ee000802b02760f360418ad482770184015800115a60c8c4f281ff079a1e943bf812d0f36000c56f835506ae00343838855123604ec0e58ad90cc633fc00f82ad05de2b441b0867d0d0a4494570402b800200ac265841f087e196c36244cb8002107c04193f9087f00ac0018e0e883f00ac00180010c46383a1e9cd43048a3732187ce0f1c66092c6a140499c1e37341238e3280570c3c01580490006083c00090551c5e446c65c430f80560774129c0031c5d077600090550be105ce38383ce80570124015907282cb1b8c80c402b805601240018ccb1c5e184c30a85ad0b561e540b9820f000224340b24173a0aa0a7c8c88001121a0d541ab8a071e3e105c49c866319fe054c00f885905de10fc22c810f04a500ae0248003053e00aa06accc301a50126024830f24360354a0b91cd0212043408880030002243482a817302de07743638566861f012406a858b0b6a15d414f922f1f72014ca1b91cd20be)) (q (ReplayFast.packedGroup 6 0x155400f93e2918749bc9d948b9986216846174885873a0e6c5604879910a108a15acc33185a1424615407fa5da04ac3d84079a08e01e4000835506ae0bbc03f887900f20d541ab842f0b5616b430a82b508bd229e73d88b91b050ad600082a10bee3ebc01b80ed118501fe8e680390096491c0424079a08e21e415588a707e60d54a349207050a01fc03c8111021204342178a930aea197415a80ad08b1229e1558109208e481c142835710f20a8c469829d114e10bc2bc86490661234e43c904706aa0a8c11b8f5b236514ae29582b4919300dc9028be09187481447d82a108aa4fc445dc2b90d2a1b8c32e826525ea51e21adc38111320d6a45cc27b1c5d22be7378d8104f638aa456d1ad1c051d6e9dc875a9103220415548a180020a8a447c30706ce07ca295c0210a5607ca16fc2df11cd22167c0858e90f321e4155810d1109223615c8c73003d2216117845e91070004440d053054121f651384d9145913c60c184f090f308bc0008053010a21d601b845e90db1044434c44302712196242893289f713ec25340bb9c3202ea431c1b7036a07ca42ac96b232120ae375900682430474090482395462abc9c145998be61662406cad5172216845c7452b8642064c8e144d781a62bb42d08be68683171476241f189ae07c42958bd280df01bc4f38341068e4b621a0c341162120061d5839f17b91ff65c48a0309ba2e4213ac27516f11fee1e48fa88fcb3aec6cb81a31b7d1f8e6cc81a31b811f462aa854d0aba30fa3c7c7d113ea1e3c58747d1945629523e6c6610cc6197422184248f970bec83682f68923172c6b0849104e108f6019823c8f871b949aa900c8a9f155c2a747b193c62aea3ccc3a318191e4e70b85291c3911364ce8b25133a228422647918ece11fa3c7c347167d0d361a6939c8f0f0ae41be86e3003d1dee383877a8f0b197419443e187c22fea3c1d0c717651df64238f0322911dee1a3891a8ef3051c49e451983f214623bbc72d17e9031e88a80c681830304609476fa5c23a823b1c03510191d86383944e8ebf0a1446f4759994a02e2206c629081906560ca8cae8e9b0f2c645473185de248a397c48720251cb600088fa83ef07dc8a647298a1a42ea28cc51919a11c7e38190048c13137430446e18cc64982365c20723191b1610493f48d7f09248f74515a58a1452358c47d232119de1a489be8cb73c9c11b92b48c83004c7d8463b9e223cb412f46238c464e52310cea50a523a8a15ec00111f60af230cccf51c2d170e00989428a570d0c50942b3984a469415945178a56145a2b3d0a70b69157e511812b155114f61a28343148914ae8dc83430692311228bcb0d16760d1c4f944d783e22bb2194d2c510d10c961948325219d048609081f2899b0bfc58d87fd1609132e52f8b2107462c12199cab106662a5a1e8c70107a112ae325825489230dcc17c443f8aba172c8ac86f6870b0544269435d8712307a15ec25521d50ac693f8a22853f12b408f8c9e84db2a445e983a317d5094e3318bf8847f27f450692d91705077664286f6833f154c78440df96ba037c5a9414596ee2d4206ac4530955031e12992b9170902ee53b8b93171a4a245bc40759e22083c5e58c8b047d01b619f8337170500ae2d68138801b335409c40038182031c01340018002000c1c1800d15a600ac03a806d15c203541e48383121a02ec0cf8acd03164b9a03ac001001a2b4c001838313ca051457080d5001a00040a28ae115a60a7c565800320aa01d456d8ad703ba2b341c2833915a23d2c7cc84cd0f4907760068001028a2b84001838327b505160158001001a2b4c14f800307060e741d1838b159a295c568820b03160ae4a3681b880570034000800315a600ac0368ae107060354000800303ba00aa036c20f070624341ce83a307162b3452b8ad1078e062c46f8490805741540068001159e279409e8ad3065a07fc001838315b63d2c3d687a50efe00ac03680d594ae0e245688691073614ac566406d80020a7c0068acb000601d456b90b3221209441ae92ea805700040068ad300062b841d186bf14ad003682a8001053e000c006802b01aa01b4136870f16a60e0c4868ced028a0ac453a838f217a2daa158c19f0abe3e2a0a2cb8316a60cfc5a28b5f069e089c0a2823b1d1509b65c18b53067e2d141078383170a2ddc1d483c714ea062c0cf8b5f069e3f241138e8a833f051c6ab8a4a80db00ac0008003070601b49ed8b848177051c9cf8c4680db00040158b7f17061c1406a800d00060e0c486829f00da067c53a859b03f63d5c1cb880716d6211405d814706964cac82f8fa0833f000401580d509ae2de205dcb830d8a02ec5af40d5800200ac5bf800d041e2e0c26c8b79223a2df2015c00307060004265859b0c2a00ac158833701aa09b4348843f033e0af221fcb59070a2dc2136c3830d810356158802b00060004136825301a90ac601584cb0c2a166c001838300020a7c1589417087e067c1c18b8d057a1b141a28aa505723e8a15ec207057910fe001800104da09d2158c2b100060e0c2658001121a14f2158c02b0996166c006820f0006000430c826d0d9610fc103834507aa19dc8f387a90d5e3ff4422878116d100ae265800d00060e0c000890d0a2e406c65c8149205616d42ba82b1005644943488a9c8a2f132c006820f0006) (ReplayFast.packedGroup 6 0x10c47208571148236b47ee8e730c5e04e418d81cf09691486078829c887f25fc4d18347133109ee13d830f80b60d3470d427b87e610e402d80571c36000447d86150c2616b42d5827b0f2a0c3c9c680bb10a622ec21acf9708b50c3e47d803b0176214c3ef80ed053a0284013821700bd09ee2d585ad0c26185402b805b1c36000447d84310176214c92e88bb1ece040c14e41ed9dd604e202dc1ed00b616ea0f8c019086e3f14799405b83da016c0f8827b086a0c3c21f4435851e25941c8427b83da4dbc21f81f183da016c13d843512ca0a3c18781f0886b016c0f6827b1dea10d49af8391061f24149cd405b80b607b4187852111be00ec117800111f6015c2ed8965046a3cc499284a905f5176e02b82450076016c00084a905f60bdc9209143259e0eb4229885320662b244ee8e1c8a434dbc21fc3f326bd0c3e02b843f11be08bc0f6805b0a4225943318153052a0c3c17d857b10c6196c42c87ca861f015c0e7929b03da193421c935f22460c3a290c43f03da3bd421a88531592387470b8529146d10fe0f6827ba6de07c621c935e83db07c42ba805b000223ec30a822f0c2625dc29090ed0b5604e40f6827b20e60c6e47d805d0ab2464423e87cd068109ee77a9072848b0a3c05d41ed83e215d402d800111f61854117861312ee148487685ab027227c402b936527260c6c42981ed048a0bc418c81e928f202ea0f6c00103da300413d80ba863714844f8805b272607c42ba800111f61854117861312ee43b42d5813900ae10fc3ef85db24660bc418d900707e6111c64f45dba1da300484e443fa72615d400088fb0c2a184c4bb90ed0b5604e40f682d5087e3504919806b05e236846fc83f3022e04d436f45218a42016c9af834d114114860f8857500b6000447d8615045e184c4bb85ab02720fcc21883ab88aa12b4264834083e307c4823885326260b4e3ca84b484f711f411fc8650a2d07c602d81f111424d7a0f8c23f00b6184c30a822f000223ec0f88056847f411ca0b41f18b5a16ac09c863105ed016e290805704f6193411f805b002e0b4c0f8822f26de29042ed830f05ea0ae415d83ab0c422fec02e81c100060aaa310c05721da10e415d83fb062207021d5c9e10ce213641d5884113ba39fa1d5c9db075629222edc23f0a42015c13d81cf0b774254876452190a60b4a1e9c5211aa50e46147839084f709ec11f936f00b509ee169821f045e015c429827b05ee0aec188803b096909ee169823f00b651a4482423f80ae016c169823f07a615d45ba8a93272609ec1228d172656214a1e9c5750b6216245ba82f10636214a122d22d048a1482188c853055602ec11a8311021e341a13dd39307a609ec69a82451ae116a605d82ab01ca0a722a0d42f21020a921f0c61f0b6d0b4e3c981f0854746bc710428d82420b4a0f8c51703e2016c5208a4f06be29420f8c23f0aea16dc2d8858b03e210c211fc4b503e30fcc2db41638baa31aa0b0c6450a8218fa034c6b10ab1016e02d909526bd016e02d89f126be411c5238a930aea0f84429405ba6be015c0f8805b00d224747cf89f880b701a448e935f00ae137c11f816302c207c402d8b42847f01a426f891d26be015c0f8891a80d327cc9af805700d207c6326904680d32ce459e85d51ace357a02dc5d51a71015e02b823f1c362494146800100ae016c4c08a0903e216ac2d693a7140e08fc47d860505462814242936511be127409c8eaf0b76176c1f9862080b7015c9d3805b09be08fc14680011fb226aa02dc057274e281c11f828d000207c45068baf135e01ac00089af0546356c2428b9880af237403781f1212a290414681f112461e4c2d485ab000218144c38d4100d2184c70b89871a8203e46bb8057084e114c23c8f6f1485015e7108e17130e350407c8d77142a10c47088f7b0f721ed43fb87ff0fba122c2308057096e138202bc42500ae016c3a288630336383c70e83a70a25248e00089f112fe27cc15189ef090a385a151c00111f63ae42fa840f08fe053421880eb07f6009a146c06f051a386c5208793149d0a3603789231c362b240f88d411252168415580f5050e38843c989df14520a8c3d4876907e60a3412649299c362b243c98a50924701bc4918e1a9237246c5a149239246249684a81f0924727c40f889231eb616242c584cf095210c2491d04703e1247685f8b3e923717546af490b9bde09dc7174905a30a4e22473c0e501751b3e00089b287a317549c286cf07a10a36022828d1c2107c60f88e1b26be34045208a3b146e0cfc3c948df9e3e3bd426784d10b2a498a46ec06f1c35234e14180ba914300046a08e1d1c2e14a451b806b138d22162c585b290e321c46a646a382420b42333c76708f10f2e59d848913450df61bd837d04c632c2151d34707aa310c64942a1910a30cc1d48aa8803f007c117c3cb0177228415040799cfa38145cb8dac803f01e404593b70002042415185b706aa0d5c05d815317f64ac4117801f08fa199c93c886881770d5c1aa807901760bb4045810d08be022c00082a30222042408693c324964edc01c802723be085c4b193ef0d46173422d40bb86ae4f6c03c83230116243c045810d21da070405d48c39f2e11f205dc0bb1c5d1a8e8ef808b00020a8c08493b70d4644047aa401f9186493404580010546042492592272836))) (q (q (ReplayFast.packedGroup 6 0x1b1c2ad82af08820a0c913860325fe005c35a8c7d1cd11b2e10790ad0c9a0fcc25486ca9117285c4a946cb8002222c8e6891b0d96289e26b85251cf11b2e19186cb1cee39fc9b392fd1d0228962d0860b10c230c2295c305061204241e4852a8d9718d44a98a171cf23b7436593d5162d285e26c8ab70a163152445d063041e3e2c648834e8da31b4444549978da2265c0fe89bc942b07a409380ea9427219c9ef4a119e860c24a1c4a0f8c2a0d02506c4770829265e368888b145123d62aa8237220e09c447a489180f622221c2c021093e0e12400cbfb11210afe40082be911708146e1437791f6009c44580ce85970b2c1bb4661932e2bbc2428af087cb19841f24a0394620d524ffc07b120d10462d58410847308e428a49fd8406442c07e49fb848e39b24f7c6e50a09092e70b8d4b049639b24f6c29d1a3e2f82445c86b024d17f62e592bc8b8f1cb4445438d871a2dda0acc5fd02b103a63808d0c80b703a402d429b8b8e0a6a27ec0ab09f9255e47d800112ad23ae47d800111d5233647d8001119918462f38610878f0f1c74d42c38ac60b0a28ec21f1e3512f628e84bc845b0b8411649ad8aea33aa0b2c6eb02c926a667b85f08de7083c379472983f21ca24b9c3f321d9126659a850b1675104e5d88ba50a1a29fa1d3c41313010e664d689a9093226aa0d4c9e70352069c6b5438d87320e341d38c168fcb25cc3f249e79b6a3a740d28d8c874b279c1d2839b16fd279e53f83991559278619586f686eb1804078837485370a6c95249dd85320a9a173cbe1054d0b964ee82e505ce368a172c2e505c636ca4eece0f1c460ba46d049db8102275e03d80268b971b6c2e541619f9605824dbceab1d5a19b43388eda8c3f187c21c498f840a263a4d9c05128b91e6623e91910f3126be07589a18ece1d924ced26d0375266e24a88d492e725cc6c849899e3e43b24c3d41b08fa090a45fc017117d226e44d834e93070c241b486f6930303ac23f42cb878e0b2a4bfc02701d63f8a316c5930c59221e4438bf892e7069c0d48d6c80bf017c013443380d63cda208c411086524ee5a18b3b0a1e29a233ac7050ce9090e8228f1f0485226e32e891e8f3311ec23c80ef26d50e5e0f181db03710dd61ba889b03e50d7649d835d0f320d641cb893a92d730bc63783a31579259e7198e2f0cd238da4b2c2dd1b5525466378c6b0906314a4a1c1c3095924f64cd8b1d09122c6a472c41917f503ae07588e4927343b4498491f923e0d3a0acc41902b124de2e584d292573d9c14e437583e60dd43514929842e0c82492cc772899248e6bc80f91c552476977928486bb0d74619491b9e3e0d3a0eec6db03b914060c6850083bb1b8c37581dc8ddf048c56e46b19aaa3a1c1248dde8b971b8c37586ef03b9160e8408ef503e114f61a5801e899b06946bc44cb9c5639c41748daa86773ffc77a842e80db01b419d433d8a7a30e41a486b08657172c1b9833d130904ee387813a811b0cac04640719576121455a4045808a160c038433389961332195c333068a0cac54c46458c8a2b52486c70f1105113e227802686772b4c56f833b1599017e0d7805e92171974830453fa47e14fa192c32501a62f241978bd283db244c0f64905819a03140d7467786ce0c621c5d12316f22db41c58b9284eb386413a443f8cee10fa46fc64d1e71237654681449143314c4e6848518d518fe1b9863e90e329fc4c6848514f10a864cc899f22d22692136c2a104d91f3e2e090fa8f271f3c616478583b606ea3bec3f128ce383236fc50f12a116962b891f91ef501c603885a48c8f191c32581388cef1b7c1a186768dbf260c1a289888d6314f4512426784ce2c14576833b163d1a563d1818509ed196e221876483932ee40e44645933602d452f463f8b961a722ddc0e5042501e6a0d807880af16ec48780568c5f435415546218e26414a2edd0cd055516ee15590cd00ad153e122875a8a4305245fd94190481113611a80ba882f266c58a848516350c4620b805e80af05e402b4267866e30c419f8bd280db0cdc0368b5280b7099c14e405780b60c4402d8057212a17c220ecce51ac90eae274877c8637420405d405780ae016c188c6231c350c3e23f80ef20a1073e0648cda80af016c2f883f300ae16dc218858b0b6215d425a405780b617c4823805b0be210c450385ab0b5a1854486822f00ae19241d5813880f3497420e90dd0b260c7a02dc079039e016c70d878f04f739ec734860b1cf101e60e780790aee16c42c48b750f2a291c2a78a9300b609ec9c68e691f9a1e4470d8871089a4ce49b4427b839e01e42bb92c116ea291c549805b0076386c2d480a10f0a214a03cc1cf00b601e49c682451c3621c415580f51a9a39041878e7a80f3073c02d80571c3609ec07a8d4d1c8239ec0178f7b0f661e2403c8871061f45e46eb40798b6e10c42c585b10aea291c6768ef505fa01e406482bb062109ee0e782aa83e3180429041cf80b609ec122938d061e073c13d805701760a54122800111f6016c6768e1b062e214c9928235087200ec9208f3103e607c410b4317921639ea0e7c05704f6016c1228e1b10a616ac2d6861501760a542fb800111f633b473d8def04ee38bc99281cf007649040f98317042e25bc34a8867018a0eea0e7c0bb10a616ac2d686150bee000447d8ced05aa) (ReplayFast.packedGroup 6 0x10cc541463d8bea03d4a138f79019e0fdc2188405081e2a0c52b843314f518ae54080011319189663391e7185d180e3018709252d180e59c8703167516be3ad8b548b3b4e6c5038e1a8b07001400f45738ff213d22b2c8f3050915262b7878b0f1a1e244148549107617642ce863c8ac7022c02b455b89361f1c2f086e32515154e37b8309147d154617092248a5b005400d80868a57078c50a4525883217f226bc2451261129e99b8abe87f70fec01e44a195a62b7c4f288ed15b512768eb8c488153208c0548aa0893320ac190446788ce35bc3f144679b7a364c0d28ec080ff0014000807e889330b41cf8aba887b2afc6188c63287a31c2183cc2f157a3184a1e8c6e83e70c1c03981f28807100c01e40a9890602a421e8a9f070e2aaa21ec393073e303a209c02d06390dc61b88454874b18c431f86f68713451c5c24371914a32a435e43678992164c315866486b7434c14e42eb8b1e108a046c08d10c10b6e24c8a688583318c2d08c60857f297c55f85a11579087e4618582841f41fc766416d843e017401340df8b0602ea054cb7b14f20e245b7408f852e3dc2039c0a906e246a43514005800a04340398005021a023a063c0c701bd023e1078175000a023c14280c3019206ba047c005021a023c02b410597ca2f4c5f18b5504522a4206fc2bf01bd03063e583bc800b001422f40af86b62c6a047c00511de0d3a041c50b171501f600085b680ef3b4c5c740758ae61c82002c075011e01d448c80c1021a507c00080c10106041403e807700ea00141078177095e050c0a4814705b651ec17b9143058205b405742db828e05240e182eb002e06bc16d844908b50b6e0a381c302920b6c292836685b73d7c16d8467251d0bae9b383668183015c03ac0c100fa01d403b88f903cb234c15740c180ea079410781750ebe030405d41eb845e218a0f2c72300e9064ea2592d48227239c0894075832601d4175820f050a14aa0c9c0010326083c03a81751f1607ac175803b0f86030c0f281ae85d701d48de41eb841e08848de803b0142241a0cfcdaf1eee38220c9c20f00ea405a082c577020901d603e816f000a083c2578193069601d4142819f093e154c2b282f9228a15448a1419f800a12bc17c914505d501d604181930696001425784950646083c03a849b093e3d04a0f819f26aa22fc117807d0aa61594107800103d63c220cfc3a501060c04678819e874b005c44e88bd118a2354468419f80fa154c03b820f098e3c2203ac19300020d2c00284af02de507c0cf9355045e01d411081e5843e16a203ac07503c90bfe9b38e7683cb01f403b820f021202ec08f81f30aca129c054855704822f820cfc083000a12bc03e8077033e33b435a8cf10602079425084a322c602ba0cfc08302de067c296801705fd067e0418e770d6a01f403b84c70e9a02ea0c9c19f050a0014257816f06460d3c6748193074a104a0c9c08300fa083c24f85530aca3c2437981931e9a1b8423e89f688270014257828500ea020c175941f0602104a1b3cf5f09ae39e20cfc3bd000a12bc03e816f06460d3c67483a5093a127c0cf843d19fe1d3410f856503260ed20cfc20f04460b441b3819e874b083c85691cd000a12bc041800105d6104c51382eb010600047af928f0d6a0e9403a888a882747340008e770a4a4d9c73f83a525fa28946e242eb844601d47b641eb815216a203ac20f094621742b2400580ea00140658918800b00042bc807502f2020c082890f095207ac002864d02f201f41078177050a06bc0ca814701060c04209400582f201f41078177050a06bc0ca890f028e05240a1808300024c6400282eb1c3e3874694846791160e920f5c075121e12a40f5864d041e05dc0bc807d0106119c2ad81470d51156e0a486b5060206540d74467841e05dc0a381790106104e6048e1c83d7083c0bb8147029207ac0f08179010600141de86bb0d72119c0868cb485d7135c2928eb4820b22143ac407580ea1c4403a8105064618d4107807700fa032c4879071038223dc1798909002e22dc46888c5224e22f213dcbab082502ae70189651c5501d6a0f807505e60a1400083f3069619241778105095215e438a827b02de156c175810d060233c408480010e2a083c0f9810900ee0a14000845b015615940c788790f2213f485591c512c216a2175c4a922a60baa2adcf8f25fe180c49b42eb841e2174175856484f701d4179828504f501d608285790ca219ec1f9890f000215e47ed85af0ca218942b1911f241e18d41078715069e226c1e481470ff601d40ba81e327561b1c300855b0a4a4d9c1808e7f074a4bf42d08c7118c62afc8df8bf68ab70c0473b427b841e418c2ad410587e612a4107864d215a09ec107834f1236051c0ba80cb0cbe0f2435a81048cbf33b40828221002e4e34459455b8226083c295c03b0186241a13dc55b0d96083c856864d07e612a400085b704f6246c73b8e7f074b4d9c1adcc670b4231a213dc00107e6156c365820f215a1934254834f1236051c0ba807700fa09ec35a93670cbe14ac1a78525000216dc1d28e330d720d6c1da427b800216dc13d8c6686b701f403b81470792083c0868109017607cc22d89cf11fe0d6a32fd3d518d1180e32f922700a6110c573455b841e42b41f984a9000203d48a9868f1e2e13fc0f081e31f16)) (q (ReplayFast.packedGroup 6 0x4d0c00085ff093a0014976834326a101fe03f8940893b17fc00280012686018497681ff093a43b4827874f0f5251347a58c668fb3475462447d3841223da3e5c7cb0e0a1c1c61647cb98d21c3461847c78c7e0aaa3e1ca0f15251e3602880868f1700e404347859112015a3afc42308fd1d660f187848e9b070407f4739829e0c622e7c3850dc61bac2e785ca8e4720ac83c438d855602ec2fb829c8373345c86981b8870f082400288fb010201ec47b4145871a05141c343958412001447d81bd03823e2c04f8187006e275a1c3cbdd16ba0e1c5e841458d3e05141ca83a117991c8600288fb12091c7e14880ba853711e414d847a8e2b17fc02b47118fca03fa379c2e501a51b863058e2086770fcc19d46cd8482155c1464361a0920d82365c6cb06860d2460a46cb94420d1450f46c782720cc402d462f800a18ba165c6db06120b2a35ac707068a495a0eec1dd099d1aa64e589c309b2271a131c0210026098c5f0463f800a0d5a0efc2d9022e077a31ec32300ad04ce0d381328c5714f47d545b38b16109c2d946118b7210ac9f040898b720aaa043c087000a0222307cdf10c8118060848bba8bd300dc92085c3021625d21d4c5e907520e8c57545e994b20e7452e45e38db6247a2e2cbcb282515ce3648561870a158229cc7070ce514c610180fc8a371a449384471933a0702236cd17220206ea233c331054d02f605e882d0bbd10461f985f5081e10bc23c92ab0b5a16ac43443c59c3a4f1473f435b83c6062c1ad432f8382119c07f42c9800a0aaa07fc3c513aa001415580ff0592295a07fc3c513aa14ec07f42c9859229d419783c513aa00144c690cd14fe1c346dd934101a229e45418a7f082229dc95f8a7a85930b2453a414d829a32ac075432f878a2754197941f14fd0cbe1978a7b08da1044541446d8a4e0f144ea800508e22632208c4d908210cbe1e289d508da2fe43718149122e2fec1978a810a7629fc07f806102f20d3c53a832310c2237c5d5446d94ee0f144ea832f150214ec53f8a83000a2634202840f14f229d452b8bef0f5a1cfc3eb90a908da13ae05884878876116a197ca8314ee0f144ea8061090e198c538911b0e060f144ea8149000a26340ed821114ea29fc19789010f5a1eac3eb84eb205a29e2275c833078a2754002898d1a32183c20283f30c21121e53b83c513aa05240308005131a3dcc5fc8a79080a34643ec87af02f20c8c4808a7488e303fc2448a80882329d452b868705930d1454140ff800203fc44f8a77059221c41fb8eb912fe480c81743c594ee0f1453f80ff1506104453d848708e2000467c9380890f2a0c52b8349078a29fc3828487040214cc403884509d62a042d090a50da620da275c3c514fe2a0c3828487040214cc404873d14ae0d24000898d00d62fa4844441194ae0d241e28a7f0e0a121c1008411246248a42d0806b0c55104652b8349078a29fc38280ff08e2000454085a109061042243c3c514fe137c5414137805a15ac30e8117026d11c64c683c514fe29dc2448871150218f4817445d83fe137432a8347231d10463f68a79080a50ba1e2c411131a295c0358a75068607fc1e28a7b027e11740b5874f0f520f5438090d9150911761e28a7b09ba2a0a208ca75078a29ec0008a810e16295c1a1944d0f522114a1f8a82878b2a0c1e290cd15010f1653a8347289a07fc53b8535121e50244c6846f14f109f61a3892481ff29dc54183c504fa00142088a810a7621c453f8a7901fe2632208c3c50dba104429c8a7e88232a0c1e2827d14f200144c6848701ff0364102847108ba03fa13ec6eb136a09f21e2c9d5078a1b7429a43c5950629fc26f83c5150217d42088a78878b137c53b83c5131a4fec24488090a621cf422e90a8878b08040008a811506295c26f83c524de29e21e2c7090906402438f427d94f6146c2f184610bea18045408a6d078a15cc53f87090b8a12244c6800501ce27545418a570caa16841a4940b04fa1fb44248843080a1fc440b933f21fe13ac53e45c595022a0c32a84d90a62263400289d5248a201c52b88450b420d2485245738dba15cc805898c8ae717d43008f3c8a6315cc0fe8a790c0229b42fa8a810e0614c4922457393aa4ccc53f89d514f2180453685f515021c0c375820514ee26d453d84d91e9e14c62f48a5688bb081405880d90a62137c22e89d48a633d3c40787af14ea2fbc52b445d8e0a1b9436e85e30dd6227c26c8a7b1f1e2fe433d849b080a14c45d583f3203e11742e293d288e303642f186eb0e721cf43e9880908e23d3c922840509b227545fc8a7a882300044c687051dfa01ac52b42c994fe000453b88710c7e27542fa8001131a081420885730b362a0c354842b23b211e421d844108860b2453e4573885e103c52b8a8314f600044c6820509b24f3440787af17de29d2164c5f500022634102889f0b3616ac2d68a8302721aa4040842b1302316c23f8b7314f64a9426c82c9279a29cc2b988028d531c142188057081e0c8c53d84d9143110462fa8001113e14a48178ced284e3de4831841108723bcca1885ad1756110c09c870f12ee344a31fc00110e229dc31f8a7e8cbf1b34276463f94ae18fc53d9401081e4ec45418a6d085e29c438284df0b363b8231fca570002263431f842f0b362a0c3828d228c7f295c000898d080a) (q (ReplayFast.packedGroup 6 0x18a417882cf06ca242418983ff05cd0b36155829985321aec11182cd1212252c2f9864680e301c44c842cd84561ae435d82990e8a480c025862905e20b3c1b282230aea184c3d0887b0f0a20aa14cc62905e208ac90182d0845718a411586b907661aec1d882d1059a008400d814b053207ac079855300ae4414474429984560ec414c8f970c520ecc1688021059a3a6423881db063e2424189838c863f18a4111845f215615e43b3429984560ecc1d886bb0d720c7c2a982ab0c52088c25540f3853203cc4ee431f8c5208ac1d983b1059a0b440a588ff12120c7c14b80ba91ff08ac1d8862907660b4401082cd029623fc0f5826b0446192c415426b852209aa47fc22b076218a41d982d1002a006c11187d31f5e015a115c64b045503ce2fa80f28cef006c418422b85561c3c28d822b27b644e2115c2ab0e1e146c77c92f70c52088c861822b11fe1a8c10483570ced23fe17786778cee0c7a43fc8ff017521f600088fb04a90cc614182af06611b9e61e887d09b61b9a03ac87f00e9024643f8090922321fc7df41d590fe0752417c87f105d205e43f881692131aec35c86f692033ffc88148ff811e0d5247cc9ab000a2822203cce50002101a47bc3a10f2523ce2ba87fb0271239e2b6815d05c6069c4a7455b8ab61b6c36c86e091bf055400f48d58b96439a469c7130ab523460028a1a918b418c23f46b584061ad2461c011003227fa1f1c20307c5129601384a519f50c4611a8310917b0fcc45b48bb8e0e2ba40fc48b990121d6a45bc57721b216d42db87950be61624387896d0dee1ae445b84350eb522de4d4832e91670d942a946bd8d7a1b0a455cd6904f2367235ec3b50d221af244fc12b1b4522762fa8af2911f2c443438b3a9117222c70b4247848e35da445c9fb1ba920d641a8e84848f361c1238d70845f08bc6e4428d845e0a32366c22f0d991f0e11787c28c1f08bc3074601845e18020eec22f03b9171611785c48aa708bc2a942eb845e0baa0f9c22f03e52216117888e80e708bc03943a5845e0e92047c22f011d21ee117898286eb08bc1ba4879845e2782195c22f06551a8e11786a2824308bc0904341845e0d0214fc22f053d0856117821490e308bc7f94869845e3a4a431c22f17951476117851c90bb08bc6ab4859845e251a424c22f1221163e117858e906308bc4c2482d845e25ea40dc22f12f11fee11789768fe308bc4b847a1845e25ba318c22f0c611e7e1178968823f08bc08f479d845e258a3b1c22f10b11bde11786f68e4f0a5c9d5471d89124cf2114c18304511b867b5849b27511a96117800111f63ce442c86468d432e3c05a8abc8cef08dc05d438995360e222cac5c10e4d102e0ff8c88871303fc20583888473165411c464391722c12303c5f7122616b42d58ec303d917be11782091b0917a609f870d09b64aea2dec11705b23f7a2d9c22f0bd115fe01c87fa8aa321b44d0429ba102336414d430f8bea420418744ef80ba1f52124c02f04910fbe2bb85b285af0b5c1718d9e839317d40e492a887db050422091a68513078433b40e1958e348204ac3db012a1c7203cc117025d00260868e111c2e35dc144856d006603d471086e100120384230852700f10a262dc8e1e84ef36c413b8d9c845b1fc472341e787e627020cec001000a27d204bc3d7008e13ba03ac56f0c3a00b403a8f2321821a9435087b30f7a1ed43a48096812300d41eb861d022e190c1f683ef1fbe1a9435087b30f7207d40ce878910622e5c2a8912f027a428432b879f0f421e743cb81d510360c0c04885bd0459036e01a8074812f1d8c0f381f50f1215440c08b970c3a045c10e803507ae3bbc06d83630b82204404b882d0afe21ea04bc041012e1c5a06dc657078604f408b821d006a0f5c3cf87a10f3a1e5c42281d5103647ec93e80db0afe181c2de82890bdd1b1e0af802d0d8d09261248fe09087087c05d483b89aa25ca416cc75109649f20fcc1f9231102162ff80849047160c1554821803e05c42f0407580ea47aa321c56f0c863f441f648099f2e3364a1c8f528ff7014c21480868fe3379c13b8e248fdb36ac0168d4a85830b0458c43c98792198c42c478d80721e322d1c8210b4508ae11586c0881b0c1420647e5979e22c2396c2f123851b1e08b861d14990ba608c82e922be3c92011c0230d8d10463968410870b00541c243a7803a0e9a195c6d906551f8e2ff90728efb17fc84a46ff8bfe31ea165c6eb05951ba602a8c7e8da3265c29386d08bf716e4045405b8bf6016a367c2070a4e277c002898e8a0317dc45d44d38ad21df20f6c28503d90e9e00883a68393162c0e4432b8dca0caa1bec28506f9130e0c68957211a40ec22090910b8e31bc37286e90a02064463386cf0dfe050424a849b09a6272462c8481040a10143f18209098628e23f1c957210e25a406281ba8d9f063426889c12076110437281911de6134e0ed908701d513460f7810906863bcc372903a893b04e422382bc875310ec81f435f97ca2f7c4a084850d9d06a61d48b1315ea0e6c53541a38352279c6c781a31b6d0d0e002801f00f105ae96f835080f30d0c2ff816b00f22fea0b5c5ff0b72018400091bf000a4bb49a18853188607fc1ea87a90e9e127409e816b24a60d7c9af449d95f2301c60288ab1805108626984d10b2610821a1c5ff0002) (ReplayFast.packedGroup 6 0x1df2303c001167e120c58f8b270bfe32621e6cb110a4e2b7c30382ab0d96325499e8b0307060f32365c5270176181c4d18b1100ae0184262870d0a4e0d249af89f126821b2a303c0050692223c38a935e839701847b48b26835b233c05d81ad0316072c58f835706aa411c17982ef258e3b9c30393de8397000426289a2835b00044d184c5017617dc1918b111e961eb439f80011346233c58f835706aa0fcc82382f303820bbc324864f0162031447a8455215204e42218b2682cf201c402874f0ea6059c0e581ac898b2c7c4678327041213140bb8061010201ec19185ef0fa62c4406880b10e1a27f236cc21f16e61f3423e40f78002268ca1e83a321163e9424280f7163e2c9c3948411165d1b5e59d800113461b5c5a183a321163e942428b1f164e17d42208fef08f2078c20789f119561dda36bc00113461a3c5f9889d070625f459346d18556243c59f8b43162229a41d18b3b127641f44d180051f4a422c366d35f13e2120c37f8b268d97500459346bb8f3a02121e6cf59000208ac1e646738b5a16ac2cd88671a261a9431a86530ce51ae68828fb684230d5c1a782111fcd1abe831838c8d4f028498346a3804202845f0415b82b639ba341c0c51a0900ae2d5802a8cd7184c4794665818e0ef40ee4591a85e0d0a018cd7b00623692295cc6b23ce30ca271c6530096166c45d44cd800216cc02b84bd201e4f7c02586a505e60ef417988f1240d12f622984b482170064008810b021a49043ce407585c201d2210c7070e062e021efd1910b2211fa134c2691636236c590426980d6138a0d2c1a50e9907766d181dd03820fcc3518e2f1c5638c429484cd1575077608684210952077429580b900720a142bf860f07e6337c983808b04d23be446c8e83045e05fc332811b1c5647041ef8e351c4e38bc71885090d061a9c6268c5718360f0425e466590460772210c1dd0b06077429580b907e638ac1348e371c5e10847c244cf860a19aa210c6691c6509a64108713104507762bf80390a5602e4332857909520fcc0ee8087009e01440248e2f26ce243c7da808a83bb0a1466f8019050a3f4c21084cf03ba076437190c3223e09a417a46a3a83e243c045452b8a5610a418d452b8a56114c69f91fe8a6b0004255452b807214ac220857f19061b747d685351c620704180452b807234fc043447b8cce11ec31386290a55199617d86648cd701ec0b8823b052a08bc30086cc8ccb19ac37942d99b46383c16c8dfa862b014c18a462d82f20a14a1d80371a09021604280868c0301ec0408cb28bc307c49824541a0ce31b20f0c6cf28b62ab202cc58d03c21774788805903b2150402b45cb8bf6015a02cc5dd00b241446bb828f1bc60a0c1738e110dda38822c7c1492161123e24781c08ab322ac6d84553860a0bb40e1416182661abc0b04541821a212228bc9d10a05140636c85e0895717d49f344a58dee0da441644919d6e487a240d1c508b510fe002835485a302ec14182af0af901f61f9807d051b114c2bb8795051901f6252807d09220b442bb8fbd007610fc24080ba894b02e402b449185a215dc01d85b70b6a02ec30a80010b1a1fc424080c51df212441c6449d9d7a1aac75d4481a4063c545f0443f875a0aac30a91cd0aee16d4a0b87f11a2e10fa23ac5890f4111362bb8fbc887f0bb405d8f7f071a418c1aa42d18aee3332146c47508f109ae1e183bf07822ff20a5c3651a2e0284878855d04d60b4493686a3002a052c42e892e84d315740f081e902a20a34134837e867b3b543568ed6847f0c8c11f844d0c2a01bc429925d000210fc47d8ff10da2145c05d86230ac6015c2d5806108561404840833d0dce27c449988650e1a1b2c7b490291a150cf628b848122420cf2240c5171cd2121436b444d800216b42b1423f864600042b1861510a602ec11a8623048a000421f863d11d210ac7f88bfb271a2dcc11f93be86931d0403743298022006422683288007082c862828500060702113c3490cae45b409e82270e950f8e06c83e288e3075ca194467800a23ec2fe858b110d08ce2c2823287cb156402e84a4820b2f8c082818315210ec641882f8865f070417984ae863f0bb44604315809a1202167c00111f625fa153c4cf21d909560508f78825704ac1cd8da28447229c197411d84aa04740029206823b0954178811d0446250a12ac2cf00ad088e167864b054e0bc4314822306120d5c484800504aa047430f42cf85e20a9c2ff811d12864c8416283650c961aec35c8629044602ec1f283311212198c18985a9093a327a166c85d27190a9e31482f1054e48ac9368943023a00141a882cc854f0b3c4848315061218a4178926d054e0b3408e42a7859e18a41788909062a0c2493682a7059b180402b42a7859a0bc49908365059e242418482a70c6a158c88782672736269c5c48b79172232e475842cf8176088c34542a785e23c7c31486bb0d722fec2c786631212088c0a9926d0d1612a435282a710ba117a08ec2f1023a08ac1da411d8af218a411182cf058a047412a895f18320b9e8e68056823b0b9c484862905e249b416781251e2e0b1408e801b004215e4166822308b640bc18f862d0cca15542a08450863f172c221842085cf18a42bc822308cd0b3e31485790d761ae411182cf04aa185c3f88944859f18a42bc822308ce))))) (q (q (q (ReplayFast.packedGroup 6 0xd449f4813d0196123a09ecc6b1866137c476895d139a115c32f848518ba314c78f85f51126127c85b897e826f066c63584df18660d1c27687a9108a1e5c3a7870505aa04f40b48c0b08161d843c08137202905a670d895d0a7a2c840f789cd00d6353209ecc6b23ce05544ae81691a42511c030813d18ba07bc605884104d227321b7c3191ef10cd64538d17062d0cb69a69366862b33649808314863b24f42558416860731b41a38c2e83f30014000900081c32ecc5c080e1173e0b245058b8f120611720d0c5510f210386070836e829b0d1c09e87810ec2102c87c84131a4103865c780e10d6e0aaa070c0ff01c22ed45c081f916ca0cb40a68bad060606820a6c50f02990c0e42d87ad0f4650f4275903e83f32ecc0708bb501fe2e0442d87ad101620f41a38bad0ab63c7c4cd8ba68343156c5d340e181c243645d640e19766038407f81a116ca07e440787af09da2e020fcc4df289621045d341a1866a235c5d3850b0731038607f81f502aa194c3318b6517660f0c09e8335170210840fc87a90f5a1d3c3cb8845060643645d68783029a45b4a37867501c20684016856b0d7e075406b831c87332e040a6d1e7029a2e7c26d836f8592282a0a6d1e70a4e23ac3c1800502922e3c4308399081e0534816408fa3ee09142eb83b505560dbc30a808f069d0e1e7378d811bda39ac738825d1e0227a21c0c283055e1a2c48443778c6a138a162cfaf0c8200e402880268533216c688903e81e70e0469685d6817318bc5868387000a23ec05c89051ef902e623783230c5e0e1c00288fb00c205bc01b8319093a131427a91ff0bde009c27f82c501763e6415580f3052a03c4608870f14263ce414c895f017250d424c83770b36365421d8495049e31043b586890d290b1600288fb004e0d2c1db82c508d913fe00288fb070e00dc237816f09ea3be42f744f5898a001402680510719131631784c500f630b2262c46f070e00dc0b7800511f61c7c2f7449d88de18bc1a78175185911be1048177000a23ec482838688db0edc05d829505223eec90a43878c5e1b141c38c2c87f7127475f439599020d4217bd4171f7a3024485834c82eb05d417b41d38ce2000a0bac00511f605d4104839503a611bc48287d285ef0fec00288fb02ea082423787d305ee11b468242f784123ff440d83190146052417b87e9095d0fee1048ffd02f20fec480901c87f7001447d8175041211bc3e9890701421aba0bac08107f60824040872102e911be00288fb118511b642f839488af30cc4e68c6b0e3a31ba208c55d22b20d021fcc44508b10f362fb8be086530ca428a43cb852a218c28e42eb836e1a0c1758056844b26ec84e82ab28923e5c84789bd055626ec4df87050c261c3c47d88670b5602ec2cd899917e63ce41d988f313620cfc339884b0eda0934127822500c2015ca3c83c9a0c60d5a1d3c4cd08bd0e4e7e383c90bfa191c1fc84b4870b48642a3892686d30bcc25941a581620692167c5f5059d0d260868fb2847b004c3514031847a00c208ec11d0f810c66086860e80e7078c0394025804a0e1200dc01b074d064e0c9889484f300542e741b988da06e205ec27901790c4641a8e2085d7043443841d7821a16ca039c1d700e50b6e15c831885530ef41dd836905ed081e220879883f723ec4e08441122a06442a583fd08ae07ec372903b09fe1d1449041fb88823bcc9f681e30d2d06462208191259226bc1ff8454803b072c0fd844116b64b240a083ed122a0644372849b05d6004400e89af07fa11520fdc0010a4e0d0c4a8850f050e1ec20e5c68f0c9a3ce429381fb000a4d540a092ed2686072c1a38f4b0f521fbc96f86db0dc21f6449f90fe83f71a3c47d89c116b64b24579901f0ecd072e9aa8141237d06b624d851681ef1d94372904a800703dc0018b3b035a436436841ad800640f459d40f78006433459d4003800606b458886d10006149c0d6893b168629a407b86d7166906b656f82070a4e06b43018b3f000629a40fd81cb05b640cc610903508762c9c2418311134600144f885330552203a188c0b50e5e400c85441cb835a2cfc0018a690a4e0c441e581ca8623149c0d68603167e000c53481fb000a0aa440788fd0d9a14ba154c7af209a2c42103c00314d22c0c56f8393035a2cfc0fd852716223f5c10387ad13461e8c58f85ff07e60aa482e8b270906179c31e86ca8553000c5348527166a0b6c11484f5016210ec22b42078a4e06b459f800314d207ec83d8fd705b603d459f846f055240dc59341cb91c22c420d6c0011346000c5348adf016a06b459a8229162106b600089a3000629a456f80b5035a2c9c854873d0f561c3c34786c107063f5c58841ad8002268c0018a6915be02d458880bb045240dc59a4003919e000c59f8001134606b42428b1f164e3ae42fa81cb16861c3c4af80bb0a36284c3d085ad0db1072e0018b3f0002268c0d68485164e2c7c588820715be149c07487ad098a10442e3880b13e22cd42848812835b000c59f8001134606b4588820715be0f345a180e907421eb4845873f0a122cd402b85c70395000e30282ab16222b7c29380050c0e000c5a183a1267a1adc9af40038c0e001429383cd069202ec411835706aa223c07283b326be27c4001815306211b9e14982710d1a1bda365c0051622223c8da935f0b36) (ReplayFast.packedGroup 6 0x3d1c38b42bd80fa00ec0508357125e241a14fc7950aee16c41558e690b12039431f807d053d023e182867722fd0166000832300b20a5403e81eb011d0a9e12580231ce10a96309861509490a7e0029339042620ea149c2e7049509e61158e68849f36ac73382e91cd108ae6d586c71c05089673884cb226d088625482f8839b034c25486691ce1068e71e82fd1e1e12a4738417384423f341388399003d059604981cd04b902461708090824f02c49df88af1a96007c38f822f06d610d206ed1cd0173017c25a40a78cf614943b3865a81130a4c43c40198b9a51e2009c01900260212011c0890046017c00086150c2623ec3fd80a7005602e402b84550b9a0372079c10b11d103767d780bb1192117a05cc05f05cd029e000802300be158a044c05f01121c5415540898046017c2e54023800a23ec02f8023011205e401b80870b8634143a2408980be473c02b4069a20a11fa011c05f02f20204215842d00f6441400288fb0aea01a430a86130b563edc3fd88f300463c44a0987d50a4217bc044802708960af43498c9e8113184c00288fb0c2a23cc3fd805f08e215d401092030112342418980f311720bd407f806d0345022600288fb00be15d4391816505761d8c32840238c26001447d86150ff6017c2ba80891802008c6828f1508b1008e01180ba8113017c8828005071901a602f808902f1017e03482c900d2001447d80a70696017c2d5861506720fcc256845f08aa10441a090e306ce2244218405f80d214ec2ba80b90b6a162406e80a705e61e8413a805f095a115427c83011c61017e034853b0aea02e42da858b1f7a037405382ef05e6473425483ff1f16418c718805f032a0c0202fc00511f6017c0d7812681bb01a410480a705e615d476f817525ee3be47c5818d0b6a4734815829e81731934053c069000a15d41a780a70c520c14398822b061221f44b687792642008498388bc814f01a41a78147000a23ec2ba85670b56029c88f8338814f01a41a78147014e3df47c582790aea159c2d5800511f6191c05d83b504ca175a053c069069e09e42ba81470ace16ac00288fb10ce1a94329864707260fd438783830a760c8c31a859b00c201ec2168171010212b41528859193e03440538115086640bc058921d01ba05cc05c8225040a121407e8c39186a4b4439d4173849e1cec3d485311fae05cc4e9424f8ed2211429c824f000503760cd81551b56037471e42a59d96128c227427980d215d41a781470ace001447d835310ce2fca034c06915260e5a034d20706ae0bbc03482a70b5602ec1428699067101a61ab82a7240e0a14152857507ee16343158b7500020d5418683f30c924334218802b09de1ba43d087c3042a1a4c034906504f24a321fbc397054e0fcc2aa83571eb6007c2ae855505de0a9c9038285054a15d4000843101760d5467f8f6703420e3429b87d100223c521cbc357054e481c1428575003e0fcc324802b0c3d0d4e88f8fdb072d0a9e15383f70aea16d42c58589282e481c14284ad0b6e1e8486683530446115405184f908a10d4e87688d508aa346c22f42a78bf60fdc15385b7000234cc86685f108390a9e1a982ef0aea16d42c59207054e22e422d42a78aea0a9490385b7000216d42c585890d4e433425482a7062d0fde2ba85b50b160c6a1a9c3f7240e0a142ba85b50b0e3f6c2c585890aae1e4433381e90b6e25b41a985672642114c45b43f78b6e0fdc2ba85b51fb6161c2c58589282e481c4b68353262639a419a840687ef15d42da90d91fb50a961ab82a50aea3ef417992f713590a9617981c1018a032c1f982a505e6192477c845507ee47142288ca91526185443f838c87ef032c14290d700560aaa1cbc28506710a9617982850aea0a9422b842707ee11ec22981c0854b0bcc2dc842b21020a942158eb91f6e23a41cb445785e60a142ba84310b16187c219c3390886115213bc2771b45076e0f181db0a02140a189c5c90c2a1e84189841087630ec41a744138b16000405d85e10719102e3a787ef108a04f609e923b008e1c041df940b250a117432a856b22e6160431b881d0e361c644088681103e17ac41743b985e624241dc440990f6070a1f6c29909e613a484d43e5a066412c1da421d843a380a1bfccb306fd0f7e13a8f4514be2c645828b210c8a50f2163c2c706a90f0e4c5899f0a1e26921ccc601045d0d460e08710868f205460243398c2a19aa11dc82d23e600846b0838c83670ce40d985292469015611d805507bd09a62a089ca844f0bbc319416582ca20ac8ac419da20a1e420b4c2ab161e243c1138a67167205a40ce8b410746510a0cecb3902d2089c00293871fae3e9499e87a90e9e1e5c422878f02d200140ce83571c350676001822714ce142c599868f17b605a40ce800501ea23349aa864d003a05042ff83f3029a1b0c8178afd15f603243e28f9307ca10c2113c6b7163905a60ce84df000504f60ff891d231104de0b489cd18d630cc4768c6b000231bc619834709be14ac3048c5d026e0c0424d813c82d331ac26f8c33068e1024637822702d204dc560422791da30ca0b4cc6b09be1c140b48c65112e203c3d784ed186505a66358001139a121462985f5206e11045e18479080a2c840358433044e31744208c0a827b00041f68950826f04dc5c9815518d6137c61983471c36)) (q (ReplayFast.packedGroup 6 0x5470b4065843200046c0806521aa1912032c08d0646505c01185f70002360430a8ad5277e22bc0328245052208ec1c1929502c219145768869063d02362fb862112be08640468b1b1b020c8c56a812700c22c14343935f0d8a0cca046c219011a22bc56a408d80ae012c310821915aa4efc1228001011641842fb895f27be0234104832d1cd102369df8383000236041dd8d0306d602341e1809b08be12a405a850314c502360ec80b514ba02345324219800e0f9c22f41f39b024efc122888b26b6049a0ecc9992116267a0cac36505e20eda07bc0f7031a07cc85891d1093607643718195210e1dbc87341f3a65e40f487640f788821d6407b41cd802a4c520bdc34d000a0054155407381e207c40398c90802b099c30289570646005417b857704390056000801500220d34604826724e618144ab83230096418405d8621046e1e4c23e844324ee04e200acc09069a099c1918015028e0004122906105b6012ca0b82710b86015a00ac0150646056c9df806983ae015a00ad3f915a900466048323039a0d34002826703e608647c285f5002a00449f38056802b00147c285f500d20054010852d0fbe0aec11c817b1e4e1d7a034c0051f0a17d4167822100d24114211859320c10886939800511f649743cc844304a6106409c8401043b193c25a4219839a0d3400281f31812099c9398323068a2c6c20b82191e4e497444982bb059e094c3cc8443000a23ec20c8139080221d40bc42198432518c02b421984322bfc84092a915c6110458c902515a908660a3825925360b6c0259045061d07ce134834512790736a0f834c83870c9c0bb41a3914223dc672418180ae165c31d8faa82fb0b6416b8da105ba37e20b2c9911376273414c89c480ab420402a416387fa17f20b0d3671f1105160c081d4826300e435d412f87ce05f42b8856d00463b62019c0330e6d047e2af8bd281a7031c0c58144816f2b6c2ea8b3c8157058c5c6409b89ce4f6436f850b14d5024e34e83a506da0be2043c70b08422e0a033ccef0679019688093be808f0fcc180400f8ad239ba003ce3d001e001c01c805107e6021a003ce3d0176003c00391cd0afe39344458dd51cd2011c0328e030a3e399c11091cd1cda15fc7268e691baa380c28f81cd1ccd019646f8e69000e47346d580650afe393473488011cda08940e680d30af218a473385a10662194425c895f17e1019671591cd1cda0bbc738866902c239aa023ce3d0afe39346d58039003e05c40238e0305da0192023ce3d239a39b42bf8e4d1cde15a42c08dab0a3e399c0d188230c0a0d3c1798e710cd2168c8aa4007a39a15fc7268dab00720b54023888b1baa39a4003801f02e2019470192950a3e12a4733406580ca399c0928f4d038603b44424065998e01947384007808e36ac01c857f099602ac2bc801f0c520cc47268dd505aa05540b8800701da4c640f98be0800f38ac7378283022a04940908e67052225246f6815b0f9217043a48775000e096c1c78130808f36ac01c8283055e01440428005008e38ac05582e300ce385a023c283055e00e40288085010e024c2bc8005008e04747fc40938c32133c94a407986324872033c2c5099e26ca032c5790239011e00f816f00720a0c1578727052a01444d9822f1c0e17bc30083b8801f38f414980bb1c7a003c0328e67008e019c6d587ed0f8e17dc30a807908123d32033c00f008e39bc0118e711c561ab4265809300ce056c3618b5c81271b0c0a240679a96003c0328e67008e39bc0118e711c561ab4265856f04f2008c092837305961e8414f4047801e008c6d587ed00fa011c4578350808f0bb47018117043a008c03e8d8105aa39bc738856f1a960a0c3ca8e4d07b2011c0b28ded048a37542c282c90e863bbc7344065801e008c6a58e6f1b561fb4141849507ba046403387951c9a011c049806505da01f410e8e031b0205946f682451baa147c73440939ce2352c1278e2a80cb019403cce03004639c41a7835705fa055478e40659cde008c738856f23ee0d3c03285f70c2a21ec1da83b703361a7c7904067801e008c738861b1b560f74737856f05060b5494a84cb23ee375410c834f05fa0c2403285f70c2a0a9443d80210f2a0edc3738e4d1bda16142ca823280cb37541f78e69198e3932007cd4b0fda0a0c9b0828f1bda019c16a800f00f2399c032863f023d019673584530756396a007cded043639bc6d58d81277e097404987730e6a01e473383dd0232003c0328cbf016d01e616a863309524a52033d361051e37b410d8d4b1cde36ac3f682830136047c1308d8104ba024c3b9874700f2019c08a81171c0610341c340678e8e019c0074079a6c2352c1ec8e4d1eca39a47018cbf02be01e2033c067197e04ba130cded1cde39b42b484531cb6211c78588251fea3cba08fc295052e0a3c14182af02b64efc01d82ab24824f7c4af900d03d603142be409ba6c20a3c6f6829505060b840ad93bf021e114c72d809b007639bc2e082af0196030c735811f0ee620fc1308359076a0bb417988ad143a39c208fc09b07b6086c392914909d2399c2a9811f1c06009c08b803f001d0b869b0828f1bda39bc736856905060b842298e5b108e1dcc7858725104a032c2ef91491cd6143407f42e18226082c65f80fe847718c41768365047622ca164c1170c3a) (q (ReplayFast.packedGroup 6 0x38bc294802d1c4a38d42b883e90f721ed43fb87dd01f6055400284e509c2011425b845f08aa383c01b811902e2259c2568ca30a5a189c27d40fb8bf638cc305849301ea022a06dc0fb01b6055404b8d430bfe38c47158e2f0a5200b47128e3508be48146e685db022a38cc0118e370d861aac64b41158c160ada07dc0db1c5e055404b80fb1a85036e04b8d431c6238ac7178529005a389406d8e350ae20fa43dc87f709ca03ee022801f1c1d036e7188e2f1c5614a40168e251c6a15c41f487b90fee138425b80971a8601ec142845f08aa222408a80a3096a368c2568d95026a3db4091817d045e017c506842e812f00b403080970133023421c40979c6200b47128e2f1c5600bc1f587b50fba14a404b8e350132036c7194099805a3894017860b0492122c2498dcd08c201ac79540979c6200b47128e2f1c5600bc1f587b710521ed43ee87b90fee1eec29483d719921fd427084b70caa38d422a8571008a383c08c8e3312ce182c33782490916124c6e680d901f641145e78e271bca12e42c084bf08d2086c2e08e2d0eba0714113867f1b4637ec48881170132025a08cce351c6238ac717852901b7008c2db8e370d8643343558c6a808b19c433681191c6500b671a8e3107e604940118e330ad2368c0938e2d1c5e07746a18e2b0c1614a43f98e27005a261c1218453051e036c6bc402d83ba350c0168e331c5e37347a28044824f12a4092c1251c620fcc71b89670d861aac63841259c5e07746a18da302be0fcc0118e371c5e38ac3618e310a521aac635941f147904660118e3681b71d6c0d2405391f600dc78a837e8057046405d80db07e6115485b902f000223ec2fb8faf010a0bac46480531012173421790470c5200aa081c04b000223ec81790b707e6411c062864f0ae6040a08cc00111f608240e1410b9732137c5024103800223ec82380c5085e1154256864900a621b420a84a31111033e138838c816b005405a8001006e036c2e181d70c5a033a05ac0b5273503ce1e680ba816b000412291cf01e6040c06d90cd001e0a6c0258417048e01c405a8e1b17f21aa2081c91901b503ce2bf845e81b70004045406589aa386c9cd87fc801f003c0328e6c80cf09140a585e280cb049c011810b099601941f3807d000e1b0c0338af480cb042c03287ed0046132c3028e3d1cde39c47158dab0d5a036c2a385a480cb0194085815b024e03cc00091cd06de02ec01b80a1000223ec148801f1d06040a085c6150046049c07980bb0232473401b801f06321844085908106e1046607981270176008c00087ed1ce236ac08c80590bba163414a8e3d041e07ac3a2824122fe0bf41f8811d8f661e245cb8e028233047407980bb0232184c14e8127004638f403e83c8823b03cc05d81190c2607c4093823d004618541f3811d05da0d3c43d8371076d046607981270046000408c84b4823b0e0c03ace6f1ce2352c6d580751c05046647d82bc81e7003c73680f31c2e008c7388e690cda000a079c11d023203cc02b411980ca047408c81330b1a1ba409293bf000e000478881eb0e8a480c02b8065277e0f9c00088fb11121152099c125023a015c0798001220a0e32092c11d000223ec02b8127006e03cc05081af125e05da08ec00f1cda015c032811d02b622bc0008255047e385a08ec065115e056c050800111f6015c01b8d0504a90196032811d000d042e0eb85ad0b56000401b92410216184447d80bb06de0c64117908108aa05d401382911a123f541a740f381e6049a033c06707f5019603290cd15b5019608e8e3d000204644ca802301762b4c032870d0162114c03e847d00da0f8c56b411d82320f9c0464119801e39b201ac8fb10de412c3a2400f824e36ac737800f0c0a39ac0b08635032a38f401a811d1cce04640928e170266352c15388e702ba44ac2698e2b28be0b5434f91da8267166c0ca8e3d006e049408e8e67001e012c00088810e1e385c09981551fba517c1718eed0336097c715413380de214c3208328824b04747338e6b032a38f401a800f07e21edc4148161000204946a5836f0336237ca2f41259cde166c00793df0c0a09246ea812512be02ec1478ded22fa056c17991f72429047608e81258bee02ea08ec59b1cd605840ca8e3d023a153401a800f07e21edc4148001026621340d38e17002a115421c80a311f63de4085819b111216f40928e02834f166c0ca8e3d006a39ac00783f10f6e20a40b0811d0a9a04cc426895f05e60ef422a81b5036e15342a5804b000223ec05184cd087210bc01b817301760f2c2b0892a8267166c737800f000218142ec84d30b7e170472d8ded01761c7c0518bcf26c2222c7bc817301160d6c117411d8c4e166c7358035001e0fc43db88290f721ffc3de87491cde181443e895f0ca239a416a811d1c56213409981a70bb2144c2a184df0501047608e82f31c06077c70b41959cd605842548e6b1cde114c72d85bf07ce001c0b0800f0c0a399c0ec85d90d3e21340ca881d22e61b5472688551ba9065627487bf0fce45248ee8ded032a380a0ecc825104e1f9c38d8545092d0586737800f0c0a39c40ec8e3d08a6058472d41d99ce200d490c83850b820b542659295029637b20b0c6ab0b7e48642ec8007104e1c6c2d386691cd101160af8044824f019405d408d804612d2032d02f00ca) (ReplayFast.packedGroup 6 0x7e47d240438012255c0f74041808230bc81e801118c2010ca0f8a388087018c0278c4e808343646374011808601040308c6f12d60042030d0d900850046a0f80110086156c0308c5880830044021855b18b2423c3178c6f00820e0c030cc6d0df628e40fe895512b230bc0e692e50ef61ea43d7806b081501068478c6f18da1bec3178a392122313c06c820d016230bc0e6804113f9010e617804307060044633806518da23b451c88d900ed010e0088c6700ca4cf4021806118de11048d0849b25f90186021801118ce08143868ef10f5a202c032885709862af2021c01118ce08143868ef10f5a1cfc4058065267a313c85480b1008631bc42b80f71579010e0088c67040a1c3477887ad0e7e01946278f6900c242a4058933d00861b1477b90ec8087319c00882050e1a3bc43d6873f189e1a848544011939230bc0218c6f210a004203ac44113de0502021c9c9000a28e4001800912ae07bc02140118006319c4ab81f9185e01d40088625003a13445f3839b157901d661781f90006319c4ab8fa5003a13445f38abd000a28e4100870d1de21eb43aa87a90e9e1a3c0018009036617a405881ad18b1019607a81fa80c72af40fa850d03061c0402183a310b601d43d689c90e7e03640fb8f6902ae1462027c04300ea27240ff87010d3e25ac77887ad0e7e2af43d1880b10ae319c032810100c6013c059875512aa11848488c61207e0fb4286940f02520252032c0d901ae313c5e0909108fa0ea4630404f80861c0434f896b00ea272483a806501b2313a021c1ff0e021a7c4b58ef10f5a202c55e8043157a013ca1e869f060e07fc380896b1de21e943cd87a9108a1e5c3f7874f0f5e25544ac855b18b231b4181877b027a21dc87f84dd00d612540a691170566410460e404f83fe1c0434f896b1de21eb43d18abd0162013c6308487207d013e03f80b103fe1c0434f896b1de2013c6278085139203e4636869f12d61dec2ad8c58810b139c29387a50efe1eb43eb87a90fde03d400482130b76124c06881db178231b43ed84950bda42cc3a887190f7e43fc8a48f3f08e501fe0ff87010d3e25ac77887ad1016010c55e404f809e0192021c04318cd01960ff87010d3e25ac77887ad0eaa2af4183909118ce143c64690351839013e23081ff0e021a7c4b58ef10f5a1e8c55e804f18ce122c84887db18c21efc81f919707d9013e0ff87010d3e25ac77887ad10162af4021c83d18d901060358b8f03fe03a43d488450fde1d3c3d7869f12aa256481e83070ab631646368303027900ce019843e807f000400180050eae02fc37f8ad4806700cc004933913a200143c38435000200240029339187602ec2d4833107fa117a019c00913a206fc00080331dea00641828c7906f21d6c81785b7153a20347194033801202ec2dd824501764204001875b0fc6101a017c6ef0f3d001e001800100fd000e00c803300be39c401f8d811cde33840018007025e0c8c00480bb02260a0c105802f04a2013c4578dab0122380c1768a52805f000c003803f1b0200246a5802f1cde03d49df87331bd900ce0018007007e00046c08009025e03d49b0946903e600cc6f6403f8006036c027400380062c14021800300ea0064737804f0baa2c4c191800901760a0c6a580f5261a3acc01f8dd5051e381c07d838102b5000e00c832300ea001402085271cde000c027868711da174c9af8085008501060208075000a39bc027806513e5010e1f98e3c808307fc00c832300ea0024002800306aa0d5c027944d1a9639bc17e82d50baa174405d87ad0ba6039402088cb118e107c9a28e2b05e60bb47388dab1c0622b41158b970a9209f2020ce6f00ea013c2ea8041210a2c82020c0bb001216ec1418019000a39bc6a58355077e03d41f98e3d261a3acc02080431baa0754185817f10b903862888fe881b7006419180db0229021e31f8018810b03d4395811880cb175484289f8809f39a405d80050c4602140278a01121e17c400080e1000a03d450388f9280251ac085404f800a002402b835505fa021403280bb0c46000407080870212013c4878b7e8213001c097828300020384a1693110bca1ea43b480070012352c126884f23023e52032c00500c90216000880d0b360024002843907ce001c032c90f0941013e5c18a010b42137c9228201106e201c36990968033015c004c5830bfe05ec00480190bfe05ea00cc10d07ce018400c804f00c9006605d8005210a044401c80850f3a04242ff91fd023a3fc436e845b00320d6a08ec27503ba0eec1b593310539013e2bf804f21020d0a032c0070231013e0028039010a013c2bf80130bfe0d0c2c883150dd6019208cc1191a9617fc2c1810d022200e42dc8005278647f40428ad5026222bc70b88d10e720a24001872d136d04662318d4a80eb01d400080e1000a05a43c78115800e001408a8e1706ae056c17980fa822b02ec1478115000e0f9c0049364822b02ec147800707ce000441183e126c101d600080e1000a05a43c78007022a07cc4578e170b72008c1c1835705da01d208ac00101c205a406dc10d0176036c011800707ce12d207dc00502b6385c7388357087e0bb46d582fd023a3c8a06dc00707ce001412593610af60a3c903815a812f032c00280010a4e416c00e89e325da227c1af404581b6025c6a18e311c56)))) (q (q (ReplayFast.packedGroup 6 0x3d2c8f387a704fe00fa03bc69f161a2b6c05b902310a10106003869f006602c44878019064600144ef8041161a29941d188510f5a1d544a681b1160205fc0c18b310d3640348bd40418176000c00081690906001448789df0dfa1a7c01980b10012124403b803f00ea17542cd8437204e010203bc00102d2000c24186fd006602c400c832323ce2974583902103e2081c58540758d3e1244002890f13be00040b48019064600fc1e8826f0dfe2c1a020c26f081e2c1a019d02f000d00460048439000f00040038010803b02ec14182af020e0024064825710ba131c7a888e2800f243c00c832300060014000801d25da4d0c0ff93470f5a202c00384830066312430491be8067000c000803312a201d455a801926860c8c0048005126a43f48f381931842126c0e58f172342274400080032686101c1cf83b508a6025a019c001000600649a180050cb20c8c0208ab5126a4a22003c003003a101c00e8033000e021c001845b0012274499c800500024bb49ed83af1f2e4e242ac815f0599001e001801d0066006403a844900021ec41919343000a4bb40ff93470f5a1d543d487ef0cb202c406480c300ee054442e817f0356001c9ed82ed13ee10fa03bc003000201d43d88c4d2686001497681ff18ae04fc04193db075e306c03b846b250a31a2041cbe510ee31a203ac009050d00ce00e8c4d0bce0064191800100064d0c00292ed03fe4d1c3d588330f5a1e8c38580ab0c1a166c0008003268625441d0800525da07fc32c80410f620fb462f80330162038a019c0030002196402087b126860014976803317ca0ef4095403380320024019823100fe09149ba401d80320c8c0048005003a274484c89df010630b455d93470f5a1e8c04a808d18d602ac1f6807518bd0236043809b0106002400e909900024d5414580af0119026e0418b8c812b11245c640838e12002400e909900320014000808700660e0c05d847d087610fc041808d057e190c7f290370f5a0b0440587a30a1613c444b84951311023600080190b6e00cc191800511621f9405685cd04e20c7c04683af1f21020e00c8323000a03fc5bc85f1206e020c8f3408d800200642db8009000a0c7c49c401d917e032c04a8709003a2aa45bc808d0a1602cc615408d813600645bc800514462aa44ef80b1064614bc4038803100a059c3f787f90ea6047c7f48c0d014e50bc98b808d26aa10ec615903f0a55029e5bc80c30192001451180b1080a02a40538c2881534a1461840a7955230840548c2b1c3228ca04dc0050561007600c8323012a3d2c3d6880b0e12000c04d80ff014e479c44b928917162e4c00e844102821a3c1f28fac814f00142f8409b8032030c06480950162039c191809b011a11040a086e50166479c0538d1d02fe141c087879e816705042fc80030a5240d47d383348137006419180950136029c8f38301016650bc987906b0ecd02ce04a80c3019202ca05ec01926aa4f6c1b48453051502ce00289d901522adc3048abe81530064002841b004e009436d86e30cc605aa053c005094d026e00c83231e961eb43aa87a90e9e02c40018005073e08a451a81b317c6026c8f384df18c5026e04d8300812b02c400c83230012001451b8c2d193207fca268b8d157611243d687a50eaa1e6c04a8c5f287a060c63581ab19e6026e9aa828b0c9a12f204ac461000603d424687e10ffe2e340048c99157630b40028a3703fe139c81b8bbf206a306c85180e08123000c00080a8811b039c99f408b8dde2172042c09b166e1b7c598407f800600049a8407787820512035c009011501a62db8615069e321c2fd817119fe0dd405d40658046012a031c70f11490186030819700ca0c8c031800111f6018479c86c307061a44346867d0e1e229405d800f00d243642bb805900fa0a348e087cb0f26226c4dc8185079e0ab41b0406980c212d2032c06300c201a43614063800223ec5098f3900c3008c486404f809e273200ac70f002a012c30b93df0be61a9200ac3bf040600541ea87ad0f4a1ea4422806100c6505c233854b0c9615dc36183a708a9018e2cd800f0e1e00048878f850046229479c91c10cfa1a444dc8185236e1e8c32a88170cf2136462680d908ca075425d84f680c31c3c7ba80610f2a0c6a030c70f011a3dd202ec70f1eea008c35e80bb01e242040f5879508bd013e101801507aa1ea43a7805d18e200545908203009e3174030853b147a01ac91d4061801e00044508fef088203bc0e492a916b604b2027c00f00c2234c0274061800214ec4508fef03c6163a02ec203002a0f543d687a318e218144ab800118ca4334635804f00ba14ac43086f1114205244498061158201942fa88c520c6029ca1883fd00c50196000945d23fe1164031c43b09e212547c78377096101860308f7c80bb3194866804f0602017435980618002003c85b84ab11410176866804f0c0a255c635850b040600541ea87ad0e7e1ea442287ef18e22c840008c5d0de2195440c86870d6a18d4450859b0b3e42dc2fa93e700ba018407e8c370636101482284c1092a13a4259937d08a6374a030c0d103a244b202ec5f5216e0824058903908b6343c3e9818b130201747cb8ee3125a02f49ba404f98e204dc51e404396f20eb41398ca6808300240f74011855630bc0208c670022010c9218b8f1da6) (ReplayFast.packedGroup 6 0x8444788f8b00a2018425a8055077a00b202ac453070606a446e9033008e4dec12291f706f1014684a805711e2018437a826d008900be6a180a51d1d004e708800d80ae385c00b800d08a6386c8e690cd27be00ac03080131c3a011c2388504801b116c017805107e615fc8e6804b0056433401c878d011603a42cc83c5121a0ff429a8301088e11c4006405188b600bc028857f239a032c882908108fe4eac1f983fd0882246404d80ef078a41ac1804051a83e00be817806a80274734866804b0afe00e4009802f12e5004600b90cd17ae2f4c0078011090a12245ea801b17b1012677a8054807f00fc021c05f208d00fe00b80018c5e014402181c11dbe0184024803f031206340e080611df2505c643869d0f420c3400040498176010c76f818703820184028862f0bee00fc02f86150761010e02d8043121a0122021c62f0766010c0eb87211ef9016e028862f0412017c02d834b0766505c02181b9036a01f406280cd0b8a1154a0b82ed069602ec309884313da0f34251845080b7017c0288209076e0d3c0308f39028e01740dd84fd08b50146104818b219606f40dd80c5019a1c8406d834f01761c7c14a90af01d9010e0078051038208240dd818b076e1f2c1a5932f00b60194068821f008501960e0838302fe0c8c1e7804f0f5a1e8c7fd8495065d016e421802680a3070410481bb03160edc3e5834b04d60e0c997875906460ad41e7804f0f4a003c028850908b6009c7cb80de80a31e6c6348b8d20d2306c62f8c050bee087c342906f0cae313440b825108d20a7477a8cac807f012410490cb06960c8c0e08edf1df2003c0bf838b110602ec36e821f080e034407a80ff1152033434287a5007e1e6c1b18251053a01447c5404980920e0c0698ede8093082402283b7031606ec39081eb019a0edc1a793df110602ec033889901d9001603a86cf000a038a018c03105ce015c0158013015100c62d682e700ae01ec215852117f202ac03280bb00b62cb4084401b803617d44af8023208d006e04b8031003605e402480310036025c29d8439086e418ca1884530096003c05d80870102088a043d0631f1608244788c9121ca087a040c32304be3bd404a40498062006c04b804900be418c1698fb6809305e404b401b812e012400d842b0d71006e04b804901762dcc078804b0bea00ac08680810036088c0c083bb077a098c06b4049812e02042fa801b009202ec078822f01c2021c1c48e2e809305bc0244031812e17d400d80990102029c0a180310093515406c4031863617d404c810d0092025c0b8801b0102029c0108605085210ac018845927be12d423b844301761bd4090817306fa1d6c1c48e351c4a1f3c6f240498bea006c04b8081014e0084882802b1f6e0434215910501ae0ef40638e351c1e38cc0e9806d0216012204cc3f30131035e23882c324f6035a04ac9311b0603e404a410da84e487204bc0970bea0434a1383f8821b04340878097087200ac054d21d08bd025e087810d28a6508c02585f512be044401c802b085219940548097053600842ce8329158625cc9c6411180ae043e086801f212903e607c8d4c821b008c05d82d316e5042e8cf93b8800b080c00240cf83d20a547c940018002033a084c1e513b5013e000804e80a70004029410780020592080c1e502c501c6000807081ff00044dc40fd8002068a01ac001006903ee0f2857281ef00041a340f580022282077c1e5033903ae00083de81d3000418e40e780023e12072c0010d4d038e00081e081c3079430040db83ca3a0a06cc1e50bdd035e0f281a081a300043c940cb8002079a064c0010719030e0009306817f000435440bd83ca24a205bc0010a5902ce0008562815f000433040ab83ca221a054c1e51301029e0f2897e81430794075409b800224f204bc0012405025600082a08123000420b408d80021d12045c0010b8500360f2800c810f079426340838002085203fc1e50cb901de0008f3a80eb0004a2d4041800234ca01fc1e510d500ce0008ca2805f079436440278002470200ec0011e2900660f28216802f00041554011800226c2004c1e5004d001e0f28138800b264c000c0070d6e00cc00c800506ae0004001c05f00fa12d2000c001000600b400840038066002442e80bb00020a14002801906aa0d5c00b800305721a640c781cf046a49dc1634017806649bc1458453002100260008285000a00641aa87c50065000600c800506aa0d5c01982ed003a00cc06180c9003200141ab82f305da0d5400080090176005c12b885d15fa24a411a81cf024612ba001c90f012100064878001000601fc01980bb05060abc06180c90032021c1f984550c9a12cc36183af0afa022a001c0330002039c06180c9021e02ec840847d116a021c05e93db075e00ba000c90f006600fc00081690162000c59e8a6b15c22c4c2418229000e2ca482e8b36807f243c34f803f010a00040b480190646000c248856500821d5c904807f0baa143c1f98b0d1646179c41c859b002101060c883fd20b500fe01f800102d2000c00c8323121e00cc058804104a200144ef869f092201dc24180070c16175403a91e8807f00040b4800300320c8c487803301620104128800513be1a7c24880770906028437e803f14ba2c1c0e381070fd61104585403f806602c448780190646)) (q (ReplayFast.packedGroup 6 0x2401590cd28721a6c1779125003e002c00c4005800e0d54000801105e6001403183bb0462001c1c8800500220d548318fef00063b8c17682f302aa00ac86683590d36003c04880e7003e135c3588669033d001600a93df002200141d780bb000e0d5400080031f1640341328481000e0e441aa802b003a0564080401d800e0d54000802b219a0074023937a803b001c1aa8001219a021417f4015802200141d782f3017617dc00383550056505c643844d27fa18542c487f10126418c0644005870602ec2fb90cd000e0d54000800500560eec387800f0c2e087c06880e70b36505c2bb870701ee00549918467017d006e05d800f0bee001c1aa8001005643342038ad5009240dc840857f0f2a257c13d937a8027273c1dd4007802214f4001800705760c1415c801307fe10d407940138006116401e8f9701e5001e001845f00360914003801106964334989801300064e34020401b87fe0ff400d80bd05a2159c025401b87fa00441a590cd000e4c4c007853d23b20244498856703d2006c05680c88037000c22d40078042001c01583ff0f2a012c19080bd03d21114a184007802214f4001830b061a228c8228597256211142218025000e100c0b64013802214f46a68011069614f48668003262643b43318153004a4ac422d801313d617d447284430836029c20180068027004429e800305de0bb415c86c31a8607041ae401180220d5c0594011802200041a78013061a006c05d85f70ee10046009801b219a015c0088029016a0ef41da806d0e1e1a444b68e1b12b6198c65c4013803a006c86680030c0a008c0138011016a2b541888873197249745a78013279e148c29f4027803a015a011c01d05ce00aa00ec01b219a0d3c00e8031007e009c1da80230d221e82013c03f0779008e387801d069e505c371901f00fd007e23a93fc803b006c013890d0779006e017801f0bea257c866801b004600c400e804b028e0c8483080bb00e640dc0b880ea80630d5c92e806f2329008e00f8003004604ec22f802d038209b2011c023003e006c001811b1fb6447c374802f0bea11fc8228f27072a040422f402f803e046c00790cd00060d7c07a80d1073a00b422f4023803e003c00d90cd00060c140118629005e039c1af8091067e0a8c203402f800617d44af86510af2117a011c003004600bc63c85ae805f008c866800f06360d7a011c01b060a0b9200fc003003e162c807802318f21d6c5aa82df1eca0b92011c01f0b16006c011806b2296489c9269461028e01a2011c01f0f2a015c011800308b210ec30a86130036104c9f583571f2e350c01f8a111246041a011c01f0f2a000c22c8613218625b47cb8412803f008c361801e8057000c22f401f8046003c866802f01764fac84080e70c720d7a00ec0030381006e007834f219a007405a801b080d00761a7805680370d3c00d83250bea257c008826d1c1d006e1a7802305ca2d5405a80568033024400740098a9e000e0018009011648740018009002301ac000802a8013000c004802b0692007c0018019001e16ac2d680090056433400d803700c2184c0118615003a11c417282fb03da004405788dd066e383a00fc0190012018400180310b5600ac01b86130046185490e801d013e0aa406083c707750066001800900560064030804b0692487404e8037003a032412f833a8033000c004802b06920024001807b005601849ef8053243a0e2405181dd08a9002600c80090006040c03c80028033002402580030632006c01b8061208e3f6c07d801900f610948d94019803e000a004c0dd0007002402b80430176015c00c80090006017c02c84b48033000c00780bb219a17dc02b800900be091401a82f905be00645aa403580ae00242c686e90c2a1774182917f011e280c046401980ae002402f82f900ae002418b83d300be01849f482df04ee37ec1af815f022e0a3409a822c80070064001805700c20ef4013c00106ad000e02b80030011006603090cd005e015c0048061003200fc013835d1c6a017c91c402780ae00248668019007e009c3098615069e2844030826d00ae002402f80b1005e10f431c8104804f433400c8057001200fc02f8035001e18543098c87069602c483182f901760324046808922b20524013943108fe132406a402781a201c48d5943d122e009a01ad0cd00c200be3e5804f18650066004805700be0d5c03e80b880134f7c02b8019048a00ec1828035001210e4017837b00c20e2c022402f848a0c2c9ef804b001e018405883830176033c0f582311106188411b900d06021be4266817f286203446608070803300ec02b8009009610e401a832300c20d5c01780bb063e3e4c2fb8621047a43b400c8931019a3e42017c057006a0d5c01d82fd0012436c9ef804b08720184446860511060e2c3898e331e8a4d7c017403b80ae00d41aa402193ee2f1a005c00f01fa3d12004c3f300a2435402b8035001600ec0308453018a003c025805500120d5405d80fd012208d40a78f931e89002e0c3802100760d541ab82d10576002c25482f903d6012c06780ba80ab0284a1840518076007402b8035018601dc04e888301921c4c04140358a764254030805700024f7c02a80510076114c072803500ee0c048068e3080a30154022805711de014202ac06100ae000413a405180ae) (q (ReplayFast.packedGroup 2 0x260038355000a0004015800f04ea0772002c01b000e0d540008011000a0024005800f002a0be402f80ea802b0014007800b0036000c3ad8009000e0d54000802b0656007c075400fa7b60042005c00500161a3c5f9400b800a002c0038355000200ac1c4802c8017006c05d8011000600143ad82911fde) (ReplayFast.packedGroup 1 0x5c0008003205d00060bd8001001a00aa000c00706aa000401580110176001404580b70f1a05c43c58039009a0324019800905e6004c4e780630331)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33790 : (runProg 6 (evenMask 217) (s33790,get4 s33790 0) p33790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R (R Z4941 u86 86) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1757 102),(R (R Z5606 u96 96) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2852 127),(R (R Z7219 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z182,(R Z4042 u124 124),Z182,Z182⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5085 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2029,(R Z5830 u124 124),Z2029,Z2029⟩,⟨(R u63 Z3126 63),(R (R (R (R Z7288 u18 18) u82 82) u110 110) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4358,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1364,(R Z5254 u84 84),Z1364,Z1364⟩,⟨(R Z2343 u110 110),(R (R (R Z6228 u18 18) u82 82) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z621 15),(R Z4735 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5370 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5000 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,Z5693,Z1814,Z1814⟩,⟨(R u49 Z2932 49),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5134,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),(R Z6012 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3182,Z7642,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),Z4450,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5276 u36 36) u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324⟩,⟨⟨Z678,(R Z4781 u84 84),Z678,Z678⟩,⟨Z1515,(R (R Z5406 u86 86) u124 124),Z1515,Z1515⟩,⟨Z2665,(R (R (R Z7041 u18 18) u74 74) u82 82),Z2665,Z2665⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z967 u84 84),Z5031,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1899 102),(R Z5743 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2989 u42 42),(R (R (R Z7252 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z275,(R Z4222 u84 84),Z275,Z275⟩,⟨Z1268,(R Z5156 u36 36),Z1268,Z1268⟩,⟨Z2210,(R (R Z6182 u18 18) u82 82),Z2210,Z2210⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7723 u108 108) u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4534 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,(R Z5311 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3399⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4860 u36 36),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5470 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R (R (R Z7163 u74 74) u108 108) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1049,(R Z5065 u84 84),Z1049,Z1049⟩,⟨Z1977,(R Z5780 u36 36),Z1977,Z1977⟩,⟨(R u127 Z3062 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4282 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R (R Z5207 u84 84) u86 86),Z1298,Z1298⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R (R Z6205 u18 18) u82 82) u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u127 Z3252 127)⟩,⟨⟨Z581,Z4630,Z581,Z581⟩,⟨Z1470,(R (R Z5342 u36 36) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6835 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),(R Z4919 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5545 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2779 u38 38),(R (R Z7189 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z785 79),(R Z4948 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1787 u36 36),(R (R Z5615 u36 36) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2865,(R (R Z7224 u18 18) u82 82),Z2865,Z2865⟩⟩,⟨⟨(R Z191 u84 84),(R Z4060 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1148,(R Z5092 u36 36),Z1148,Z1148⟩,⟨Z2050,Z5854,Z2050,Z2050⟩,⟨(R u63 Z3140 63),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4378 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R (R Z5262 u84 84) u96 96),Z1371,Z1371⟩,⟨Z2351,(R Z6432 u108 108),Z2351,Z2351⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z646 79),(R Z4749 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5376 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3553⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z923,(R Z5008 u96 96),Z923,Z923⟩,⟨Z1848,(R (R Z5711 u36 36) u96 96),Z1848,Z1848⟩,⟨(R u113 Z2947 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5138 u36 36) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2170 106),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3192,(R Z7665 u118 118),Z3192,Z3192⟩⟩,⟨⟨Z460,(R Z4470 u96 96),Z460,Z460⟩,⟨Z1398,(R Z5291 u84 84),Z1398,Z1398⟩,⟨Z2465,(R Z6660 u110 110),Z2465,Z2465⟩,Z3351⟩,⟨⟨Z691,(R Z4791 u86 86),Z691,Z691⟩,⟨Z1519,(R (R Z5410 u86 86) u124 124),Z1519,Z1519⟩,⟨(R Z2673 u36 36),(R (R (R Z7045 u18 18) u74 74) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,Z5046,Z980,Z980⟩,⟨(R u102 Z1906 102),(R Z5762 u36 36),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u106 Z3001 106),(R (R Z7256 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4238 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1280,Z5191,Z1280,Z1280⟩,⟨Z2229,(R (R Z6189 u18 18) u82 82),Z2229,Z2229⟩,⟨(R u63 Z3233 63),(R Z7730 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4550 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1414,(R Z5323 u86 86),Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3420⟩,⟨⟨(R u15 Z730 15),(R Z4865 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5511 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨Z153,Z3974,Z153,Z153⟩,⟨Z1069,(R (R Z5071 u84 84) u124 124),Z1069,Z1069⟩,⟨Z1983,(R (R Z5784 u36 36) u124 124),Z1983,Z1983⟩,⟨Z3085,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z340 79),(R Z4300 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,(R Z5223 u84 84),Z1307,Z1307⟩,⟨Z2300,(R (R Z6210 u18 18) u82 82),Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨Z589,Z4646,Z589,Z589⟩,⟨Z1480,(R Z5351 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2542 49),(R (R (R Z6884 u18 18) u74 74) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3510⟩,⟨⟨(R u79 Z751 79),(R Z4924 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5549 u36 36) u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),(R (R Z7193 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z4968 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1797,(R Z5659 u96 96),Z1797,Z1797⟩,⟨(R Z2884 u24 24),(R (R Z7228 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4078 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1158 88),(R Z5105 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2054 u38 38),Z5867,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3154 127),(R Z7351 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4414 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6520 u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z657 79),(R Z4758 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,(R (R (R Z5380 u36 36) u86 86) u124 124),Z1507,Z1507⟩,⟨(R u113 Z2633 113),(R Z6985 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R Z5013 u36 36),Z941,Z941⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z5715 u36 36) u96 96) u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z1257,(R (R Z5146 u96 96) u124 124),Z1257,Z1257⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6152 u74 74) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3197,(R Z7672 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z481 u42 42),Z4494,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1402,(R Z5303 u84 84),Z1402,Z1402⟩,⟨Z2478,(R (R Z6696 u110 110) u118 118),Z2478,Z2478⟩,Z3359⟩,⟨⟨Z695,(R Z4815 u96 96),Z695,Z695⟩,⟨Z1536,(R Z5414 u86 86),Z1536,Z1536⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z5052 u124 124),Z1023,Z1023⟩,⟨Z1923,(R (R Z5766 u36 36) u124 124),Z1923,Z1923⟩,⟨(R Z3013 u124 124),(R (R (R Z7260 u18 18) u82 82) u108 108),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z300,(R Z4250 u84 84),Z300,Z300⟩,⟨Z1286,(R (R Z5196 u84 84) u86 86),Z1286,Z1286⟩,⟨(R Z2237 u108 108),(R (R Z6194 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7824 u104 104) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4570 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5328 u86 86),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u113 Z2528 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3437⟩,⟨⟨(R u15 Z735 15),(R Z4892 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,Z5531,Z1629,Z1629⟩,⟨Z2757,(R (R Z7179 u18 18) u82 82),Z2757,Z2757⟩,Z3668⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3990,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1074 u86 86),(R Z5075 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2002,(R (R Z5788 u36 36) u124 124),Z2002,Z2002⟩,⟨Z3091,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),(R Z4310 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1321,(R Z5231 u84 84),Z1321,Z1321⟩,⟨Z2317,(R (R (R Z6218 u18 18) u82 82) u110 110),Z2317,Z2317⟩,(R u127 Z3260 127)⟩,⟨⟨Z608,(R Z4686 u124 124),Z608,Z608⟩,⟨Z1490,(R Z5359 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2547 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3521⟩,⟨⟨(R u79 Z755 79),(R Z4931 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5574,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2834 127),(R (R (R Z7198 u18 18) u82 82) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4980 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5664 u36 36),Z1808,Z1808⟩,⟨Z2912,(R (R Z7232 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z4106,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),(R Z5125 u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2108 u42 42),(R (R Z5886 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7628 u110 110) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4426 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z5272 u36 36) u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨Z669,(R (R Z4773 u84 84) u96 96),Z669,Z669⟩,⟨Z1511,(R (R Z5395 u86 86) u124 124),Z1511,Z1511⟩,⟨Z2645,(R (R Z7027 u108 108) u110 110),Z2645,Z2645⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z963,(R Z5018 u36 36),Z963,Z963⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5730 u96 96) u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2978,(R (R Z7248 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R Z270 u38 38),(R Z4202 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1262,(R Z5152 u36 36),Z1262,Z1262⟩,⟨Z2191,(R (R Z6172 u18 18) u82 82),Z2191,Z2191⟩,⟨Z3210,(R Z7690 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z485 u42 42),Z4510,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1406,(R Z5307 u84 84),Z1406,Z1406⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6746 u74 74) u118 118),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3392⟩,⟨⟨(R Z718 u74 74),(R Z4839 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1549 u96 96),Z5419,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7116 u74 74) u118 118),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1032,(R Z5059 u84 84),Z1032,Z1032⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5776 u36 36),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u63 Z3037 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4266 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,(R (R Z5202 u84 84) u86 86),Z1291,Z1291⟩,⟨Z2248,(R (R Z6199 u18 18) u82 82),Z2248,Z2248⟩,⟨(R u127 Z3248 127),(R (R Z7830 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z573,(R Z4579 u36 36),Z573,Z573⟩,⟨Z1447,(R Z5336 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6819,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R Z4911 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5539 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2774 u38 38),(R (R (R Z7184 u18 18) u82 82) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3688⟩⟩,⟨⟨⟨Z174,(R Z4006 u96 96),Z174,Z174⟩,⟨Z1086,(R Z5080 u86 86),Z1086,Z1086⟩,⟨(R Z2024 u104 104),(R Z5826 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3096,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z366,(R Z4330 u36 36),Z366,Z366⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5237 u36 36) u84 84),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2338,(R (R Z6223 u18 18) u82 82),Z2338,Z2338⟩,Z3264⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4714 u124 124),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1494,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2575 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3528⟩,⟨⟨(R u15 Z761 15),(R Z4936 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z1752 106),(R Z5584 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2846 127),(R (R Z7215 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4942 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z1758 106),(R Z5609 u36 36),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2855,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z185,Z4046,Z185,Z185⟩,⟨Z1129,(R (R Z5086 u86 86) u124 124),Z1129,Z1129⟩,⟨Z2038,Z5831,Z2038,Z2038⟩,⟨(R u63 Z3127 63),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4362 u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1366,(R (R Z5256 u84 84) u124 124),Z1366,Z1366⟩,⟨(R Z2344 u110 110),(R (R Z6230 u18 18) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z622 15),(R Z4740 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2598 49),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5002 u36 36) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨(R u113 Z2940 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4138,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5135,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),(R (R Z6034 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3186,(R Z7645 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z450 65),Z4454,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z5288 u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6636 u104 104) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩,⟨⟨Z688,(R (R Z4782 u84 84) u124 124),Z688,Z688⟩,⟨Z1516,(R Z5407 u86 86),Z1516,Z1516⟩,⟨(R Z2668 u36 36),(R (R (R Z7042 u18 18) u74 74) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z5032,Z969,Z969⟩,⟨(R u102 Z1900 102),(R Z5747 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2990 u42 42),(R (R (R Z7253 u18 18) u82 82) u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4230 u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1271,Z5166,Z1271,Z1271⟩,⟨Z2211,(R (R Z6184 u18 18) u82 82),Z2211,Z2211⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7724 u108 108),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4538 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,(R (R Z5312 u84 84) u124 124),Z1411,Z1411⟩,⟨(R u49 Z2514 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4862 u36 36),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5472 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩⟩,⟨⟨⟨Z146,Z3903,Z146,Z146⟩,⟨Z1063,(R Z5068 u84 84),Z1063,Z1063⟩,⟨Z1978,(R (R Z5781 u36 36) u124 124),Z1978,Z1978⟩,⟨(R u127 Z3063 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4290 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,(R (R Z5212 u36 36) u84 84),Z1300,Z1300⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R (R Z6206 u18 18) u82 82) u104 104),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨Z585,Z4634,Z585,Z585⟩,⟨Z1471,(R Z5348 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6837 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3505⟩,⟨⟨(R u79 Z748 79),Z4920,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5546 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R (R Z7190 u18 18) u82 82),Z2806,Z2806⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4949 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),(R Z5616 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2871,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z192 u84 84),Z4066,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1153 u24 24),(R Z5100 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5855 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3151 127),(R Z7338 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z390,Z4390,Z390,Z390⟩,⟨Z1375,(R (R Z5263 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2352,(R Z6474 u108 108),Z2352,Z2352⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z647 79),(R Z4751 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5377 u36 36) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z5009 u96 96),Z924,Z924⟩,⟨Z1854,(R (R Z5712 u36 36) u96 96),Z1854,Z1854⟩,⟨(R u113 Z2952 113),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4170,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5140 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R Z6103 u18 18) u74 74) u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3194,(R (R Z7668 u104 104) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z471,(R Z4474 u36 36),Z471,Z471⟩,⟨Z1399,(R Z5298 u84 84),Z1399,Z1399⟩,⟨Z2471,(R Z6668 u118 118),Z2471,Z2471⟩,Z3352⟩,⟨⟨Z692,(R Z4795 u86 86),Z692,Z692⟩,⟨Z1520,(R Z5411 u86 86),Z1520,Z1520⟩,⟨Z2679,(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),Z2679,Z2679⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,Z5047,Z990,Z990⟩,⟨(R u102 Z1907 102),(R Z5763 u36 36),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u106 Z3008 106),(R (R Z7257 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4239 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1282,(R (R Z5193 u84 84) u86 86),Z1282,Z1282⟩,⟨Z2230,(R (R Z6190 u18 18) u82 82),Z2230,Z2230⟩,⟨(R u63 Z3234 63),Z7731,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4558 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1423,(R (R Z5325 u86 86) u124 124),Z1423,Z1423⟩,⟨(R u113 Z2525 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3432⟩,⟨⟨(R u15 Z731 15),(R (R Z4866 u36 36) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨Z158,Z3978,Z158,Z158⟩,⟨(R Z1070 u86 86),(R Z5072 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1984,(R Z5785 u36 36),Z1984,Z1984⟩,⟨Z3086,(R (R (R (R Z7274 u18 18) u82 82) u104 104) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),(R Z4302 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1310 u18 18),(R (R Z5224 u84 84) u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2301,(R (R Z6212 u18 18) u82 82),Z2301,Z2301⟩,(R u127 Z3257 127)⟩,⟨⟨Z590,Z4674,Z590,Z590⟩,⟨Z1481,(R (R Z5352 u86 86) u96 96),Z1481,Z1481⟩,⟨(R u49 Z2543 49),(R Z6889 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3514⟩,⟨⟨(R u79 Z752 79),(R (R Z4926 u84 84) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5550 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2820 63),(R (R Z7194 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4969 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1798,(R Z5660 u96 96),Z1798,Z1798⟩,⟨(R u88 Z2892 88),(R (R Z7229 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z200 1),Z4090,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z5113 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5869 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3162 127),(R Z7430 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4415 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R (R Z5267 u84 84) u96 96),Z1382,Z1382⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6552 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z658 79),Z4764,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R (R Z5381 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u113 Z2634 113),(R Z6987 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5015 u36 36),Z943,Z943⟩,⟨(R Z1867 u104 104),(R (R Z5716 u36 36) u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7245 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,(R (R Z4190 u84 84) u86 86),Z258,Z258⟩,⟨Z1259,(R Z5147 u96 96),Z1259,Z1259⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R Z6164 u74 74) u118 118),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z3199,(R Z7674 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R Z482 u42 42),Z4498,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1403,(R Z5304 u84 84),Z1403,Z1403⟩,⟨Z2479,(R Z6703 u118 118),Z2479,Z2479⟩,Z3372⟩,⟨⟨Z697,(R Z4816 u36 36),Z697,Z697⟩,⟨Z1545,(R (R Z5415 u86 86) u124 124),Z1545,Z1545⟩,⟨(R Z2696 u84 84),(R (R (R Z7052 u18 18) u74 74) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨(R u102 Z1957 102),(R Z5767 u36 36),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3018,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),(R Z4254 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R (R Z6195 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z7826 u104 104) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4574 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R Z5329 u86 86) u96 96),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u113 Z2529 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u15 Z737 15),(R Z4899 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R (R Z5532 u36 36) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2766,(R (R Z7180 u18 18) u82 82),Z2766,Z2766⟩,Z3680⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3994,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1075,(R Z5076 u86 86),Z1075,Z1075⟩,⟨Z2003,Z5823,Z2003,Z2003⟩,⟨Z3093,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z349,Z4314,Z349,Z349⟩,⟨Z1327,(R (R Z5233 u84 84) u124 124),Z1327,Z1327⟩,⟨Z2318,(R (R (R Z6219 u18 18) u82 82) u110 110),Z2318,Z2318⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z612 u74 74),Z4694,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1491,(R Z5360 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R (R Z6902 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R u79 Z757 79),(R Z4933 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5575 u124 124),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u127 Z2837 127),(R (R Z7199 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4981 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5668 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2920 49),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4114 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R Z5127 u96 96),Z1171,Z1171⟩,⟨(R u106 Z2110 106),(R (R Z5961 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3166 127),(R Z7638 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4430 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R (R Z5273 u36 36) u84 84),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨Z671,(R (R Z4774 u36 36) u84 84),Z671,Z671⟩,⟨Z1512,(R Z5396 u86 86),Z1512,Z1512⟩,⟨Z2647,(R (R (R Z7037 u18 18) u74 74) u82 82),Z2647,Z2647⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R (R Z5019 u36 36) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z5738 u96 96),Z1871,Z1871⟩,⟨Z2980,(R (R Z7249 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨(R Z271 u38 38),(R Z4206 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1264,(R Z5153 u36 36),Z1264,Z1264⟩,⟨Z2193,(R (R Z6173 u18 18) u82 82),Z2193,Z2193⟩,⟨Z3216,(R (R Z7714 u104 104) u110 110),Z3216,Z3216⟩⟩,⟨⟨Z512,(R (R Z4514 u36 36) u96 96),Z512,Z512⟩,⟨Z1407,(R (R Z5308 u84 84) u124 124),Z1407,Z1407⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6748 u18 18) u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3394⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z4849 u36 36) u96 96),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5429 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2700,(R (R Z7121 u74 74) u104 104),Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1045,(R Z5060 u84 84),Z1045,Z1045⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z5777 u36 36) u124 124),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u127 Z3056 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4270 u86 86) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1292,(R (R Z5204 u84 84) u86 86),Z1292,Z1292⟩,⟨Z2249,(R (R Z6200 u18 18) u82 82),Z2249,Z2249⟩,⟨(R u127 Z3249 127),(R Z7831 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z574,(R (R Z4582 u36 36) u124 124),Z574,Z574⟩,⟨Z1452,(R (R Z5338 u86 86) u124 124),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6822 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3464⟩,⟨⟨(R u79 Z744 79),Z4915,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5540 u96 96) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2776 u38 38),(R (R Z7185 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3689⟩⟩,⟨⟨⟨Z176,(R Z4010 u36 36),Z176,Z176⟩,⟨Z1096,(R Z5082 u86 86),Z1096,Z1096⟩,⟨(R Z2025 u104 104),Z5827,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3097,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3097,Z3097⟩⟩,⟨⟨Z371,Z4338,Z371,Z371⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5244 u84 84),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2339,(R (R Z6224 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z616 u108 108),Z4718,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1495,(R (R Z5365 u86 86) u96 96),Z1495,Z1495⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6907 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3531⟩,⟨⟨(R u15 Z762 15),(R Z4937 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1753 106),(R Z5586 u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2847 127),(R (R Z7216 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z4944 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z5613 u36 36),Z1765,Z1765⟩,⟨Z2859,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z188 u84 84),(R Z4054 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1141,(R Z5087 u86 86),Z1141,Z1141⟩,⟨Z2039,Z5832,Z2039,Z2039⟩,⟨(R u63 Z3128 63),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z380,Z4366,Z380,Z380⟩,⟨Z1369,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1369,Z1369⟩,⟨(R Z2345 u110 110),(R (R Z6231 u18 18) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z634 15),Z4745,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,(R (R Z5372 u86 86) u96 96),Z1501,Z1501⟩,⟨(R u49 Z2610 49),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5004 u96 96),Z917,Z917⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5136 u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,(R (R Z6036 u18 18) u82 82),Z2122,Z2122⟩,⟨Z3188,(R Z7648 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z452 65),(R Z4462 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R Z5289 u84 84),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6640 u104 104) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨Z689,(R Z4783 u84 84),Z689,Z689⟩,⟨Z1517,(R Z5408 u86 86),Z1517,Z1517⟩,⟨(R Z2670 u36 36),(R (R (R Z7043 u18 18) u74 74) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5034 u124 124),Z978,Z978⟩,⟨(R u102 Z1901 102),(R (R Z5748 u96 96) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2991 u42 42),(R (R Z7254 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4234 u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1273,Z5167,Z1273,Z1273⟩,⟨Z2212,(R (R Z6186 u18 18) u82 82),Z2212,Z2212⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7726 u108 108),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4542 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1412,(R (R Z5316 u86 86) u96 96),Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨(R u15 Z726 15),(R Z4863 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5509,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R (R (R Z7168 u74 74) u110 110) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩⟩,⟨⟨⟨Z147,(R Z3931 u96 96),Z147,Z147⟩,⟨Z1064,(R Z5069 u84 84),Z1064,Z1064⟩,⟨Z1980,(R Z5782 u36 36),Z1980,Z1980⟩,⟨(R Z3068 u124 124),(R (R Z7271 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4294 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1301,(R Z5218 u84 84),Z1301,Z1301⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R (R Z6207 u18 18) u82 82) u104 104),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨Z586,Z4636,Z586,Z586⟩,⟨Z1478,(R Z5349 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3506⟩,⟨⟨(R u79 Z749 79),(R (R Z4921 u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),(R (R Z7191 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R (R Z4950 u86 86) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),(R (R Z5653 u36 36) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2881 u24 24),(R (R Z7226 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z193 u84 84),Z4070,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1154 u24 24),Z5103,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5856,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3152 127),(R Z7341 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4406,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1376,(R (R Z5264 u84 84) u96 96),Z1376,Z1376⟩,⟨Z2358,(R Z6476 u108 108),Z2358,Z2358⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z648 79),(R Z4752 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z5378 u36 36) u86 86),Z1505,Z1505⟩,⟨(R u113 Z2624 113),Z6971,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z937,(R (R Z5010 u96 96) u124 124),Z937,Z937⟩,⟨Z1860,(R (R Z5713 u36 36) u96 96),Z1860,Z1860⟩,⟨(R u113 Z2953 113),(R (R Z7242 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4174,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z5144 u96 96),Z1235,Z1235⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R Z6104 u18 18) u74 74) u82 82),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨Z3195,(R Z7670 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z473,Z4482,Z473,Z473⟩,⟨Z1400,(R Z5299 u84 84),Z1400,Z1400⟩,⟨Z2472,Z6670,Z2472,Z2472⟩,Z3353⟩,⟨⟨Z693,(R Z4796 u86 86),Z693,Z693⟩,⟨Z1532,(R Z5412 u86 86),Z1532,Z1532⟩,⟨Z2685,(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),Z2685,Z2685⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5050,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1911,(R Z5764 u36 36),Z1911,Z1911⟩,⟨(R u106 Z3010 106),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4242 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1283,(R (R Z5194 u84 84) u86 86),Z1283,Z1283⟩,⟨Z2235,(R (R Z6192 u18 18) u82 82),Z2235,Z2235⟩,⟨(R u63 Z3235 63),(R (R Z7752 u104 104) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4565 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5326 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3433⟩,⟨⟨(R u15 Z732 15),(R Z4867 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5521 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3982 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1071 u86 86),(R Z5073 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1999,(R (R Z5786 u36 36) u124 124),Z1999,Z1999⟩,⟨Z3087,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4306 u86 86) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1315,(R (R Z5225 u36 36) u84 84),Z1315,Z1315⟩,⟨Z2314,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2314,Z2314⟩,(R u127 Z3258 127)⟩,⟨⟨Z591,Z4676,Z591,Z591⟩,⟨Z1482,(R (R Z5353 u36 36) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2544 49),(R (R Z6894 u74 74) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3515⟩,⟨⟨(R u79 Z753 79),(R (R Z4927 u36 36) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5564 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u96 96),Z4975,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1799,(R (R Z5661 u96 96) u124 124),Z1799,Z1799⟩,⟨(R u88 Z2903 88),(R (R Z7230 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z201 1),Z4098,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),Z5114,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨(R u127 Z3163 127),(R Z7442 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4416 u124 124),Z406,Z406⟩,⟨Z1383,(R (R Z5269 u36 36) u84 84),Z1383,Z1383⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u79 Z659 79),(R (R Z4768 u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,(R Z5393 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2635 113),(R Z6988 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z5016 u36 36),Z960,Z960⟩,⟨(R Z1868 u108 108),(R Z5726 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2965,(R (R (R Z7246 u18 18) u82 82) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z261,(R Z4194 u84 84),Z261,Z261⟩,⟨Z1260,(R Z5149 u36 36),Z1260,Z1260⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R Z6168 u74 74),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨Z3200,(R Z7679 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z483 u42 42),Z4502,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1404,(R (R Z5305 u84 84) u124 124),Z1404,Z1404⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R Z6714 u18 18) u82 82),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3378⟩,⟨⟨Z705,(R Z4824 u124 124),Z705,Z705⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5416 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7107 u74 74),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R Z5054 u124 124),Z1026,Z1026⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5774 u36 36),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u63 Z3024 63),(R (R Z7262 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4258 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1288,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1288,Z1288⟩,⟨(R Z2240 u108 108),(R (R Z6196 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3242 63),(R (R (R Z7828 u104 104) u110 110) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z565,(R Z4577 u36 36),Z565,Z565⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5330 u36 36) u86 86),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2530 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R Z4905 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5534 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2768,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2768,Z2768⟩,Z3684⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3998,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1084,(R (R Z5077 u86 86) u96 96),Z1084,Z1084⟩,⟨Z2015,Z5824,Z2015,Z2015⟩,⟨Z3094,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z353,Z4322,Z353,Z353⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5234 u84 84),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2319,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2319,Z2319⟩,(R u127 Z3262 127)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4696,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1492,(R (R Z5361 u86 86) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3525⟩,⟨⟨(R u15 Z759 15),(R Z4934 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1750 102),(R Z5579 u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4989 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,(R Z5669 u36 36),Z1812,Z1812⟩,⟨(R u49 Z2921 49),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4122 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R Z5128 u36 36),Z1181,Z1181⟩,⟨(R u106 Z2112 106),(R (R Z5962 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3175,(R Z7639 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),Z4438,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5274 u36 36) u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6612 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3321⟩,⟨⟨Z676,(R Z4776 u84 84),Z676,Z676⟩,⟨Z1513,(R Z5404 u86 86),Z1513,Z1513⟩,⟨Z2652,(R (R (R Z7038 u18 18) u74 74) u82 82),Z2652,Z2652⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3847,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z965 u84 84),(R Z5020 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5739 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2987,(R (R (R Z7250 u18 18) u82 82) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4210 u84 84) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1265,(R Z5154 u36 36),Z1265,Z1265⟩,⟨Z2197,(R (R Z6174 u18 18) u82 82),Z2197,Z2197⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7716 u104 104) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4522 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1408,(R Z5309 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2509 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4855 u96 96),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5454 u36 36) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2701 49),(R (R Z7123 u74 74) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1046,(R (R Z5062 u84 84) u96 96),Z1046,Z1046⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5778 u36 36),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u127 Z3057 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4274 u36 36) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1294,(R (R Z5205 u84 84) u86 86),Z1294,Z1294⟩,⟨Z2252,(R (R Z6202 u18 18) u82 82),Z2252,Z2252⟩,⟨(R u127 Z3250 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4586 u36 36),Z579,Z579⟩,⟨Z1455,(R Z5339 u86 86),Z1455,Z1455⟩,⟨(R u113 Z2534 113),(R Z6824 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R u79 Z745 79),Z4916,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2777 u38 38),(R (R (R Z7186 u18 18) u82 82) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3690⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5083 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),Z5828,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3124,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),Z4350,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R (R Z5245 u84 84) u124 124),Z1341,Z1341⟩,⟨Z2341,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2341,Z2341⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4726,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1496,(R (R Z5367 u86 86) u96 96),Z1496,Z1496⟩,⟨Z2594,(R (R Z6908 u18 18) u82 82),Z2594,Z2594⟩,Z3533⟩,⟨⟨(R u15 Z763 15),(R Z4938 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5587 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2849 127),(R (R Z7217 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),(R Z4946 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),(R Z5614 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,(R (R (R Z7223 u18 18) u82 82) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R Z190 u84 84),(R Z4058 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1142,(R Z5091 u96 96),Z1142,Z1142⟩,⟨Z2040,Z5853,Z2040,Z2040⟩,⟨(R u63 Z3136 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4370,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R (R Z5260 u84 84) u96 96),Z1370,Z1370⟩,⟨Z2347,(R (R Z6232 u18 18) u82 82),Z2347,Z2347⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z645 79),Z4747,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R (R Z5374 u36 36) u86 86),Z1502,Z1502⟩,⟨(R u113 Z2621 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R Z5006 u96 96),Z922,Z922⟩,⟨Z1847,(R (R Z5709 u36 36) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2946 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4146 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5137,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2135,(R Z6084 u108 108),Z2135,Z2135⟩,⟨Z3191,(R Z7655 u108 108),Z3191,Z3191⟩⟩,⟨⟨(R Z455 u74 74),Z4466,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1396,(R (R Z5290 u84 84) u124 124),Z1396,Z1396⟩,⟨Z2454,(R Z6656 u108 108),Z2454,Z2454⟩,Z3328⟩,⟨⟨Z690,(R (R Z4789 u36 36) u86 86),Z690,Z690⟩,⟨Z1518,(R Z5409 u86 86),Z1518,Z1518⟩,⟨(R Z2672 u36 36),(R (R (R Z7044 u18 18) u74 74) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z5042,Z979,Z979⟩,⟨(R u102 Z1905 102),(R (R Z5750 u96 96) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u106 Z2997 106),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z284,(R Z4237 u84 84),Z284,Z284⟩,⟨Z1274,Z5178,Z1274,Z1274⟩,⟨Z2214,(R (R Z6188 u18 18) u82 82),Z2214,Z2214⟩,⟨(R u63 Z3232 63),(R (R Z7728 u110 110) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4546 u96 96) u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,(R (R Z5317 u36 36) u86 86),Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3418⟩,⟨⟨(R u15 Z727 15),(R Z4864 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩⟩,⟨⟨⟨Z149,Z3955,Z149,Z149⟩,⟨Z1065,(R Z5070 u84 84),Z1065,Z1065⟩,⟨Z1981,(R Z5783 u36 36),Z1981,Z1981⟩,⟨Z3079,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z335 79),(R Z4298 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,(R Z5222 u84 84),Z1304,Z1304⟩,⟨Z2295,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2295,Z2295⟩,(R u127 Z3255 127)⟩,⟨⟨Z588,(R Z4642 u124 124),Z588,Z588⟩,⟨Z1479,(R (R Z5350 u86 86) u124 124),Z1479,Z1479⟩,⟨Z2541,(R (R Z6876 u108 108) u118 118),Z2541,Z2541⟩,Z3508⟩,⟨⟨(R u79 Z750 79),(R Z4923 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5548 u36 36),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R (R Z7192 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R Z4951 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1796,(R Z5655 u96 96),Z1796,Z1796⟩,⟨(R Z2883 u24 24),(R (R Z7227 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z194,Z4074,Z194,Z194⟩,⟨(R u88 Z1156 88),(R Z5104 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5863,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3153 127),(R Z7348 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4413 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,(R (R Z5265 u84 84) u96 96),Z1377,Z1377⟩,⟨Z2364,(R Z6518 u110 110),Z2364,Z2364⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z656 79),(R Z4757 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5379 u36 36) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2632 113),(R Z6978 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R Z5011 u96 96),Z940,Z940⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5714 u36 36) u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z4178,Z244,Z244⟩,⟨Z1236,(R Z5145 u96 96),Z1236,Z1236⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R Z6144 u74 74) u104 104),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨Z3196,(R (R Z7671 u104 104) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z480,Z4490,Z480,Z480⟩,⟨Z1401,(R (R Z5301 u84 84) u124 124),Z1401,Z1401⟩,⟨Z2477,(R (R Z6676 u108 108) u110 110),Z2477,Z2477⟩,Z3357⟩,⟨⟨Z694,(R (R Z4797 u86 86) u124 124),Z694,Z694⟩,⟨Z1533,(R (R Z5413 u86 86) u124 124),Z1533,Z1533⟩,⟨(R Z2694 u124 124),(R (R (R Z7050 u18 18) u74 74) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5051,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1917,(R Z5765 u36 36),Z1917,Z1917⟩,⟨(R u106 Z3011 106),(R (R Z7259 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4246 u84 84) u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1285,(R (R Z5195 u84 84) u86 86),Z1285,Z1285⟩,⟨(R Z2236 u108 108),(R (R Z6193 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7753 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4566 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5327 u86 86),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3434⟩,⟨⟨(R u15 Z734 15),Z4890,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z5530 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2750 u118 118),(R (R Z7178 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3986 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1072 u86 86),(R Z5074 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2001,(R Z5787 u36 36),Z2001,Z2001⟩,⟨Z3088,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4308 u86 86) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1318,(R Z5227 u84 84),Z1318,Z1318⟩,⟨Z2316,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2316,Z2316⟩,(R u127 Z3259 127)⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨Z1483,(R Z5355 u86 86),Z1483,Z1483⟩,⟨(R u49 Z2546 49),(R (R Z6896 u74 74) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u79 Z754 79),(R Z4929 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5572,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2829,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2829,Z2829⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z4977 u124 124),Z811,Z811⟩,⟨Z1800,(R Z5662 u96 96),Z1800,Z1800⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7231 u18 18) u82 82) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R Z5116 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),(R Z5871 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7574 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5271 u36 36) u84 84),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R Z4770 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z5394 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R (R Z7018 u104 104) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z5017 u36 36),Z961,Z961⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5727 u96 96),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2966,(R (R Z7247 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨Z268,(R Z4198 u84 84),Z268,Z268⟩,⟨Z1261,(R Z5151 u36 36),Z1261,Z1261⟩,⟨Z2189,(R (R Z6170 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3201,(R (R Z7683 u110 110) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R Z484 u42 42),(R Z4506 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1405,(R Z5306 u84 84),Z1405,Z1405⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z6731 u18 18) u74 74) u82 82),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3380⟩,⟨⟨Z711,(R Z4828 u36 36),Z711,Z711⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5417 u86 86) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7114 u74 74) u110 110),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,(R (R Z5057 u84 84) u86 86),Z1027,Z1027⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5775 u36 36),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u63 Z3025 63),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4262 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1289,(R (R Z5200 u84 84) u86 86),Z1289,Z1289⟩,⟨Z2241,(R (R Z6198 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R (R Z7829 u104 104) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,(R Z4578 u36 36),Z567,Z567⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5335 u86 86),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2531 113),Z6767,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R Z4910 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2771,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2771,Z2771⟩,Z3686⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,⟨Z1085,(R (R Z5078 u36 36) u86 86),Z1085,Z1085⟩,⟨Z2016,Z5825,Z2016,Z2016⟩,⟨Z3095,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),Z3095,Z3095⟩⟩,⟨⟨Z357,(R Z4326 u96 96),Z357,Z357⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5236 u84 84) u96 96),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2321,(R (R Z6222 u18 18) u82 82),Z2321,Z2321⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4710,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1493,(R Z5362 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3527⟩,⟨⟨(R u15 Z760 15),(R (R Z4935 u84 84) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1751 102),(R Z5582 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u127 Z2841 127),(R (R Z7201 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4991 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z5671 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2929 49),(R (R Z7235 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4126 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),Z5130,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2113 106),(R (R Z5964 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3177,Z7640,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),Z4446,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6616 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3323⟩,⟨⟨Z677,(R Z4780 u84 84),Z677,Z677⟩,⟨Z1514,(R Z5405 u86 86),Z1514,Z1514⟩,⟨Z2662,(R (R (R Z7040 u18 18) u74 74) u82 82),Z2662,Z2662⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R Z966 u84 84),Z5030,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),(R (R Z5741 u96 96) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2988 u42 42),(R (R Z7251 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4214 u36 36) u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1267,(R (R Z5155 u36 36) u124 124),Z1267,Z1267⟩,⟨Z2198,(R (R Z6176 u18 18) u82 82),Z2198,Z2198⟩,⟨(R Z3225 u118 118),(R Z7717 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4530 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1409,(R (R Z5310 u84 84) u124 124),Z1409,Z1409⟩,⟨(R u49 Z2510 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R Z721 u110 110),(R (R Z4857 u96 96) u124 124),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5469 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R (R (R Z7154 u74 74) u104 104) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1048,(R (R Z5063 u36 36) u84 84),Z1048,Z1048⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5779 u36 36),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u127 Z3061 127),(R (R (R Z7268 u18 18) u82 82) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4276 u36 36) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1295,Z1295⟩,⟨Z2261,(R (R Z6204 u18 18) u82 82),Z2261,Z2261⟩,⟨(R u127 Z3251 127),(R (R Z7851 u110 110) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z580,Z4626,Z580,Z580⟩,⟨Z1465,(R (R Z5341 u86 86) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R Z6827 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u79 Z746 79),Z4917,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5543 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u38 38),(R (R Z7187 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3691⟩⟩,⟨⟨⟨Z180,Z4034,Z180,Z180⟩,⟨(R Z1100 u24 24),(R Z5084 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2028 u104 104),Z5829,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3125 63),(R (R (R Z7287 u18 18) u82 82) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4354,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1355,(R (R Z5248 u36 36) u84 84),Z1355,Z1355⟩,⟨(R Z2342 u110 110),(R (R (R Z6227 u18 18) u82 82) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3267 63)⟩,⟨⟨Z618,(R Z4734 u84 84),Z618,Z618⟩,⟨Z1497,(R (R Z5369 u86 86) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2595 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u15 Z764 15),(R Z4939 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5598 u36 36) u96 96),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2850 127),(R (R Z7218 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33790 ok33790)
