import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s14853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 122606687322150) (lf 90117) (lf 90117)) (lf 103916265447589) (lf 16175194319) (lf 8264843985735028801552)) (node (node (lf 5301985295) (lf 1044909887589253128) (lf 5301985295) (lf 5301985295)) (lf 11806492703664705601568) (lf 68727329366109) (lf 112163609083932)) (node (node (lf 14698111123) (lf 8560090981101837107236) (lf 14698111123) (lf 14698111123)) (lf 14430036119) (lf 3408159) (lf 15034024032)) (node (lf 125356406513826) (lf 1990891) (lf 3285391) (lf 1080977173957705806))) (node (node (node (lf 2483101701) (lf 105015977803836) (lf 2483101701) (lf 2483101701)) (lf 136901614297241) (lf 16577880243) (lf 1117002668415320080)) (node (node (lf 10805715081) (lf 12348981260) (lf 10805715081) (lf 10805715081)) (lf 1035945575865450695) (lf 2105591) (lf 524328)) (node (node (lf 103364831715482) (lf 1044925280752042020) (lf 103364831715482) (lf 103364831715482)) (lf 16711950489) (lf 3359035) (lf 138553498501216)) (node (lf 57727112224777) (lf 7047274567) (lf 3408255) (lf 122606687084582))) (node (node (node (lf 13355786375) (lf 14966227036) (lf 13355786375) (lf 13355786375)) (lf 138001260109995) (lf 16577781975) (lf 13691453464)) (node (node (lf 5838675991) (lf 101167015542804) (lf 5838675991) (lf 5838675991)) (lf 12175328513094792527882) (lf 8658067521) (lf 131954818023464)) (node (node (lf 1237135) (lf 8560136020396645777450) (lf 1237135) (lf 1237135)) (lf 68725718605853) (lf 3162451) (lf 138551887888448)) (node (lf 16040452267) (lf 13282196222757368004648) (lf 1134996726765027356) (lf 105014500835348))) (node (node (node (lf 900803498022609030) (lf 738665111853760520) (lf 900803498022609030) (lf 900803498022609030)) (lf 139100906021045) (lf 8389615675) (lf 95667980976156)) (node (node (lf 1261025489527668744) (lf 103361878130708) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 6510206993) (lf 3285391) (lf 13691699254)) (node (node (lf 10805780625) (lf 12348915804) (lf 10805780625) (lf 10805780625)) (lf 6510321697) (lf 3440993) (lf 981902379933450326)) (node (lf 8929061901273753084066) (lf 7181262891) (lf 16644333688) (lf 891817740586237988)))) (node (node (node (node (lf 1106053) (lf 122606687518758) (lf 1106053) (lf 1106053)) (lf 11437512784544503578646) (lf 16040911055) (lf 13691387920)) (node (node (lf 13892722831) (lf 747687700647411724) (lf 13892722831) (lf 13892722831)) (lf 680003) (lf 114852675792889672658288700) (lf 1080973872201596956)) (node (node (lf 8043618171440365453450) (lf 1044936279626416164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1761481) (lf 3195173) (lf 13826097230)) (node (lf 1368103) (lf 7315726437) (lf 3252619) (lf 1080983771027472474))) (node (node (node (lf 11074084997) (lf 122608835002438) (lf 11074084997) (lf 11074084997)) (lf 136351858475160) (lf 66528306044981) (lf 1080976070419546128)) (node (node (lf 5570207763) (lf 7248510988) (lf 5570207763) (lf 5570207763)) (lf 1035945575865442438) (lf 2056439) (lf 14362001448)) (node (node (lf 270359) (lf 801732000922091558) (lf 270359) (lf 270359)) (lf 51133398278219) (lf 3408193) (lf 1008916279774150708)) (node (lf 102816082649227) (lf 16577798375) (lf 10939924496) (lf 1004393985495842824))) (node (node (node (lf 7305658333200028598407) (lf 738665108095467528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9224227824150620029082) (lf 70926621122665) (lf 900819991233216536)) (node (node (lf 10268893319) (lf 103366441533460) (lf 10268893319) (lf 10268893319)) (lf 113813212455051) (lf 8657969217) (lf 131955086458920)) (node (node (lf 2214830105) (lf 8560136024794692288562) (lf 2214830105) (lf 2214830105)) (lf 1567320846489067548) (lf 3359063) (lf 117661436018774)) (node (lf 16174669969) (lf 132506789388489) (lf 11678277678) (lf 122609103093780))) (node (node (node (lf 2885902347) (lf 747672311108517896) (lf 2885902347) (lf 2885902347)) (lf 138551150198940) (lf 16980599003) (lf 13691486236)) (node (node (lf 10805780617) (lf 7785381908) (lf 10805780617) (lf 10805780617)) (lf 184725470298128) (lf 3178765) (lf 13691732026)) (node (node (lf 352291) (lf 12348981356) (lf 352291) (lf 352291)) (lf 876645) (lf 3162467) (lf 1008926176720978010)) (node (lf 1482805) (lf 16846250155) (lf 1135009371618508858) (lf 122606553104420)))) (node (node (node (node (lf 1138823) (lf 122607492628530) (lf 1138823) (lf 1138823)) (lf 135802102669479) (lf 7584211049) (lf 109960826978320)) (node (node (lf 13892706439) (lf 101166210138124) (lf 13892706439) (lf 13892706439)) (lf 1876173) (lf 140754468946108) (lf 981896879422521372)) (node (node (lf 33537050976269) (lf 8560136017098110894116) (lf 33537050976269) (lf 33537050976269)) (lf 16711868569) (lf 3326245) (lf 16107798640)) (node (lf 819750800901554310) (lf 7315693605) (lf 3506553) (lf 1135030265090900064))) (node (node (node (lf 2617319431) (lf 14966030418) (lf 2617319431) (lf 2617319431)) (lf 67623924949035) (lf 2023543) (lf 8855401004873196158992)) (node (node (lf 97866870866067) (lf 1044925280483049492) (lf 97866870866067) (lf 97866870866067)) (lf 15638012103) (lf 2023663) (lf 16643981352)) (node (node (lf 1319067) (lf 101166210711590) (lf 1319067) (lf 1319067)) (lf 104576584825608357357895706) (lf 3547567) (lf 963880283634581558)) (node (lf 1053944578863022218) (lf 16040911015) (lf 963859940119330832) (lf 1044957718224109576))) (node (node (node (lf 84122371432583) (lf 74772964802568) (lf 84122371432583) (lf 84122371432583)) (lf 35738222026781) (lf 136905775456441) (lf 927851484602286104)) (node (node (lf 12282159239) (lf 127555697704980) (lf 12282159239) (lf 12282159239)) (lf 1053962173398212746) (lf 17249050849) (lf 13691633710)) (node (node (lf 4362346521) (lf 97864320385074) (lf 4362346521) (lf 4362346521)) (lf 778327) (lf 3440987) (lf 136353133691000)) (node (lf 1966224) (lf 1117020816129425608) (lf 1335360) (lf 7248535572))) (node (node (node (lf 13624369291) (lf 846777894142705672) (lf 13624369291) (lf 13624369291)) (lf 516151) (lf 16846250203) (lf 123155772080156)) (node (node (lf 3959660571) (lf 6936723459416915230756) (lf 3959660571) (lf 3959660571)) (lf 12470512453668972421186) (lf 3424531) (lf 14362001472)) (node (node (lf 1400995) (lf 103361341521980) (lf 1400995) (lf 1400995)) (lf 106994141370981130044981282) (lf 3211625) (lf 1080987069293920352)) (node (lf 29140480991253) (lf 1639378441600868458) (lf 123158725419104) (lf 1004400584578973734)))) (node (node (node (node (lf 1335435) (lf 127556168122472) (lf 1335435) (lf 1335435)) (lf 9076653869361651826838) (lf 17248952553) (lf 963880281084444688)) (node (node (lf 1140973577) (lf 103366441533452) (lf 1140973577) (lf 1140973577)) (lf 47834057990151) (lf 1007735) (lf 11677319208)) (node (node (lf 85837127663781805736280084) (lf 891802892347424804) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 2040009) (lf 3162419) (lf 138552827412566)) (node (lf 8486322024707295297670) (lf 1876133) (lf 3391869) (lf 9150548944137946316878))) (node (node (node (lf 4765048839) (lf 127558314950748) (lf 4765048839) (lf 4765048839)) (lf 138001394393267) (lf 16712130775) (lf 8264843990133075312664)) (node (node (lf 10182836929063844724740) (lf 91267250044948) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1646729) (lf 9445859000902036996286) (lf 13691846696)) (node (node (lf 1269911) (lf 1044926380263669798) (lf 1269911) (lf 1269911)) (lf 137453853434010) (lf 3244363) (lf 13691846720)) (node (lf 11142328850567594852366) (lf 9076870068535266164902) (lf 927831143637172248) (lf 14966030348))) (node (node (node (lf 110511187435657) (lf 74772964868104) (lf 110511187435657) (lf 110511187435657)) (lf 68723839311925) (lf 16712016057) (lf 1080973871933161496)) (node (node (lf 1253401) (lf 909830483788398612) (lf 1253401) (lf 1253401)) (lf 999912930287337614) (lf 3162371) (lf 123157382692916)) (node (node (lf 6510092321) (lf 1044938479991849020) (lf 6510092321) (lf 6510092321)) (lf 1827031) (lf 3293533) (lf 1008919579651211342)) (node (lf 100617462112403) (lf 7449976939) (lf 14362632278) (lf 860278799299035172))) (node (node (node (lf 1206980094170578948) (lf 101164197511176) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564847) (lf 2072701) (lf 900818891990007836)) (node (node (lf 10537361547) (lf 6936741473815424745508) (lf 10537361547) (lf 10537361547)) (lf 1761367) (lf 3490073) (lf 1671368)) (node (lf 10773348921001831055364) (lf 1876131) (lf 3244397) (lf 1135039060915486832)) (node (lf 64325524299813) (lf 7449927727) (lf 85771570872336) (lf 1004411579695415334))))) (node (node (node (node (node (lf 90119) (lf 105014501408806) (lf 90119) (lf 90119)) (lf 101167217918116) (lf 16175194287) (lf 9664004112)) (node (node (lf 9731956875) (lf 12348194828) (lf 9731956875) (lf 9731956875)) (lf 1441222253865320480) (lf 68727329366077) (lf 927851484870721564)) (node (node (lf 12550627467) (lf 801730901410463780) (lf 12550627467) (lf 12550627467)) (lf 16577650839) (lf 3490079) (lf 16107765872)) (node (lf 125355399856260) (lf 1925283) (lf 3178869) (lf 1008923977966157910))) (node (node (node (lf 1409392645) (lf 105015977869372) (lf 1409392645) (lf 1409392645)) (lf 136901614280857) (lf 16846315699) (lf 1135017066924834832)) (node (node (lf 87970662170760) (lf 1044938474622779404) (lf 87970662170760) (lf 87970662170760)) (lf 963883583378350214) (lf 2105583) (lf 1638440)) (node (node (lf 103364831715482) (lf 1044925281288912932) (lf 103364831715482) (lf 103364831715482)) (lf 16711753881) (lf 3391803) (lf 927851486078681134)) (node (lf 1400875) (lf 7047274535) (lf 3441023) (lf 122608834625599))) (node (node (node (lf 11208351879) (lf 127558314983528) (lf 11208351879) (lf 11208351879)) (lf 138001260109979) (lf 16577781943) (lf 123155503644696)) (node (node (lf 5838659603) (lf 846774590507466772) (lf 5838659603) (lf 5838659603)) (lf 12175328519691862294538) (lf 8658034785) (lf 138551887888424)) (node (node (lf 1564823) (lf 846777896961278002) (lf 1564823) (lf 1564823)) (lf 68725987057693) (lf 3195219) (lf 117661435084864)) (node (lf 11745419407) (lf 136905372803303) (lf 1335336) (lf 122606686879764))) (node (node (node (lf 900803498022609028) (lf 738665112927502344) (lf 900803498022609028) (lf 900803498022609028)) (lf 139100905971869) (lf 8255135803) (lf 98966515908636)) (node (node (lf 101715094462601) (lf 108859436351508) (lf 101715094462601) (lf 101715094462601)) (lf 7583948817) (lf 3293443) (lf 123157516910646)) (node (node (lf 15100813457) (lf 12348981340) (lf 15100813457) (lf 15100813457)) (lf 12987084341976450695200) (lf 3490145) (lf 1008923977697722454)) (node (lf 8929043885775664726162) (lf 16040943819) (lf 16912769148) (lf 1004411579561197604)))) (node (node (node (node (lf 1138821) (lf 122606955757610) (lf 1138821) (lf 1138821)) (lf 11437512784544503480342) (lf 16040911023) (lf 123154966773776)) (node (node (lf 11745222795) (lf 101166075904012) (lf 11745222795) (lf 11745222795)) (lf 1679561) (lf 114852675792889672121417788) (lf 1117002669220626460)) (node (node (lf 1286173) (lf 101166076493860) (lf 1286173) (lf 1286173)) (lf 2040023) (lf 3227941) (lf 14362968150)) (node (lf 30239724216359) (lf 7852597349) (lf 3375481) (lf 1117012568046501978))) (node (node (node (lf 1122437) (lf 122609103241290) (lf 1122437) (lf 1122437)) (lf 136351858458776) (lf 13724936103172250681444) (lf 7896134284241535614992)) (node (node (lf 82814444134824463330082835) (lf 801730896981164052) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1646791) (lf 2056431) (lf 14630469672)) (node (node (lf 778273) (lf 846777896155971622) (lf 778273) (lf 778273)) (lf 67626206978131) (lf 3440961) (lf 1080973873812209716)) (node (lf 837765199679471754) (lf 15638257863) (lf 819744752043212816) (lf 105015709597704))) (node (node (node (lf 1122313) (lf 747672307484426248) (lf 1122313) (lf 1122313)) (lf 9224227824150619963546) (lf 1693423836756623476) (lf 109961363849240)) (node (node (lf 12282175639) (lf 108863999754260) (lf 12282175639) (lf 12282175639)) (lf 120410282221707) (lf 8657838145) (lf 1008919572671741992)) (node (node (lf 2214830097) (lf 846774594265645106) (lf 2214830097) (lf 2214830097)) (lf 1826911) (lf 3424599) (lf 119860459274330)) (node (lf 1425552) (lf 136905372803273) (lf 12080930868) (lf 14965948436))) (node (node (node (lf 5033517067) (lf 747672312182259720) (lf 5033517067) (lf 5033517067)) (lf 138551150149788) (lf 16980598971) (lf 113260167282716)) (node (node (lf 12416458905) (lf 127551134302228) (lf 12416458905) (lf 12416458905)) (lf 1513271053890732048) (lf 3244301) (lf 1638464)) (node (node (lf 417827) (lf 8560181066288524214332) (lf 417827) (lf 417827)) (lf 876647) (lf 3228003) (lf 1080983770759037018)) (node (lf 33538661834789) (lf 15772246187) (lf 113260637044800) (lf 105014367191076)))) (node (node (node (node (lf 1204359) (lf 105015978426428) (lf 1204359) (lf 1204359)) (lf 135801968418983) (lf 7584194665) (lf 1008885487811166224)) (node (node (lf 13892968591) (lf 1044926379994693644) (lf 13892968591) (lf 13892968591)) (lf 1679493) (lf 16980590780) (lf 1008918477186793500)) (node (node (lf 51129237020685) (lf 846766897684250660) (lf 51129237020685) (lf 51129237020685)) (lf 1843401) (lf 3162407) (lf 16644669560)) (node (lf 1035927981531652258) (lf 7852564517) (lf 3539321) (lf 1135043459230433400))) (node (node (node (lf 4764803079) (lf 127558314950738) (lf 4764803079) (lf 4764803079)) (lf 94905178124558541550665754) (lf 8121147479) (lf 85772107743256)) (node (node (lf 29139004497941) (lf 90167738400788) (lf 29139004497941) (lf 29139004497941)) (lf 13490512009) (lf 2023615) (lf 16912449576)) (node (node (lf 1319063) (lf 101166210777126) (lf 1319063) (lf 1319063)) (lf 138003407790235) (lf 3162439) (lf 1008916279908368438)) (node (lf 1433647) (lf 16577781959) (lf 1008895936393117712) (lf 14965440524))) (node (node (node (lf 110510650499207) (lf 1044909887320064008) (lf 110510650499207) (lf 110510650499207)) (lf 68723839311931) (lf 16712130745) (lf 963880281621315608)) (node (node (lf 14429642887) (lf 12348915732) (lf 14429642887) (lf 14429642887)) (lf 1679562) (lf 17249018097) (lf 123156980039726)) (node (node (lf 6509830169) (lf 891816092660973628) (lf 6509830169) (lf 6509830169)) (lf 778319) (lf 3490139) (lf 138552156946556)) (node (lf 32439150206995) (lf 1117024664621465800) (lf 1638563) (lf 14966161428))) (node (node (node (lf 13624500363) (lf 101164197314568) (lf 13624500363) (lf 13624500363)) (lf 516143) (lf 16846250171) (lf 131951865233436)) (node (node (lf 6107144219) (lf 7305658340891777351716) (lf 6107144219) (lf 6107144219)) (lf 12470404365078690807826) (lf 3277077) (lf 15033172032)) (node (node (lf 1466531) (lf 103361878392892) (lf 1466531) (lf 1466531)) (lf 1892581) (lf 3309929) (lf 1117015866312949856)) (node (lf 64324987412517) (lf 1639378441399517284) (lf 131954818441328) (lf 105015709843494)))) (node (node (node (node (lf 729663413244969092) (lf 1004411581171810364) (lf 729663413244969092) (lf 729663413244969092)) (lf 9076653868811560468630) (lf 140753663541480) (lf 981894679593959440)) (node (node (lf 1140957193) (lf 12348784652) (lf 1140957193) (lf 1140957193)) (lf 12027736546106338197510) (lf 974943) (lf 12080021544)) (node (node (lf 85837127663781805736280076) (lf 891802893421166628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1646745) (lf 3359031) (lf 123159932829786)) (node (lf 22542605918217) (lf 1892455) (lf 3416479) (lf 9298122896727891165262))) (node (node (node (lf 9597689991) (lf 7248535644) (lf 9597689991) (lf 9597689991)) (lf 103916399583387) (lf 16712130743) (lf 10200875032)) (node (node (lf 10182836931262867980292) (lf 101166478606356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 15638012041) (lf 8658067577) (lf 113263120072744)) (node (node (lf 1269903) (lf 801734199945347114) (lf 1269903) (lf 1269903)) (lf 1126021967331803290) (lf 3211601) (lf 113263120072768)) (node (lf 11142328850567594819598) (lf 1908841) (lf 10940022812) (lf 127558314950668))) (node (node (node (lf 684626317392527492) (lf 74774575480840) (lf 684626317392527492) (lf 684626317392527492)) (lf 68723839311901) (lf 1153058410315186360) (lf 1135017067461705752)) (node (node (lf 1261025489527685140) (lf 103360267517972) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1071978770998050958) (lf 3187075) (lf 138550545711156)) (node (node (lf 10805813401) (lf 103366441926716) (lf 10805813401) (lf 10805813401)) (lf 1827023) (lf 3318163) (lf 1080977173689270350)) (node (lf 133602945179827) (lf 8255283307) (lf 14631067738) (lf 1004393987374891044))) (node (node (node (lf 1206980094371930116) (lf 846751502910849032) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1441187619047702560) (lf 68727732084845) (lf 918836589034422300)) (node (node (lf 12550643867) (lf 7305676355290286866468) (lf 12550643867) (lf 12550643867)) (lf 12618104422856248672278) (lf 3391773) (lf 13826064462)) (node (lf 88255274414891845003001860) (lf 1925351) (lf 3260781) (lf 1135043458961997944)) (node (lf 64325524299797) (lf 7449731119) (lf 702640711002193936) (lf 1004413778718703654))))) (node (node (node (node (node (lf 155659) (lf 122606687453222) (lf 155659) (lf 155659)) (lf 103366241173668) (lf 16040943823) (lf 109960826781712)) (node (node (lf 9731956871) (lf 103358119706636) (lf 9731956871) (lf 9731956871)) (lf 581699) (lf 68727329235005) (lf 981894680399265820)) (node (node (lf 14698111115) (lf 846777896021753892) (lf 14698111115) (lf 14698111115)) (lf 1108007568553853078) (lf 3522847) (lf 16644636792)) (node (lf 1026919682161262724) (lf 1990819) (lf 3277173) (lf 1117010369023246422))) (node (node (node (lf 2483134469) (lf 122608834723910) (lf 2483134469) (lf 2483134469)) (lf 101717040857240) (lf 137455464243378) (lf 927853683088670736)) (node (node (lf 1204243) (lf 103361341259788) (lf 1204243) (lf 1204243)) (lf 1035941177416278150) (lf 2105567) (lf 1671208)) (node (node (lf 12617752730) (lf 6936741474914936373286) (lf 12617752730) (lf 12617752730)) (lf 1117015867253129368) (lf 3350935) (lf 109963242897460)) (node (lf 10994736874783047434250) (lf 7986798663) (lf 3506559) (lf 14966030399))) (node (node (node (lf 11208417415) (lf 127558315049064) (lf 11208417415) (lf 11208417415)) (lf 7010609527555859234970) (lf 16577650871) (lf 138548666662936)) (node (node (lf 5838921751) (lf 1044932977064558612) (lf 5838921751) (lf 5838921751)) (lf 120410416455883) (lf 8658034753) (lf 113263388508200)) (node (node (lf 1826959) (lf 101167015886898) (lf 1826959) (lf 1826959)) (lf 1567320846489067610) (lf 3227987) (lf 963883575726948416)) (node (lf 16040452263) (lf 132506789404873) (lf 113260637044776) (lf 122606955347988))) (node (node (node (lf 2885787659) (lf 828753600028393480) (lf 2885787659) (lf 2885787659)) (lf 103916332548252) (lf 16980599027) (lf 10469507100)) (node (node (lf 10268893321) (lf 111058459639828) (lf 10268893321) (lf 10268893321)) (lf 7584096273) (lf 3211529) (lf 12482773050)) (node (node (lf 303139) (lf 127555697737832) (lf 303139) (lf 303139)) (lf 140752589668512) (lf 3514795) (lf 1080981571735781462)) (node (lf 8929061900174174208146) (lf 16040943787) (lf 927841589735833654) (lf 105014366978084)))) (node (node (node (node (lf 1204357) (lf 1044957720505810986) (lf 1204357) (lf 1204357)) (lf 101717107957927) (lf 16040714415) (lf 900818891184701456)) (node (node (lf 13892706443) (lf 846766893925957644) (lf 13892706443) (lf 13892706443)) (lf 1876169) (lf 17181942010) (lf 1135017067730141212)) (node (node (lf 15944730714125) (lf 101166076559396) (lf 15944730714125) (lf 15944730714125)) (lf 1761433) (lf 3260709) (lf 14631403610)) (node (lf 88859811084653856798556166) (lf 7047258149) (lf 3424633) (lf 1135026966556016730))) (node (node (node (lf 1351813) (lf 1044957722653294666) (lf 1351813) (lf 1351813)) (lf 1531963) (lf 13724918087124272316468) (lf 8043708236831480463376)) (node (node (lf 12013723795) (lf 101166075904020) (lf 12013723795) (lf 12013723795)) (lf 15638012103) (lf 2056415) (lf 15033172008)) (node (node (lf 221207) (lf 101166210580518) (lf 221207) (lf 221207)) (lf 51133398278171) (lf 3506497) (lf 1135017069340753972)) (node (lf 1053944579064422562) (lf 15638257831) (lf 89619861864464) (lf 1004411577682149384))) (node (node (node (lf 22541666230281) (lf 101164196659208) (lf 22541666230281) (lf 22541666230281)) (lf 9224227823600260169882) (lf 1693423836756623464) (lf 1008889885857677336)) (node (node (lf 12282159251) (lf 111063023042580) (lf 12282159251) (lf 12282159251)) (lf 1053962173398221003) (lf 17249050873) (lf 11677466670)) (node (node (lf 4362346525) (lf 97864320254002) (lf 4362346525) (lf 4362346525)) (lf 794719) (lf 3490135) (lf 123158994157664)) (node (lf 1966254) (lf 1117024664621465828) (lf 12215148598) (lf 14966030356))) (node (node (node (lf 11476787339) (lf 6936741458422261956616) (lf 11476787339) (lf 11476787339)) (lf 532543) (lf 16846315739) (lf 117658213859356)) (node (node (lf 12416393353) (lf 7785512980) (lf 12416393353) (lf 12416393353)) (lf 50033618214931) (lf 3293453) (lf 1671232)) (node (node (lf 1351843) (lf 8560199080687033729084) (lf 1351843) (lf 1351843)) (lf 942183) (lf 3260771) (lf 1117012567778066522)) (node (lf 33538661834773) (lf 13429788193594314408036) (lf 138549404860480) (lf 105014367256612)))) (node (node (node (node (lf 1335431) (lf 122608835559494) (lf 1335431) (lf 1335431)) (lf 9076653869361651925158) (lf 8657969261) (lf 112163608985616)) (node (node (lf 1187857) (lf 101166478606348) (lf 1187857) (lf 1187857)) (lf 125358017413252) (lf 17181941948) (lf 1080976071224852508)) (node (node (lf 51131384569877) (lf 7453376408669798318116) (lf 51131384569877) (lf 51131384569877)) (lf 2040033) (lf 3162411) (lf 123159127523406)) (node (lf 1035923583015338118) (lf 1908965) (lf 3187075) (lf 8265105228598277226574))) (node (node (node (lf 4764852231) (lf 7248535634) (lf 4764852231) (lf 4764852231)) (lf 103916399648939) (lf 8121147447) (lf 702645109048705048)) (node (node (lf 29138736029701) (lf 101166210138132) (lf 29138736029701) (lf 29138736029701)) (lf 128106595147913) (lf 1958111) (lf 109963242799144)) (node (node (lf 1319055) (lf 8560136018197622521894) (lf 1319055) (lf 1319055)) (lf 137453853434058) (lf 3162443) (lf 1135019268766662714)) (node (lf 25841409253391) (lf 16577781927) (lf 1116982327450206224) (lf 122606686879756))) (node (node (node (lf 84122371432581) (lf 101164196724744) (lf 84122371432581) (lf 84122371432581)) (lf 68723570860061) (lf 17249018089) (lf 981894680130830360)) (node (node (lf 14429905047) (lf 12348981268) (lf 14429905047) (lf 14429905047)) (lf 1695823) (lf 17249018081) (lf 12080119860)) (node (node (lf 4362346513) (lf 909830491170488380) (lf 4362346513) (lf 4362346513)) (lf 1843423) (lf 3244381) (lf 963883583377424462)) (node (lf 92487031301390908245950482) (lf 1117024664621449416) (lf 1671331) (lf 7785406484))) (node (node (node (lf 1206973497100812292) (lf 1044936277747367944) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1564859) (lf 16846119099) (lf 136349911810076)) (node (node (lf 3959644179) (lf 747687704271306788) (lf 3959644179) (lf 3959644179)) (lf 12470512451469747699730) (lf 3293461) (lf 16643981376)) (node (node (lf 1351717) (lf 1044938474891575356) (lf 1351717) (lf 1351717)) (lf 1925349) (lf 3342697) (lf 1135030264822464608)) (node (lf 64324987412501) (lf 1639378441600868452) (lf 963883580894396494) (lf 122607895887910)))) (node (node (node (node (lf 872488965) (lf 105015977672764) (lf 872488965) (lf 872488965)) (lf 101717107974297) (lf 7852679251) (lf 1008916277358231568)) (node (node (lf 2214731789) (lf 127555697704972) (lf 2214731789) (lf 2214731789)) (lf 118211393167559) (lf 115457138689183988937637950) (lf 12214255656)) (node (node (lf 103364831715482) (lf 891802893958037540) (lf 103364831715482) (lf 103364831715482)) (lf 2039961) (lf 3424567) (lf 138553095848026)) (node (lf 57727112241189) (lf 7449944167) (lf 3359103) (lf 8265123247394833252438))) (node (node (node (lf 10134560903) (lf 14966161500) (lf 10134560903) (lf 10134560903)) (lf 138001394393259) (lf 16577880279) (lf 10201071640)) (node (node (lf 1237015) (lf 846770192460890132) (lf 1237015) (lf 1237015)) (lf 15638012041) (lf 8658067569) (lf 119860189937704)) (node (node (lf 1564827) (lf 846777896424407082) (lf 1564827) (lf 1564827)) (lf 68725987057755) (lf 3260753) (lf 123158724870208)) (node (lf 91277957943849737030778894) (lf 66528037642281) (lf 837759151358033948) (lf 7248535564))) (node (node (node (lf 900799099506311300) (lf 828752500516749320) (lf 900799099506311300) (lf 900799099506311300)) (lf 68723570810909) (lf 2056315) (lf 10469310492)) (node (node (lf 1261021641035644936) (lf 1044938474622779412) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1071978770998018190) (lf 3219847) (lf 12214337590)) (node (node (lf 10805813393) (lf 103366441992252) (lf 10805813393) (lf 10805813393)) (lf 1843297) (lf 3375457) (lf 1117005970708299854)) (node (lf 133602945163411) (lf 7315742795) (lf 15033720928) (lf 860280998322323492))) (node (node (node (lf 3154255887) (lf 8560136001704948105224) (lf 3154255887) (lf 3154255887)) (lf 1441222253865320508) (lf 70926889558125) (lf 109961632284700)) (node (node (lf 14698127515) (lf 828760198977306660) (lf 14698127515) (lf 14698127515)) (lf 12618104422856248573974) (lf 3490077) (lf 14362935382)) (node (lf 10773348927598900822020) (lf 1990887) (lf 3309933) (lf 981897982155374670)) (node (lf 64324987297813) (lf 16175194347) (lf 900805697044971536) (lf 105014501195814))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105014501474342) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 103366442524836) (lf 16040943791) (lf 13422952464)) (node (node (lf 11745239183) (lf 7784792076) (lf 11745239183) (lf 11745239183)) (lf 614467) (lf 68726792364093) (lf 1008916278163537948)) (node (node (lf 14698373275) (lf 101166076362788) (lf 14698373275) (lf 14698373275)) (lf 1843415) (lf 3178789) (lf 16913072252)) (node (lf 1026919682161262724) (lf 1089999768121016482) (lf 3309941) (lf 1008926176989413466))) (node (node (node (lf 2483200005) (lf 122608834805830) (lf 2483200005) (lf 2483200005)) (lf 136351858475188) (lf 68727597867061) (lf 1008918476381487120)) (node (node (lf 3422724115) (lf 127550328897548) (lf 3422724115) (lf 3422724115)) (lf 1035945575462789254) (lf 2105535) (lf 13825065000)) (node (node (lf 12617777309) (lf 6936777503711955402790) (lf 12617777309) (lf 12617777309)) (lf 1794139) (lf 3375425) (lf 927851486481334324)) (node (lf 10994736881380117200906) (lf 16040927463) (lf 89619861667856) (lf 122604673466376))) (node (node (node (lf 13356032135) (lf 74768132964360) (lf 13356032135) (lf 13356032135)) (lf 9224227824150620029098) (lf 2039929) (lf 900818891721572376)) (node (node (lf 10268893331) (lf 97864319909908) (lf 10268893331) (lf 10268893331)) (lf 129206509478091) (lf 8657969249) (lf 123158993305640)) (node (node (lf 8191210140627507527822) (lf 101167016083506) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1567305453124927516) (lf 3277139) (lf 113263389507662)) (node (lf 8781505959233624260750) (lf 136905372803301) (lf 131952334995496) (lf 122608834625556))) (node (node (node (lf 5033271307) (lf 6936723444023752441864) (lf 5033271307) (lf 5033271307)) (lf 138551150198964) (lf 16980599019) (lf 13423050780)) (node (node (lf 12416393367) (lf 7785299988) (lf 12416393367) (lf 12416393367)) (lf 184725470445646) (lf 3293449) (lf 13423296570)) (node (node (lf 319523) (lf 127555697803368) (lf 319523) (lf 319523)) (lf 843877) (lf 3539297) (lf 1135024767264325718)) (node (lf 8929061901273685835922) (lf 16846250187) (lf 102265520652346) (lf 105014367060004)))) (node (node (node (node (lf 1335429) (lf 1004411580500721714) (lf 1335429) (lf 1335429)) (lf 135802102669491) (lf 1974385) (lf 900819990696345616)) (node (node (lf 11745222791) (lf 1044925280483049484) (lf 11745222791) (lf 11745222791)) (lf 1646725) (lf 140754468946108) (lf 927853683893977116)) (node (node (lf 33537051025429) (lf 846766896073637924) (lf 33537051025429) (lf 33537051025429)) (lf 15101255833) (lf 3309861) (lf 15034056800)) (node (lf 88859811120682653817520134) (lf 7852630117) (lf 3449251) (lf 1080987069562355808))) (node (node (node (lf 1105927) (lf 6376095826) (lf 1105927) (lf 1105927)) (lf 32439015923739) (lf 13724936101522781798452) (lf 8265105194513416765456)) (node (node (lf 12013756563) (lf 846766893925957652) (lf 12013756563) (lf 12013756563)) (lf 13490512009) (lf 2056383) (lf 16107044904)) (node (node (lf 86441664369572614215221262) (lf 1044936279760633894) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 67626072694811) (lf 3522881) (lf 927851486615552054)) (node (lf 1053937981793255562) (lf 16040911047) (lf 109962102702096) (lf 122604674056200))) (node (node (node (lf 9740061023700435124228) (lf 846751500762972168) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1548349) (lf 16712130793) (lf 112163609051160)) (node (node (lf 14429642899) (lf 12348784660) (lf 14429642899) (lf 14429642899)) (lf 1053962173263995018) (lf 17249050865) (lf 13423198254)) (node (node (lf 6509830173) (lf 1044932977870307378) (lf 6509830173) (lf 6509830173)) (lf 778331) (lf 3391835) (lf 131955087179888)) (node (lf 16107552912) (lf 1080992019110461640) (lf 12483584058) (lf 127558314950676))) (node (node (node (lf 11476885643) (lf 801715508247674888) (lf 11476885643) (lf 11476885643)) (lf 516155) (lf 16846315707) (lf 119857237147676)) (node (node (lf 828750302635278472) (lf 828753601907441700) (lf 828750302635278472) (lf 828750302635278472)) (lf 63227757748243) (lf 3326221) (lf 13825065024)) (node (node (lf 1368227) (lf 1044938474623041596) (lf 1368227) (lf 1368227)) (lf 942187) (lf 3178857) (lf 1135026966287581274)) (node (lf 64325524299827) (lf 1639371844329750628) (lf 113263120769102) (lf 1004396186532397094)))) (node (node (node (node (lf 1204363) (lf 14966784092) (lf 1204363) (lf 1204363)) (lf 9076653869361651925142) (lf 16175194345) (lf 927851484065415184)) (node (node (lf 1140973581) (lf 97864319909900) (lf 1140973581) (lf 1140973581)) (lf 1630279) (lf 1056863) (lf 1135019266753396764)) (node (node (lf 51131384569869) (lf 891802891676336164) (lf 51131384569869) (lf 51131384569869)) (lf 1843353) (lf 3359023) (lf 123159664394326)) (node (lf 1035927981061849222) (lf 15638241445) (lf 3219847) (lf 8855401038958056620110))) (node (node (node (lf 4764917767) (lf 7785406546) (lf 4764917767) (lf 4764917767)) (lf 103916399648923) (lf 7986667575) (lf 900805697581842456)) (node (node (lf 10182728842672787832836) (lf 846767993437601812) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1908937) (lf 1958079) (lf 13422297128)) (node (node (lf 1826977) (lf 1044926379995136038) (lf 1826977) (lf 1826977)) (lf 122060489179290) (lf 3195211) (lf 8265069188806141919290)) (node (lf 61026049810471) (lf 15503777959) (lf 10939990040) (lf 122608834625548))) (node (node (node (lf 110510650499205) (lf 846751500763037704) (lf 110510650499205) (lf 110510650499205)) (lf 35738221977629) (lf 17249018041) (lf 1008916277895102488)) (node (node (lf 7896026202252887867526) (lf 891816085010481172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 5302214727) (lf 17248952545) (lf 13423247412)) (node (node (lf 6509830161) (lf 103366441795644) (lf 6509830161) (lf 6509830161)) (lf 1827035) (lf 3277149) (lf 981897981886939214)) (node (lf 102816619602099) (lf 1925227) (lf 13825761358) (lf 14966226964))) (node (node (node (lf 1206980094371930122) (lf 101164197445640) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 1564855) (lf 9298289549712696230074) (lf 138548935098396)) (node (node (lf 10537361555) (lf 747687705345048612) (lf 10537361555) (lf 10537361555)) (lf 12470512453668770955282) (lf 3424537) (lf 16912449600)) (node (lf 55528894308389) (lf 1990885) (lf 3178861) (lf 1117024662405972080)) (node (lf 33538661720085) (lf 1957999) (lf 1117005968225271886) (lf 1004406082137194534)))) (node (node (node (node (lf 1409359877) (lf 122608163717180) (lf 1409359877) (lf 1409359877)) (lf 136901614297269) (lf 7852679219) (lf 1080973871396290576)) (node (node (lf 9731956873) (lf 12348915724) (lf 9731956873) (lf 9731956873)) (lf 118211393151111) (lf 2105595) (lf 12482723880)) (node (node (lf 10738704538) (lf 1044925280483508260) (lf 10738704538) (lf 10738704538)) (lf 16711950537) (lf 3506487) (lf 136354475212896)) (node (lf 57727112241161) (lf 7986815079) (lf 3383707) (lf 8855446079352376918102))) (node (node (node (lf 11208302727) (lf 7785406556) (lf 11208302727) (lf 11208302727)) (lf 102816351084699) (lf 16577880247) (lf 13423018008)) (node (node (lf 3691192343) (lf 93466273333268) (lf 3691192343) (lf 3691192343)) (lf 1663051) (lf 8658067553) (lf 123158724870184)) (node (node (lf 1826971) (lf 1044936280029069354) (lf 1826971) (lf 1826971)) (lf 53332555816989) (lf 3293521) (lf 131954818023488)) (node (lf 11745452199) (lf 13282160193960349040680) (lf 89620667170844) (lf 7785406476))) (node (node (node (lf 900803497552822404) (lf 6936714436824497684488) (lf 900803497552822404) (lf 900803497552822404)) (lf 103916399665309) (lf 8389615707) (lf 109961632088092)) (node (node (lf 1261025489527685128) (lf 103361341259796) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 7584096335) (lf 3227907) (lf 13423263798)) (node (node (lf 15100813469) (lf 127555697705052) (lf 15100813469) (lf 15100813469)) (lf 8657838173) (lf 3408225) (lf 1135020369217814606)) (node (lf 6863008549520194945170) (lf 7315742763) (lf 16107462768) (lf 105015709827108))) (node (node (node (lf 5301739535) (lf 1044909887320719368) (lf 5301739535) (lf 5301739535)) (lf 11806492703664705601568) (lf 70926889492573) (lf 1008892084880932892)) (node (node (lf 12550627475) (lf 6936777502612443775012) (lf 12550627475) (lf 12550627475)) (lf 16577650887) (lf 3359007) (lf 14631370842)) (node (lf 98967120789636) (lf 1892515) (lf 3342701) (lf 1008919579919646798)) (node (lf 103916265447603) (lf 16175194343) (lf 918820095554453520) (lf 122606687240230))))))
set_option maxRecDepth 524288 in
private def p14853 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11a42484a1784b609fa50ac4d706c9122e140848b1427160429445698ad2152c17e498789a2261a508c4d1133d03be0a080ee941f0a04506c4f901bd282e4be82189413032c10b4a07820e0cea502c0cb0431280e26b899e9403100c20d49ff875a26f24fec0ed00c127ee06080de93f30edc15349f7823e03ec13349f1823e279e09d80a2937703cc1a0845f066126de1c88995134a0fca4d7c2c505b526b6158841a8a63132c298499f82c60d921cbc029072d262e0ad811e930f057c1b244f989f214b24bbc5a100b916961fd81ba876b0eb41da45a38a5a158c4f94397872e061a2d0c03b007a051a2b5c12f0ad5167e20082dc8b3b100420d459b897e16661a183628b2f09dc4f341d582de07522cac0211359163e01189868b130e3c4cf457386ae27c2233c4670ae509fe136827e8b0b0d3c4dd4571850a15c22b2c0271315156e0b289ae8aa7132c4db428384da0a0a0dcc2730371069e0b481a6834b05a40d2420b84e2082a0c7c167031d06360b3818c837709cc0dd42c1850e0b020dec273037905ee0b2817a82fb05940be453184da25da13ec26d04f909ee136827a85eb0a2417a429b850a0a6a178c28905e10bce14482f286630d3c19844f18a6213c2297c5310a5d04be2b2812e89fb159427e45258aca154a27cc56509f11446292851089df149427740078ab6001a2acc55b0ab114fe2ad853e89db156c27640ab8b1e02aa2a5c58f0a9516062cd85988a9f166c2a745238b36148a282c59f0a09138e2cf84e28a93167c2a445218b3e148228dc59f0a3515b62c085848aaf16042ab45558b12155229cc5890a7113ae2c484ea8a77165c29d44ff8b2a13fa26cc59509b115062ca8540893b168424e456b8b4a12722b4c5a3093914162ce849c86e315b41b845038ad60dc227fc56906e104be281812e89e3141409744e389fe04ba055c4f10155001e271800689bf137c00344d989b2001a119c26f04650bee1a882fa85fb0d4417e42c3850e0b0a17bc28905ed0d8e1a6836293e705644f9485984ea21621dac16f076927b60b889ec936309d44d849c5876e27124dac4cb136927661f089d8932b0e444ca406382da018a0e3c279038d06ae0b881aa835f05c40d741ad82e206b219ac35706690b661ad82d885bb0d6c16e421584ee085210cc2770431086e13b821a849b09d4126424784ea091a122c2750489065e0b78196832705bc0c9419982de06620d8c1710361077e0b981de83c705cc0f1419182de0642182c3590609085e13b821683cf05cc0f341e182e607820f2c17303c925e6200897886730d5c19c433786ae0cda19dc35706750d961aa836493c705c44f1418582da06124c7c277131d27d606d85878ac213de2c784f6832b0edc0ca45018a0204ba2a6c5650a9914762c7851c88cb13d42c342a9808e0edc154408f82e611ac23281e68117023c045801a93e70d34265836293e304140418146937305644dc487b82c203ba42cc46b048d21461d683d087fb0ffc1fe83868b1b163c2c6484f909e211e4288115022e211a428c859022221421e6c3ad0799213e42b884f022621ea4eac39913a927be25084a9091926e61a684cb06c626e414049ed87d60e1a124c275049127ae098813901dd07560ea83b5807e065a0eac3b5076212e20b5c16b03a927a60ad80ee936311ac1244573899e26c2273c5730ab6139a4f3c2190196034402f49e582de0eb40c9424b84ea092a4f1c3eb00e606c24f0c4bb084e1222205c9db13bd101e2058407070d277e0b48065034d27761ef816900ca27440d389db8a2a13a24ecc16900d6069a0c2c399005a061227ac55b09e9275e20c841709712756016818293a70dec1be847692f70edc4bd427f898209fa4e8c0651339273e28a8506939b26fc26684b893970d6c1ac82a88a33165428c49c982c2271e04480a2841309c410449b584da26d20cac16f008e07140ca49c5841a25ea4e1c2e505be18924e0c5270a2f167c28b44fb8b3613ea4dfc46708ca0e1a4dec16f032925ee0b7897a937703cc19842db86b6024c16d49b98a5a158e2b28562936f09c44dac159050526ce13a847313630ff425c412786ae09d423a84b8824b04940988126932f0dc44cb83f2935f0e340bd40ff81fe006a4d6c19b135705e4272c04f0a12165c27249a988d612e24d3c4cf091926962bc850a934711a424649a1834205e24cfc48107e5267600e899b813601d24ccc371132f15dc2ca8568932b0594012817c93270f741f7499187be0fba11dc23b028d15e62c4857889c313842c2842e931f111406a8216931b02a405d498b872607f40be4989817613ce286858109e514d629a859509d1261e089807a930b030421980df089a0fd627c85650b210606226851b0b3e162a031c39703010186031800900c10fc6227845509710da61fa836907e112561b583be85b7103416d44938926127c24a498386b60b6a4c0c1bf039d14ce2ca853489b7136c299456f8a6616542b745158b2a14522a3c4e10a8d15c61d0829a89bb13742b8497f872e060a0bfc16d02fd060e0b681828a271654289418782da061a067c0cf01a6006a4bec0d1019a006a064c0c9018e006a4bdc047032d25e61ab82c505b50a06136828082f305940bc4943928625e40f781f911f925e648681eb128d250e482894303e625724bbc15904fd) (q (ReplayFast.packedGroup 6 0x2e40cb8773003e0d641ad8399005a1ec43d687c507820aa4400839d074208040c343c1904e1f5c1cec1fb08c9065e1ac835b0f4d02e61dd80b9073a05fc3d4802103420e34224817b0a0e143c286854109ea15b405d83c106b60d6415487ad0f62065c21782f70682209a1e0c7f902fe1ea40d08021071a05ec28484dd14a60364004835506b20f0422382ab064911260fe87b0885b00843e443a186b20d6c3e9439f804e26221cec0a90f5905fe317817e832f10743d6417f82fe1f12014c029030505fe1b687f880130e841d183bb001202e631687b680130e841d187b10f9602e40f4839b03fa07d43e1839d032e00240bf41979396065c3fc439d86b20d6c3e740b987420e8c1cd83bb0f961f6c3fc836d0f5202e43b9436d81da0ae41b3c02b0f7502e61d083a30f621e841cf839d06ce0db41a5801f0eca1f0c3d185070a1e14342a084f50ada1eb405482f501720bdc216842f0182112422f85688ecb0e841d187ad07460e843e5839b0fb61f5c3d8836708ca1d923edc35906b60aac15047d7903608040c24465822a121423247a3834205ea3d0c35906b61e8c15487a08fa7206c15487f68f9f203c15487f08f970e8c1d087c48f5b0d641ad87ff055220923d4c35906b61eb415487a88f8b0d641ad881505521fd23dbc35906b61eda3e1c35906b61f0a3d9c0db09f20a023b9c7b30c5b18b450987c50fa602dc3e6877307121f5c1ef816909021f2c14487ce8857120421547cf883a265a2cac0310b291f261c689a08f8f0e340bc47c387460e843d3c7db05521f8a2d1c1590996168c141462d8f9a18b43e4477386b20d6c1d183a10f860aa43e3468b8d160cfc3b9462d8f960ca40a2813706ae18b440687c70c5e1e9c05187ce901b0d5c1ad82d70ead18b60a2813706ae0d6c15582b90f8e1e9c051862c8f9f026c30d47bb807e017a3d8c35906b6202415488288ecb0d641ad83a307421d8e40082a9104d17fe3b182df0ec9119620e8465131902de42285ff0f7604dc09f8357057220e441987cf023e044c05b882d06521a1205bc7cf106620e402580231426203442183df016d17fe3d888390f76051409b813f0f9e047c08980a3013617fc14585fc8c4b0a2c312479782a61e5a4fac0c102a612fc4fa83628c5f0d641ad862e8c5b026c16b862c94270d5c1ad89f980e60fac168479f8836163a3aec75d0ee51e5e26183630ac21634226446588ca10ba0dcc081037118c610c81e08c5f0acc4d4461986aa0d6c1ac86190ec60b843aa462b828a0d6409b835b0c5e18ac3cb82e10eca27e4318462b828a0d6409b835b05be0b943aa89f90c5518be0a2835506b204dc1ad87950f3e0b8c3b1862f13f3016405149e7942612224d8c20d04491ede3db82a90f6926a602082a28917130422f848a930b011c4fc480384c226c22c7ca450d05162626789a889ab04c44f3449d89aa267a119c49d0a4608ca2bdc06707ba200a2acc3ab05490d7e1c081b0869308d44f140b78b121204089838f083a02a42bb857d0af6150427a84ed0ab215b417a80b70b1e0d24215809d06be2612533c4b1083526664cc8a66931307dc088898902f929861c48a61143605e2534c06700e9299e20983ee947f019c1ee82c0832f08340cb4519888a28fa20fca63089505ae1c9841f02f605ac28c850694cb285c27185268237053408d4a638a5e164a0c6c5130319269615a82a68fb326941f747c1896e129c3e087d894c30e8420983be94bf013c27383be94bb01942878a5789da2672527c3a1077d2936004818283bf09e40e5419983c2077c1be80130331201e03280748f83201c3e043e187c20b02279c353010204ba053c0a703e213ca403c27704f22792401c5070a1e142c29984ed0af20b0403a82e307dd1ff602082a68fe70adc1e947d984f2293a3e0c9d50fb2200c40389d50fb229340f487c1004e05f4286856d0a1e13d43fe8a570fe51ff605487fc8fe71fcc4ea87d9004e29340f48277085a02e422380d90451296e15d8a5980560a5252bc41d0ff9277e1ef89de8ab713ac28544f3817213cc2ad4a55804e294e05c84f302f529460be842d0ada1432401c3911005293e20d81cc949b293413b87f3063a0892526c277044e1fca525c27704f21d6e01f819084df09bc23085048c3f146c293461d8c3e185e30b875905c6187230bc2e505be185a30fc61f0eb60b843b8442188461082091c15d024503e608384750671020e0418085003503de07c80f714930154028801a948f03c42308232886f10dc062820a8f17030421982fa8eef0cf43c5475d8eee0b7c3ae4a4585be1a22521c0bf086a082a520c96f1146044c46e471d94821c7419f867694830cf41a1866e947f03541824a3d82a6037a51dc15313f528e6219844a946f03ec12f811c946b054413fc25904fd188613a80fb028d0f56206809305b9092e3b9862105c21d720d5ca2f020e06ac12543d387a60dcc1ea4a3387d206c2518c0c1025d28be1658105067515ae06284370ad528b608081469457127c251833b0276260a506ca0d050528a627b852b050527ce0a68a170a5a158c1a189f2940f13441b241ab835e06ac1f58a06944f057c50a411b8502046c27e852c944b03dc07c801a94470fcc510c4ef0afd287e18b8060943b10f425c4421884212e20dcc3fb0371286e26e85089433) (ReplayFast.packedGroup 6 0x69c07a84d885870f7416149fd8c2a1d34170874693c309dc21d84b8854b011c15249db84c6124a4e7c3c707860e1a323c4d708020d9409a82dc8c1b191c026860c854b0edc15249cb939e05f24d6c23d146526ae1bd837507a126861c98a509333197c0268636857b0af44fe49978c9e185402686b88b4b0f2c20d4571810216922b7c52b0a960bf41708a4f0ade15c24c6c433089926261108a048a6b29a429a8a3e89f3013451e84f913690bf606082fc89e713e440a432f899a123217dc3fb04e60d3c295852d0a4e152c2798505065e0bea49bc4cf080216fc49b820108360eac1ca87fd06160f4249cc019059d24de2df8401099e26b22a4c5490fbd24d616882d2926705bc0e3492f80ba00ec02082dc924706c40e34921808201722c9c5930505247e255849f083523de1e283c9137d23d61e383c3137d23be064839c823b058407b811c91270e442f64427887e109a21bc445086d1e9e1db87a6911f103420081cc8ed70ef43b8876b067e1a22444c933033a2432440c92d12be0674483400d801a004c02f487f8e121c3c16f87108dd31bb4374866890d7003c00a805e8be70b7c2f943af80820eba434c0df09f209ea364c03f10651b1636286c88417062c1054861863208a2422c861108a06840cd893687630ec40c94863925621c40cd890481731c0c05c87008f6f242c43b819b12611b1e35787b70d4d1b1636382df0d89210e4e889db0349196632c89391242066c44046598cb2218c0ce886a8cb3068442146518ca21962407c80f0e9d0f8603583e090c321a4430819d10fd219e339886585be19aa429c88f0336224a425c84b033a214a42fc88f033e2222422c91f033e23d2421c8f7033e248241cc207041a0812414c83910ba20a443a4839907223bc0cf8908907306840cd892e90670ec44de482d876207144de4829833a2192412c82510fa217c0ce8866904b2094488819f11e120960cd81a1126913960cd84e4903708a40ff87c889cb00c41c8802109ca05ea25ac17309691b9e1ef8065144601d231cc6e70dd508ee31c823a8dcf199c12886e68c6b0c14192423b8c6a08ea374c2510dd1206621982808e7f05440a686368e771cf439d873e902b1324141480f85be1d1a39dc2df0e75203616282d8901304cc0a080a28c7318d40a8814d0c71201607e898a90070b8439d47ff94c6146a2ccc4bb0b3112d625a801a8f8b10d4140473583b610920dec0810379195e0a682808ca3194432b44b5896e12d405687c48cf71cd434b82530cf51cd64f982510e691fee04482d8850313141404731804226aa30fc4c50c3d18d60ac814f02a618d2326c0c1017e1cc211dc64d029219fa036c4b7096a06b4036823a8ff30f940d747f7817a086a0d6c3e50359194616f8650841302fc21a82088bf7174c1c34587874e0f3a213c21d0bf5034610b821501a226f208cc4bf01660d0c08c43638ac20d8a20fca35084e107a225c4bb029e112a2afc58706c513ee0b781730429112e12e844a823305241b185610abe13dc27d811901b5112e1a1842708960d8a202c40908091fd612e86648fe317841c345fb83b6282224cc14f0bf5112e2b0855f0b1a1604225849913c101b603681ae8f5b03043d647ef8a320c923f1c25b0ce11f5e0eb898e8f93035410d45558aaa1f243eb89228fb7010416c47d783ea07f448047d382620ce23e7c1d7100604e609c821a85fb10cc17e47cb817e036a3e4c5551161013e019804f149d1f1605781468f87121c241896287eb130c06f83f5089510de06a8218831b06342834181830210da297c0af0a5d153e2a785288f6f0b7c356412d804a04b4403455b804a0004096c55b02f104a622c83d281c308d410140dd81c204a406e4119825a0462223c44707a51ed611a82688f6313143d6c151141d1ea6083824c8f4f011c4de420b898a0544105461f82a20a06140859394c61132297c23703c9082627b851d0b1a082406d81f50895146e25d84270895139e005801100bd082e521861f050101ee2c585930a3614bc10581290501013e273804e80ef10d4226400180f6000403b4559856a01042ac47a380820a923d0c0bb000a01e23cfc6b30cba096c3504773802206ba215c02514c105ae1c7842a814f07cc0b54027804e029a0d5c4750355075652581d48a8b02bc2a245ed804a05e22c4c2750b1113ce13984f28bd3095452345c1829a285a2b2c1650ac916fe044859e8b7b16fc2de85e904a217022dec25304b616f22dfc5e70bda09542df41a580ca0f7c0d24765874e0ea425c4757872a296a104c435041118b63b4861b05c21d5a2b9c1390266047a2b4c3e305a10ebe1d782a4810b057404281468aab15544a781fd118915560f981f111d515263e0819d1031151609f813d08420792232c15101b511262aa8544880b10141c343c186ca04c409a833b0956260a1d0c4a3095612321cec1610ae629241ab8a2c840305744e34197829e04620c3c4c3147105fe1aa83570ed21a141a1876e81730b7c37d405b8a92162a00fc31b00b500261dd80090c5a1ed2004c7ff101210741c58801003e0a140048137027e0d5c1ad83bb01721fec50987ef0f6a047c0b4811302fe0b341eb8999100905fe25a84a506aa0d6c145879f0d0d02e61ab835b05ae0ca43ab828b0ef9007e00f838b0f61007e0bf87a90776))) (q (q (ReplayFast.packedGroup 6 0x28f4242855e803f05b40b78171124a066c47c400f8b92003c00f8069006e0b842d3406989be07242e282df0b8d00de26f85c4801f172429d8403039201a401b85b30b5e150c0e485af001e0c6c0b781c90b5a16d44da852b0b1a100c0b68545077620a420d84eb04511516265817302de26342d88077048616aa01bc5c909be14ec0b7840302e2071c0a08037003f01a42ee400f83920054007801e806f0b8401b85ee855b133c20d40378bd605cc0b782ad0486086c2fa843b136a17dc01b8544855b17ac2f282ad0a8b0c6c2dc42ad8aa614ac27b804d0559150e26985a48a77177c2e4806909be175c16f85dc8a0324c44b2819d121501a62e48501010e01a4251899e8a47174428fc5bb04a2173a280c5c903a205bc0b8840309ae071c09a836487030e04425884889e72244445819b109913ae0b9816f02e21284251821b0282071a26fc093081a01a226cc17302da080a1f9c10707e5126e0af811e892f053c2cc405b931a016c17e4483837e073223ec7750d0e0d043b4447b930a11ce1988a0488db00ac02e44638982279c13e442f88de11cc4e743f9829e05340a5861287e705cc0b8847504990fbe0a884f308c90fae13680f314c90f0621d82188767054440a4235818208d21d2c0c108c90e7e12d811a873304fc25c417980420e443ec8178846b05442628a0c846708d4119438190be0684429435383ae019a070c0e1040d07be0ad862083db07b40fc823283db07b445981ef115507b60f681fb12050d2e0eb822a86630ecc22287fc85df015447742ed80e20b42156c0bf14790aa635686a10cba27cc359429f916207b4480412b811204aa14cc6a30c0e013431f4243888a1f2211bc29d068906be03983eb035d08d60f981f903fa230a119c23303e207dc4a5423391c207ac46341a7887626220c9c401053e0b720c3c37d06ee0f420b4c3591439059621081e6828b08dc0f3411b898203cc1a0811a821b10fc10c821b03b608aa061c19f089902ee0c9819106f61dca055c37b0702079406840a981ba029e0a88a2880eb12c4364821880d305c449940678876085a032c39507560ab41e8402d805a0e6414a403987221f6444940378a5616342a584f705ca130c17e80c1131a061c27c8a3d071600cc2b74035819609dc25c8a05043608741218544805f0f7c1f9400982d2019426c4007800e27543f4400780d21ebc00380090eae0b4c03487af0f7200940038009057600ac1ad8559104e0a140b2835506ae0afc509880b107a01941c883df006a265401b840f132215dc2be851509da069c03a8079012a03c430c805d0c5a00bc23184d9066202a40e980c305da02ac2a840379426202c41e83df07221ee403280690f5e00940038009072a0aec1ad8559104e0a140b2835506ae0f3c30e837b07360eb404a82d1100201d4273803909d218ac26c84ff05de20c201ac06506aa0d6c287850b09da15e403a8991012a185a003c7b9000e20ac41e88930a1615e4509880b07be0e441aa835b07de04b417182e50d95001e00383931081001e3dc80690f5e18bc41387cd10820d4c01281790a1a15b428784f50a0e150428a8067050a05943d2835506960d6c05481fd000e0e7c52a80bb085e268401c8037006a207c0a4810d09c61404097855d0a46147c2cc8a43014e20442f489d91062202c17a823505321cda034c7b910820e4c0a2882b00d200940bc850f09da284c4e8880a80d3284c405806506a60e4c236802502ca1e941ac834b06b6066c40082a9104e0a1404d83c100ea20f427483df0dce29744ee884300d213fc241847d08f626540e983f9074a08ca238c1b31085051642083930f720d641ad8471033620041548827057e012c3dc8145026e0d6c04d849701460b5c3124497828a04dc05182d30c2911c6033802502f2143c276899a88db0d641ad803100661d8a1e0c02502ca137c275899a816f0adc42840a9815220c2004c0b70342067440b87af06da00221a9c41d10610d1e20e82f682030404058418d831a05e219ac3ab05410bce08282f2863f0eac3fe42f38202006a178c4010b0d0b9e49c838681eb0b9c1a7834d05e20c243b482e705e20c241a9834d0eb203d4179898302760cda179c0f509560cd2178c351069a1c5c173c313060e0d1c07a82e714560f02173c30706a60d443aa428188da11c41c3412b8802260a07ac12b060e04ac07a82f082570d341a8812b01ea1e0a095c2e701ea126c095849706a21d0c18a85930f0903d61a983510a860bcc16282e70ec20c7c3cc834d0f2a1d1407a849b025614ec3cd8281090620ea18fc351069a0d4c3ca831f0ea91d861a8834d06a60bcc16285430f2a0b9c07a831506a20d4c1a687950e8a126c09587990a761e6c24282808a870c241798307069a0b141a987588a7713444d142f3868e0c1c1a3830905e50d1604482dc85e70d3c1a6876885e30c241a6874c85cf0bcc20980f506a60d341a2882f05e2150c29d82e6868b03d41a282f381ea0d3c1a687bd10761f4441a811305e60bc229bc53b0a6d155e02082af00bd14f601582af1241112614e85be868b0d4c1a6841305ce14f42ab8344868f0d3c1a8834d0ec20c4c3ce42f1883a0d3c1a882f0868b0d3c1a68481068903d63df87d5069e0d3441f8837022603d4179c449068d03d61a7835101520bca034c51500d2) (ReplayFast.packedGroup 6 0xb2c25782ee800b040c01582bb08da12941bf80c7072e0eb41cd85590fc2247448c88f302ce001448a891b122e0a2420e816b07be118c47d4005872e23cc0b3891d12362464002891682d70e3c240850309fe15e42c183ed02d6103c2234005871e0f741438329083a140c1b885390a8e0012081c2bb08da078401584a506fe091406383a9074e12fc15d846d03c21294081802b06fe09140638a030db6198c36a89f30db1078601582bb03ce017a081c02b057611b4252837f048a00ac15d805f01da031c1cb84a507520eb41d3837f06fa0aec236802b00be165c18e83d30972032425f826b0466078413a8102836f1c1438386fd0dd606dc38044bf8732099424944b9802e078c4a18265073209aa256c07105a50cde165833684731cac39382df0e51031e15d802b00be031c0f3c31d07a5031e15d802b00be03b4063414386860cf4342410387520dfc0b0809f07ca051c1ce89d301ff040c07f40c7857611b401584a506fe017c12283a9075a0df42cb80c702c225fc20c809f0406081c095814704ea12bc2468268818f050c063897f07ca080c103823903cd129601582bb00be0c7423042f1872a0aec178802b08cd122e03882ce819b0334058418183160602077c13501dd122613b80cb028d08561198215115d119e1a2892e88c7028404f807313f20bbc02f8383020e278a230c39505760f42045c08b038d11760df81ae808b01140218146884302840a341ef8126167a003c00703dd0fc600383f082cb001c0b24035800e00d220fc00712ed0fd600389e0810b001c04243f3800e1d921f2c00713ad0e6600385888727001c2104385800e18821c1c0070b410d6e003846683ab001c0ea4359800e27321abc00713650b0600384b8828f001c0a3429d86d60b020bfc413132104fe1be8377079d04de00b81b0800f001c25284ad091a0a741458137027e047c0bf4355875a0f3a1a3c28b07a10b0e345876c82ff0d541ab847d02fe0cfc19e868c800b0b0c002834685f70c6418d822884a3054412841b782b210cc0db401f81020fec00f429d86aa1c3c17d8359067a1d4c17d8357053a0c641c9435985f60d5c14e839306321d2a17dc4ad094a123214ec6a5053a0e0c376815906b2130c1ab835b0e161c2438686410866030427c860903921b4417d89b487070e141c143938eee1e4a1c2c13f13150e0e3348357067e0c6c3a5435385621e443c383410d250ac61a98697067a1a4214ec13f026e047c14e835705620d543874353867e0d0c3c642b185be1a5419f8788853b0d541ab835b0efa1dfc19f868e84ff0a2c3ba426f83fa2302128c0c10f65091e07e822e848b0574118ca25023d08be0ae811e842b244c0fa88fe83db024400d41bd8f4e0b6c15240f18a2e0fec0de407b898a03c421a807a837312c4251845a836f1ffc13f41b585620f3a0cbc5ef0be617c20c9c3a1055905ce0a8886882db090c114414f9122067444e414b827a0e620a2c24f03d904e610f8352825f02440c9412b815e0512045c1b3001e022a036c3e500d9046e260841e8233097408c40f382921662078c4c500ed037e2e9828b0ba90056092801480d302244c140158b76005406f85a900d21744078801501e60d3c007814b00fa09cc095817302de04bc2e682430bb2030408d412f817e046e18b85b680d30054034811b0bb504ae271852704f5046e2688a1881e303c412885d081e305cc0b8806910b2147c2f3401f8a6227040dd4015802a05cc0b8806910b2148a00ac5dd0b76053c0b9817100d221642e780f1002a007c0b9817100d221642e7816d11fe08c4007816f11e206d40db811b0b9a17441a6800f04e605cc0b784cb0a6214b4293812f048e141208dc139001d007e2ee85bb029e05cc0b8806910b2173c078801502de05dc00f8927046216ec00785d10a6214b429385250a2e15c42eb8089023604ac15f81970bb625e42ea4197867e161200fc00f003e05cc0b782430bb217442e18531033a14b412288190bc1007e09c85cc802b05cc0b8806910b2003c0d9816f0ba217742e181cb039a147c265892504fa007c0c5852710da173428b8243037200542df85d682ef003c0d981ca80d30e4c03440df801e06cc50181cc80d3065c034800f03660e141bc838306fe17442f185c30b76173c2ee84c104a60564298852b0a5a149c27b85170236072c06f85710bae16fc0bb829d0bf505de1008015802a0dfc15982a681bf025428b800f02e600540b6816f06fe05c40c585cd0486037c47c801f0372067443685d7128226942df40df82e605bc007818b0b9a090c2ec85dd069a0e140b6837907060dfc0db826f086210cc10d82150fe202f40658245043e16dc11785cb01be23fc0bb8594848f10c43fb419780d2042c2de85e3072605cc0b685d10b9e177426085c108c203c41a1852d0a4e14a427e85210b02065c12385e88727003c0d9811b1406072a123c48903ea08142e54245801e09cc0b9816f031606d42e68243034e17642db83511461046e00781b3039901a62f1817302e2091407d85bb00d2096c2e84069801e01a408d81398316170a034c0690b99046e0b7816d11e205cc4938171124a091407d824708ba0fcc11685d10bb616ec1a0814d0236118c245802503e60e4c4e589de80d305cc0b78171048e09142548138806f030425f843307ea)) (q (ReplayFast.packedGroup 6 0x31c0554233846609d41338265126e0012119c3cb001a027c05083c3078e105c06f823309a609ac13380fb018e10e406b43e583121e9c2df86eb0d9e18fc37d81510ae2270413d41d983121e9c2b885bf0d4d020e35484370d3901ee0ec83bb020e01b40e483e506e20e541e888510752020c03d88090431020e20c899e80f7020c03d40ff84ea03fa1f2c2b703b10aa63e087ab03361f7a117ca0304170c94222863483b308bc0c981d914061bac383870113e612fc33341d98552280c11780df0416064c050809f03b201b40838325086e0a4c3dd4361871610dc364841a83b301540ec42a98df208be15c806d0416275410184d503ae08bc1f682ad04d1082e083806d0816082c26f840b1406064c4ea81c9097e0d8441482a886c30c943d3819101a60f92105c28b00da041c20589d50392082c0b083610d49102e06f809f0056064c205846f01d209d44c58268881700ac15c84b900be00f450183e5894a18d21b0c8290a921354205420b8392041c105432f8dd61b7c1c7863e84171a940d1c6d10dda1c4c370820b0c81041e07e80df020e23d4197410781fa105c26980df089e031c13483c307960c2c25f87fd0b7e001207ec06d01c7134c0dc841a81070d840d1406d81c603f4036808304ca09d4235841f03260eec1f2843101cf1bac38286570ccd020e083841f01ce03b40b080df01061be203dc6f30da61ab4371871f031601ea1b0c3610dd61c143e286de883f0c6c083c06d099e041c07e833b84ca11ac246410780da133c06f81c9074207fc071822904ee106c508810701aa111412183e50f4e23dc31a4107899e0c9447b848c81fb01b406f826301c608ac1138277020e12fa071c06d08b2247c197406d80da03f419d826b01be09a413a80e301ce1be40b0808389aa028c149808281c7058404f805508de038a19dc0fd01da05844f8410782c2027c07b80e281fb280c07e806d0392041c158c14303471bac2d18700820f09a420f810708ea06bc19d40fd897e01b406f80fd045200ac1b884a508c103f60d1806d09ce02840e484d3005612e402f85bf000a106c25387f9070603f420f82b081fb03f4158c2d3049b106c2ce856883471be4036c31b051601b2078c4d509d60b4a036c2b9097e0aac2df82b7063208a411581ff057209a448f84a503921354404824d07ae068c0d7818901e2058c26b806d083503c611d833b0dda09ec15885270da603c438a44eb835e0932274c4310c821bb430f87128717190438580c10c8205cc37642bb87160aea23ec34b0451050e23e81430d1a0cfc3b7414b937a00440a544e382c6028a245c92b033a256207fc05f01fe03a2090c4d502410bce179848a89bf202443d44c190e6257c0d08906897f1354117438f817e05ca06bc38301ad020e1c78082808b26f426a8044897300ac2ab44b7933e0c920a7c14f111512be06087b0803f062c00f41d988de1222066c1d90199129e25384b7083512962508a66869708641a5821a819325f406482288577067c15d44618f761182237c05101ee03fc134446986ea118e169829487c3206c11542e985ae0ba429b83e0883f09ac13481ff083d1186273897d07ad115e0b883f507d20c9a093c4c5024d0dc6002806505e10c9e13b838706e20e4c06842a384560c9a150c2a105460dcc5264453899e123a223c64d02e50e7e32d864b0c6e0e7c32a444388621e5a211c06f03610e3e0ff80b086af09d41608357071d107e23a87a8883b0b244c1440b808a06421f6c3a104d107d648688fd03ea22b21ebc219043607fc11543a7868627d21cbc0b100350e3e237838682d305a4220838685630ac44dc4371888610fc1c3435987ce0b02181c30306490cce229845705810ca62118476864f10dc19242ef935606c206bc0d7028d0bb64ae81fd11910b2e086822881c7038c0a342bb80620e8c52f40e981ca03a40a34289944a051a01dc03b0fb50a1e205880684ff03ec08f41df937e12320a5c2810295061e0c38606834f09ac3da82028047143c01184f509da1e820c3c6fb05c21c020c0c36f07ae0bdc19382d0824f10d40c04009900e00242744103843a28140d383a907a1001608180a1000a049c1c184a7095e09d415d848d030e048c31c84af094e1234411881d104212043834187823e09a209ec3330295049e09e83950576059c09384a907520fc42304167882e161a093c13d0576049c24f841907e20f4a093c13d000a00443ab82c1024e0b4c0a5c3e705a1049e09e82890581040e15d802b00c203a408181df083d040e15d827f030e00141ca83d10752049c03089ab0206105c20c831700221d5c0a5828702ce11a449a428788f20a1a144c33305a5049e15d8005072a09fc1e883a91356040c20b841900221d5c0938934850f0b4c199847684ff0aec122c31d00c108ce4f7835883cf0b8435d41e18c1e0b84397416b900618420b3c6230ebe0b8413f41038576079c03040c784ea10bc1604005800a040c0638397094a0dfc1bd82bb08da00ac02f81610eae1f940b340058206031c1cb80050fce12941bf837b057611b4015805f02c21d5c0b3c09f05a607841768232800b0014142810300561d5c15d846d094a0dfc063839b06f60e5c02f816105a6027c0f082d113f201c411987c10fba059c3f583df0fda10740b5423381ca051a0f0c2f30672) (ReplayFast.packedGroup 6 0x11ac229405380a601ee00f8075849e124a029c053003e02f40414053806e106400f824f01be014c036c8f70921014e01b83cb003e02f402980c8806f00dc3758a03003e093c02b80bd047600dc00f80c9136a14b42b187070b36199a022c0fb024500de1898037003e093c18c80450dea18f437980bd0cca01b402b86f680db0724366801f0896125c12a80c30daa158437286f10a3a1f5c0368a430db901b60c4818b086e1b72022c319006e007c1278045017a014c02bc4cf00d9014e4da852b0b1a13dc2d1801f016a014c18480a880a7132c1d281150cea19dc2428a38808b072438f86d30c8601ec262815108920a0c38a852707f6020428b81bb0312062c21b86e2806f01143758045006e0c4c3794037808a18f403a86f5045200dc33280db0de2111406a805703921b3431e86f5003e03cc12a855d0dca145c1a581890f4e15c402940db80ae030e0608153069a07243668273003e03cc1d385610ace043c2a584f105fa020414b80538b7e1bba01bc0450c7a01d402986f1006e015e0c986f6806f1bd40ae8153003e093c01b804b02410116022830700ea015c022801f039202f406140c98fc61c82061c2290fde08a406a84450f4e0d2c31c40bd803e093c092405786120112029c22901aa09dc00f824f01be0574090815d013e014c02b8288808b280c02240a98cda096c38c404580ea01ec022832480f7072438f86d30c861c5c05484c502a210cc141852b0a4e152c2c6851705fa030c14b85710b7e1c52022c075045601141148277003e093c06f82ab051601ec4ea828d0156081410781db03ae0ff41dc838706b619ea022c01f049e012c0548125008a064c05a40a98e3e190c11a8716808b26d429584f70b46132c0548045147901d603a8319062a1c0205ac64504b618ca055c4d5024501d618583190dd60d7418c8075003e093c0e485a30df212fc24986390356050a041c70704b6199a03ac04b00ea1baa03bc25904ae19da03ac9b50a5613dc31f8a3b0df901b648f848e808b030408a866c803f007c351801f05161a9200fc07700ea007c022887100da27541ca8905033602dc495406d80ee007c022806c80ef01d41b8807700b2027c050801f008a037c0e4881313aa00d4364875b019612241ce80f7062e0ab4158407780ea0dc4022801f13aa00ac01a82b90f7501d64ea807700ea0f0c1e3841709a6007c02280df0392103c04a890510e2066c49589e50f4e0fd422b85bf12a6052c49e82e912a901de18e8075000a12e42df4075803e038a036c9d500c7256448281a110e1013e4ea8828806b122c482401f809e072404180770106013c031806d003e087418b830d0832105c1dd804500ea12a401a81230e0a039c21986fc80eb114c0db86d6803f018c1dd806d02c2020c03a804f0392271c00f830f0e0a1bac36786df024e1bf2031c083009e072403b8075008a018a03bc1890f4e16fc03b406d809e020c0368a03045201943f7406d810601d4022806c81070adc041408590ae22dc0cd88ae810701d4027804513aa209418d807b93aa08a441c822a80ef1c1437586cf0df613142b889c104f901d607682b909ce013c114807501be00ac064822e80eb03b425c404f808a0724027822106421164191831101da01d43d3882513920a8203ac5bf003d013e22c804e803f1bac36786df0e02007c37d404f808a013c18c806d80c607241f2406393aa2092027c4d3008a013c10f8319123e123c50186d7024a18fc38387010232199a027c04b06320cba022c06d008a1a8402781070d62131413e852b0a4e163428b807500c60eec03b844d0d3a10c4502406380da011402781070d621a8403d869b098a09f4293851700ea018c34e84a51409018e35084c504fa14ac2c684350a36064c359404f80f6011434d86a100da103c04a863b02a209ec29585270a2e01d403186b1098a0824027808280c70114350807b0c76054413d85270a2e01d403681c909a6018c05e80bf07821a72031c69b02a209ec29584f700c6036c05984bf0cb901d60e481d90d31013e262815104f614ac2c6854b04a228e417e898d0f5a02d4214804e80c7012c050809f071e05cc34e80bd04ee019c03a8147072614ba022c06d01fe137c0e480fd00da01ec05580ff008a042c0d189ff1012018c154841709aa02141358265073211ac10980f08347106421b82b7096d042e07e807b00c603fc03681c913ca1edc02280ab082e103c04a84f3034611e41b4857d09da0004085826507320ea41ca8346834701ec07f8274808b02ac036807b01fa018c07f82a9082e0eec0e481a304320eb4022815d04d60994274839884330eec40484e90431068e05581c9034503fe07e80ab06e103f603680fd09be03f403d80df013e0164028805504660ab419380ff07d90c9e0b080f7023d08ce02a805100b2027c06f80ff04cd03f603d80fd032609d207ec06d039203f41198327055a12c4364802b0516165a193c0a100f627dc135423381fa012c145832e81fb012c055806d039203f42678361034503f603d809f0142012c05581c904d6099c1c281a301aa0e2a055c07b00da03f403180ab055201ec11980fc84eb12fc1354233882e037c119841701be099c21783f0815703f4036807b063a02aa119c8f507e102ae1e183cb078e105c26980df03920034119843b064e)))) (q (q (ReplayFast.packedGroup 6 0x19cc1de82df00b503062fc8127018219c2093c3130ccd016e02d866b052e0d12044c667062619c404486730802049c33540898cce0c24432866d06a20fdc200840d0ce6198413983130ce2131c17286690bf2009c0448633063219d432e8433077a26343cb805b0b22162c14b854d0a0a20343c5832b0cdd049e00f82e10bf1030617286730cce030418d86328183199c06083090cd9030600f86710bf2197406084f90cc9043e013812a81e70f5401b40ed8e9e1854171874681d303b4059408d8276023206cc3010649035e2ff8754818b1c044dc86ea81530e4c0be82c08147193432980c50c91023e21181c680eb043c22d407186fe0de41e7406f811e081202cc06f047e0d7c06b405380ea0c12022c04500a50156079829f0295014619f86fe804f0584111802703ce015402880df0461009e051809f004e01ec051805914b20de41ba8373003e0154028830d062e03a43fe82150215009e0518291004e01540c140278146039418e830d062e0a4402a80510446058404f807b028e009c26c8203015212b400d4027824e027c072816100f6051c00f8059021e015402880d908c601c40db8467101a20b41d084b50286009a0dbc0590173007c05c412780f6027c00f8059021e01440b080d9135211ec0938985054e0b141be81b70d461b5c00f80270aaa1dac16140a382c2021e04380a28447088c043c087006d088e0b080ed0145043e1ca810e804f241c4a2895f119e2204013410f821e039a0a0c71d044502360a080b1011908ce35586ad067a1aca117ca25072d089642b88dd034222ba09ec0710279032613880c884471c8438d83410ce107ee0848117022a220a084c8c912ae044c44c40d186fa10fc06840bd821202f448681fb115901d6250807482af055c24c422191b6243c0fe8972843300fc236421582760bcc16c42138036023420e4199841a0662107c7790eea0b7c3af41ed8c0a1b0417286be811b02340f642098222229a006c223001901d625484b1096601d2102c3d512f6068a0fcc21d016507de48788af0226223209bc3e9048204dc0b241ef882e031a0f5c15b03cf27ac08f41e58d0e0b8434141e38f8625a4242896083b31d7c31182e10ee905f612081c8815b0f7c0be4077815a01da0b5c16b0e79075e04d860283ab007c05a41cd83de00da0bec3910fb205f20e5c87903fa21520e4c3e908ed06ee01b808709c506de05481e28363135c50041ab909a22740d0888a81230b7404889fe8347103404981c6833f18140f386be831706fc01b40bb837e02ea0c4c03703a2021c0e3417f87aa073a0b4c89d109a067c448415d880e00da0a6c873090221da087c3ab079d0426176890481af02a40f240b393aa0032056c1690e82097433e400d801a01ee13c8037829a072a006c00d04520ae403080a1006e281c1928445015a08a403080a1140e0c9406a844504560e8400f81cd013e20e403d87cf038e0624047c9e305b500de0068229057200dc0478445015b0db41f0408f864a21ac030802b08c212844cf4037801a0ae401b84b900f70c1c3f78228806f003415c8061003e073401b84b907a900de0308125003e073402589a9021e08a4030801f07a6027c273886b052202b425b802b06da128c169897d021a071c1dc89ec801b003415c8061003e073427384b9043e0c5400f804b07aa1be405982d2801b0ae403080a1013e00342738225006e13344ed807b04c2268c084830b01ad01ee15c800d00c2027c050801f039a00dc11283a1011e081201bc2250572018400f81cd013e139c01b897b00f500de01b824f057201841858315003e073402583d502b901ee0bf807a806f0ae418a8125006d01ee03d8332831305fc1988061003e073404f84e70f460a941bd834b124505fe44783ae811f1334047816503aa0b040e38439047e035a087c7530ea2193c39c8749021e05ce3a9873904b61a020b4c25904ae1a320aec651088e1cea0a6c01f039905160a28214829703cc488407b80f6071a056c4a1088a12da054c0ad0151041e08382cc823b0b3c083c3e306b103760a5811c8167053439d823905a2091c11d810704ae09ec29584f70ca202cc06e4153880a0d120a6c3e307ce0cca0a5c9c30c520b843c0412b8972039a093c9a90ffa1024034412189ce1eec055407b87d226b403d81b0823b189c3bf82e30f1d046625884ab084a1012087c4bb0f59042e407874c820f163c3434105880a0b7207fc6b90ea20ef43a740fd83ae0924254834a81ef04cc1eb40f381e607dc0f588c481e725240f888dc818f134c06340f1871205fa061c14d0185039e178800481c7041419b40db856a0c7a064c3510ad5030e1a783ea817b07dc0fc88d4816b1c3c30482e10e1102be101812b040d02ae27d8a0a815302bc0a3408394d228844c9407b8482081203bc6790e4a096c396407582d20b02029c6db00a61b52022c0770fea1bda01bc6670e0e1c044f986ea803f00dc00f807b0d65007e01b86a1003e093c12d82530cba011434f406d829a0a0a01bc06d006e0c6c375406d803e01b403a801f010600dc00f824f01be047412780aa80db0c6c01b405384b6198a01bca03006e106400f824f01be014c05486f700da1baa054c0530de600dc20c8417003e037c05e86650686095437286eb0c7a0eec1e583c9078a1bd422183568103) (q (ReplayFast.packedGroup 6 0x258444d895f10e6056449640af805a020c0798090805b0c1c18b8315062600b40578a110ea2193c3a4873902e610cc07f861e815f020c0bf80ec805b0c4c18b802d024a261c24d80fb04ce07440af8365094212fc0158a5901660ddc09080ae81db0c4c076412d893e0d92016c31300590446200892e81070aac37c405f925a258448384e510e500c609389d5003a222c48281111216022c4838125090e1a3402b8688803b220c0ce803111a2007442a88d3005600cc46581a502fa22d2018c01d024e215200ec8d313aa22b41c88083119a06b446883950136007415b812d117606bc4f181b3006206fc45a819b00be156a018c167031622d411e803103360634063839b07a104b646989d5115a0e440d688d1072a026c4e8812d09de066c2bf88b51322103c1aa408391a606740d688d1013600741c880830a6a103c16b8143119506b64698223033b2754456419983962172001c09b072217b4398850f0006295a0cbc8f5018d03d620880f4831f22244b3416d83fe05b20c0c50d06de1382052c125014905c60f285fc82cb007c0bb83fc801f06cc007840681ef07040d640f581ea141206dc60b004e190a05cc0b9030d008e089856503fa008a052c05f00b501ee18b807b0326036a03dc0f700f60a44508817709a2036c24681df06ca23d41d68135045227540e380a5040503de14880db142205dc2688193092612344f781df06ca0eb447a80f681b728440e8403983ea059401c81f101b505960f9826e80f7261c268833b0925016603d8058815301ec05440a580f6029208ec07b0239041e03d810682a301ec0b2412b80f60fca094c07b0705042e0e286c8818f01ec1f840918216007c4fe408582921f2a020c07b02b60a22019c02b0081009620083d50121002609488dd110a00240938856801304a446e88c9001204ac46b400993aa22bc46f80c7112623240258085132a04a446e800902a222f2004c033050a026c46f89d5115e031c44988c9132a07a40258085004a0f7c4ee8843001208b40d98199118505460df89e5041a0512063c12911ba0adc28784ed11be274445e89d5115e26740018391004a15ec46c809b0e62012c09488dd072a275400a808511922144047845102ce031c4f1412993aa0eec0948225115e237c44282311436224a094c12905160542094c88513aa22bc09488df0a7a086446b81a5116d05461dd88df08260ae401c88db090205420a1c395028d04a609482b913aa237c00f82b711ba08940a1412991be05c420988dd003e04a44644171803e1c0a053c0a708c9056600e84130429002614381d3001101b6264806c82af213c0f341518ea6015c3a7411582a2045408888a882a322940898970827304e408a8113114504e6104896e826f01bc01b411b933217f2020c041055e0172084c02b046903f60ea887e81af009c25b40d3887e1cd2052c49f014903260ac835d0476009c0ab40c1827203f2052c4ab026d027631d80270c05017e0fd810911360444467402985720274015802700be0ae404e8029004e12e41858634805302740138445087208a4014405f81a6017a014c2b9003e042c148802905720274222843d014a009c25980c9015e0302064c4390605029615c8027003e194439d809d08721d74218810b052208e408d84410942065c0ef820e813b0ae4013801f0e76012c328815101ae27ec27b852b076626d43b8409785a60d4a03cc9d5040500e601c82b711aa00e40eb81288073221c11b885b057223b401c88e513aa22cc01288eb071a104c2bd80830f8e025411f403991da23a4475823710b62754459802b007206740be88b8807323ac209823710b6275445980250056224c21580390a0e143c28588e307be0f6c1ec85130a8213b429f857900820abc45f836902e201cc23f801b014a0dbc1b588e703020bd417b82d505f20d0419e832d05d6261403c8097013a22e400180c9031d08fe11b885b13aa22cc475819d043222e211bc8ed110e23ac4ea88b304470684216850909ba08c20ebc223046e216c00f81d7110d088e12088eb046e216c11188b9033608fa120c23710b6068411fc9d5116508de07488d48447088c42d8037036606fc45f88ed1086221a11ac03f00b908c61c68413092a00e2111c10f057a2352093c10f024d085604d82ba83df04ec09a811e83cf049402d41e38a66136c01982d7053a0a6a067c0cf00a5071e0e880370806071a0dbc1e312ba255c240895a836b113c0f741a9804e08aa0d2c19d0855022e2098908802f005c00581a9011505f601f8161857201720a5c027016503c6088805a81b7225c4ea890301e2253c06d8929033a0e8c1c6814b077e15d4288889312a1052e078894f082625420a3c3ab036903c646380db1252275448180f110de066c44b809b12a20e442ad8113129903c608782bd128d039e22c87f281b703c44a780db01ce21bc08782bc81cf051c44b40db912e03c44a7814710de0ed44c780db01cd03c64a88037037e24ec0d98897034a14542bb80f080cf087c0334147806e051c4a8405d80ba009c02f41478366210c0c5893a8287104c357412b88b20192093c53d01cd030604f8420811f0e541aa4089827603ec047405b80b618cc18d866680b7199c093867101120c6433a805b0cda030400f823710cd016e32e81270ce2130c04480c1003e) (ReplayFast.packedGroup 6 0x92a02dc00301650146001816a809f000c08d404781be06d2020c0df011900fe06f81048077000c1fc402780060a6200fc0df0501006e001862c801f000c0e8400981be006a002c60100070014404800f0006275400481ff004e019c17d801e804f00fc001803b005a003c4ea80050012009c26a880903fe02c4114821102de18d40ca804700820a9201dc00f004e000c4ea8009007e05b401683248007003c013803b045500060ab80010342000a020c0830526084a01dc319003f007c381804100761274028804f0ef61a343a0806d0a56163426486c3077a2634088405180820c5438286eb00b62054295858d0a4e09b40288041060e12f437f86fd08be10cc07a898c80b7009c01d873e80a3010400280dd09c5013e508804181721c040028201006e1be402d86eb135e01442d1400f8082003c01f801f00e202e41ca806880830adc007c00f13aa010403580750342013c49f803700d601d40d08965000a06cc42181aa809f001400f80fa8083010400f83190e0501060208005009d01ae0028875082621da020c02d004e00fc192806b0a320102035c027007e00641488293064a05bc06c897b008e0edc0ca81bd054a0bfc10b8213058e07742fd4069803e04fc0a3815280c300140304063803e05dc0cb405d8196001c4f44055899e167401b806507a900ee00284be80130154004803b000a1354091805b012a07a402e811700bd0176426888b1122139444f403b801201540028863001f00140dd801f0d8e1a8c01b82ab07a90026007800908b2009c114400f80aa001426a8123001e00fc02d801f016e0014013803b0cb218ec35080bf022a0fba01dc05b003e02dc0028413082a000401d805d0702124c3cf405d817e016c0a480f1022e021405384f706c61bca01dc005004e025404e80db0702045c2d1863c801f002401388610dbd002602a800510121354013801f043e021c06081630012003c07b89e3007601a4363400f803e00140438163004e202410f82cb006e06240d1800f052203f202ac055107225ea02ac02d107200fc020c00d017100fe00281ba807b00dc1ea80b88077001426a8027101208a40608123104a0b4c37440298d6e197c36180c30d79002600f80e6800b052c01980050012043c0dc8028800b0014004c037007a284401382b906ce275400f80090076035c0c4403d814200fa004c027014200ac0b08129007a027c15c8367070a002401fc4a306c9002600f81890112278c2344005804e00ac0b0803d00660ae401484b10c69000e09281f700b5000600080e912b100064ba89d50002209443e89d50006228a000c00510fa00044518009128211c40e7400980022602002c97510fa2754002800907ba25b422e88a3104a000e04d8002801325d400289d5081e244443e817903162092002c00512ea103c4ea891110fa00844a08055015900164ba840f10fa2754488800512da228c04d8003104a11744a089d11442022a002c9d5122225d41c8840f10fa0f744c981790aee018c412803f138a25044b5806b03c5000e4888975072229042ad40019146001443e89d5122225d400189d5122225d40028027012a018c41280090082265428784ed02720002020c1e91362015201fc20d0175001e03f800700ba00fc07e8401056607bc16e403f800e0a2c02e40078636007c03f8187080200fc02082dd08e6001a020c01f00fe024c0c3400780fe039400f8187000e04da01fc10b003e05dc01f80370386039401580408217017401b81c3021601fc15982dd051603f2049c093006d01fe189831700bb007c030400b93c60e5415b805d08c6031c00582ee80b3024c0d18059091100964c2802480fb01f403f872282230c1c3b3401380260c2c15341078bfa184431180b50c3500361ea800c81ff0df41d6863080a726ac032805281f7120c41440f3872a2142076c39507a1037609d8135025a0ce2040c261010100b6145802c80870784399400d8322010c00640d7834e081a069c1ed0222067a067c41908aa0f3205bc71105161c0a05ac5c10a9e26ea055c26504d627bc1cc408b87222642022c3cb0089016609d813100b101d6045890a80e7183435a405d935a002c0398462808b043c122403b808a09ac0024029868a00a201ac9ff1066106a018c43b015500363d383b105b9001607480050572287c00682b9000a124c0db81d8800b003415c8035060e26a4013800500561eec018895b12b222644a981a5125500d6014800d8572275400682910031005600f8110801b00ac14a803b058a0b1c16480150066119c06784b1094610040068317133e0182006c1270056017401f8035092607b406b8075001a08cc11086d6807700ac01d805c806b03a401a40b381920fe433f40af872a02da04bc9d30255006600c802d010602441838317062a007c0308091144e193c4cb805b0ea21ce43a48847095d020e04180f2805b006404181cd0032007c18980b48033020c00c802d02fe037200cc02d010600641a280fc803302bc15c84d5051a0a3c15b802d010612ac19c80190ff602cc25f86c5030613041d08096816702bc14680df09560c6401382fb0456034c0ae4019815e0ae426a84ab0672128c25884bf06320a3415b802d0106041c1f1811d07aa102400c82e7023202cc0d481db05f502ce00884ab094612341a989bd12c6))) (q (q (ReplayFast.packedGroup 5 0x100c00c8009002208a401d89d5000602e4351800d135e0f540198065055a050442240138036014405a807080230044000821d004d0046000821d0012000c192844501aa0044009821b054a082a009c401000208744ea800900060064008832505a6111406a812f04860b241628013002a005c13480f30559005e00c829300d90056127800100060e6412f81410189004e12188390001004600081f903fe055a000c009000208ac003c061005d000601b8001000e100c055400b80960052000c00b0026000c004801100020a8c25280cb0436281401b80eb00b100060098185002e015c00e8001024a01da000c0010d6900760c281448003042400040178dae004410681850179004e0048065000600f2008c9d50012089c05e86d6800f001c01040098012002e00180b88013134c2ce845909a600642ce8045078e0f0c2008063018e011c00f831d05a60a4c18582c705920094194803100f201040c282dd0026054403c803900d60152001c31509ae000c2ce80650c8d000e18b8307062a004419a80610032289c03d84d705a602bc0768291052628541ff83a9026204cc09a80490006038c07c80090086040402a801d01fe013c0f481830016026c089805e80070ea415f806113560b4404b8003002e11f41a5807d00aa028c04d804d0051004618a8019144e01ec26b891f0362106c18b830705a601841488a15057e016c0b28133002228bc01a82cb021a015400180a30132026c0b48028809b01341cf405b923e135c12687d31429010e11480cd045500be0138054800f018401d800680570014011c05100ce1f140214021807607aa005c8a111160154010889f072200740fe802302f6142c2bc800b112a00bc240889a8017222c450801d03fa0adc1ca81670d6a038400582068047222c450801d03fa0adc1ca8055004213cc0478167075a02bc067840f008e018c22780c7015a007c44a81c9037e02a406889e4802b275402a805b00de049c00a8909113a257c011801c802b0ae401581270826042400e870300fe001c00a806900e2053c089888080df049c4b38413057200ac0938703021201fc0c7806880b7015415c8127005601840848501062e01a202ac05513aa217202ac84d02ea21e40a6887703320152006c97b001901561c88995030226da01dc125062e0154131803a80ab016c18b815b063a099c4d38055023e04f4169809080b7056c13f403b8076056c51b821d006e01bc05c403b82b627dc092400580760324002805a80bb087402e400582aa0012001c003020d01c6001817080a7037c029406d81be08ba035c00300e5010e001804280d3000c06940678006) (ReplayFast.packedGroup 2 0x20409b86390045002e01b8007001a0eec00080090006275410380d7049e08140154007806e00340038001000600644ea82d3014a080c1a482050171001e005830d001a001a005c00d0016000c004800d064a000407789eb084e017400c8193094a247c1698707140a0ce415f8291130a00fc009400d806e)) (q (ReplayFast.packedGroup 1 0x97c0924003800e0e54002800900062014192857300a50016003800300120004002839500ca03cc28c8103064900160058007000600141dd80010012) (ReplayFast.packedGroup 0 0x7802d0002001c00289db083200240768003012e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14853 : (runProg 6 (evenMask 217) (s14853,get4 s14853 0) p14853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  intro h22 h28 h36 h38 h40 h70 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s14853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6280 u110 110),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1325,(R u127 Z2840 127),Z4764⟩,⟨⟨(R u15 Z320 15),(R Z6881 u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1630 u24 24),Z3194,(R (R Z5148 u36 36) u38 38)⟩,⟨⟨(R u79 Z657 79),Z7224,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u108 Z2224 108),Z3462,(R (R (R Z5378 u22 22) u36 36) u86 86)⟩,⟨(R (R Z912 u84 84) u86 86),(R u113 Z2534 113),Z3823,(R Z5793 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6526 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1430,(R u113 Z2953 113),(R Z4866 u36 36)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z6981 u28 28) u70 70) u122 122),(R u88 Z396 88),(R u88 Z396 88)⟩,(R Z1812 u97 97),(R u127 Z3249 127),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96)⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z7290 u118 118),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,(R u108 Z2287 108),Z3589,(R (R Z5414 u22 22) u86 86)⟩,⟨Z986,(R u49 Z2597 49),Z3882,Z5890⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6700 u110 110) u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1491,(R u127 Z3061 127),(R (R (R Z4943 u22 22) u38 38) u86 86)⟩,⟨⟨(R u15 Z519 15),(R (R Z7095 u28 28) u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1894 u38 38),(R u63 Z3268 63),(R (R Z5274 u36 36) u84 84)⟩,⟨⟨(R u79 Z751 79),Z7441,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2358,Z3697,(R (R Z5716 u36 36) u96 96)⟩,⟨(R u88 Z1159 88),(R Z2671 u36 36),Z4186,(R Z6106 u74 74)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z6760 u110 110),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1533,(R u63 Z3128 63),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z7127 u74 74) u122 122),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u40 Z2039 40),Z3324,(R (R (R Z5343 u22 22) u38 38) u86 86)⟩,⟨⟨(R u79 Z789 79),(R (R (R Z7683 u28 28) u110 110) u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u40 Z2469 40),Z3760,(R Z5774 u36 36)⟩,⟨Z1283,(R u49 Z2719 49),(R (R Z4306 u22 22) u86 86),Z6198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6292 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1364 u28 28),(R u127 Z2849 127),(R (R (R Z4790 u22 22) u38 38) u86 86)⟩,⟨⟨(R u79 Z335 79),(R Z6901 u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u49 (R u1 Z1679 1) 49),Z3200,(R Z5154 u36 36)⟩,⟨⟨Z669,(R Z7235 u28 28),Z669,Z669⟩,(R u108 (R u106 Z2270 106) 108),Z3489,(R (R (R Z5382 u22 22) u38 38) u86 86)⟩,⟨Z917,(R u49 Z2542 49),Z3854,(R Z5808 u38 38)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6600 u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1445 u84 84) u96 96),Z2980,(R Z4873 u38 38)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1817 u97 97),(R u127 Z3253 127),(R (R (R Z5202 u22 22) u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z7331 u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2300,Z3615,(R Z5547 u36 36)⟩,⟨Z1063,(R u113 Z2622 113),(R (R Z3986 u22 22) u86 86),Z5968⟩⟩,⟨⟨⟨Z139,(R Z6714 u70 70),Z139,Z139⟩,Z1496,Z3082,(R Z4981 u36 36)⟩,⟨⟨(R u79 Z543 79),(R (R Z7107 u28 28) u74 74),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1901,(R u63 Z3273 63),(R (R Z5282 u38 38) u84 84)⟩,⟨⟨(R u15 Z759 15),Z7585,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2374 u38 38) u42 42),Z3716,(R (R Z5755 u36 36) u38 38)⟩,⟨(R u88 Z1218 88),Z2685,(R (R Z4254 u22 22) u86 86),(R Z6140 u74 74)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6775 u110 110),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1550 u86 86) u96 96),(R u127 Z3153 127),(R (R (R Z5079 u22 22) u38 38) u86 86)⟩,⟨⟨(R u108 Z609 108),(R (R (R Z7169 u74 74) u110 110) u122 122),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u40 (R (R Z2053 u36 36) u38 38) 40),Z3372,(R (R (R Z5354 u22 22) u38 38) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7687 u28 28) u118 118) u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2510 49),Z3765,(R Z5779 u36 36)⟩,⟨Z1288,(R u113 Z2744 113),Z4510,(R Z6220 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6436 u110 110),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1376,(R u40 Z2865 40),(R (R Z4849 u36 36) u96 96)⟩,⟨⟨(R u79 Z344 79),(R (R Z6920 u28 28) u70 70),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u106 (R u98 Z1755 98) 106),(R (R Z3227 u110 110) u118 118),(R Z5160 u38 38)⟩,⟨⟨Z688,Z7245,Z688,Z688⟩,(R u108 Z2278 108),Z3496,(R (R (R Z5387 u22 22) u38 38) u86 86)⟩,⟨(R Z964 u84 84),(R u49 Z2548 49),Z3863,(R Z5813 u38 38)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6660 u105 105) u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1465,Z3018,Z4891⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z7050 u74 74),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,(R u108 Z1852 108),(R u127 Z3257 127),(R (R (R Z5206 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z7341 u28 28) u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2319,Z3620,(R Z5611 u36 36)⟩,⟨(R Z1074 u86 86),(R u113 Z2633 113),Z4026,Z6020⟩⟩,⟨⟨⟨Z172,(R (R Z6727 u70 70) u110 110),Z172,Z172⟩,Z1503,Z3106,(R Z5013 u36 36)⟩,⟨⟨(R u79 Z555 79),(R (R Z7115 u28 28) u74 74),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1923 u97 97),(R u127 Z3293 127),(R (R (R Z5318 u22 22) u38 38) u86 86)⟩,⟨⟨(R u15 Z764 15),(R (R Z7632 u118 118) u122 122),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3737,(R (R Z5759 u36 36) u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z2697 u84 84),(R (R (R Z4270 u22 22) u86 86) u96 96),(R (R Z6163 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6818 u28 28),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3164 127),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R u15 Z621 15),Z7177,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2104 u42 42),Z3405,(R (R (R Z5367 u22 22) u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7728 u110 110) u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2524 49),Z3794,(R Z5783 u36 36)⟩,⟨Z1296,(R (R Z2777 u22 22) u38 38),(R Z4574 u36 36),Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6482 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1392,(R u88 Z2903 88),(R Z4862 u36 36)⟩,⟨⟨(R u40 Z360 40),(R (R Z6971 u28 28) u70 70),(R u40 Z360 40),(R u40 Z360 40)⟩,Z1783,(R u63 Z3237 63),(R (R (R Z5193 u22 22) u84 84) u86 86)⟩,⟨⟨Z694,(R Z7261 u110 110),Z694,Z694⟩,(R u108 (R u106 Z2282 106) 108),Z3553,(R (R Z5407 u22 22) u86 86)⟩,⟨Z969,(R u113 (R u98 Z2577 98) 113),Z3874,Z5826⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6692 u110 110),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1480,(R u127 Z3050 127),Z4917⟩,⟨⟨(R Z483 u42 42),(R (R Z7067 u74 74) u122 122),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u108 (R u98 Z1859 98) 108),(R u127 Z3263 127),(R (R (R Z5268 u36 36) u38 38) u84 84)⟩,⟨⟨(R u79 Z747 79),(R Z7395 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2344 u105 105) u110 110),Z3665,(R (R (R Z5708 u36 36) u38 38) u96 96)⟩,⟨(R Z1153 u24 24),Z2645,Z4090,(R (R Z6088 u70 70) u110 110)⟩⟩,⟨⟨⟨Z185,(R (R Z6744 u74 74) u110 110),Z185,Z185⟩,Z1513,(R u108 Z3117 108),(R Z5018 u36 36)⟩,⟨⟨Z565,(R Z7120 u74 74),Z565,Z565⟩,(R Z2025 u104 104),Z3317,(R (R Z5336 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),(R Z7640 u28 28),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3747,(R Z5764 u36 36)⟩,⟨Z1264,(R u49 Z2701 49),(R (R Z4290 u22 22) u86 86),Z6170⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z6828 u28 28) u122 122),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u127 (R u79 Z1599 79) 127),Z3177,(R Z5105 u36 36)⟩,⟨⟨(R u79 Z646 79),Z7191,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2189,Z3437,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86)⟩,⟨(R Z887 u22 22),(R u113 Z2529 113),Z3813,(R Z5787 u36 36)⟩,⟨Z1306,(R u63 Z2824 63),(R (R Z4752 u22 22) u86 86),Z6260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6286 u118 118),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1338 u74 74) u122 122),(R u127 Z2841 127),(R (R (R Z4768 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z6889 u28 28) u70 70) u74 74),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1631 u24 24) u28 28),Z3195,(R Z5149 u36 36)⟩,⟨⟨(R u79 Z658 79),(R Z7226 u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u108 Z2225 108),Z3465,(R (R (R Z5379 u22 22) u36 36) u86 86)⟩,⟨(R (R Z913 u84 84) u86 86),(R u113 Z2536 113),Z3842,(R Z5803 u38 38)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6530 u122 122),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1436,(R u113 Z2956 113),(R Z4867 u36 36)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z6989 u70 70),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R Z1813 u97 97),(R u127 Z3250 127),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z7291 u122 122),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,(R u108 Z2288 108),Z3591,(R Z5465 u36 36)⟩,⟨Z1023,(R u49 Z2598 49),Z3883,Z5918⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6704 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1492,(R u127 Z3062 127),(R (R Z4948 u22 22) u86 86)⟩,⟨⟨(R u15 Z525 15),(R Z7096 u74 74),(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1896 u38 38),(R u63 Z3270 63),(R (R Z5276 u36 36) u84 84)⟩,⟨⟨(R u79 Z752 79),(R Z7567 u28 28),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2364,Z3699,(R (R Z5719 u38 38) u96 96)⟩,⟨(R u88 Z1161 88),Z2678,(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z6108 u74 74)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z6762 u118 118),(R Z193 u84 84),(R Z193 u84 84)⟩,Z1545,(R u63 Z3140 63),(R (R Z5074 u22 22) u86 86)⟩,⟨⟨Z599,(R (R Z7144 u74 74) u122 122),Z599,Z599⟩,(R u40 Z2040 40),Z3325,(R (R Z5348 u22 22) u86 86)⟩,⟨⟨(R u79 Z793 79),(R (R (R Z7684 u28 28) u110 110) u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2477 u44 44),Z3762,(R Z5775 u36 36)⟩,⟨Z1285,(R u113 Z2738 113),(R (R Z4310 u22 22) u86 86),Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6336 u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1366 u28 28),(R u127 Z2850 127),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u79 Z340 79),(R (R Z6905 u28 28) u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u106 (R u98 Z1749 98) 106),Z3201,(R Z5155 u36 36)⟩,⟨⟨Z671,(R (R Z7236 u28 28) u118 118),Z671,Z671⟩,(R u108 (R u106 Z2271 106) 108),Z3491,(R (R (R Z5384 u22 22) u38 38) u86 86)⟩,⟨Z922,(R u49 Z2543 49),Z3858,(R Z5809 u38 38)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z6616 u110 110),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R (R Z1446 u84 84) u96 96),(R Z2986 u42 42),Z4877⟩,⟨⟨Z429,(R Z7040 u74 74),Z429,Z429⟩,(R u108 (R u98 Z1846 98) 108),(R u127 Z3254 127),(R (R (R Z5203 u22 22) u84 84) u86 86)⟩,⟨⟨(R u15 Z730 15),(R Z7332 u28 28),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2301,Z3616,(R Z5548 u36 36)⟩,⟨(R Z1070 u86 86),(R u113 Z2623 113),Z3998,(R Z5982 u28 28)⟩⟩,⟨⟨⟨Z141,(R Z6715 u70 70),Z141,Z141⟩,Z1497,(R (R Z3094 u28 28) u44 44),(R (R Z5002 u36 36) u96 96)⟩,⟨⟨(R u79 Z544 79),(R (R Z7109 u28 28) u74 74),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1906,(R u63 Z3274 63),(R Z5288 u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z7587 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2401,Z3719,(R (R Z5756 u36 36) u38 38)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z2690,(R (R Z4258 u22 22) u86 86),(R (R Z6148 u74 74) u105 105)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6777 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1552 u86 86) u96 96),(R u127 Z3154 127),(R (R Z5080 u22 22) u86 86)⟩,⟨⟨(R u108 Z610 108),(R (R Z7171 u74 74) u122 122),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u40 (R Z2054 u38 38) 40),Z3375,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7702,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2514 49),Z3769,(R Z5780 u36 36)⟩,⟨Z1293,(R u113 Z2745 113),(R Z4522 u96 96),(R Z6226 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6450 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1382,(R u40 Z2871 40),(R Z4855 u96 96)⟩,⟨⟨(R u79 Z346 79),(R Z6929 u70 70),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u106 (R u98 Z1756 98) 106),(R (R (R Z3228 u110 110) u118 118) u122 122),(R Z5161 u38 38)⟩,⟨⟨Z689,(R Z7247 u122 122),Z689,Z689⟩,(R u108 (R u106 Z2279 106) 108),Z3498,(R (R (R Z5388 u22 22) u38 38) u86 86)⟩,⟨(R Z965 u84 84),(R u49 Z2550 49),Z3864,(R Z5816 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6664 u105 105),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1470,(R u63 Z3024 63),(R (R Z4905 u22 22) u86 86)⟩,⟨⟨Z471,(R (R Z7052 u74 74) u122 122),Z471,Z471⟩,(R u108 Z1853 108),(R u127 Z3259 127),(R (R (R Z5207 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R Z7342 u28 28) u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2341,Z3642,(R Z5613 u36 36)⟩,⟨Z1129,(R u113 Z2634 113),Z4034,(R (R Z6032 u70 70) u74 74)⟩⟩,⟨⟨⟨Z174,(R Z6728 u70 70),Z174,Z174⟩,Z1504,(R u108 Z3107 108),(R Z5015 u36 36)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z7116 u28 28) u74 74) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118),(R u127 Z3295 127),(R (R Z5323 u22 22) u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z7634 u28 28),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3739,(R (R Z5760 u36 36) u38 38)⟩,⟨Z1241,(R Z2698 u84 84),(R (R (R Z4274 u22 22) u36 36) u86 86),(R (R Z6164 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6825 u28 28) u110 110),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3165 127),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R u15 Z622 15),Z7179,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2105 u42 42),Z3417,(R (R (R Z5369 u22 22) u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7729 u110 110) u122 122),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2525 113),Z3799,(R Z5784 u36 36)⟩,⟨Z1297,(R (R Z2778 u22 22) u38 38),(R Z4578 u36 36),(R Z6246 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6500,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1393,(R (R Z2906 u104 104) u118 118),(R Z4863 u36 36)⟩,⟨⟨(R u40 Z366 40),(R (R (R Z6978 u28 28) u70 70) u110 110),(R u40 Z366 40),(R u40 Z366 40)⟩,(R Z1788 u36 36),(R u63 Z3242 63),(R (R (R Z5194 u22 22) u84 84) u86 86)⟩,⟨⟨Z695,(R Z7263 u118 118),Z695,Z695⟩,(R u108 (R u106 Z2283 106) 108),Z3572,(R (R Z5408 u22 22) u86 86)⟩,⟨Z973,Z2594,Z3875,Z5827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6695 u110 110) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1481,(R u127 Z3051 127),(R (R (R Z4921 u22 22) u84 84) u86 86)⟩,⟨⟨(R Z484 u42 42),(R (R Z7070 u28 28) u74 74),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u98 Z1860 98),(R u63 Z3265 63),(R (R Z5269 u36 36) u84 84)⟩,⟨⟨(R u79 Z748 79),(R Z7422 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2345 u110 110),Z3690,(R (R Z5709 u36 36) u96 96)⟩,⟨(R Z1154 u24 24),Z2647,(R (R Z4126 u22 22) u86 86),(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z6747 u74 74) u122 122),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1516,(R Z3119 u122 122),(R Z5020 u36 36)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z7124 u74 74) u110 110),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z2027 u104 104),Z3318,(R (R Z5339 u22 22) u86 86)⟩,⟨⟨(R u79 Z785 79),(R (R Z7641 u28 28) u118 118),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3756,(R Z5765 u36 36)⟩,⟨Z1265,(R u49 Z2705 49),(R (R Z4294 u22 22) u86 86),Z6172⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z6835 u110 110),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R (R Z1627 u24 24) u28 28),Z3182,(R Z5129 u38 38)⟩,⟨⟨(R u79 Z647 79),Z7193,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2212 u44 44),Z3452,(R (R (R Z5374 u22 22) u36 36) u86 86)⟩,⟨Z888,(R u113 Z2530 113),Z3814,(R Z5788 u36 36)⟩,⟨Z1307,(R u63 Z2826 63),(R Z4757 u96 96),Z6264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6288 u118 118),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1339 u74 74) u122 122),(R u127 Z2846 127),(R (R Z4774 u36 36) u84 84)⟩,⟨⟨(R u79 Z331 79),(R (R Z6890 u70 70) u74 74),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u49 (R u1 Z1675 1) 49),Z3196,(R Z5152 u36 36)⟩,⟨⟨(R u79 Z659 79),(R Z7227 u28 28),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z2241 u105 105),Z3467,(R (R (R Z5380 u22 22) u36 36) u86 86)⟩,⟨(R Z914 u84 84),(R u113 Z2538 113),Z3847,(R Z5805 u38 38)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6580 u105 105),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1441 u84 84) u96 96),(R (R Z2961 u105 105) u122 122),(R Z4868 u38 38)⟩,⟨⟨Z406,(R (R Z6990 u70 70) u118 118),Z406,Z406⟩,(R Z1814 u97 97),(R u127 Z3251 127),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),Z7296,(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,(R u108 Z2293 108),Z3613,(R (R Z5532 u36 36) u96 96)⟩,⟨(R Z1046 u22 22),(R u49 Z2608 49),Z3885,(R Z5938 u110 110)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6708 u122 122),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1494,(R u127 Z3063 127),(R (R Z4951 u22 22) u86 86)⟩,⟨⟨(R u15 Z531 15),(R Z7104 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1899,(R u63 Z3271 63),(R (R Z5277 u38 38) u84 84)⟩,⟨⟨(R u79 Z755 79),(R (R Z7574 u28 28) u110 110),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R Z2369 u38 38) u42 42),Z3701,(R Z5726 u96 96)⟩,⟨(R u88 Z1162 88),Z2679,(R Z4222 u84 84),(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6767 u28 28),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1547 u86 86) u96 96),(R u127 Z3151 127),(R (R (R Z5077 u22 22) u86 86) u96 96)⟩,⟨⟨(R u108 Z600 108),(R (R Z7151 u74 74) u122 122),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u40 Z2050 40),Z3352,(R (R (R Z5352 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7685 u28 28) u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2504 u104 104) u110 110),Z3763,(R Z5776 u36 36)⟩,⟨Z1286,(R u113 Z2739 113),Z4438,(R Z6210 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6340,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1369,(R u127 Z2852 127),(R Z4816 u36 36)⟩,⟨⟨(R u79 Z341 79),(R Z6906 u70 70),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u106 (R u98 Z1752 98) 106),(R (R (R Z3224 u110 110) u118 118) u122 122),(R Z5156 u36 36)⟩,⟨⟨Z676,(R (R Z7237 u28 28) u122 122),Z676,Z676⟩,(R u108 (R u106 Z2272 106) 108),Z3493,(R (R (R Z5385 u22 22) u38 38) u86 86)⟩,⟨Z940,(R u49 Z2545 49),Z3860,(R Z5810 u38 38)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6620,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1447,(R Z2989 u42 42),Z4878⟩,⟨⟨(R u65 Z446 65),(R (R Z7041 u28 28) u74 74),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u98 Z1847 98),(R u127 Z3255 127),(R (R (R Z5204 u22 22) u84 84) u86 86)⟩,⟨⟨(R u15 Z731 15),(R (R Z7339 u28 28) u110 110),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2302,Z3618,(R Z5550 u36 36)⟩,⟨(R Z1071 u86 86),(R u113 Z2624 113),(R Z4006 u96 96),Z5996⟩⟩,⟨⟨⟨Z158,(R (R Z6719 u28 28) u70 70),Z158,Z158⟩,Z1499,(R (R Z3096 u28 28) u44 44),(R Z5008 u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R Z7110 u28 28) u74 74),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1918 u97 97),(R u127 Z3291 127),(R (R (R Z5316 u22 22) u86 86) u96 96)⟩,⟨⟨(R u15 Z761 15),(R (R Z7629 u110 110) u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3722,(R (R Z5757 u36 36) u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z2695 u84 84),(R (R Z4262 u22 22) u86 86),(R (R Z6156 u74 74) u110 110)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6782,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u63 (R u15 Z1563 15) 63),(R u127 Z3162 127),(R (R Z5082 u22 22) u86 86)⟩,⟨⟨(R u108 Z611 108),(R (R (R Z7172 u74 74) u118 118) u122 122),(R u108 Z611 108),(R u108 Z611 108)⟩,Z2096,Z3378,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7709,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u49 Z2515 49),Z3771,(R Z5781 u36 36)⟩,⟨Z1294,(R Z2774 u38 38),(R Z4550 u96 96),(R Z6230 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6460 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1389,(R u40 Z2873 40),(R (R Z4859 u36 36) u38 38)⟩,⟨⟨Z353,(R (R Z6934 u28 28) u70 70),Z353,Z353⟩,(R u98 (R Z1761 u97 97) 98),(R (R (R Z3229 u110 110) u118 118) u122 122),(R Z5162 u38 38)⟩,⟨⟨Z690,Z7257,Z690,Z690⟩,(R u108 (R u106 Z2280 106) 108),Z3517,(R (R Z5393 u22 22) u86 86)⟩,⟨(R Z966 u84 84),(R u113 (R u98 Z2570 98) 113),Z3866,Z5824⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6667 u105 105) u118 118),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1478,(R u63 Z3025 63),(R Z4910 u96 96)⟩,⟨⟨Z473,(R (R Z7056 u28 28) u74 74),Z473,Z473⟩,Z1854,(R u127 Z3260 127),(R (R Z5225 u36 36) u84 84)⟩,⟨⟨(R u79 Z744 79),Z7350,(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2342 u105 105) u110 110),Z3661,(R Z5679 u38 38)⟩,⟨Z1141,(R u113 Z2635 113),Z4042,(R Z6040 u70 70)⟩⟩,⟨⟨⟨Z178,(R (R Z6736 u28 28) u74 74),Z178,Z178⟩,Z1510,(R u108 Z3114 108),(R Z5016 u36 36)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7117 u28 28) u74 74) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1977,(R u127 Z3296 127),(R (R (R Z5329 u22 22) u86 86) u96 96)⟩,⟨⟨(R u15 Z766 15),(R Z7635 u28 28),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u127 (R u79 Z2437 79) 127),Z3745,(R Z5762 u36 36)⟩,⟨Z1259,(R Z2699 u84 84),(R (R (R Z4278 u22 22) u38 38) u86 86),(R (R Z6167 u74 74) u122 122)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6826 u28 28),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3166 127),(R (R Z5086 u22 22) u86 86)⟩,⟨⟨(R u15 Z630 15),(R Z7184 u110 110),(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z2107 u42 42),Z3418,(R (R (R Z5371 u22 22) u86 86) u96 96)⟩,⟨⟨Z864,(R Z7730 u118 118),Z864,Z864⟩,(R u113 Z2526 113),Z3800,(R Z5785 u36 36)⟩,⟨Z1298,(R (R Z2779 u22 22) u38 38),Z4626,(R Z6248 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6518 u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1423,(R u49 Z2920 49),(R Z4864 u36 36)⟩,⟨⟨(R u40 Z368 40),(R (R Z6979 u28 28) u70 70),(R u40 Z368 40),(R u40 Z368 40)⟩,Z1796,(R u63 Z3247 63),(R (R (R Z5195 u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z7264 u122 122),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R u108 (R u106 Z2284 106) 108),Z3575,(R (R Z5411 u22 22) u86 86)⟩,⟨Z974,(R u49 Z2595 49),Z3880,Z5853⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6696 u110 110) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1482,(R u127 Z3056 127),(R (R (R Z4941 u22 22) u86 86) u96 96)⟩,⟨⟨Z512,(R Z7071 u74 74),Z512,Z512⟩,(R u108 Z1864 108),(R u63 Z3266 63),(R (R Z5272 u36 36) u84 84)⟩,⟨⟨(R u79 Z749 79),(R Z7423 u28 28),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2351,Z3692,(R (R Z5713 u36 36) u96 96)⟩,⟨Z1155,Z2665,Z4142,(R (R Z6095 u70 70) u118 118)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6752 u28 28),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1519,Z3124,(R (R (R Z5057 u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z7125 u74 74),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z2028 u104 104),Z3320,(R (R (R Z5341 u22 22) u86 86) u96 96)⟩,⟨⟨(R u79 Z786 79),(R (R Z7642 u28 28) u122 122),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2454,Z3758,(R Z5766 u36 36)⟩,⟨Z1277,(R u49 Z2706 49),(R (R Z4298 u22 22) u86 86),Z6174⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6836,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1628 u24 24) u28 28),Z3188,(R (R Z5138 u36 36) u96 96)⟩,⟨⟨(R u79 Z648 79),(R Z7215 u28 28),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2214 u44 44),Z3456,(R (R (R Z5376 u22 22) u36 36) u86 86)⟩,⟨(R Z889 u22 22),(R u113 Z2531 113),Z3816,(R Z5791 u38 38)⟩,⟨Z1308,(R u127 Z2834 127),(R Z4758 u36 36),(R Z6270 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6290 u122 122),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1340 u74 74) u122 122),(R u127 Z2847 127),(R (R (R Z4789 u22 22) u36 36) u86 86)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z6900 u70 70) u74 74) u122 122),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u49 (R u1 Z1678 1) 49),Z3197,(R Z5153 u36 36)⟩,⟨⟨(R u79 Z660 79),(R (R Z7234 u28 28) u110 110),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u108 (R u106 Z2269 106) 108),Z3488,(R (R (R Z5381 u22 22) u36 36) u86 86)⟩,⟨(R Z915 u86 86),(R u113 (R Z2540 u97 97) 113),Z3848,(R Z5807 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6588 u110 110),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1442 u84 84) u96 96),Z2978,(R Z4872 u38 38)⟩,⟨⟨(R u1 Z414 1),(R (R Z7031 u70 70) u110 110),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1815 u97 97),(R u127 Z3252 127),(R (R (R Z5200 u22 22) u84 84) u86 86)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z7321,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,Z2295,Z3614,(R Z5543 u36 36)⟩,⟨(R Z1048 u22 22),(R u113 Z2621 113),(R Z3982 u84 84),(R Z5960 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6713 u70 70) u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1495,Z3071,(R Z4969 u36 36)⟩,⟨⟨(R u79 Z539 79),(R (R Z7106 u74 74) u122 122),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1900,(R u63 Z3272 63),(R (R Z5281 u38 38) u84 84)⟩,⟨⟨(R u79 Z757 79),(R (R Z7577 u28 28) u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R Z2370 u38 38) u42 42),Z3703,(R (R Z5753 u36 36) u38 38)⟩,⟨Z1181,Z2684,(R Z4242 u84 84),(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6768,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1548 u86 86) u96 96),(R u127 Z3152 127),(R (R (R Z5078 u22 22) u36 36) u86 86)⟩,⟨⟨(R u108 Z601 108),(R (R (R Z7162 u74 74) u105 105) u122 122),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u40 (R (R Z2051 u36 36) u38 38) 40),Z3357,(R (R (R Z5353 u22 22) u36 36) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7686 u28 28) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2509 49),Z3764,(R Z5778 u36 36)⟩,⟨Z1287,(R u113 Z2743 113),(R Z4470 u96 96),(R Z6218 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6416,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1371,Z2859,(R Z4828 u36 36)⟩,⟨⟨(R u79 Z343 79),(R Z6914 u70 70),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u106 (R u98 Z1753 98) 106),(R (R Z3225 u118 118) u122 122),(R Z5157 u38 38)⟩,⟨⟨Z677,(R Z7244 u110 110),Z677,Z677⟩,(R u108 Z2275 108),Z3495,(R (R (R Z5386 u22 22) u38 38) u86 86)⟩,⟨Z941,(R u49 Z2546 49),Z3861,(R Z5811 u38 38)⟩⟩,⟨⟨⟨Z88,(R (R Z6659 u105 105) u110 110),Z88,Z88⟩,Z1464,(R Z2990 u42 42),Z4890⟩,⟨⟨(R u65 Z449 65),(R Z7042 u74 74),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u98 Z1848 98),(R u127 Z3256 127),(R (R (R Z5205 u22 22) u84 84) u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z7340 u28 28),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2314,Z3619,(R Z5609 u36 36)⟩,⟨(R Z1072 u86 86),(R u113 Z2632 113),(R Z4010 u36 36),(R Z6016 u110 110)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6720 u70 70),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1500,(R u108 Z3105 108),(R (R Z5012 u36 36) u38 38)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z7114 u28 28) u74 74) u110 110),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1922 u97 97),(R u127 Z3292 127),(R (R (R Z5317 u22 22) u36 36) u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z7631 u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3735,(R (R Z5758 u36 36) u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z2696 u84 84),(R (R Z4266 u22 22) u86 86),(R Z6160 u74 74)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6817 u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3163 127),(R (R Z5083 u22 22) u86 86)⟩,⟨⟨(R Z612 u74 74),(R Z7176 u28 28),(R Z612 u74 74),(R Z612 u74 74)⟩,Z2099,Z3380,(R (R (R Z5365 u22 22) u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7727 u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 Z2518 49),Z3793,(R Z5782 u36 36)⟩,⟨Z1295,(R (R Z2776 u22 22) u38 38),(R Z4558 u36 36),Z6236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6480 u28 28) u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1390,(R u88 Z2892 88),(R Z4860 u36 36)⟩,⟨⟨(R u40 Z357 40),(R (R Z6970 u70 70) u122 122),(R u40 Z357 40),(R u40 Z357 40)⟩,Z1765,(R u63 Z3235 63),(R Z5164 u38 38)⟩,⟨⟨Z691,(R Z7259 u105 105),Z691,Z691⟩,(R u108 (R u106 Z2281 106) 108),Z3536,(R (R Z5404 u22 22) u86 86)⟩,⟨(R Z967 u84 84),(R u113 Z2571 113),Z3868,Z5825⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6671 u105 105) u122 122),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1479,(R u63 Z3037 63),(R Z4911 u36 36)⟩,⟨⟨(R Z481 u42 42),(R Z7057 u74 74),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u108 (R u98 Z1858 98) 108),(R u127 Z3261 127),(R (R (R Z5258 u36 36) u84 84) u96 96)⟩,⟨⟨(R u79 Z746 79),(R Z7392 u110 110),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2343 u105 105) u110 110),Z3663,Z5683⟩,⟨Z1142,(R u113 Z2636 113),(R (R Z4058 u22 22) u86 86),(R Z6068 u70 70)⟩⟩,⟨⟨⟨Z180,(R Z6737 u74 74),Z180,Z180⟩,Z1512,(R u108 Z3116 108),(R Z5017 u36 36)⟩,⟨⟨Z562,(R Z7119 u74 74),Z562,Z562⟩,(R u40 Z1978 40),(R u127 Z3298 127),(R (R (R Z5330 u22 22) u36 36) u86 86)⟩,⟨⟨(R u15 Z767 15),(R (R Z7639 u28 28) u110 110),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3746,(R Z5763 u36 36)⟩,⟨Z1262,Z2700,(R (R Z4282 u22 22) u86 86),(R (R Z6168 u74 74) u122 122)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z6827 u28 28) u118 118),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R u127 (R u79 Z1598 79) 127),Z3175,(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z7186 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2108 u42 42),Z3434,(R (R (R Z5372 u22 22) u86 86) u96 96)⟩,⟨Z879,(R u113 Z2527 113),Z3810,(R Z5786 u36 36)⟩,⟨Z1305,Z2806,Z4642,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6520 u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1424,(R u49 Z2921 49),(R Z4865 u36 36)⟩,⟨⟨(R u88 Z385 88),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1809,(R u127 Z3248 127),(R (R (R Z5196 u22 22) u84 84) u86 86)⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z7287 u110 110),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,(R u108 Z2285 108),Z3578,(R (R Z5413 u22 22) u86 86)⟩,⟨Z980,(R u49 Z2596 49),Z3881,Z5857⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6699 u110 110) u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1490,(R u127 Z3057 127),(R (R (R Z4942 u22 22) u36 36) u86 86)⟩,⟨⟨(R u15 Z518 15),(R (R Z7081 u74 74) u122 122),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1871,(R u63 Z3267 63),(R (R Z5273 u36 36) u84 84)⟩,⟨⟨(R u79 Z750 79),(R Z7431 u28 28),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2352,Z3694,(R (R Z5714 u36 36) u96 96)⟩,⟨(R u88 Z1156 88),(R Z2670 u36 36),(R Z4146 u96 96),(R (R Z6099 u70 70) u122 122)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6753,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1532,(R u63 Z3127 63),(R (R Z5063 u36 36) u84 84)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z7126 u74 74) u118 118),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u40 Z2038 40),Z3321,(R (R (R Z5342 u22 22) u36 36) u86 86)⟩,⟨⟨(R u79 Z788 79),(R (R Z7682 u28 28) u110 110),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u40 Z2468 40),Z3759,(R Z5767 u36 36)⟩,⟨Z1282,(R u49 Z2707 49),(R (R Z4302 u22 22) u86 86),(R Z6186 u28 28)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6878 u110 110),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1629 u28 28),Z3191,(R Z5144 u96 96)⟩,⟨⟨(R u79 Z656 79),Z7216,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u108 Z2223 108),Z3460,(R (R (R Z5377 u22 22) u36 36) u86 86)⟩,⟨(R (R Z911 u84 84) u86 86),(R u113 Z2533 113),Z3817,(R Z5792 u38 38)⟩,⟨Z1315,(R u127 Z2837 127),(R Z4759 u38 38),(R Z6272 u105 105)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14853 ok14853)
