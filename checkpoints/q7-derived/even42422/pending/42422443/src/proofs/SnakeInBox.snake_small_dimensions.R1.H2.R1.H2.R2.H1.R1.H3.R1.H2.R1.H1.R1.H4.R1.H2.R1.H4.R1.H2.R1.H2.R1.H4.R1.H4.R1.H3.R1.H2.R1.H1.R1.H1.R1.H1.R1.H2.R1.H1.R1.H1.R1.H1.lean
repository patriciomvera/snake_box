import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 630578717843881992) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 14765457500) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1826911) (lf 3244363)) (node (node (lf 11476770955) (lf 81373255860236) (lf 11476770955) (lf 11476770955)) (lf 499771) (lf 16846250187) (lf 109961632350236)) (node (node (lf 117108525670547) (lf 9002902902068126203924) (lf 117108525670547) (lf 117108525670547)) (lf 110514207752328) (lf 16577650871) (lf 1835104)) (node (node (lf 1319067) (lf 12349390886) (lf 1319067) (lf 1319067)) (lf 64327135043605) (lf 3187075) (lf 1004413778718703654))) (node (node (node (lf 1409392645) (lf 101164196855816) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322962) (lf 115461874925636) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 876647) (lf 3490135)) (node (node (lf 85771370446980) (lf 936825693676109836) (lf 85771370446980) (lf 85771370446980)) (lf 8657543217) (lf 16040911023) (lf 113260972589096)) (node (node (lf 14429642899) (lf 891803990382395428) (lf 14429642899) (lf 14429642899)) (lf 114912858300615) (lf 8255135803) (lf 136354475212896)) (node (node (lf 1315106069458231300) (lf 882808885621522480) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 1098995421161226388) (lf 3490065) (lf 134155384815664))) (node (node (node (lf 10134560903) (lf 9002812823478508863496) (lf 10134560903) (lf 10134560903)) (node (lf 1396180759362191382) (lf 13959495760) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 7315693605) (lf 3178861)) (node (node (lf 1187857) (lf 891794094777729044) (lf 1187857) (lf 1187857)) (lf 125357748953220) (lf 16846315731) (lf 113261375242286)) (node (node (lf 12550627475) (lf 891810587452260388) (lf 12550627475) (lf 12550627475)) (lf 14027448465) (lf 114852675792886373586534460) (lf 119861129461846)) (node (node (lf 1035927981531652230) (lf 1098987168514752560) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 104576584825608357357961242) (lf 3326247) (lf 1507423))) (node (node (node (lf 110512261111943) (lf 891787499989942280) (lf 110512261111943) (lf 110512261111943)) (lf 16644513960) (lf 15503777959) (lf 109960827043856)) (node (node (lf 5570224147) (lf 7305712375291212873748) (lf 5570224147) (lf 5570224147)) (lf 1646665) (lf 1135043461982863572) (lf 117660227125306)) (node (node (lf 103914654638229) (lf 945859281344233508) (lf 103914654638229) (lf 103914654638229)) (lf 133605361377491) (lf 2056431) (lf 12818186276)) (node (node (lf 1400875) (lf 9002857882564526833714) (lf 1400875) (lf 1400875)) (lf 68725987057693) (lf 3408193) (lf 13289119814)))) (node (node (node (node (lf 1106053) (lf 6272559592575707807752) (lf 1106053) (lf 1106053)) (node (lf 3288719377) (lf 107764756545596) (lf 3288719377) (lf 3288719377)) (lf 778319) (lf 3211601)) (node (node (lf 13624369291) (lf 765688905285795852) (lf 13624369291) (lf 13624369291)) (lf 499741) (lf 200118431989860) (lf 117658213859356)) (node (node (lf 116558702747794) (lf 9002947938064399990804) (lf 116558702747794) (lf 116558702747794)) (lf 1486237360290619402) (lf 1693423836756623476) (lf 117661569302606)) (node (node (lf 1269911) (lf 11408900138) (lf 1269911) (lf 1269911)) (lf 134705007206611) (lf 3293443) (lf 1004423674323501094))) (node (node (node (lf 4630814725) (lf 747672311913824264) (lf 4630814725) (lf 4630814725)) (node (lf 3422855189) (lf 13154189380) (lf 3422855189) (lf 3422855189)) (lf 1925349) (lf 3375457)) (node (node (lf 5301739535) (lf 1098955282677366796) (lf 5301739535) (lf 5301739535)) (lf 21475885104) (lf 1949904) (lf 138549740404776)) (node (node (lf 963870385950048390) (lf 101166478606372) (lf 963870385950048390) (lf 963870385950048390)) (lf 8191291231262545068174) (lf 16980598971) (lf 8265096208204882935862)) (node (node (lf 10847144907794660253702) (lf 12616958000) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12617996332616565440534) (lf 3391773) (lf 891817741525762098))) (node (node (node (lf 13355835527) (lf 101164197412872) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 14093713490) (lf 101717107859607) (lf 101717107859607)) (lf 16443613413) (lf 3424633)) (node (node (lf 44533509398537) (lf 81370840072212) (lf 44533509398537) (lf 44533509398537)) (lf 47834057990151) (lf 2007157) (lf 136351119769646)) (node (node (lf 14698373275) (lf 97863514603556) (lf 14698373275) (lf 14698373275)) (lf 1008921229322158224) (lf 139104664527069) (lf 138555109113976)) (node (node (lf 26940786663433) (lf 114356189265968) (lf 26940786663433) (lf 26940786663433)) (lf 8191345281055680184474) (lf 3326251) (lf 1004418178241675324))) (node (node (node (lf 756683911430455428) (lf 9002956938666584981512) (lf 756683911430455428) (lf 756683911430455428)) (lf 11585104750433446215706) (lf 13282128667113555558440) (lf 117657408552976)) (node (node (lf 10403094675) (lf 846777894948012052) (lf 10403094675) (lf 10403094675)) (lf 57729796874311) (lf 2023543) (lf 1638472)) (node (node (lf 103914386137229) (lf 1098986069003108388) (lf 103914386137229) (lf 103914386137229)) (lf 1089990970819895442) (lf 2023647) (lf 122608163455012)) (node (node (lf 102266259726474) (lf 134152364916786) (lf 102266259726474) (lf 102266259726474)) (lf 123709890977949) (lf 3522881) (lf 14966931530)))) (node (node (node (node (lf 1204359) (lf 7231790284410349322248) (lf 1204359) (lf 1204359)) (node (lf 11289920815357227327506) (lf 134153036005436) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 1827023) (lf 3227987)) (node (node (lf 1206973497100812292) (lf 846753699786424332) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 139100906021021) (lf 138554371817700) (lf 113260167282716)) (node (node (lf 1237015) (lf 9932963860) (lf 1237015) (lf 1237015)) (lf 119860593516682) (lf 136905775554745) (lf 119860995244116)) (node (node (lf 1237135) (lf 11945787440) (lf 1237135) (lf 1237135)) (lf 134704470319253) (lf 3383707) (lf 122607492284464))) (node (node (node (lf 10000375941) (lf 101164196954120) (lf 10000375941) (lf 10000375941)) (node (lf 7852236837) (lf 114362497499206) (lf 7852236837) (lf 7852236837)) (lf 1990891) (lf 3514795)) (node (node (lf 11745239183) (lf 9002893890470824935436) (lf 11745239183) (lf 11745239183)) (lf 11953940565910847266820) (lf 7852679219) (lf 119858042454056)) (node (node (lf 18790645768) (lf 103358119936036) (lf 18790645768) (lf 18790645768)) (lf 1712209) (lf 16846250171) (lf 119860189937736)) (node (node (lf 127005338443943) (lf 891820483057057840) (lf 127005338443943) (lf 127005338443943)) (lf 135804116066455) (lf 3178789) (lf 12819251250))) (node (node (node (lf 1122313) (lf 7305793433487435923464) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 16375513192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 3187075)) (node (node (lf 114908697043081) (lf 846758097833033748) (lf 114908697043081) (lf 114908697043081)) (lf 127008023060679) (lf 139104933028083) (lf 1490998)) (node (node (lf 51131384569877) (lf 1507364) (lf 51131384569877) (lf 51131384569877)) (lf 12470512453668972429395) (lf 1139548161054703836) (lf 12818907144)) (node (node (lf 57727649128485) (lf 852016) (lf 57727649128485) (lf 57727649128485)) (lf 1810525) (lf 3424565) (lf 105015977771068))) (node (node (node (lf 900812294115631238) (lf 6272559594774731063308) (lf 900812294115631238) (lf 900812294115631238)) (lf 103916399583387) (lf 7315742763) (lf 109960827043856)) (node (node (lf 14161207443) (lf 103364025614356) (lf 14161207443) (lf 14161207443)) (lf 44535120437257) (lf 16712130803) (lf 119860189937736)) (node (node (lf 6936696433977169445004) (lf 852004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 64327672045651) (lf 1126035162746568894) (lf 122609640030244)) (node (node (lf 1053944579064422538) (lf 936856486981271620) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 139103322218709) (lf 3227973) (lf 14966997074)))) (node (node (node (node (lf 872488965) (lf 9002677715489687502856) (lf 872488965) (lf 872488965)) (node (lf 102266796662930) (lf 9002902928456405270596) (lf 102266796662930) (lf 102266796662930)) (lf 1585337444088922192) (lf 3424597)) (node (node (lf 702640716170477700) (lf 101164465389580) (lf 702640716170477700) (lf 702640716170477700)) (lf 16912982172) (lf 1958119) (lf 95668786282536)) (node (node (lf 712727) (lf 1098959680724336660) (lf 712727) (lf 712727)) (lf 1695823) (lf 16712106168) (lf 119861129461846)) (node (node (lf 10805813393) (lf 114361557975088) (lf 10805813393) (lf 10805813393)) (lf 134704470204565) (lf 3244301) (lf 122609103093808))) (node (node (node (lf 2617319431) (lf 990866690986606600) (lf 2617319431) (lf 2617319431)) (node (lf 1387172460931350548) (lf 13288407110) (lf 1387172460931350548) (lf 1387172460931350548)) (lf 7852597349) (lf 3178857)) (node (node (lf 11745222791) (lf 81367081975828) (lf 11745222791) (lf 11745222791)) (lf 125907571875973) (lf 16443662547) (lf 100067235512366)) (node (node (lf 10537361555) (lf 134148203610148) (lf 10537361555) (lf 10537361555)) (lf 53331750363153) (lf 114852675792889672658419804) (lf 8043708267617806041160)) (node (node (lf 819750800968704134) (lf 1098986069003108400) (lf 819750800968704134) (lf 819750800968704134)) (lf 1108007568553853078) (lf 3326245) (lf 1098983324385181746))) (node (node (node (lf 4899282953) (lf 882780300735184904) (lf 4899282953) (lf 4899282953)) (lf 136351858475176) (lf 16040911047) (lf 3383707)) (node (node (lf 936836693155233932) (lf 1098959680723877908) (lf 936836693155233932) (lf 936836693155233932)) (lf 963883583378350214) (lf 139104933028053) (lf 138550679928886)) (node (node (lf 103914386186389) (lf 882808885621522468) (lf 103914386186389) (lf 103914386186389)) (lf 120410953392339) (lf 1056887) (lf 14966423564)) (node (node (lf 12349415590) (lf 846777896961278002) (lf 12349415590) (lf 12349415590)) (lf 68725718605909) (lf 3522871) (lf 14966882372))) (node (node (node (lf 5033271307) (lf 7231790286609372577804) (lf 5033271307) (lf 5033271307)) (lf 9224227824150620029082) (lf 15906726091) (lf 92369446043676)) (node (node (lf 1220629) (lf 8117450179329202356244) (lf 1220629) (lf 1220629)) (lf 110514274869385) (lf 16577880279) (lf 1687630)) (node (node (lf 8117414155484147122316) (lf 101166210220070) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 64327135158293) (lf 8658034785) (lf 12818645028)) (node (node (lf 131403384971431) (lf 13557497930) (lf 131403384971431) (lf 131403384971431)) (lf 1135030266232520916) (lf 3211591) (lf 15839518828))))) (node (node (node (node (node (lf 155655) (lf 76974940848136) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 1507432) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 794719) (lf 3260747)) (node (node (lf 13624254603) (lf 8707529812508821061644) (lf 13624254603) (lf 13624254603)) (lf 4094124061) (lf 16846250155) (lf 1277980)) (node (node (lf 117108525670533) (lf 111060607123476) (lf 117108525670533) (lf 117108525670533)) (lf 114362699792520) (lf 9150697582724241866934) (lf 2031736)) (node (node (lf 1319063) (lf 101166210678822) (lf 1319063) (lf 1319063)) (lf 12544200348022960848916) (lf 3219847) (lf 1004418176765280294))) (node (node (node (lf 2483134469) (lf 9127100424) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 8117513256112264724548) (lf 4094058533) (lf 4094058533)) (lf 942187) (lf 3391835)) (node (node (lf 85771571798148) (lf 9395634188) (lf 85771571798148) (lf 85771571798148)) (lf 21475328048) (lf 16040714415) (lf 116559507521576)) (node (node (lf 12282159239) (lf 11140382756) (lf 12282159239) (lf 12282159239)) (lf 131405666967751) (lf 16980599027) (lf 138553498501216)) (node (node (lf 1368103) (lf 891816085010481200) (lf 1368103) (lf 1368103)) (lf 9003002017000365523092) (lf 3375385) (lf 105015709941810))) (node (node (node (lf 11208302727) (lf 882806691161735176) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957927) (lf 134154378182736) (lf 101717107957927) (lf 101717107957927)) (lf 7852564549) (lf 3244397)) (node (node (lf 26939175837705) (lf 909808493555646484) (lf 26939175837705) (lf 26939175837705)) (lf 125358554259588) (lf 16846315699) (lf 116559910174766)) (node (node (lf 14698111123) (lf 909824986230177828) (lf 14698111123) (lf 14698111123)) (lf 15101206729) (lf 139105067245805) (lf 123159932829786)) (node (node (lf 1384489) (lf 936859778536783920) (lf 1384489) (lf 1384489)) (lf 121510733439179) (lf 3162411) (lf 1827000))) (node (node (node (lf 92918464454789) (lf 114358336749576) (lf 92918464454789) (lf 92918464454789)) (lf 1531963) (lf 1108016365720617126) (lf 1179664)) (node (node (lf 5570256915) (lf 97866467393556) (lf 5570256915) (lf 5570256915)) (lf 44535120453701) (lf 1117027414004498644) (lf 119859250413626)) (node (node (lf 121506840682645) (lf 12616957988) (lf 121506840682645) (lf 121506840682645)) (lf 1089990970954121427) (lf 2056415) (lf 122607492284452)) (node (node (lf 1342130966160039946) (lf 107764085456946) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 12839492372788973043740) (lf 3440961) (lf 14966898758)))) (node (node (node (node (lf 1138821) (lf 6567707497755597504520) (lf 1138821) (lf 1138821)) (node (lf 3288670225) (lf 108864268189756) (lf 3288670225) (lf 3288670225)) (lf 1843423) (lf 3293521)) (node (node (lf 13624500363) (lf 76969035464716) (lf 13624500363) (lf 13624500363)) (lf 1024061) (lf 1639378441399517284) (lf 123155772080156)) (node (node (lf 116558232961156) (lf 115458653700116) (lf 116558232961156) (lf 116558232961156)) (lf 1486246156383641610) (lf 1693419988264583272) (lf 123159127523406)) (node (node (lf 1269903) (lf 12349423658) (lf 1269903) (lf 1269903)) (lf 121510330785941) (lf 3318163) (lf 882810541734133802))) (node (node (node (lf 9463472261) (lf 9002758780282980319240) (lf 9463472261) (lf 9463472261)) (node (lf 7852154917) (lf 134153572876356) (lf 7852154917) (lf 7852154917)) (lf 1990885) (lf 3408225)) (node (node (lf 5301985295) (lf 97865930522636) (lf 5301985295) (lf 5301985295)) (lf 1613893) (lf 1933520) (lf 109962437656616)) (node (node (lf 153933104447496) (lf 891806189405683748) (lf 153933104447496) (lf 153933104447496)) (lf 8781650092566125297806) (lf 16846315739) (lf 113263120072776)) (node (node (lf 10847144912192706764806) (lf 990895278289027120) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12618104422856248672278) (lf 3490077) (lf 1004413779524010034))) (node (node (node (lf 11208417415) (lf 1098979473275912200) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 134154512400466) (lf 135802102669479) (lf 135802102669479)) (lf 15906676933) (lf 3449251)) (node (node (lf 10035389090457605750792) (lf 1098959680723779604) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12027736546106405347334) (lf 8389599349) (lf 138550143057966)) (node (node (lf 1286173) (lf 1098976173398310948) (lf 1286173) (lf 1286173)) (lf 1728595) (lf 139104664527037) (lf 9150593983432754987092)) (node (node (lf 57727649128487) (lf 1098992666072973360) (lf 57727649128487) (lf 57727649128487)) (lf 9224371956933029675162) (lf 3359023) (lf 12819333180))) (node (node (node (lf 900799099506311300) (lf 9127657480) (lf 900799099506311300) (lf 900799099506311300)) (lf 103916399648939) (lf 108807751456828358694338600) (lf 123154966773776)) (node (node (lf 12013707411) (lf 12349243412) (lf 12013707411) (lf 12013707411)) (lf 44535120453641) (lf 8121147479) (lf 113263120072776)) (node (node (lf 121506572181645) (lf 909835981346619428) (lf 121506572181645) (lf 121506572181645)) (lf 1089990970954113170) (lf 2023615) (lf 107764957872164)) (node (node (lf 128655344124075) (lf 1098976173398753330) (lf 128655344124075) (lf 128655344124075)) (lf 139103053766869) (lf 3547567) (lf 1004423676739420234)))) (node (node (node (node (lf 1204363) (lf 7748299118475156291592) (lf 1204363) (lf 1204363)) (node (lf 102816619585683) (lf 7674737355146901635140) (lf 102816619585683) (lf 102816619585683)) (lf 1843297) (lf 3277139)) (node (node (lf 1206980094170578948) (lf 9395535884) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 12685099164) (lf 1957999) (lf 117658213859356)) (node (node (lf 188435) (lf 129752305074196) (lf 188435) (lf 188435)) (lf 128656686538890) (lf 16712122612) (lf 123159530176596)) (node (node (lf 1564823) (lf 1098976173398310960) (lf 1564823) (lf 1564823)) (lf 134705007206597) (lf 3211529) (lf 105015977410608))) (node (node (node (lf 13221601413) (lf 882780298319101960) (lf 13221601413) (lf 13221601413)) (node (lf 7852236821) (lf 936857581124190278) (lf 7852236821) (lf 7852236821)) (lf 133056612319460) (lf 3539297)) (node (node (lf 13892722831) (lf 114358605185036) (lf 13892722831) (lf 13892722831)) (lf 1459221260487139332) (lf 7718199347) (lf 123156577386536)) (node (node (lf 3959660571) (lf 114354578391076) (lf 3959660571) (lf 3959660571)) (lf 53331750412361) (lf 16846119099) (lf 123158724870216)) (node (node (lf 100616656707719) (lf 936856480001851440) (lf 100616656707719) (lf 100616656707719)) (lf 1108007568553951430) (lf 3195173) (lf 14966734898))) (node (node (node (lf 40133315338247) (lf 7674728314962298044424) (lf 40133315338247) (lf 40133315338247)) (node (lf 9076653868811560468630) (lf 134156257230956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274567) (lf 3219847)) (node (node (lf 114909770817673) (lf 936830091722620948) (lf 114909770817673) (lf 114909770817673)) (lf 127008023109831) (lf 136905641320661) (lf 116560447045686)) (node (node (lf 51131384569869) (lf 12348882980) (lf 51131384569869) (lf 51131384569869)) (lf 12470512451469814947858) (lf 1139548161054703804) (lf 14966390792)) (node (node (lf 57727112224777) (lf 16375513136) (lf 57727112224777) (lf 57727112224777)) (lf 53332555817045) (lf 3359031) (lf 1004411581708681284))) (node (node (node (lf 900812294115631236) (lf 666609713886167052) (lf 900812294115631236) (lf 900812294115631236)) (lf 138001260109979) (lf 7181262891) (lf 113259361976336)) (node (node (lf 12013756563) (lf 9002857866071852417044) (lf 12013756563) (lf 12013756563)) (lf 57729259970569) (lf 16712130791) (lf 123158724870216)) (node (node (lf 8117288054694580748428) (lf 15838576676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 51132995624981) (lf 8658067577) (lf 1564708)) (node (node (lf 1433647) (lf 13154844740) (lf 1433647) (lf 1433647)) (lf 123709890928797) (lf 3293509) (lf 14967079004)))) (node (node (node (node (lf 1409359877) (lf 747672307484622856) (lf 1409359877) (lf 1409359877)) (node (lf 133053390700723) (lf 114362363281476) (lf 133053390700723) (lf 133053390700723)) (lf 123709958095056) (lf 3359063)) (node (node (lf 702640716170477700) (lf 846753699786522636) (lf 702640716170477700) (lf 702640716170477700)) (lf 1564859) (lf 1958095) (lf 100066832859176)) (node (node (lf 5838659603) (lf 765703198936973348) (lf 5838659603) (lf 5838659603)) (lf 44535523139655) (lf 2056315) (lf 123159664394326)) (node (node (lf 15100813469) (lf 1507376) (lf 15100813469) (lf 15100813469)) (lf 1098999269653364932) (lf 3293453) (lf 122609640030256))) (node (node (node (lf 4764803079) (lf 74773770403848) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 134153707094086) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 3211625)) (node (node (lf 13892706439) (lf 801722100888141844) (lf 13892706439) (lf 13892706439)) (lf 125908377182341) (lf 16443662515) (lf 102266258800686)) (node (node (lf 10537361547) (lf 101167015542820) (lf 10537361547) (lf 10537361547)) (lf 1513254010252492816) (lf 114852675792889672658419772) (lf 8265123239698251857992)) (node (node (lf 1035927981531660455) (lf 936857579513495600) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9076798001593970114710) (lf 3162407) (lf 122609103994954))) (node (node (node (lf 79791760605864921497911300) (lf 9002893888271801679880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16644513974) (lf 16040911015) (lf 92368640737296)) (node (node (lf 936836693155233928) (lf 828760197903564820) (lf 936836693155233928) (lf 936836693155233928)) (lf 1035941177416278150) (lf 136905641205973) (lf 109963645616186)) (node (node (lf 121506572230805) (lf 891816085010481188) (lf 121506572230805) (lf 121506572230805)) (lf 133605092925651) (lf 1007735) (lf 882810540257738772)) (node (node (lf 11342758024) (lf 12349489202) (lf 11342758024) (lf 11342758024)) (lf 68725718605853) (lf 3359035) (lf 107764958167108))) (node (node (node (lf 5033517067) (lf 7305577262904345001996) (lf 5033517067) (lf 5033517067)) (lf 9224227824150619963546) (lf 15906726059) (lf 95667980976156)) (node (node (lf 237589) (lf 9002893894868871446548) (lf 237589) (lf 237589)) (lf 114912455614601) (lf 16577880247) (lf 1736788)) (node (node (lf 8117414157133615890572) (lf 846767993437683750) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 64327672045637) (lf 1056889) (lf 134155384815652)) (node (node (lf 131403384971407) (lf 13960151120) (lf 131403384971407) (lf 131403384971407)) (lf 1008927827197329564) (lf 3293511) (lf 16376127604))))) (node (node (node (node (node (lf 155659) (lf 666607514057605128) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 15839199340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778331) (lf 3342667)) (node (node (lf 11476787339) (lf 9002677717688710758412) (lf 11476787339) (lf 11476787339)) (lf 8389107771) (lf 15772246187) (lf 113260167282716)) (node (node (lf 85771907383428) (lf 9002920916466635718676) (lf 85771907383428) (lf 85771907383428)) (lf 114362699776136) (lf 2039929) (lf 2064508)) (node (node (lf 1319055) (lf 11140923430) (lf 1319055) (lf 1319055)) (lf 12544308438262509879316) (lf 3252619) (lf 12819152934))) (node (node (node (lf 4630618117) (lf 74773770305544) (lf 4630618117) (lf 4630618117)) (node (lf 4094058517) (lf 9002956971651933814852) (lf 4094058517) (lf 4094058517)) (lf 1594336947366314084) (lf 3244381)) (node (node (lf 1171471) (lf 990868890009862156) (lf 1171471) (lf 1171471)) (lf 21475885116) (lf 16040960209) (lf 123156577386536)) (node (node (lf 14429642887) (lf 91266444738596) (lf 14429642887) (lf 14429642887)) (lf 114912858267791) (lf 16980599019) (lf 138555109113976)) (node (node (lf 30239724216359) (lf 909830483788398640) (lf 30239724216359) (lf 30239724216359)) (lf 1098999269653250196) (lf 3424537) (lf 882810542271004722))) (node (node (node (lf 13355786375) (lf 936849886690279432) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 1098992666073170000) (lf 101717107957911) (lf 101717107957911)) (lf 7852564517) (lf 3482023)) (node (node (lf 44531361882121) (lf 936830091722522644) (lf 44531361882121) (lf 44531361882121)) (lf 1630279) (lf 16309182643) (lf 117659421818926)) (node (node (lf 12550627467) (lf 936846584397053988) (lf 12550627467) (lf 12550627467)) (lf 14027399313) (lf 139105067180253) (lf 136354072559706)) (node (node (lf 26940786663461) (lf 13556596784) (lf 26940786663461) (lf 26940786663461)) (lf 138003542139091) (lf 3195179) (lf 882810542942093372))) (node (node (node (lf 110512261111941) (lf 936823496263729160) (lf 110512261111941) (lf 110512261111941)) (lf 11585104750433446281258) (lf 66527500509225) (lf 113259361976336)) (node (node (lf 5570453523) (lf 801722104512135188) (lf 5570453523) (lf 5570453523)) (lf 57729259987013) (lf 1135041812513980628) (lf 123157785346106)) (node (node (lf 103914654638221) (lf 1098981670956531748) (lf 103914654638221) (lf 103914654638221)) (lf 981902380739747986) (lf 2056383) (lf 14966784036)) (node (node (lf 1342130966965346314) (lf 9002893911361545863218) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 123709890978005) (lf 3473729) (lf 1098987173548294214)))) (node (node (node (node (lf 1204357) (lf 828743704423596040) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 9002947960054632546364) (lf 1466419) (lf 1466419)) (lf 1827035) (lf 3162451)) (node (node (lf 7453250302387237781643) (lf 801717702841630732) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8389107741) (lf 16980484331) (lf 136349911810076)) (node (node (lf 954848892909928580) (lf 8117513229723985657876) (lf 954848892909928580) (lf 954848892909928580)) (lf 1486246157188947978) (lf 1693423836756623464) (lf 136353267253326)) (node (node (lf 1564827) (lf 846774590507466800) (lf 1564827) (lf 1564827)) (lf 134704470319301) (lf 3350935) (lf 14966669354))) (node (node (node (lf 10000343173) (lf 9002776794681489833992) (lf 10000343173) (lf 10000343173)) (node (lf 7852154901) (lf 9003002007648207601732) (lf 7852154901) (lf 7852154901)) (lf 1925351) (lf 3440993)) (node (node (lf 9731956875) (lf 12349177868) (lf 9731956875) (lf 9731956875)) (lf 1459221260487163973) (lf 1990771) (lf 9150485872852442087464)) (node (node (lf 18790662164) (lf 97859890708516) (lf 18790662164) (lf 18790662164)) (lf 8781650092566125265038) (lf 16846315707) (lf 116561655005256)) (node (node (lf 100617059377319) (lf 103361072824368) (lf 100617059377319) (lf 100617059377319)) (lf 12618104422856248573974) (lf 3408159) (lf 945860937054306354))) (node (node (node (lf 13355901063) (lf 103363220307976) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 9003002015344788996178) (lf 100617327796375) (lf 100617327796375)) (lf 16443547845) (lf 3506553)) (node (node (lf 114908697059465) (lf 801722100888240148) (lf 114908697059465) (lf 114908697059465)) (lf 12027736550504451858438) (lf 8121131093) (lf 102266795671606)) (node (node (lf 33537050976269) (lf 103366441533476) (lf 33537050976269) (lf 33537050976269)) (lf 50033618231379) (lf 139104664395965) (lf 122604673695752)) (node (node (lf 57727112241161) (lf 1098993765584617520) (lf 57727112241161) (lf 57727112241161)) (lf 9224371956933029609626) (lf 3162419) (lf 14966816828))) (node (node (node (lf 7379454313395251101828) (lf 134149546344456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103916399648923) (lf 1925227) (lf 136349106503696)) (node (node (lf 14161191059) (lf 1098979474081218580) (lf 14161191059) (lf 14161191059)) (lf 57729259986953) (lf 8121147447) (lf 116561655005256)) (node (node (lf 121508719730837) (lf 13288128548) (lf 121508719730837) (lf 121508719730837)) (lf 1744981) (lf 1958111) (lf 122608700391460)) (node (node (lf 128654538793098) (lf 12617973820) (lf 128654538793098) (lf 128654538793098)) (lf 121510733455517) (lf 3178821) (lf 1062972121162809418)))) (node (node (node (node (lf 80273610948740) (lf 81372987424776) (lf 80273610948740) (lf 80273610948740)) (node (lf 133603213631667) (lf 108864805060676) (lf 133603213631667) (lf 133603213631667)) (lf 1585337444088922204) (lf 3293523)) (node (node (lf 86321394720907) (lf 1062926485121433612) (lf 86321394720907) (lf 86321394720907)) (lf 16912982202) (lf 7449731119) (lf 119857237147676)) (node (node (lf 188423) (lf 134150351650836) (lf 188423) (lf 188423)) (lf 128657491845258) (lf 136905708437688) (lf 136353669906516)) (node (node (lf 1826959) (lf 103366441533488) (lf 1826959) (lf 1826959)) (lf 121510330671253) (lf 3293449) (lf 122608163455024))) (node (node (node (lf 13221666949) (lf 936823494652854280) (lf 13221666949) (lf 13221666949)) (node (lf 7852040213) (lf 9002947965552190685254) (lf 7852040213) (lf 7852040213)) (lf 1876069) (lf 3162467)) (node (node (lf 11745222795) (lf 9002956940865608237068) (lf 11745222795) (lf 11745222795)) (lf 125908377215173) (lf 16577896691) (lf 136350717116456)) (node (node (lf 6107144219) (lf 393252) (lf 6107144219) (lf 6107144219)) (lf 44535523123217) (lf 2072701) (lf 136352864600136)) (node (node (lf 127005875314855) (lf 13153894448) (lf 127005875314855) (lf 127005875314855)) (lf 999917328870719638) (lf 3227941) (lf 990896933328093234))) (node (node (node (lf 2751602697) (lf 7748515291257270468616) (lf 2751602697) (lf 2751602697)) (lf 136901614297257) (lf 7047274535) (lf 3391869)) (node (node (lf 7674566190327676371080) (lf 9932505108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 118211393151111) (lf 139104664576213) (lf 117659958689846)) (node (node (lf 10478020865789331144716) (lf 129754720993316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12470512453668838203410) (lf 1139548161054572732) (lf 1004423672310235144)) (node (node (lf 57727649128457) (lf 120953259130928) (lf 57727649128457) (lf 57727649128457)) (lf 68725987057755) (lf 3424567) (lf 1004413780731969604))) (node (node (node (lf 1138699) (lf 6567707499954620760076) (lf 1138699) (lf 1138699)) (lf 138001260044443) (lf 16040960235) (lf 119856431841296)) (node (node (lf 14161240211) (lf 7748515297854340235284) (lf 14161240211) (lf 14161240211)) (lf 57729796874249) (lf 16712130775) (lf 136352864600136)) (node (node (lf 8117414157133615939732) (lf 16375513124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 64327135158341) (lf 8658067553) (lf 1826852)) (node (node (lf 26941189349415) (lf 107764488405060) (lf 26941189349415) (lf 26941189349415)) (lf 139103322218653) (lf 3342661) (lf 1564776)))) (node (node (node (node (lf 2483101701) (lf 74770012209160) (lf 2483101701) (lf 2483101701)) (node (lf 133053122240658) (lf 936856481612562500) (lf 133053122240658) (lf 133053122240658)) (lf 123709958095008) (lf 3408215)) (node (node (lf 79174300680324) (lf 891789696731316236) (lf 79174300680324) (lf 79174300680324)) (lf 1564855) (lf 1958063) (lf 109962437656616)) (node (node (lf 5838921751) (lf 101166210138148) (lf 5838921751) (lf 5838921751)) (lf 100949364644900102929465358) (lf 8389615707) (lf 138552827412566)) (node (node (lf 15100813457) (lf 12348882992) (lf 15100813457) (lf 15100813457)) (lf 990909030104334484) (lf 3326221) (lf 1826864))) (node (node (node (lf 4765048839) (lf 1098953083654111240) (lf 4765048839) (lf 4765048839)) (node (lf 1396146124410372118) (lf 1098987168515031110) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 7047258149) (lf 3309929)) (node (node (lf 13892968591) (lf 846758097832935444) (lf 13892968591) (lf 13892968591)) (lf 125358554284229) (lf 16577880275) (lf 109962840309806)) (node (node (lf 12550643867) (lf 846774590507466788) (lf 12550643867) (lf 12550643867)) (lf 14027448521) (lf 114852675792889672658288700) (lf 119860592590926)) (node (node (lf 1035923583082487942) (lf 13288128560) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1794139) (lf 3211559) (lf 122609640865874))) (node (node (node (lf 92918464454791) (lf 7674737322161552801800) (lf 92918464454791) (lf 92918464454791)) (lf 136351858475176) (lf 16577781959) (lf 95667175669776)) (node (node (lf 936836693155217544) (lf 6936777493816350752788) (lf 936836693155217544) (lf 936836693155217544)) (lf 1035945575462789254) (lf 139104664461525) (lf 1523770)) (node (node (lf 103914386186381) (lf 909830483788398628) (lf 103914386186381) (lf 103914386186381)) (lf 133605361361107) (lf 974959) (lf 12819005460)) (node (node (lf 101166412513416) (lf 1098979476094484530) (lf 101166412513416) (lf 101166412513416)) (lf 68725987057749) (lf 3350935) (lf 1098986074036666436))) (node (node (node (lf 9597722763) (lf 7453151215494289850380) (lf 9597722763) (lf 9597722763)) (lf 9224227823600260169882) (lf 16040943819) (lf 100066027552796)) (node (node (lf 5704491029) (lf 7453376399873705295892) (lf 5704491029) (lf 5704491029)) (lf 114912455598217) (lf 16577781975) (lf 1753174)) (node (node (lf 221207) (lf 936839987327270950) (lf 221207) (lf 221207)) (lf 51132995510293) (lf 1056865) (lf 122606686961702)) (node (node (lf 855780147877691534) (lf 114361558171728) (lf 855780147877691534) (lf 855780147877691534)) (lf 9298167940976811344028) (lf 3162443) (lf 16376389748))))) (node (node (node (node (node (lf 1161938600137375748) (lf 6124985639985762959368) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288719401) (lf 16376070260) (lf 3288719401) (lf 3288719401)) (lf 778327) (lf 3359055)) (node (node (lf 11476885643) (lf 747674506507878412) (lf 11476885643) (lf 11476885643)) (lf 68723570860061) (lf 1941613) (lf 116558702215196)) (node (node (lf 954848892909928580) (lf 114359142055956) (lf 954848892909928580) (lf 954848892909928580)) (lf 1663051) (lf 70926621122665) (lf 116562057658446)) (node (node (lf 1826977) (lf 846770192460939306) (lf 1826977) (lf 1826977)) (lf 121510330785989) (lf 3285391) (lf 14966636582))) (node (node (node (lf 4630683653) (lf 1098953083654012936) (lf 4630683653) (lf 4630683653)) (node (lf 7852236851) (lf 120959433146436) (lf 7852236851) (lf 7852236851)) (lf 1892581) (lf 3318163)) (node (node (lf 3154255887) (lf 76972793659404) (lf 3154255887) (lf 3154255887)) (lf 175930450870320) (lf 1949932) (lf 136350717116456)) (node (node (lf 14429905047) (lf 1062940778772611108) (lf 14429905047) (lf 14429905047)) (lf 8781650092566125297862) (lf 16980599003) (lf 109962840309806)) (node (node (lf 10847144912193109426215) (lf 945859281344233520) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1761367) (lf 3490073) (lf 1004410480989077554))) (node (node (node (lf 11208351879) (lf 12349145096) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 120960372670546) (lf 135802102669491) (lf 135802102669491)) (lf 6778560549) (lf 3252619)) (node (node (lf 44533509398541) (lf 9932406804) (lf 44533509398541) (lf 44533509398541)) (lf 47834058006599) (lf 9224480056519836713138) (lf 123156980039726)) (node (node (lf 14698111115) (lf 11945787428) (lf 14698111115) (lf 14698111115)) (lf 15101206673) (lf 139105067180221) (lf 138553095848026)) (node (node (lf 57727112241189) (lf 13959299120) (lf 57727112241189) (lf 57727112241189)) (lf 9224371956933029675210) (lf 3309867) (lf 1004413780195098684))) (node (node (node (lf 110512261177481) (lf 115457848393736) (lf 110512261177481) (lf 110512261177481)) (lf 11585104750433446281242) (lf 13282196222757368004680) (lf 116557896908816)) (node (node (lf 10134659219) (lf 9002812830075578630164) (lf 10134659219) (lf 10134659219)) (lf 40136939708425) (lf 1135043461982748884) (lf 138550948364346)) (node (node (lf 121506840682637) (lf 13153894436) (lf 121506840682637) (lf 121506840682637)) (lf 1089988771796639890) (lf 2023663) (lf 105015977410596)) (node (node (lf 102816082649227) (lf 9002902918560800620594) (lf 102816082649227) (lf 102816082649227)) (lf 139103322218715) (lf 3506497) (lf 1004418179181199434)))) (node (node (node (node (lf 1138823) (lf 6936642379230459625480) (lf 1138823) (lf 1138823)) (node (lf 3959873587) (lf 12617318460) (lf 3959873587) (lf 3959873587)) (lf 1827031) (lf 3195219)) (node (node (lf 1155085) (lf 101164465291276) (lf 1155085) (lf 1155085)) (lf 8389107741) (lf 16980484325) (lf 138548935098396)) (node (node (lf 116558702747780) (lf 9002956945263654748180) (lf 116558702747780) (lf 116558702747780)) (lf 128657491869899) (lf 1693423836756607080) (lf 117661971955796)) (node (node (lf 1826971) (lf 936846584397054000) (lf 1826971) (lf 1826971)) (lf 117112149942421) (lf 3449251) (lf 105015306240048))) (node (node (node (lf 13221568645) (lf 801715503818473480) (lf 13221568645) (lf 13221568645)) (node (lf 4093943829) (lf 1098986069003403332) (lf 4093943829) (lf 4093943829)) (lf 1990887) (lf 3490145)) (node (node (lf 9731956871) (lf 7748515293456293724172) (lf 9731956871) (lf 9731956871)) (lf 1459221259681832964) (lf 7852679251) (lf 9298059825442386935848)) (node (node (lf 18790662152) (lf 12348424228) (lf 18790662152) (lf 18790662152)) (lf 8781650092016033906830) (lf 16846250203) (lf 117661166649416)) (node (node (lf 96218610196615) (lf 1098981670956531760) (lf 96218610196615) (lf 96218610196615)) (lf 118211661586583) (lf 3440927) (lf 1004418177570586674))) (node (node (node (lf 13356032135) (lf 9002857859474782650376) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 134155183489116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 134156258156740) (lf 3539321)) (node (node (lf 88520417976457) (lf 101165002260500) (lf 88520417976457) (lf 88520417976457)) (lf 118211393167559) (lf 8389566549) (lf 109963377180726)) (node (node (lf 51129237020685) (lf 108863999754276) (lf 51129237020685) (lf 51129237020685)) (lf 50033618214931) (lf 139104127525053) (lf 860285394489851912)) (node (node (lf 26940786647049) (lf 14764703792) (lf 26940786647049) (lf 26940786647049)) (lf 9224371956382669815962) (lf 3391797) (lf 1004423675799896124))) (node (node (node (lf 900812293645844612) (lf 666609713080860684) (lf 900812293645844612) (lf 900812293645844612)) (lf 138001394393267) (lf 7315742795) (lf 138548129792016)) (node (node (lf 12013723795) (lf 7674692292762348781588) (lf 12013723795) (lf 12013723795)) (lf 57729796874309) (lf 7986667575) (lf 117661166649416)) (node (node (lf 121508719730829) (lf 1098987168514752548) (lf 121508719730829) (lf 121508719730829)) (lf 51132995625029) (lf 1958079) (lf 122609103093796)) (node (node (lf 128655344099466) (lf 1098981675520393276) (lf 128655344099466) (lf 128655344099466)) (lf 139103053766813) (lf 3195205) (lf 14966980688)))) (node (node (node (node (lf 1089541) (lf 8707529810309797806088) (lf 1089541) (lf 1089541)) (node (lf 133602945163411) (lf 891820485338775620) (lf 133602945163411) (lf 133602945163411)) (lf 12987084341976450695248) (lf 3342675)) (node (node (lf 86321394720901) (lf 1098955282677268492) (lf 86321394720901) (lf 86321394720901)) (lf 138551150198940) (lf 1958123) (lf 138548935098396)) (node (node (lf 450583) (lf 9003001981259928535060) (lf 450583) (lf 450583)) (lf 1053962173398212746) (lf 16712122552) (lf 138552693194836)) (node (node (lf 8191210140627507527822) (lf 107764488110128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 134705007206549) (lf 3178765) (lf 107764957872176))) (node (node (node (lf 1105927) (lf 9127198728) (lf 1105927) (lf 1105927)) (node (lf 1387172460931465236) (lf 115462009143366) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 7315726437) (lf 3342691)) (node (node (lf 13892706443) (lf 134149814779916) (lf 13892706443) (lf 13892706443)) (lf 117111478853765) (lf 16846332147) (lf 138549740404776)) (node (node (lf 6107389979) (lf 120952453464100) (lf 6107389979) (lf 6107389979)) (lf 53331750412305) (lf 68727329366109) (lf 138551887888456)) (node (node (lf 127005875364007) (lf 107759119401008) (lf 127005875364007) (lf 127005875364007)) (lf 1108007568553951382) (lf 3309861) (lf 105015306682418))) (node (node (node (lf 4899086345) (lf 107761266884616) (lf 4899086345) (lf 4899086345)) (lf 12416630952) (lf 6912794663) (lf 3416479)) (node (node (lf 936828446616682632) (lf 990873288056373268) (lf 936828446616682632) (lf 936828446616682632)) (lf 1035945575865450695) (lf 139104933028069) (lf 123157516910646)) (node (node (lf 10478164998020038606868) (lf 134152767569956) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12470512453668972421138) (lf 1139548160517701820) (lf 122604942032908)) (node (node (lf 101716168335497) (lf 134148204068912) (lf 101716168335497) (lf 101716168335497)) (lf 53332555816989) (lf 3506487) (lf 1004418178778546244))) (node (node (node (lf 2885787659) (lf 6936642381429482881036) (lf 2885787659) (lf 2885787659)) (lf 9224227824150620029098) (lf 16846266603) (lf 123154966773776)) (node (node (lf 14161436819) (lf 107762072190996) (lf 14161436819) (lf 14161436819)) (lf 114912455614661) (lf 16712130743) (lf 138551887888456)) (node (node (lf 8117414157133615939724) (lf 134148204068900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 46734814781461) (lf 1056893) (lf 122610311200804)) (node (node (lf 11142328842871013425166) (lf 13289062470) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 139103053717661) (lf 3162439) (lf 1826920)))) (node (node (node (node (lf 4630585349) (lf 801715503818375176) (lf 4630585349) (lf 4630585349)) (node (lf 133053390676114) (lf 9002947964452679057476) (lf 133053390676114) (lf 133053390676114)) (lf 123709957996704) (lf 3424599)) (node (node (lf 85771571798154) (lf 909804095509233676) (lf 85771571798154) (lf 85771571798154)) (lf 1564847) (lf 16040943791) (lf 1376296)) (node (node (lf 12282159251) (lf 846767993437601828) (lf 12282159251) (lf 12282159251)) (lf 100949364644900102929432590) (lf 8389615675) (lf 123159932829786)) (node (node (lf 123156108116112) (lf 134152767569968) (lf 123156108116112) (lf 123156108116112)) (lf 1098999269653364884) (lf 3457297) (lf 129757338239024))) (node (node (node (lf 9597689991) (lf 97865662087176) (lf 9597689991) (lf 9597689991)) (node (lf 1396180759362289686) (lf 134153975529546) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 7315693637) (lf 3342697)) (node (node (lf 7600842263877932630150) (lf 882786895388770324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 116561655931012) (lf 16577880243) (lf 1425454)) (node (node (lf 14698127515) (lf 882803388063301668) (lf 14698127515) (lf 14698127515)) (lf 15101206735) (lf 114852675792889672121417788) (lf 123159127523406)) (node (node (lf 1035927981128999046) (lf 108858631045168) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 51133398278219) (lf 3309863) (lf 1564856))) (node (node (node (lf 110510650499207) (lf 108860778528776) (lf 110510650499207) (lf 110510650499207)) (lf 136351858475176) (lf 16577781927) (lf 100065222246416)) (node (node (lf 5570207763) (lf 7231925398996240449556) (lf 5570207763) (lf 5570207763)) (lf 1035945575865442438) (lf 1135043461982863588) (lf 116560715481146)) (node (node (lf 88521223348365) (lf 936852081955274788) (lf 88521223348365) (lf 88521223348365)) (lf 133604958691475) (lf 2056439) (lf 14966489108)) (node (node (lf 12349415560) (lf 103366038880306) (lf 12349415560) (lf 12349415560)) (lf 53332555767837) (lf 3375425) (lf 1099000917779185732))) (node (node (node (lf 10403029131) (lf 7748299120674179547148) (lf 10403029131) (lf 10403029131)) (lf 1548349) (lf 16040943787) (lf 102265050841116)) (node (node (lf 696341) (lf 108861583835156) (lf 696341) (lf 696341)) (lf 114362699792580) (lf 16577781943) (lf 1785946)) (node (node (lf 1288081172219478030) (lf 11140464678) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 64327672045589) (lf 3162371) (lf 1004410480183771174)) (node (node (lf 1071961176664260774) (lf 14094368850) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1135030266232471708) (lf 3195211) (lf 5460866824533992112136))))))
set_option maxRecDepth 524288 in
private def p17310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46c1898a8d060a0f4439683eb07ca1cdc3998575082a0ad6316858f0b4a04b2138c01908520c52136c0c50675041e1c0837b06ea23ac50089ff01da16ea05bc43508520ac41bd837504da0c5200cc001108e10845038435016e27cc17981070002211c04188ad003210d42f9858b0b6e25440f8c1d3034102de0008847010622b400c808b131601d4009800f0842281c21a84270896254450281d308e206842d885b50b02161431a85990c8601b44fd80b7140207c44ff84af084a114c4fb82f7153507c62158387154102de29b848a80db0064062809080031084503800104e212c44ed806d13e6112c4a88a05056a27e404188ad004602dc2d885810b8607c215ac00100da27cc2258a050842281c13884af13fe108c03a8013086a10ac54382b506d20ef41d7830c80db0aac210806d089d16ee215836d06ea2a8a138c27100da2812244c1d1034101b621a8421140e000422589f300da041c2f9858b0b6e25442dd8a8e84e309c44a84107855a0db40834271890e00042108435089e09c42378a8705f227dc2298489084a1904328863484e3121c210844f0002281c4fc8083115a008c0f885c30b0216c405b822b13b507c600089f90116262c23884870842113c03a81e504c62a62000c421140e00044a88235045623ac4ed802d01d6005204cc2dd13ed00060f8827113da10a43df87c312a2008c4568001131602640f7400183e225440218981038e16ec502804513ee114c01b899b03ea16f400045bb8896254401489f284e31084503823112a107c60f885bb12a10266020803f001202641388196819f191c321409982ca033c04c45bb8086260421a81c7034107c64a88037008a27dc2d885810b76010c4c08453038e06a40f8898b03ea266a0f8c04513ee16dc2c585f3086a07c4502844b13e60b9415741f1885201144fb8453008626042d885810b7600dc0e381a903e607c40d5823b0c6a010401f8421086a1efc3e185fd05c20ba44fd863b084a11bc4fc83150292065c06981d900e118ee0088a07085612c410e89da8bfb16cc2c1863b008a27dc221c45308d1108621a8951153a2a7c55285b30886160c210863b0bfa11a2552c951089a27cc0148435151d2a7e54e8951089a27cc0148449140a10d421382e105de0b9417989fb13ee211c02282db064227e42378443151d2a764a8844d13e600a421a8a9d055e01b6170806c953b254422689f3005210d42f9858b0b6e2a3e0d085fd83a2266a221c5b70b1617cc4a8844d13e600a421a844311d617f41574a8d86320c844fb845314df00ec16545fd889a27cc50184270f7e1f0c17082ef05ca0bcc4fd89f7108e011416d802d064a005407480d300d5110e2db858b0be616c42c085fd12a211344f98029140610d4213844313f20abc17082ef05ca0bcc4fd89f7108e011416d8319061601e4456802b1519110e22689f3085229bc221831494df254422689f3005210d4159444386ee0df4136ca01078627fa05bca03086a10ac21387bf0f8608d40d088eb0386074c0e38231006a03ac4238981043e08744f68043049a06f41368015016a065c0b0810480db01b454f89f880db280c22180b70bda16042fe842700ea003c17289f705b60c6418584731316020445685f10b0a166421a807500da0242221c025003e22b44238a8f153902de21a842700ea003c05b8a0708922814501846f05ca27dc16d831914dd0ebe2fe85810c82122205bc43505660db4221837b06ea23ac50089ff154a10ac0098369028e0d9c213800f00161efc3e182db075e02dc0cb816302192a7e54f8aa593ee0b945014aa393fe2a861e18368953f109c00782db06422a764fd82ef140501b62f9858b0b6e2544060800f001606840e1806d108e030c4cd4a9b86420b6a54cc42b0026113450389510456087c4ed4a6f891229bc1854a8792a201d40058a8711d60afc2258a0508de11345038435072a0e3c50089ff0a6e0efc53f8a6f06192a1e2268a86952f16d42c28643152b11bc2444a93801e002c0354a91804a111c0d04a8f801e002c546c0d100d5041e22188eb0026002c15682af06f6009450088ad02d6041a221c443004e0e041594a8b8a02049c1db4a89877a0f0c4ff84af01be0d52543c235140d2a1601982c08c9b169c318864c821f127410141098a4e0f2a039c10f001a0422038c073001201c2541c40b083d2a06074810494ff11bc2454a7d890a022c1894a7b8a6209da074c0e901ce065a195c4a30655080614f820094f31044251832e8b831044195458d8b1a17022fdc6270bf529de32885fc8c7316042fb46138bee194431c45ff8ca2170a0f1c5f90bfd0006000847103c5161e2c3861294eb114c1654a738b0618ea2fcc5830bf129c630086470c2129be2fe86510c8116f62de81a88b8b11341cc82c283fb0a7c0fe45bd8b7a194c2e246458ca216ea2cfc6450b3d29b60908125002929ae091811f002929a6293813f0795299e02781be8dc703ac10e44e780ba018c00a44e189ce10ac27043d385021b8c37283d30dbd299607584bb043905de0c1818902ed298e09d813f062929860c2818b02ed297e17282f310bd296e121825a92af24c4115898c9277296c4ab8227046224ea4abc9570446277252ec92f0462267a52dc94d13b208ac4f74a59808e012c0cb4a5780660b0a52ac0310219) (ReplayFast.packedGroup 6 0x4ec2734269826609a2143c13902760052134c28704d12bce08b812e93f304f44fc4ab588322ad40984af1817a043a577c4f90ae10c7624a831c95db14b413c84bf897e15c2575ca730b652ba61f08575080509a628f826895cf11ec0f542a7854e14fc30d85e095cb015c0654ae380ae2b8620c8ab5025d2b7e2dc85f495bb0a9456dc655025d2b66055831e95af0b1c277811d07592b56215821c95a72aa42544ad1815e036a567c33109552b3602181bc9597112c15e4ac9823204ba563c13f07992b1623082dc9587152c1d24ac1829214cc1e644218bce108420c45a18b42179a55fc0b104012af61fa8650939b02c432548ad8afa0a9c32cc44f0805195e0ce841c8cab169c2f3465183361072325c49d0401191e251820083ef12540fb463791ee273231ac5c90afd18c608c812c8c4f00fc02081968c4b126c1964623801e01a22f5c49b095117a61a284aa8a8312740ff452581ee131410f44898c36150210bc29d042d101614f88ac826f101409b43f38a4a0fca20bc43d0911100e2018416863b102418e45dd8bd617a22ecc5eb0bb116ae31885aa8b4318c42d045a78c62169a2dcc5dd0b7116762ee859c800f189c003460b8c4e182a2cdc6270b35185631386148c33192c30c45d18c96174230fc64b0c3d186e32b86548c1b195c31145cf8cae173a303c6590c35180632c86068bb719642ed45d38cb2174a2d7c6470c4916a632386008b33191c2cc44258ca2109229ec6510a791626328860c884b18d4212457f8c6e10920bfc5af02fd001e2c480068a7b15fc00342678806105c31586570b5204cc0ab86550a3e14f431486590bb608b41334407806a0e5416143ab880e0eaa1d6c40707590c7e204831e882b100c20a490b881a242a555c29b155504262068108883f102c20f4a8785362a1a55dc57d0551190e23986428bfb13142fe43e583360f922c0c40d0b01043e14f810e94f70a6c53d4a6987de29a20ffc29f03fd081614f8204865f104419743c7881a0f1a194c41106510c9e2088326865b10441964251853a0942129c29d04a509f614d827c84ef0a6c13b43bb881e0eea1dcc40f07710ede20783b6849f0a7412743b3881e0eca1dac40f07691076205841c879f10341e743cb881a0f2a1e4c40d07910f3620683cc8837102c20d4a8b881e2a2a2e2c0350b892ae624e84a8956f036c02381bc956b18b42d2c64b0b4916b62d6817e8c4318c431045d58c961752559c49d094d2ac609e817088bf117c28a4aaf88960b0a552c48d091e10ca485c1470211235e027846105bd229605c80b50029164e201857d0829053646b89ab029a2292290c57d07be03f455285930a4123de485837906ea23da485c90b07022882556c52707de1552511c29f0162043a290c2830266055a1e0c379144504de09b8521069a0f02555c52904ed106620184189553126424b8432954f18b4324c64b0c912a9620183df08292936021802d00d128b648b8a2d06ee2932551c55f0aa12a7e2628a9e9543103c27e82d1077127364dc88d906ee273254fc0f706cd2a76242843284f30a6c13c45c98bba172254dc0ed06d12a665468a91808606fa547c40d081e0d8a546c45f08b615c2544c0ed06cd2a1e29482788b2b189c2ca4a67814e07da502c4250356163431b427b853609ea4fcc29b0a5209ea4edc485011607ba4c5c573099614f2101c29f0405260621d846a915b07fc3e0c4a1093e10ca0f2c07703c9107e1a1841e8e5f1cbc51482ed14291cbe17982e71471194e2af8516887f009421f464380f6079221fc43f056517ce31385f28c8311242a584de8c771184533462f8aee0a92304c5ff0b6117362c7857081bb19442e640d781ba061406b45fd81ee0daa04cc0990bdd17de02480bd05bd085e00a8a6b042e093a2e5c0830621170e2078a6d002a04e40cb45bd8bbe16ee32c85ca8b2718ac2c8c6570b51163e292858b8a4610ca051c3d70dfd027e04f800b0145161604183128657104405e832a8b07020c18a45818a560d741e5453788060aa420b844f8bce1086318862e87e7125c2b843e588160fcc20e43c3881a0a6c2998570875f00d416043a989b2155219dc4c501ee08720bdc4b5086613cc271417982f206040bd42cd88ae00f4166426d80b616cc04cc6530b2500060008a02803300c408240018002211c4a881d3013210d4136844b140a06842da85850c86006454a89f884db0004423895103a6108450389f304da08d4118822b11d627b44ed80eb152222b40188169020909b6000884713e60bcc04c84350b6e162c2f982ae820f14a42b84099803a254200cc0190002211c21a8429013227cc4a881d3062609b44568033034216c42c085f70676041c4fd433b8002211c17a842900320c4c18c85b30b06182419d827181820272136c31903a606842d885b30b02160c2fb8609020e27ec08dc2f504d9041e546832105da27da04cc0190852026418a40b78c3619642d140998236108450381070032000442382f3016e17b42c085f7055610a42138313151a0c14396839b074a0d2c1ac80f90e5e09c401b803b013109c60008421140e006442382f3016e17b42c085f7063229d408c87c10752186c2c885a30259046e2108a07020e0064000884705e602dc2f685810c1a17dc15584290f8209c41de83c3151227fc257835506a2)) (q (ReplayFast.packedGroup 6 0x162431c831506260ef418c835506a2000c1d382dd14ea23fa029c429086a109c02985b103e22e3c46588c5117612bc072830b11860c541898321077a0c64460898108a60bb401d860f0bf20b2a185c07908de1cb417688c105b60b7418c83a7061629c41a940538852109c2c48053119622ec25780e513020d4c1de83a7062a0b7446188c100f200ec29e4053886a10a40e981a10b6e166c471858901ca260402983bd062a240a238c817100a20643ff84af08e116a60a58b6e88e310ac21a822b0462202c407880d043a087c121826304d6201c404845508e218d45b1458d801a002c00486090b1a08d4411458d885610d4416858d046a12bc06f8973045a109c30a86110b52185a31fc45305da29ba30bcb8f128a109c39682ed12820b6c5c48319128601e4237830a8c2b0d4c1d382dd109625022e3c45305da1e122c6c2350b1a12bc06f842b085210d4213823315aa087c0e6884b0c2e171c30a835306aa0e9c1de82dd062a1de230bc889048620822c6c427086a08d425780df085610a4119821d043e163430b863f06a60d541d383bd05ba0c543bc884f88a60bb4234477984c6253c4ad896b048609ac490892b08aa1de22c6c263047617242c6884f1112090c4aa894d16c609ac494488984c6249c5b1891f04d6246a425c2ed0e5920b6257884b1059221e12181be909f115458a484b846a08cc10e821f112a2244447823b048609ac443888908aa073401c8471140915fe2c6857e905b08b411a888c8c13182445b482b88a60bb4235460994a610ac21a8017001a290c4138229045e2104427884b043e20ac131826b038e1824416484b843a090c4254a4381be10d400b8b8f12ea074c0d085b10b6e166c0298b931485014e03c853d0122014c3964b938e5a0bb451f8b91971228ea5c7c2f50e592e36121821c94eb0bb453a4b8b9222294411a89708c1311c40d0860903c90eee28083ba971310a4213832105b6003c1894b8785ae0b7c0228304970b004c0504b7d8386095a5bdc64f0a112d9e009809c94ff0a6c5ab498181ca12cc1aa47e58a921f6e22484e48f7311e424847b784461ec2327c5dd0c9d1ed62bd82a88e230efc38847ad801e027204dc01301351d6e11a875a8f4b0efc186478580761e121edc09307b629fa3c2c31b0595078e0f1830a81330e64085401f803e0ac404c805a8ef311cc31a86428ea310b424842598ea209643bc843d08761daa3bcc7db088e1de212cc75104b21e123d1c2090d311d3e326812c8b0b11e42c242598fea0a6c5b382590ed61e945bd82230fba2d5c3e242598ee60a6c12c874f04461fec3d182950f951ea6004801102151e8e2a587ca8e9f2d9c5bb87b90fca1edc3d181c303a62d3c3a747a38052068417284490b6e16cc2f98a73056226041b6850509c6138425c85490f5a0dbc3da425980522d9c5bb84c904561e8c3d487b705ca09640e1878f082e16dc2d985f314e60ac4266898084b30a7412c4b7b8ed62de611587a496cf0a6c14e829f16c3086c10c842f002207023f2c29b053a1ea45b387e480ef01dc04847f58ade129a3f0cb790bdd1efe22982ed16f51d463c28751089a0a7c14e842703820a6c215801104421dcc3fd822b0f611d463f087850ea22d3c0eb87be8fc31e145be87bf0ee61fd40e9843d170a1d7400d8b770fc2114c1708b610a0a11ac31f85b903412e1614e856b0b8a144c12d87be970700341614b7d85360a7414f83af0582002400681c1085e08845be4b81885a0c4a5bfc29b053a2d9a5bec75d0f6208a43b94b7b8b662de6539846896ef0a7414f8b7588c2013c0e04b7388f2160a5b8c0790b6e166c0494b6f80f2024a52bc44d0726295a5b6c02f05812dae1a080da83d30a6c14f81e896d30a6c14f8ae696cf12ec10d4b658026042a5b1c47103c916662cc85b496c30a7412d4a5582d629520f4c08103d12d7e282825a93030b94229898096bb00b41c88b5b81da042a12ccb5104b12d6601782c296af152c14a4b5589722a6a5a9c29d04ad2d462b58512969f0a7414f8043037118961a08624969b174c2ef4b4b80520ab456fcadf034112fe26184be969311345424b4789aa13743e04a83833a0d1c541431d81560c725a2c567094d2d0e275811907592d060a4853307952cfe05680af002916862d082a8967b13fc1294b3b89de04741204b39823213ac1d54831888e0ac2410c8211062254c0e7899c906307540e9892e904320c442481d11041176620c8b370bb218ca59bc11709da09021ddc12707752cd627585088dab045c08c86d48273045c59840f5827205c2078c0f501e2065a599c11916612bee17e8afa966315e45704b2f8012003c0504b2d851618ba595c29b027a065a594c13d04f52bce02b8af2964f128c05e832c960f04745834b2582c203a2591cb0d12752c860408b1f88f607b258ec1ed010a020406c49f9852227e258dc13d150d2c6625d84e28b7716ec2ef82a8962f112426f4b15807206aa589c5a70bad2c46115883c961f00b40354b0d81d60862585c12707712c264528202960f13bc11f4b0580220412133c3e104cd2c0e0d6820303220942323c0bd0c8d2c0602881a303b92b6e2bb8adb05512bfe0198aae95db0a6c5764627805a189c00a4afd8316036a57dc02f057d2be62d285e305512bde22e82dc95eb03ac085413b8272) (ReplayFast.packedGroup 6 0x1f8a228c40f08220c621edc7f7081e104417f8305058a2e1c022842f08a210dc018843d0ac6063c3ec840100520f6c0e385ed0bde1624539822108d61ecc28280eb0612190400a808104f510de1b787d887fb0dbc38843c787220ffa1dec5c50ebd0e563a680d114990e262258a84862f10342088083062d01e603c80a086af0b943ec435580721d621a9c16905310d3e09682b38caa0a92086c389078d033e22a845308010246009810c80f3004c082403980720d4c1fe40398fee102c20680390ebe1dd421e802306aa024421b85b70b36033c03c87ed0b520fea03cc7f7087a008c21b80790fd1033e2db85f3077a0e541cb834e812300e43af877506aa0acc3cf407988de01e41de80cf06da0e541cb809086ab119c23883570f2a08c43d0822306aa1e421abc40b081a0d5a238c0230fee10f421b85b70be6101c1de85fd069d119e3fb8397080e008c21e83bd069e17d42dc84370f3910fe0758104886f008c20b43fd8ada129a165c31b059507960f285ee856715b424384a6812316c42db85f305661f5c3ef8091095e1092067c40b081a16dc2da859b019e024c245814b0a6a0ff20f8c43d03e110d60b6840b081a0e5c2c6442388f607ba1edc2af05de1fba1dec38b07fd0d5625d83970fc90d3e3ec87fd0fe20dd415940e1881610341c9860f077900e601c875e81ab103420882e906361ce201cc0e10fe600e43f480d50b6615a4289840d0fe20efc3a240d58fe6038401c87e90b661fdc207840d0ffa141c3f883bf069e03543a082f985f2106206ac40d08221cf418d83330fc6035439842f98c5a169431840d5811e06540c3840d05f20bdc3a987ef01aa031433a434f881610343a142c9869e0b2429e4091881e104422a84530efe235c3e940398fb203843f987f70816104421d802506aa0acc2f685f50bde18e42ce8a730ffa1f0c048845507b61d4c0e68039084610d400f80c1018a0d243f744238fee10ec170846887b700b43ba822b0f6611c4075839b021502463f48079004a1fdc20784110f0e235c1ed830103ae2934060809087b710043c387e907b61d4c31f831b0fde108c0ea879c884700ec172843b081610441a480c1003d100620784110f0e235c3f143db805a075c021806e86ab0dec3fe40e5806a2aba070c0e10ebe17143f983550ac60f6c07283c70fe103961b780e487b70f1c20687d7077e1bfa1aac3c70fce1fac3ea830d86de1bea070c0e10ebd08861df898083cb29cc23340e18fe61fdc1b68399072203843c687e908e60c343eb83bf0442181430185c90b0e26043d3830904c60792186c4730876009415985ed0bea29dc2dc82210ee2105c3cd43098976038e075821e81c30e641b680e10ff21f643f9843f0be2033c2fa859d0bda29dc01287f7086e1fa403c846f061a01e41ed40e187220e641b687f701c21db43bb87710ede10ec01282b3077e01e42f685f50b1216744c08763097603ac10f826b0ed2054c04940e188921fdc30a836d07320e443ec8023087a0acc011843d0bda17d453b85890b3a16e40d081c3038e074c07180790126024406085ad0f9e1f241df80e081c71f1c11180e281c313244c080e101c71e043dd87ab04862992070c98100f20c24049830d0122108c06080a906aa038407184010b5b054c3aa8a4d0f11100620082370b9e16b230ac54b00a5172e20684110b950ef652b840b030e063c20685c50779183e2a683f8859700f422b82ca8a1b2a9c286417f8c3e05fa305c42b170518261c683c685f3103c20882f88bff109c3a842f9808a0be416c45fd8a92102c206839707f1101e22584068bf30bf45b645b3871e0ffa2c6c54d07f911c6207840d0bf910d6170840f08221fdc3a982f305da1f643f182d905ae002421382c087ff103c20683a6878f12e454743bd82e20fea1d3c0ed06c90d5e2a7816d07f90d4e206841106a311e41874319808a0b62185c70107aa1bfa153c5770a3a0a9a15dc04f15890ae60ea8468835300f40d4422180f21e9208dc11b045608b4402411b901608d440f40e586960f441e3871080a711ec248401788f20c4a002c4850629000e019802f006a005c0058009089a112c15c82bb000600141bc886d0012002c00b800506f222dc004800b002e00141bc89750012002c00b800506f229440e98435034216c42db86390b360de4214805306260c6431f8b910955014e51f89d3018601e404840059222205421484351102014c00288cb120a074c18981a1063216c42db86390c1618fc480832102362422002c429086a109c4638005120501b61fc83ff027e0f3a002c3150626074c0d085b10c720c6431f83bd0b1212bc0028357074e0b7447f400583a606842d88639063218fc00288ff03a606842db859b00da0c844834053922603944634003885610a421a8427002e0034005800906962e2c2c684710006220c4378885095e014c2d885ff0c7216241188877061621f4237842508a621ec16e822b10ea0d4443886431516098c1104351885600341358a8b04410c2e18a8313077a0c641a8863f074e0b7443d405383a610d40d04003922610ac2148435084e014c4638b8f03a606842d8863900062424072890506260c8418c863f120103960e98a970341000e0e981a10b6629cc2da80cf00062a54427834b11fa0b74545821c800712bc0e981a10b62))) (q (q (ReplayFast.packedGroup 6 0x1cc41a285e908961d0c03383048e9b03e403c81708e8712743a0c69f0e7f081c35f473d86661be20e7c1cf12e11cee5668ab6839307540e481cf124916360f9858d03b51ce6224844b094a287a29bc4dd0a6d1cc639886628cb3159c32c86c88e631274373471187de2b1a373c2090d7d1b3610486c08d270824365469184121b1a33bc74f0a1119d619b86f88ce719cc33a82070cb919d632d867384161e8a147c0fb051e2ba41f0862d0c5616942c881570255196626b851282370ab415c82ed0235191608e83aa891703ec24545b9883218ac2c880fb056a2ad40be80c302a90f9e0d681d8855b0ab41f3864512ed046e08d85b88c9b14ec2ad85088c8b08b411a8948859b132c39141a9859a06a2321c1170bf5190608c83ad016f02dc097463f87c20a34227463984b6076231ac12106d118c61648a1e875b04641d6462584c2208230bc117077918562be8659084918462bc85d88b9f195409643ad858e13ac1d643e7855a232215cc2b90b9d0f361f383cc8c1f076c0d6825b03bd182e14086cc8c130a2433e4605851214f22dbc72f0b6d180e07481288bfb15dc56e45fb8afa2b82159c0fb05120acc0984489891217822ccc12f0c9a142222bc12704a10c46008806a834300a40d041a988ae06a20b7c16f0075068656f831080ef008c03b85990341046e08d8819045221020abc17d02ad099e2ba82668beb0b6c05c81fc8be3050427345ef8af62b722f6c04b037d173e4b788c1045a25022e5c083013917260a4827c8b7f206c0e588248b73046c41345898af6162229bc5610a6d16de4358a5f10ad16d627681170af2106431685b38b4a175432483bd025a08b428445af81fe133411c45ad8ace145a2d4c00b001e01ba2cec9710396248a2cdc3330a79165e021804104a516562bc8418813700c404d4593822e2b82166c5bf0bf60b32191c3230b1b013c16d4589966e2d3415244af8af212ba2c3c16d00e50ad615a84188ad30b1c1d6444f8b26113c212453d8afa1084212453787e21542286c71709961c5204dc16901360412283c0f106d512ce2b38512895f143420c448b81fe1a1a238caa7083111be14582810dcd11b6058819901b511ae040809c88d300ac04e4467808a0b6a157c7e1055d021e04381ec8673158425440df86de037a142c33915c5099e1428266886f2d3c54c418d81e606321fdc0230341041e14d81068623111c1fd412382460c420f8c01d03e110962be82a487230e445aa441781661892200c40d14d10fee01482ae87c70a541edc299027a09f21e5c50116150d661f68358877b13b411f4399810201f4100435986b20e5609f83ca86cb016409743538ace15842638aa8866b116416d4317862e19dc19a873e862f0ce41998672862306cc12840c78622031c06280c91145031e40180c7106d0c464e38863018622ca138c209054616f45334221833202bc0cb41f3862207cc13882ed044107ce18881f310a60ba442c4311862e09c41888220862f07cc428431184e20bd4509422184422872138c2f104e10b2616482e505c62912164ca3d05de28d215cc2b9045608a448042b991c208d44f342ad855a27ac11a88e4855b08ac114891884e30bcc1738a3284430bd41758a1683e707cc43282e510b907ce17782e310c106360c7818d034f12fc10f40e188c2163a06fc3bf04420f8c2d78610819f12a40ed80938932070203ac57d0a6d016e04081ee807715842a840218af22cd200fc60b06c9001e2008187031e1034208801f0c12001c3ac87f10072008407c80e102e61fcc0a7801b00761fa4188807501261a5434882c90b2d00ee1df8694804f103c20683d70e81006e2078692800f007c019844d0586001c21e8774800f007c226840114ae1fcc2e587e90c121fc41df801b0fde17e43a98b4905c2001c31e80cf05721e7200dc40d0822006a003c01f0c121fc41cc875f01be295c3f985cb0fd20efc2268401081a10445a482e1000e1fbc00dc31b0e79001e2ca80330bf21d4c3ce803b00360754003805b00ea09c200fc401019e0d5c3ec843b004e00e43af801f078e069c3ac87750ff21fc43d98029096607cc21285ed055d07ce236846f062e1fa20d3c0270ebe1e1c53282430f85009e3ec80ff08020d5c21d8027056217bc53980cf08d21dd40e8879c832b10f4234416b8522155206ac16b07f500de218842b0921007e3af80390fee10341e3801f0ee21d5c5b985c50bfa1dbc3b6877708760dbc15685ed0b1208843b183090eca00dc2b1818f164209ec2a5835280f302040f6403794ca090c2b681950405007e3af801f0bfa1fca00fc7f7087a1d7c01c840d077a1d645b98037003e1f54014836f056217d42dc840d16e6105c3cc40378fee10f41e387d700520abc2f686450f7a00c43fb803702d201e201bc3c70ac6063c3e482230f5e0c24532827b0476090c23d80810f0607b422a81c703e6069a00fc039077a1d6400f8331077e1fdc3af803707b6014406a8437038607441ca4437877e0144205840f0ad210343a087430d62075c28b8b330e89035621b843d01aa2d2c3ec43db8fee103c20684110602235c0ed86b101ab07440e3877c806f1034398401f877e00e41de87590fee10f43af840b081e1034208843707b61cec39c80d505b2114401b87d90fde1d4c19b81d3003d03561df87ef01aa) (ReplayFast.packedGroup 6 0x197a099c3dd0bb9007600e8a830e610456373866281bf0d0c25540db8932125c07e8432815f1b0c1048666810f1a4c337401d8e060074380407787d6160200ec08700ee06a400e8579093a02bc29e85950c5a192406d84c90a1213b436840db84fe125c0cc85610aa612940be8b1d13f102be24d849d06621d041918067015d00760d48077010e126424b80fd003a036c26a843281b70fdc24d8199093a03f42b0803b0aaa129413f853d0e820c8c099806701ae036c04b81db04860d4c554835f167d00760d48077010e126c24b849d01fa2aa40ab84b9097610041878211099206640a58535018214f4212844f06621d04191873d0bc60f440e180670b4a192425580d701b60e142a58aff031605d407c812d0262045400e895d127a258406f895882af021c07e8157042309fc330817d85021b720abc1a900ee126c24e853d089e0cc43a0832307a2019c01d815581ae037657f8304810f15e403b81a901fa158406e825b010e055413f8609022e2aa426a855507a2105431685a50baa04b411283bc82ab14f4099c49b093a1d04191811380ce077a043c579093612742b0848b010e09fc304811709da04b433b85a5099218b42aa83d10829037603b849d01fa0374089808f04fe125c2b085d91551044e2b0844f07a2044c149855509aa2aa2089c4250bc6187c2278aa90ac2159c26a8215098e0d2c1ae835b16721c641eb868881bb127407e84990936125c0d48561010e09fc04785d90865023e14482810cfd021e24580c10a7a109419885e30bce16942e886490b5604b4098817d022a014406b808f02aa19ec3428687040e166c26685af003a0e1203bc1a90182127407e81570e5e125c03b857b0e46021c35d86d6810f1c8c59685e10c36178c324828b059a15ec2b08087063a2cd42ad871b13160d64185408784761c8c59685e30c9217442d2828b059a2aa4256871309c20e1407f85af0cda08dc096813103e20a5408985b104c6037410840778ac215ec391868b051a0a942f0861b0bbe176c2f385ab0bc6174414c82cd01f608dc11c820d00ee021c3724077851a147c09982690a760554220807682af19f432c8157093a03f412d84970c6a1d4436c8551027118d607e828b0ac22aa4227869107a218d233ec6590af219f436c868f022e0d3a33ec5790c7e19f435dc4ed06391a46185844e8cb306a43488497093a03f432c846f0aa214f232cc4970332158409e866104fe14f41988b1d0cb209f2348c15701fa126424b85790d221a3c219834f02320e0c38e46918af218fc554831d09d60e0c34445d9842a021e13b808704f1055e2ec825b09c2055c5034675828a07b22ecc1a9093a03f42b084970bb206640ab84e1093219b413f8295027a10cc29e821506622c7413e466d8cc211bc50845d982ae1384039848b122916e60c880da8aa30cc424884aa87bf064406c41a98352198a18ecb2d09962dea0d4c49d063a0b9c33981c301fa124c24d86cd01520cdc2ca86290c020c7c2a882090b2a18b42d285790d722aa42ec83df15e606a22a8c49d05ce126c36683370aa216e4336827f0a7919b624e849b0d9a0cdc07e8661041214f4335c2810d7519862b0813d04f2196610a8aa88aa3126c2a845b9841219ea2a8c5790512154209cc5790271154609585b884db13542a8407988fe01e200ec01d04da07c22cec1270b3a0eea31ac35d0729186608e856887bf19241ef84c91669174e07f84cd0ced167626282528757182429e434f81f60a241a7423f89de045c2b085670b4616942e986070bc608fc1d58b2d041a0d2c39184d1098d04961db83b3024a0b6a2c8c4c5086504e62ec8b01027101be015806e87bf13bc08e85610ace187c2ea83de8ab308cc4ba4521845a251a287c4b90a25142e2698512875b16740e883ac87bf0eac583834b041a131a1d6c1c513090e1628785590a150e0e1ad8a8a863b19b410486c8860f1af4104866085cf1a4433542c9817e065a0abc4cd0a1904ae33a866281fb1cc4164848f09560d1c198874f093612742b083ad01fa13742a9827f0a7a1c0207ec49b0df2123c25583310dd21c04249857d083218b4314862b0b4a1864300859115b20c741638307058a158437d86fd0c6a1c4434183df0a4203f436e8149079e0d2c1c2838309920b9c2a9812b04fe055a31ac42b0ace0ee431a83b2875b10a42b686c70d7a1b042be84190c5a187c32c83ad0a7a1b142da828105121ae435d867b024e27e40cc876996561d8e04281ec85930b2438247518d96081c3544749899a1d221b2ca4114360b9451840cf822e0d92057c0d7019e02bc39cc009001e066405042658a3e0992326c4490a2502be06d80af019d18ce324861b099619322e7c5cf16590b263988a8305911776145844e8593177425584490ace144c16487028bbb1c041988575083218cc2ee8b2c8e5f081c363458d83a2071441444898ae62cb414584cb09110c8e374873d0e010b263a183230956112c224874f0936109c3b184ab0896126c21386e90b1a119c265844905921ce2191c00109361d0c3a786e909961414213825b0e5e11341918a51079628ec17687508e5f126c3a786e90e86141412d84270e5e0c8c1e5472f85ae1cbc3a843238646119c0ed4765851a1a2a3b1c6e90b1a119c2658755859228bc1748a188ea31be432086fc8e9f)) (q (ReplayFast.packedGroup 6 0x11ec10046c3850e06640cb80d9012a29aa35dc5430a8a0e92349c47508f62afa24ac6010929135e26884d708650abe25984a8810b11ec04241cb804a10ec22a82ae838b071448e81cb12a51a4600e84a88d131a7c1058662838b07440e246878ace12a2042c42303d6021410140b7823202dc5a1468589360ad2001c2bf00060af22e0c0b309361702340c345157119fe25085ae8cfb0074253467b80aa015c02c865a8cef264c11488d88cc319844b4463b8c76235a33acb8906420b04004800b17020b6a337c22b046208d446e466d8cda08a411789e08cdb23cc11188e6896f10a425b466b8ade129c3b9866d0f960a6c5ab866b0ff519b6337866d0eba08945bf87b08cdf19b43ae82330ff519b63b9829b053a2c343db466b85360a7411a822b0eba2c343d84669881e2bba30fc49d0c3d14361168938837706ec25444cf8a1a133c3a4413195f204c2333c567099a0942301c603032d19862f889e5045223ea31dca8b0c7508de14584cb046d197e12a85168c670a1c0b8462f9552129a0fac7f50f2e0a6c14f862f16d207d4335462f8f8a1dac53f87dd0eb60a6c14e8b0d16f117061a085c083eb09640fa878a82a300b4085414f829e21cc0a8889a8c3b15dc31785e30c661782306c43d03a607c4575882a89a7183430e44a189b6134c2194147853e12842b84143828e050a31ac02b0c6912de21884e4872b12dc25c83948cb30bfc5ac83028cab113415e464f8b9e12e425a8193076d050e0a180148a5f2db406b452b8a5614bc219464981120c52048c00b012118d6041801486170c2c39983370e5518c614e84f70ae1187e1a384a8800b022c0024619868202c408784eb809e13aa07ec0fd0951182e0068b668c1329640e045f18be208d411588de89d7118416d43ad875a13aa302c6f709961bd22f8c8bf045a24fa2f3c49d021e174e2e981fe816b003c05a81bf021d177626084bd0ae1176622582c0870f0e1c56545d3816a07ba02ac67100aa1aaa2e7c4b7096a15c22dfc101020622920fbc0ab03ed16e627984f1086516ce55284f109a214522d8c9ff140e0dd44f945af89ea144a2d0c20b0197168406545ab867e17aa2cec3310951163626c8512859f0b3c593458190de08b4446457389360d04254455189a2144a1dcc4f50771128e41b89d105e626d222ec45d0ae108fe15d8203094608fa29dc015114a010c10141c5838a260a29cc2810dbd11c623889b4809310bc0244509933a142449745378ac2129a29ac55f0a25054e2bd83ce800f001c3fb414f829e054c46843cd8a4e0f3228fc5010b39125624a8ad88a1f149c38844578a02115a285c291163514260e38978866b011419a44eb926a27440e3897e89c3112c5b642a3825e195415144cd808612b21bcc379115d07364d68931038e25ea0ddc45b037507260e481cc898f242c00b41c9839216342df44ad88b606f223ec47d1022204c1ba881888fb11f41c0837710d111f642d837910a911c64e9838111a911060068b84884326f441b82ed13a1073641b89d1039a25fa20ac415106a272417989b2882b105417782f51065105641d82f1136d104e41b893503a627421f5c9f1108a0bcc4fe41f983f2055a1f4c9bd136a0b944e843dd87d20f744db82e3137d0fa64d989bb05ca2722141c68105061b6a1efc90d06ea23e20d0c44703410f7617482ef13610f3e2108aba877b2aac33a8a86875703dc1d040218af211c4010438587d219421b0c3cf07f10d7e1a1841a86bb077c12481da84db0fc429b826d155107ce26581f286b3132c2b98b2d0c9e2cd218ec61b0a710c2e18b8670860f00ac03542eb8796096a173c0ed073509b62b0826c85bf27dc50182e513e50b5e06884aa849f27ec4f982e313ed05160a285f081ff093c0eb825281bb03fc06e42cd894a035a11ec11704790ad622c82de81ff15842b3835f01fd0a9615282b505ea0ba442f42b590d60bac51c42a590c628c41768a4084d328ac11589e2847f116416b4239844a2772104c9ef11d208b44ec41a9830616e20c0c47d062501fe03f807d032d012602482da82af11fc0f6415583022bf209ec497092104ce1f88656824b060c1ef40ff89aa131a06dc11909d6174a043c11709da16ca00ec0fd003a021c2b3850b1551021e07e801d0e86159c09980870a2e126c0aa82551552036c24c82d7024a2a0c36a86d70e3603fc11f812c824b1b5438386ed0e261c3c369834709de12ac0d4861900a202da06dc49909360492043c13301fa127400e87430932126c2b380af01b60b9c07f813d060e049410481570232145426885cf010d055e10482550daa055c09684ef0b46181c2b486cd047104962b3850f024904f624b8343096609a42554133893a00743a185670266145c12a849b02aa125c09e841309360c8c2be84970a7a106431685a5054a03fc09642a584fe15842b68111022e182c1d581990ed22ca209ec7070dda1b4c199857d0a7a181408b827f05020a2c34382b50dbe1c5c0cc89f9027a1d320aac34500ce05542554133893a00742b380af01b60a9428a84d10266021a152c743003a127412a82a5022e055a152c0ff093604ac2be82b4851b2a0c379426989a21242104c66904121b12131c0eb14a908e633286190cd108462a4849083e71d5431841a981ae2bfc0f9417d86c2131a0abc6b90412) (q (ReplayFast.packedGroup 6 0x12ca3adc48f15a51c1e0d1825903821c1c2b845c380c6017409d808d0b850d761ae825a8eb30f3c399405f80be2b42298c66b021914b629685308eaf16e4289457983b2010c2bc475381a212a22bcc1d90a2e15ac2bc4747827605ca22fc45f0a2a13dc0e0474581de148a2e4c5330b911cee33586de8e73112421b84e48cbf059432f40a180fe0282301c3f3162d0b260078602827b057403f82c90012027207ec5b904b502fe25480fd0279004e00980be8e57157c13782528e3b07ac1e34711891a123c2a386df89f604322d6c047037d110612b85ac8033110400c46cd83d606fa361c24901a9048619d812086fb0df41a64381869a0e04516469788ee14b421945218cd213f421944c58d9a1314290897482ff06c42194135826a05fa34ac301060a0cf446b4197893a0a7c24781968cef0d0c25445318a6210ca295c29f000e17da0bec52b02f90dde1bb838111690dd643c888506ea21fa33ac00705b513ee27f84fb086519b6288814709ad197e305809d025201fa329c5110219193e015846a8c8b02140ff463d88f610ca301c01302510d5e1ab816102b2180a1d8c5470219013602683b089cf139c59f808c8b17162c24846318b721452315c5ad094d189e21a840f0921116622c84a68c1310d42194607831606140ba45f38abe14521ccc033093a0e642f9809d08da0282301c12901a9084622482108be70e241a285cc8bbb11242488557891e10dc2a185568b9f112c24841978b72065a2e6c03301391716213842f15a516ce1218b748b3b16b425445798ca6197c2b8c1eb038115b603f809c8ac712642d9455783d610ca2a6c5170a3211242dc4297852e08d433b452f846a2842291c3970439141e49a88d504522642262c6cd046a08a44f444bf828200521d8c3b115ed0e361c6865484430884597433587ba0cd420a44b9895611761c4844b0a5d0f6e1ed827688a306641aa44098cda181c45e417f881204740bf8ad687bf03dc2628b8c874f0e2c1d340298c7a00a42f98830869b0d341ef890f06f623d21efc36f06e223ea1a6c3df122d001e003834c886f001c3ad42c9800e0b2221ac0070dbd10460038710881f001c38e440d800e1b0a205c0070c05051e0038146834f001c0d3407f800e01fa1ffc0070bb90fce00385ce878f001c30443bf800e18c2110c0070441041e0038106872f001c25f4357800e2c921aac007165503c600380f0861b001c31342ab800e2bb2131c00707e507ae0038a8c838f001c21b4197800e17320c7c007150103a600380e8821b001c2b840d5800e065a01cc0070bba141a010c08308ba005a00dc47b03d6022c560400781aa1ecc003875f01d600e400d87f302da00641aa4007800e1ff411a8774800f1dd43fb8021021a001c3ec82f30ea5001e00387d8804300843ec810d8072006c3f9854d01aa0e4c22684e509761eca010c7f70556001c17083570041001e00387f7038e063c00d87f3021a1fc41bb8446831f00e400d87f3086a1d7a01cc18f00361fcc01c83970f9a0c343ba403981aa006c3f98775077e00e43af87b304c61d621dfc22f0f990c36117875e831f1ff43e682310ee903560c78227044a088c3bd801b0fe6102c206875f00720e5c06a8756831f148c3e6818f0ebd0be60048b04831f006c3f984350eea08ac3fe4187805a10fa082c02d0209008622887e28037102c3808021003604642be834f0d05008620684b900420f442b18187031e103420882f90aae15540ba8351078e0c341d487450fd20efc3f842f984fe0ffc29e4021881e15b437e859d0af20be4315802087ff15b42ce43d58d6e0f54358430d87fe1fc42e2830d0fb10f5e1eb869707aa1a521ebc3d707c21d1a291c2290ee912e637f83d50e09009e00487ac8037009c00d436986d212e42918554857f0afc15e8009084e0b6a311c4ef0c8918660058622837b1cec39c81bc8ae70e3c07241218ae604841da42a3822e0a8a242c81d162220ba240c8d9119a08ac45c41ed89960082045c08b090a07b218acb73062a12042ab460792ca08b449e457387660f2c27c821c88bb020c0198573013911662b38514869b116422e4137826e0d322c0c581112d143626083c506d50a5e286892c8213042414b460184fe1caa18bc40f0c9d0c2e18b830a8b430d1430c455182821d72269c4f10aa1127e17b8674842f13ec10b413789a604da102c49f040915a62be85a08abb13dc12b431f858e1804303831f0aba15a23aec21304f902ce0598b6a8eb712942e74667893a199a0a7c4f308c505360a7814c8eab193424843cf8afa0f3a1a6c4ef06991d3e2b085548e9b157c2aa434d869a19121d1c3f7074518ae119853c863b0c7431540cb8aee032a172ca0b05ca283a171c36505c60bbc51c466f846208bc48a465f89ee197a284c8f7145624541bb8a4a838b0714284466d8cde19b23a4c189030605d23a1ca47144e0dd45274741817a29e239ec231128d18be213842f0c5d1cc6159868e8e5f1c9431f868c8e571cac118866c8e571cac465822711751cae112823312951c762a285708e33112436243218642005a388c5dd06d11c1e2a385fe8dcf02cc1a080d88dcb12a4330c49b066917c62f8866080df011403746df88ea11dc2b842c980fe0b22223c44716951b4e22484b909c91b3648a88c70456238a362c7c10866) (ReplayFast.packedGroup 6 0x12ac01b836504bd00e60288039053a02841988341068a0d1c06880cd015a049412a805d0e421bcc385857b0c820acc38d868b024e04ec06a405d80c6017414e805102862cc408880d500a22cc408883cf003a19f4247848d09f605140c641438dea1c342be82b304fe2ad43bc868c815b0a74028805f0d3e0954056857b01b21c8c159828b0d1617bc09d811101a90366056857b00c601740288b31156a044407c80d5039a18cc0a2814308de0f5c22740a18072014425582070142123c25486910932126c130805d00c6019c16d82c107ba036414641198516187206cc339053a12a45698675003a147c19940ad8dea1c94145870c814300e410384ab090e09d402e806300ce17ac050865707a202cc37a84890ded028625585ff05b612e401b8b170d0e0ce419180ad063e0282056c7210de607cc39140a180a2288c55a8ae101f2044408c8253014202b459f8b1f0aa203dc14a83bb058e0a0437040a1853a036420680a084eb0984103c2550249054e269875a8073096c0a980390932125c092806706620d1c13a80670cc2007402883e9036d00e6511812500ce054c1988347019a03441a084a709c200e40dfc48f091a04a633580b081eb16e42c64039807201443808705051e1a0a01cc12500ba129c03182870bfe00dc33580d50e8a04a407a803907da172414a817680730d4401c40f5963e11ec33f82c88073017403182870b86139c205803901ea19341d0412980ba018c14380d50fb6144c2d7855f0c9204a420580f106c21d1a0dbc6cf0c861bca0a9c12500ce06fa092c05f0d3d02c62dc87570a86043204bc26f0435017e0e180b10c4a2a0c0e1805f093a025a02fc75303860a8409280b100be0a8c10384a706620a7436f81b702a5081e09283310162288c0a941258162070c02f8125040e12a2150c49d099a0eb2103c2610ccd025e26682a0812b025404b801482a71c0c38086bf040e054a163c95f141a08d447741d583aa074441141cf839e21aa151c0b10386189415183ad068a0d0427580b100be1c0c3748465079628e437c82c70df90a8e25585ff0542070c55c8acc854302c40e1826103890a0e1418772837329744ca40b180be13dc14e80b104c606e425384990eb906e602f80b109ee06e425283bf0a86144a0dcc1b9037f12a425c801d093606ee19a86e8816306e40588341037e06ec25384970932072427581c704eb195425941bb8376017a0e6c29908a20a520e3c5b70dd106fe05883470372017c0e185a901a603340e3873f037d071e14e89cd093a288c55981b7077e00dc211871904ea1b0c2f941bf838606fc2668acd0bfe129a0dfc1c30b520cc40dd84a70a6e055c0e281bf0b4607320dfc299052a0f8c1228354837713dc14e82e8837317a40dc83450952126402f84f7053a10d426b82ae83730d142f4868100be12a424d849909ee0a7421a81c30a26128436983ad0c76133418140cf878a0fe2058c4ab0d0e12a428984970932112426b849080bf06e40588345068e0cc40e1825f00be06ec103867d019e273451188210b52071c294842283770f3c4ce872108ca1bca0dccb7d01620d1c1a2833100be06e4103867d019e123c246829f1446177431841b981620d1c19881a5879e1c02067c2cb0afa1b1a05ac3231331017e02f80b106620d141a380b5003a033c5be8a230386129c2ff8a911041033e10381c30ea215dc16540b58dd21a3c1e78059054502ce25584a9003a02ca058c1c301622df40e240b1957206ea02fca83019e070c12f805f01620cc40df8a0303a22542058c1c30332017c03780cf063e0c8c0df8207059602c423680b505ae036202fc1c3019e097c0e283450332017c0dc80b50bd1033e54180cf038606941988345037e0a8410382cb156602d62ff80b485971b1c35c86bd00b2164a05ac199139a02c451180b50bda0d5421141bf879e1ba436b872300b2045c56d41a58332070c36a806f09522ae4255801d0b7a02ce22e833480df1b9c20b806f0165033e5418425038606640d2853d0662033c02f82cb144617140df44259506110419883450a7a10943b9444183861102212c6d70e46016408b85fc819f10942f185a5019d069639086d70b12068c0d28a230d8d033e37480cf0da11b560e183450883110425445bd8de61af436786eb157606942de468f879e1a3a096c6d50259168e1e785a28d1f1d9439145a385161c8a18fc57b0aee1c92097c119025e0c7c2d1428985160a24347433395760f3c2f185a50ef60ccc56487088ef72b24377418d831a094a386c70d0b361c822dec5bd03ed1de607c86328eef13ec23142cb8d7e1c0c16586d08eeb09640f547738a7a1bca32ac4a10ca90a8e15186d6816f1bf405b87028edb2a7c284414184f6050429182768c9311e400b864905920352324c1430c911d5601b83648c9b112453f864c8abb157428945158d0e2b4c22485148c9b1db432943658d0e193456942e9886a1d52171c36505c628541748a2887d713f4231431b893a1332178c899133a265c0e281cb12f10bbe248843115a5078e1f581e305ea0bc44fa42cb834a16220f1c84305de212203dc47300f60c6c0f182ca8907120c086450d8a1a0e823b8c1b50dbd1dbe4e882ef13691b7e246848f0b1e1b7a3b6c54708ee12423b5c2210ae11da621a85dc8ebf13d4094475d89ae))))) (q (q (q (ReplayFast.packedGroup 6 0x23a133c3a1067606f2131c26304ce089c39e426793d2088c4ba42639422277c115896284bf157c2b3856b011d08d61b88a20845f001c219422d82be15b20f4c37506ee0de4458407580ea1c0204ec09d001e197a0eec1dd03d5016e0f4848300b505ce0c285bf02e508a61f98543000e2a92095c12b0e010886113823311b5085e2a78ac28423135426e843284170ffc1b14207893a2c22102ca9d0556276a0f2c44b03c90136026832e83ef00641a441f391ae14ac10241eb90421a7a0f3c44d03cb0e4c15e41d18122087a0e6c523067603ac1cf41c584ee09e40f384be837b180420440ef8a861cea048c0ef012102c6335830c80c7018c1a6837f016106de2ae8260835313dc289419d83a2111a074c10b0cd603a20ccc8d513a608d449a4197925e233c11a899e831b08bc114898c822304442624155803a103a0a9c933139608d44694145877e1b32076c0ed0209050e07583aa82770a7427b843481430284240413386ce1422098c64713b61d02092c36f1495048e4e989b506f6273a08cc7c10405044e4c789cb045a234a088c36d0ed903ce4d489d304662352078c0190d12266a06ec43b03ca0ac205fc511086a1282038c7050e021a0c13386dc805f0064038802f067a0d0c05f40d9891a065a04bc4c3012d035e17e84e081a7068c3ba4069854e1c8a017c0190c3211a401784ab02a600bc3aa84aa805f098400c80d3005e01a402181c50d3d034e00c807105c212a424e831b0ce60bc205fc69f0e02198c37c833704160f3a03dc9bd1312271c4e2807b12fd02d600c807081671ad426586b681630dcc1be8a24812303cc06a40878cd60fca037ca6d076d019e31784a7092e1d72031ca2d07020f041a6405f8a1a0e92028c0f1082100e62ba831d0805006601c801900be04940288341068a018c33e899a80c70a74247848d094a1b7c27d809503ba115c18c846280a30064092805f007212a425586870eb6007409181df00ce018c02882170cae04cc1fa80910916233a02fc0b10032017c043806f06620d141a380bf016a168405940b58162021c0378347068a006402f8331017e02d45ba80b2819b123c552858f0cd102d6043801903b101be00c8ab90952126403781d8810f02c400c805f0d4e1a6c08b84ed010e0cc41a08345068e02fc06686a10d4a17ec0d184af0b2a0bb45118629092a1a62043c57b0952007415480870bc502c602f801900721a7c02ec0b5016201740ec40b18fea02c205ac4a90ac612aa058cb450c5e116413184d680bb068c12c848f091a155c31840518952007424d80b4807300e4511805f00a206b434f405180a2017401c861f0032017c05883310b4202cc05f40cd8d4e1a94308869a817f1a7405f86f28167280c4fb800105be0bb42fc8846816300e400c84ab0d26037202ec0390bd21a4c24880190001014601c849d0032129c349854c8073006402f803903be1a7a01cc05d00a20cc41a08345068e00e405881a304b2017c16b80d3019a02cc34f40bf8dea04e436740b180ba01441a2803906820d1c00c80bf03be02c205fc5ff0346096456680cd01a2034c19880b280a3035c00c81df00ba1a1c25580390346096400c805101b2195c21a80bf04220c7c4cf892f046a04c206cc01913f6036425580190646170423c80dd8002124206cc0190226035e255803901b2035c2ff81bc81b312ac01c85ff159902ce06c87008163121c02e805f0d520464353405d803218ac02e81250072068c12c80190bfe01bc0d984f70ed2117a037c1c10086077a02ec019095600dc28a403980320764092401980ba00641a28039024a075c1a084eb068e0cc433e84210eb1017600c806f00ba00e409284a5015b096c04ac1a304b21dc2047c521021901be01c805d034609640378b45094e18bc131875c80df006401c805d03460964252848f091a02c202ec05d0072049424e81d700320d041a284eb094e1ba4349808e80bb00e409281d700320d041a284eb0dd201bc092805d00320d041a286e90072092c0eb84eb0346096421a808f8b9e16da02ec25b007204940eb801906820d1427586e900ba01be33e842080bb00641a281250dd2095401c85ff038200e40928019068a00242ec81d7068213ac2db4019803200e40d1825900ba075c06b8155035212ac19c8389157212a40f58221003a126c0e0833504aa1af437586f503ee15ec2dd405d8032017c03786a5011e0174354406f80be1a740ce806f0165023e02f80190d3a18fc33c819900de1a84145859a803300e405681d70bd2044406b8155067212a455c8b2114b6007413e809505260064047868301f6234204ac039015a044409d8a5b03ae05542f480d7034609640d4822109521d6c06e8094827700e405681d70bd2035c19c84870222296c12d81ad16420f8c13b870308de1874382411180720ce40eb81a902aa035c0d182590d0209543b540ad80721a0425484ab093213340de82cc814303e414b405d89561d6c254826109a212ca01cc03900be076c34f40398072060c0ce80d3033212ac343848700ba081c12980a10eb612a41308691042a126c033832309720cd414140a180a2028439081190e45028618f872f02321cc202ec4ab00a2017424784a904ae007424d806300ce0c8c1608335036d0176028805d00ce12e434885eb09520cd419181b680bb) (ReplayFast.packedGroup 6 0x1124014867b06a219ec5a9842b03aa0724061821d034e09bc02f40c38cb603ac07b81430c16030c35141d58856109c11a8b8c8053047c224855d023e00642258013091e1124251802913a61abc26586ac823f11240ed811f03aa296c11541d58032047c0ed825b035a045208fc1db0032112c009844908560cc42d781a90576047c2db82cb04fe1dca08fc0190896004c0ed84490b5e0aec0d481a304b2123c252842b05960a641f283850ca2082c2c38509023d073e0ef81ea82eb0fdc1d18175052214920e2c3bf0ebd06ae1f281f6833b0a7c08681070b1e06c42f3419589ee2c0a0c9ca8b076e0d1c5ba416786561d0419e823e82ab0ffc047836a826f2dd414781c0824b1294066412195e62c4c30b411f8b6e1cb2088c88b1002074c4534109937220f417989d682070434125857082031bec37f83d90e09026e29c809a81cf185438040dd88aa06aa067c5610aa5001e00382dc8137269c4d589a107fa2692044c0890625025e36d86ed0d9e1bbc09b86f0800b08fc002406f85aa0f2a032cb410211017e4268823046221b2014c41303aa073a009c01306ea033c03281d70386017c3438097013601bc014844901ba112458c850681bb2b4c2688036805311c4170802881370dd406782e10386075c04b836d005324d44da80290329025e348805f80260dd406781d705f612941f5805f05d501b61e5812080bf16bc1dc84f508920c5c0c98608804b19ac117401380260dd4067806106ce0bfa00dc09f02ce15b2009c375019e075c009801b05f6134c1bb401b8026033c17d837503ae129412d848f091a1ddc199401386ea006c12a8343006e0cc419e80130fb614d402f80250221017e3ed82cb04fe0d92012c7db04fa2a2400b806d0249004e19e84a506ea006c12a8343019e0bec032806103ae070c170836d00260554326829b03ea11bc3b38793033a1f42009c36d0a0a2d4429a824300260a641f1809d08f6017c05082b9055a17c4229819d01ba00942c0405f86ae16fc3b1401386da07141338013050e09e423782f080370d0c01b80cf05f60cc41ba806503ae070c17084a50bfe2c5c073801b0cd6017c14a826f098a161c544812503d9017e3358503021a025c262809b0b0e2a24092810280372c5c12d82950532017c080816d040e006c16b405f80be091c2624103869a040c0f4896d12ce25d44b88453004a132c06e40e7962e039c18d8af504c5039e58b84a504b6039c123826281cf070c0eb8b17023e0db40738207022a0aca08fc05f048e06f202fc29d021a017c08f82a28447088c46642cb84c61b8c18d42438286067a067c375019e090c18284a5037e00dc19b87db0b5d090e121848d091e03d2121c3010bfe0cdc2d780bf053e0b2a0c6c8d1031a24c2067c375019e0386246848f060a12940ed830101c20c0434a8b77011d067e0cf8522838b080c05c81c4819f0dd401b830506020d0c2528b1706f2076c19b8b7704b614045458243021a033c262827d15360c84560829504c50de601b8b1706ea076c1bc839b07be096c15581150457274c4c8822b12690de61ba803703b60cdc58b825b14b62a2c1c584c483db1c54387871703da1c4a116c09f006208b21bac02f06e90dde252814f15490dd613081b706ea134c2a1854b0a221124180822f053e2dfc33987930f1e088c3b0422f886a08ba1bac037036e11242728261036e2d4c0aac5ff017d018e31b815500c50dce32585ad03fd0dbe224803709bd07160e2864486cf1a1425440ab814e02ac332414789fe051a1b2c53d0e25006e00d85c9048e0f0a163c2c7065d0d8627d825a86a321b441f822b10450d3645b88ab0456224a1a3c56704010d1606981c0868306c40ec433b81ae077a19cc66b086d0cde34a81da85a7129416943358cd61ce20cac9d112fe11540ca426984d224d2037c27d16b601ba046c08d07690cce14e86de865b12342ab432396460862168c4fd05a107ee23f81fa862b0b8419a408381060c520c4c2190dc624ea046c18903220232081c7250db216d439140158206040400a431f88f60ef457341fb83f61d8a13dc2271259093612681d884671a5c13d4219940e27b411988ea8123024410c431b863619bc2ac88c6863b035c0ed42d185a20eca10dc31d0435050623b829b14f6050418ec29d048e10d218dc8f10a5e258a18cc2f707950c4623989a485cb0b9450440ff801a0c42073c0e7020203fa137c24704de0432178ca09088e258a0cfc29b0431063e3b789c68027067c0828013031d03fe12d843f01fd0ba60eb802e85cf01245ba42df8cd610d216bc39b05ae0daa16cc0ef04b501263238048847f08fc05c80bd05b1012602484eb084e17d216bc2e707490b4e39d825a859b19ac1d84269937a2744306883683d3111c13440c388fa030c0f440058c8e00143a042cb83b609545ba42c781760702159c9b5088e24d2158c24316c10896112818d125907f615d8a8b16e9068649c81a11371012632384eb080a01240fe42ab835a076a0b8c18b030a05c2154c8a504010a9e49b89d503a620e2151c14304a50a863ab825a852f0b4c1e5428f808e0cb210ac21515550a3626383508507283c4b1884d0c1a282a140c16302b6035213ec00b16c902360468a6c846b004444341258e8604941bd8234824b04945154277827e0f2213ac55f0ace)) (q (ReplayFast.packedGroup 6 0x34e23d80f6813f00141a4408b80321a22037c019022901962be834e809b2c9c0458064803719ac015801b013e01bc0268abd03ed01560e1805480b319ac329405580b2015204cc019025500d601a809881a319ac11640cf81a2193a026c5670099033624e8676818b11d40a040b58862086a058c27f044902b62178142813b11240774093893607da048c01d032d01fe22587b880f30db40994075818a19c2037c02b0b9501ae51b886705da2922030c5ff006e124431e847905ce191c163401580c200542478b6d03b601ac03784a5012a12340d182590bba077c160800d075e067c03a81b101b2096a03acb75016901be00c84a90936007420d811e80d7018400a848f16da076c0ef82c1001600241c385490a9e15141f880d3154a01bc2548ab900d607e410a809280df068c12c8019094a0d24002810280d712a455c82b106a5017e3488021831e1ba200ac01507e20f4403080190042126c00e830b00e9008600a83f10a8a153c2a48061091e006403784a8802b01ac0308021091e12340e1801900f201fc254809106920014040805f163e27e404e812702f205dc21780e3002a076c59e8045029e096a04ec48f091a151c2a5873b0541017e035805f053a0a6c2b2825b05260ea202fc1c30042018403c807f09520064048848f091a027438880ef00bd02760e1802100c201e403f84a90032024424780ad0452027402f40ad83860084030807900fe123c035848d01fa02b204ec54b042e053407681da8123070c010806100f201fc2548331091e123419f809d012102b6247848d020e0a4c2318126813b006437486630df2015c054812f0dfa097c0ce81148123070c010806100f201fc00c8abd03b603fc08286e90cd60e9411483e881032a4c0ed407f8032129424d801d062a01fc20d830a80ff26cc45089c9039625f203cc06b00c2123c24680190346075c03c8493094a126424e801d082a049c13f867104e21c9a03cc1a304b201ac030848f091a12a42ee807f00f22a9203fc1d708c2071a035c06b094a01fc2a385430a52076404a832280ff01ac2528061091e12340ec81a301a60964552821100f30ffc0a6406b80c21ba412786e503c5018600c806b0026123407080610a86084406980b080c30064035801300c2153c1fb80e100f20e840c3893a80f301842a2854f00d60064009838b091e12340ec80d30b22033a030c01900d6004c247848d073601e40ef81d9094a01840d180950486096449d870707fe05fa035c06b13360cec348406b891a123c07a806b094a02b418e407d93ae270449c811b107901ae035840706be006403dc6910952126c09589c680f31a444cd406b80f601e4247806b15a62ae403e838316e901ae035848d00f601e425285dd024a0c6403f407b80f201ac247848d00f601f425285dd012a01fc55283ff072e0e7c2a781bc80ff034c2a28547039a06f203ec69106062b4c0eb84d5032d01ee02782f706cd01e60ed848f05fa1a4456984d5033101ae2b78259034600ca010c66b004100ce18e84a88043006404f83f7004e123c2468021094a126424e849b003a084409380790b0a05a40ae8165052204f40c8803300d60244122824c80d70b84554849b06a60d6c15a81970606075c03d4033957a0e2418581750225008600c809f07ee123c24680f500420e2403583a505b200ca035c0210712123400c848f01ea027c1fb802702d200c400a81270b9601ac217850f039e01fc12d80ef05ad00862468019091e027c1fb80270c160084009803302d200c400a822d024e11ac217817d13f2038c03e839b05a203bc164407d8032004c1c8893a8067006404f83f7004e182c247848d074a1aec1ce821102fa0552010c019013e00cc010856d00fa0fdc247848d019a09d416883b1071e1d2203ec019006600842b685cd0102027c4fc848d091e0fdc04e82c9024e1d24077842f01c6098a010c0190b9a01f4040864b013e0084287848d091e03d41fb80270c16060c0af8165024e10bc550836b073e03bc2a185710c71027600c809f0e2202720bec5270a1e034c31a81dc828713e40be40a38d06028c38041278422050a03fc66b02be01fc093825a82a32bfc00941498966144c27984f109522d14014863c82630f543594065864e07ec1944005853e123424784a5033a09d411f864715e200140b38131036205241028291154a153c25e8064829b0e6c1d7839e8287050c2aa8490828711dc2c5411f8616271a08dc43d03a61efc0f840f780021242067c209044208e447640c3819e129a05ac11b0dd102c60ec802e8047008c5b883fa80bf0d2424d84a700de149c2a286bb0736017c07681ce80df0d2424d8553091a1cec121826280bf0d241cd874d0aaa144c2c784c105ae0a5c12d404d83220132016c14d0d05000600080298892017c26280290032112c0098449094a123c02f806f01fe2a4c0168b0f0a76165c58f855f07c6098a037c0290032112c00984a5089210ac214806f161e003c008803f008a1ea417c81ab065e298c0588161059501be02f84490989017e014844b0032004c215805f01fe087202fc0290892112c2528019002602d4215829d048e2a4c07f810d043e09cc299805f020a2c3c0a8830d035601bc0b182d680bf091400c80ff043e075c14e8247021a1cac18d4029823e00642258013094a) (ReplayFast.packedGroup 6 0x2c010817902ee00c412b8261077e04ec26c866d09ae1ea401184ad06122cf2018c00b01e10086005802f03d601dc005c021006a010c005815f00620054074400b806a0014010802b002a11242a584e30976021c00e800a808700d400280210a96152400c819101a2181a01ac0050042152c2a48a61006a010c2b38201000a00842a4854b02f2010c25a85670892150c026801509c61ea40ec83bf0689013625a84490a2200542714043800a00842a58549006a27e42a18abd0a62007402684d5072a010a026c0050042150c298801d05be152c2a48179006a27e4184817708922af4219845b03b2076c59e825b16ba13642008042806b0014010854b0a9205dc0bc84490a86006423d804d09762994075863d013a13ec01a845b028e055c128801301010136010847b000a152c2a1850b063e07bc0268531168e09f2026c47b0892159c25a804d0c79010e4e783d3135100ee00e899a80432af456780588037026402c400b831a02c411188b8800b006c002801900160fbc1fb802102da00ec00e80af0186123c246854501ca023c1d385b08077002c010816d000a06e2011c9f904fa2c7a010c00504320014005854f0cfa065a005c01b000a0224005806f03b2077c02180210e0e0244077402180b605e2005c01b000a022400584a703b2077c04a804303821c1c2178188801702240e18abd0296007401d874f0016129424d81690132008a00dc49d003601bc00d80050042018c04484a90662017455e848f091a005432281a30362163c2198555014a09fc4ff8a01140e0dc429e810080c714a40b54021803600140448b03035a2a8c3a682910c89006e044801b093a00140108341154a022c49d40218186006e2a78ab2800b001400d80ad0112070c00c8abd02960084247848d06c20b3400e849b094a002c09580228043001413f8abd094e00ec24d83d10132039a002c0c3003600140bc8545015a123c24682d30d2203ca00dc0050112006405a848f091a0054305815115fe006c02d854700c60074252802080c703ec262405b816a022400a8aff0032182c3a686070e9e2ab40418369020e016c031864b015e026a00dc0b50112005400c8151004e12342478005157a0fbc2a28583016e12a4064808f0e76006c1a4816701f902de00e849b094a0c2c0a940b5818605bc25340ad80ce144c26984f31549001600280c3000a05b4037c03b094d00160448019157a00140568013016a05840ac8547010a02dc1ae8013010a02dc12a81db00de036205ac089016a076c04480ad0032004c58780150f5102de0208b0e816b022400280b504b609240da80ed0e9e0cca05ac089000a0954289874d09ea0fdc0b1815b0f5202da056c0ad011100160448005015b00540724023939624cc45089c3088a008a002c019002606440448abd01a2017c0498349000a02ec58781db012a03d4383854514c102260db80f080ef00ac130405980660692005c4a50016016400c807f003a004c4cd4059893601fc00e81ba801711e4247854f0a9612a400e849b09322aa4187818101120a342c880ad00ee002c007836705860c54161865902461cb2015c0590056167202cc0b500b2144416f844909a22aa40944059819e02d2015c0b50056129402c8543019f112428882df092100ae015802f016a077406a84a508920064013849108ee0412015c0b50056035c069402b8032182c01384a5016a034c01580cf055215e4009830681a712940ed81df01a611dc02c40b580320abc25280270c16144c00085190a6a06a40a48757033e12341ed81c501a202d2082c1df01c20772071c35501c5007e00f8362816b0a5405a81bc82070cd43ab41018e5216243a540fd868a076a07dc73b033d01360d8804c800f19ac00340f58cd6040a031c66b00c503be335871081db19ac14040e38cd60742070c66b028901463358050817f19ac05f408f8cd6023a06dc66b0c050366335871c81ab19ac19640d38cd61772064c66b0c4d02de335840a814b19ac1ff409f8cd60f1a045c66b072d021633580d480df0064559809f157101362e98118806719ac05b86d1003a022c0378033034606c40528ab301b2121c38281170aee0a2c59685e30bc2175430d8b3b048208f437e84e90ab6083c21a810d0a7e1b7433f8533020100ce00c804d003a022c0378085156600cc0094085810a0322052c0a50e050326037801d03fe2ae40698ab2814b013405b8b5e810b19ac374806f15e200740ff8a7d0406062c05286f9016e1b4455c8085156607dc2af847b091e2af41e6808f0d061bfc09a86fc816f0074037808b035a080c0c880b704a608340ff81e1030a013412a8703010a1c141458b2d0bc6177c2e885db046e099407c80fb0dba1a0c155821304d62ac40158206810b07fc0838085156502de026808b00de0954381857b0a021bf406d83590df61c1400a8ab2809b0074045806f009a0654026808b00de2ae4198851709ea1bf406480b703460762064c0190cc601bc2d580cd0df21ba40548057025d02de026806f0116017428b84e915720cc438286d1022e1c042ba84190c5a1754120404d811601bc02683e70da10136381857b0032198c045806f022e03843808139050a0cc404c80c90dd2191c02682cf058a02da070c1170e0613b42bd80190cc601bc06686e900ae04842f782270b31))) (q (q (ReplayFast.packedGroup 5 0x17425280d7089600cc0ed802d002a035404a80e5058600340cf80a0805b017400c80d7004a00dc2e785ff08ee0b7c1258503005a009c1cc8344805b017400382f700da009425280db0896014c03f80d7006601f426782b7011a15cc0504025800e017417b80d700661414134400780c6017422582bd01ae001c049801501a6036a003c06300ba079c22583af150a024c01680db00ba035c00c83310066000400384210ce21ccc39386ab014e01542b4400780ba112c54283af05820024031838d0002079c016833909920cc4243849f03fa001c01283ad0a361acc35b805900720f8413b868280c7112c1d7806280cb19ec41b406380660662016c033000a152c016405d8086112c02e8b6d150a031a02ec0430182000c03d405b913e2004453889d1152044421c84430c26171a02cc6b30d6e04c4358851d0071012614a8005052500c614482990061010e00c866280470114011403b8a8614c2018c033135100860ac81610109007617a8074800700640018013089619dc1af841f003a101c0cd803111aa0fc42454003807619da000c49d009a0084000829900e60a2424588f08003010c010849d009a12a455980010a32145c2a6808709b61c6427a847b031606142fb80bd05120a6411980030dd207dc17281e50839000e010849d009a12a419880488003010c010849d09520cc4559804d005202fc0d485350b5e1d5c001847908f60a640b3854103e6031417480010093033403840439566127402685fe804312740218ab309521534014804d0eae00842ff84a0808700841f2849d09522acc0158487009a10b421484310d8a010c2df83ed02e209fc01983d1066222b4034871e80432acc015849d0032013402d842d085210c423d813b0d8a016401080130091008607282c302e200340cf802080b32acc24e805b009a12dc28c40499566127425480590c9615040248647032202e40d583b900b611dc070800b05d2000202dc04d09521534014810280b312742548ab3009a11ec2a680290921010e0c58172803f00242ec4003894e0dcc23d84a10ead0006282804300020a6414482828003077c02182550dd2108400e81db00060a940fb84a700020182001c5b7070a0f9400f800300d5010e0ef825500b6077c002868300ba010c08e805900ca1bca02ec0590d9d010e021805b8dde0166210801d009b06fc033404389de047400282550086175c12081a303b5010e31085a70c4604b41a580f909160fc426c839e806b08c413d403186860bbc06f40078abe13d40034023807e0cba010c2950a5a0f8a005c033133500160058005005e07ac0338260800b00142a585430a92) (ReplayFast.packedGroup 4 0x142ff84a50bb207dc0cd809f06aa04fc2db81ab083a01441e88039012d007e001801503b606bc0d98007000a17fc24d8061005204da00ac045000600c412a800f0022075c01f8041003e08ec0178007000a0dbc01b800903860f2c02c801505c600cc159402f800e00141b78037021e2c7c00181c30b56066c019801706aa038c024846f005e0c444c340318022001c00285ff006e087401180330455005607b84790029008e58b80bf0fb50056252802303ed001e0198031091e12340018015007a2b2c02f84a5007601cc003403d801a004a01dc17b007500be4d1897b131a26b44d7803d08a6037425884390afd001e23886fa800700bc0018019000e00be017801900660192009c019002501661b6810b00f101562f287b480a700cc4eb860506620aba026c605034100d601a89568073064c1da402d85c2128c15f8420800f001c00940258006037a006c007001a112c00182c10012017406b8033094a000c19f804d0bfe1ba416d8420801b00cc4cd844b000e000c15e805d01ae098400a800303b600cc252833f01b613ac21087350e6e132c03e400780ba035c2258033094a009400681eb000e1234002825d0e76149c2a280a3054e1a7a003c05d000e035c00681eb004a129417b803301b600b403e83ad0165003602e80d703be)) (q (ReplayFast.packedGroup 3 0x129a003c00100cd001657d802c800712ac000c00b001a003c0038005006e17fc0118013001200cc0008003038600442f582db05c60132008c005038601340cc8019161e076c2db81090382092416d85b3006a0c9401040098032009c004400f800600cc0098007000a00dc2ff8001003200ac12a8023001207040ed8b0f01fe08740504001800e0014000854108f6003a000c00303ae0004307400f81ee2ae2004c0150022003c0048007000a000c01b81db171a013c00f80170052176400380050bfe00dc011801905c600cc4e3805300b600742424029802a007c00780030012076c0d78b1f0366013c0258047000e) (q (ReplayFast.packedGroup 2 0xc2d5800900020012003c0430b56001c001802500661ba4198800d0025001e01980250dd2000c2d58331000e1b0400580a90027015c06540078066009437480030b560cc4360800b0d9602a457280070b3e0154364401187d2119c2514001800209b2007c0011565003600c80aa8017006432e40098002) (ReplayFast.packedGroup 0 0x3c004849b003600943748009093216ac01980110066001c38280250dd2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17310 : (runProg 6 (evenMask 217) (s17310,get4 s17310 0) p17310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4277 u22 22) u38 38) u86 86) u102 102)
  have u81 := (R (R (R (R Z4278 u22 22) u38 38) u86 86) u102 102)
  have u33 := (R (R (R (R Z4279 u22 22) u38 38) u86 86) u102 102)
  have u97 := (R (R (R (R Z4280 u22 22) u38 38) u86 86) u102 102)
  have u12 := (R (R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86) u102 102)
  have u26 := (R (R (R (R (R Z5331 u22 22) u38 38) u86 86) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u28 := (R u32 (R u26 (R u12 Z1406 12) 26) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s17310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6717 u88 88),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z7678 u28 28) u44 44) u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2401,Z3665⟩,⟨⟨(R u65 Z226 65),(R (R Z6896 u44 44) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R u26 Z1501 26) 32),(R u113 Z2743 113),(R (R Z5078 u22 22) u86 86)⟩,⟨⟨Z492,Z7144,Z492,Z492⟩,(R (R Z1868 u108 108) u116 116),(R u127 Z3063 127),(R (R (R (R Z5386 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z7338 u28 28) u44 44) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2156,Z3318,Z6264⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6752 u28 28) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u81 81),(R (R Z7754 u44 44) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2514 49),Z3722⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z6952 u88 88),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u32 Z1621 32),(R u127 Z2850 127),(R (R Z5200 u22 22) u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z7179 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2004,(R u63 Z3140 63),(R (R Z5413 u22 22) u86 86)⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z7512 u88 88),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,(R Z2186 u108 108),Z3397,(R Z6400 u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z7824 u44 44) u108 108) u116 116),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u49 Z2548 49),Z3810⟩,⟨⟨Z353,(R Z7044 u82 82),Z353,Z353⟩,(R (R Z1761 u97 97) u102 102),(R u113 Z2955 113),(R (R Z5319 u22 22) u86 86)⟩,⟨⟨(R u79 Z656 79),(R Z7218 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u120 Z2066 120),Z3203,(R (R Z5802 u38 38) u102 102)⟩,⟨⟨(R Z969 u81 81),(R Z7538 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2318,Z3506,(R (R (R Z6475 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨Z177,(R Z6853 u116 116),Z177,Z177⟩,(R (R (R Z1446 u76 76) u90 90) u96 96),(R u113 Z2636 113),(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R u1 Z421 1),Z7098,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1818,(R Z3014 u90 90),(R (R Z5357 u22 22) u86 86)⟩,⟨⟨Z709,(R Z7242 u82 82),Z709,Z709⟩,Z2121,(R u127 Z3254 127),(R (R Z6178 u82 82) u88 88)⟩,⟨⟨Z1023,Z7587,Z1023,Z1023⟩,Z2364,Z3615,(R (R Z6582 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1190 32),(R (R Z7692 u44 44) u108 108),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u63 (R u15 Z2421 15) 63),Z3690⟩,⟨⟨(R u65 Z238 65),(R Z6902 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 (R u26 Z1512 26) 32),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z5082 u22 22) u86 86)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z7157,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R (R Z1893 u33 33) u38 38),(R (R Z3094 u28 28) u44 44),(R (R Z5391 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2168,Z3325,Z6280⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6776 u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1296 26),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2526 113),Z3758⟩,⟨⟨(R u15 Z309 15),(R Z6958 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R (R Z5207 u22 22) u86 86)⟩,⟨⟨(R Z562 u76 76),(R (R Z7190 u28 28) u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2025,(R u127 Z3154 127),Z5634⟩,⟨⟨(R Z940 u17 17),(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z940 u17 17),(R Z940 u17 17)⟩,(R Z2211 u44 44),Z3452,Z6414⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6826 u28 28) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,(R (R (R Z7834 u44 44) u108 108) u116 116),Z1375,Z1375⟩,(R u113 Z2572 113),Z3860⟩,⟨⟨Z372,(R (R Z7050 u82 82) u116 116),Z372,Z372⟩,Z1783,Z2965,(R (R Z5325 u22 22) u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R Z7224 u82 82) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2078 u102 102),Z3220,(R (R Z5816 u38 38) u102 102)⟩,⟨⟨Z976,(R (R Z7549 u88 88) u116 116),Z976,Z976⟩,Z2343,Z3525,Z6512⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6873,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1471 u31 31),(R Z2670 u56 56),(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R u65 Z437 65),(R Z7107 u28 28),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1824,Z3018,(R (R (R (R Z5373 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨Z714,(R Z7256 u82 82),Z714,Z714⟩,(R Z2134 u97 97),(R u127 Z3258 127),(R Z6192 u82 82)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7626 u44 44) u108 108),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2378,Z3619,(R (R Z6612 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1261 u17 17),(R (R Z7726 u44 44) u108 108),(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R u127 (R u79 Z2447 79) 127),Z3701⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z6906 u82 82),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1536,(R (R Z2804 u86 86) u102 102),(R (R Z5157 u38 38) u102 102)⟩,⟨⟨Z512,(R (R (R Z7164 u44 44) u108 108) u116 116),Z512,Z512⟩,(R (R Z1919 u97 97) u102 102),Z3101,(R (R Z5398 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2172,Z3341,(R Z6352 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6794 u28 28) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1306 26),(R (R Z7777 u44 44) u108 108),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u113 Z2534 113),Z3763⟩,⟨⟨(R u79 Z334 79),Z7000,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1736 u33 33),(R u49 Z2921 49),(R (R Z5280 u38 38) u102 102)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z7204 u82 82) u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z2030,(R u127 Z3165 127),(R (R Z5756 u38 38) u102 102)⟩,⟨⟨Z950,(R Z7522 u88 88),Z950,Z950⟩,Z2235,Z3488,(R (R Z6430 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,Z6839,Z141,Z141⟩,⟨Z1392,(R (R (R Z7847 u44 44) u108 108) u116 116),Z1392,Z1392⟩,Z2594,Z3866⟩,⟨⟨Z392,(R Z7084 u88 88),Z392,Z392⟩,Z1799,Z2992,(R (R (R (R Z5343 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨Z690,(R (R (R (R Z7233 u28 28) u44 44) u82 82) u108 108),Z690,Z690⟩,(R Z2104 u33 33),(R Z3224 u128 128),(R (R Z6010 u44 44) u108 108)⟩,⟨⟨Z983,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z983,Z983⟩,Z2348,Z3566,(R Z6522 u116 116)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z6886,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1481,(R u49 Z2707 49),(R (R Z4859 u38 38) u102 102)⟩,⟨⟨(R u65 Z447 65),(R (R Z7123 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1831,(R u127 Z3045 127),(R (R Z5377 u22 22) u86 86)⟩,⟨⟨Z718,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z718,Z718⟩,Z2142,(R (R u127 Z3263 127) u128 128),(R Z6212 u82 82)⟩,⟨⟨(R Z1075 u81 81),(R Z7645 u28 28),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2386,Z3635,(R (R Z6656 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6747,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z7740,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2479 u16 16) u44 44),Z3710⟩,⟨⟨(R Z294 u86 86),(R (R Z6947 u28 28) u88 88),(R Z294 u86 86),(R Z294 u86 86)⟩,(R (R (R Z1552 u86 86) u90 90) u96 96),(R u127 (R u120 Z2837 120) 127),(R (R Z5193 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z7171 u116 116),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z1977,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z5403 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z7505 u28 28) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2182,Z3375,(R Z6372 u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6802 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u26 Z1314 26) u28 28),(R (R (R Z7788 u44 44) u108 108) u116 116),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,(R u49 Z2543 49),Z3793⟩,⟨⟨(R u79 Z343 79),(R (R Z7039 u82 82) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1754,(R u113 Z2946 113),(R (R Z5314 u22 22) u86 86)⟩,⟨⟨(R u79 Z645 79),(R (R Z7214 u82 82) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2048,Z3198,Z5763⟩,⟨⟨(R Z964 u81 81),(R Z7530 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2240 u108 108),Z3496,Z6446⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z6845 u116 116),(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1442 u90 90) u96 96),(R u113 Z2632 113),Z3881⟩,⟨⟨(R Z403 u88 88),(R Z7094 u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1813 u97 97),Z3003,(R (R Z5351 u22 22) u86 86)⟩,⟨⟨Z703,(R Z7238 u82 82),Z703,Z703⟩,Z2110,(R u63 Z3233 63),(R (R Z6084 u44 44) u108 108)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z7567 u28 28),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2354,Z3579,(R (R Z6552 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6891,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1496,(R u113 Z2732 113),(R (R Z5057 u22 22) u86 86)⟩,⟨⟨Z459,Z7133,Z459,Z459⟩,Z1848,(R u127 Z3056 127),(R (R (R (R Z5382 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨Z722,(R (R Z7308 u28 28) u88 88),Z722,Z722⟩,Z2146,(R u63 Z3270 63),(R (R Z6222 u82 82) u116 116)⟩,⟨⟨Z1168,(R (R (R Z7662 u28 28) u44 44) u108 108),Z1168,Z1168⟩,(R Z2395 u102 102),Z3644,(R (R Z6684 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6726 u44 44) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1180 u88 88),(R (R (R (R Z7679 u28 28) u44 44) u108 108) u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3666⟩,⟨⟨(R u65 Z227 65),Z6899,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1503 32),(R u113 Z2744 113),(R (R (R (R Z5079 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨Z503,(R (R Z7147 u44 44) u108 108),Z503,Z503⟩,(R (R Z1869 u108 108) u116 116),Z3068,(R (R (R (R Z5388 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z743 79),(R (R Z7340 u28 28) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2158 u44 44),Z3320,Z6272⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1293 26),Z7755,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u49 Z2518 49),Z3735⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u127 Z2852 127),(R (R Z5201 u22 22) u86 86)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2009,(R u127 Z3151 127),(R (R Z5414 u22 22) u86 86)⟩,⟨⟨Z917,(R Z7513 u88 88),Z917,Z917⟩,Z2187,Z3432,(R Z6402 u28 28)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6819 u28 28),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R (R Z7826 u44 44) u108 108),Z1369,Z1369⟩,(R u49 Z2549 49),Z3813⟩,⟨⟨Z365,(R Z7045 u82 82),Z365,Z365⟩,(R (R Z1763 u97 97) u102 102),(R u113 Z2956 113),(R (R Z5320 u22 22) u86 86)⟩,⟨⟨(R u79 Z657 79),(R Z7219 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u120 Z2073 120),Z3208,(R (R Z5807 u38 38) u102 102)⟩,⟨⟨Z970,(R Z7539 u88 88),Z970,Z970⟩,Z2326,Z3517,(R (R (R Z6476 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨Z179,(R (R Z6864 u44 44) u108 108),Z179,Z179⟩,Z1447,(R Z2645 u116 116),(R (R (R (R Z4790 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u1 Z424 1),(R (R Z7102 u44 44) u108 108),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1819,(R Z3015 u90 90),(R (R Z5358 u22 22) u86 86)⟩,⟨⟨Z710,(R (R (R Z7243 u44 44) u82 82) u108 108),Z710,Z710⟩,(R Z2130 u97 97),(R u127 Z3255 127),(R Z6184 u82 82)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z7592 u44 44) u108 108),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R Z2373 u38 38),Z3616,(R (R Z6584 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1199 32),(R (R Z7700 u44 44) u108 108),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u127 (R u79 Z2437 79) 127),Z3694⟩,⟨⟨(R u65 Z239 65),(R (R Z6903 u82 82) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 (R u26 Z1513 26) 32),(R (R Z2778 u22 22) u38 38),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7158 u44 44) u108 108),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R (R Z1894 u33 33) u38 38),(R (R Z3095 u28 28) u44 44),(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z7429 u28 28) u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2169,Z3326,Z6310⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1297 26),(R (R Z7762 u44 44) u108 108),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2527 113),Z3759⟩,⟨⟨(R u15 Z320 15),(R (R Z6966 u44 44) u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1712,(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R (R Z5268 u38 38) u102 102)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z7193 u82 82),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z2027,(R u127 Z3162 127),(R (R Z5753 u38 38) u102 102)⟩,⟨⟨(R Z941 u17 17),(R Z7518 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,(R Z2212 u44 44),Z3456,Z6420⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6828 u28 28),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,(R (R Z7836 u44 44) u108 108),Z1376,Z1376⟩,(R u113 Z2573 113),Z3861⟩,⟨⟨(R Z378 u16 16),(R Z7052 u82 82),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1788 u33 33),(R u26 Z2978 26),(R (R Z5326 u22 22) u86 86)⟩,⟨⟨Z671,(R Z7226 u82 82),Z671,Z671⟩,Z2083,Z3221,Z5848⟩,⟨⟨Z977,(R Z7551 u88 88),Z977,Z977⟩,Z2344,Z3536,(R (R Z6514 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z6875 u44 44) u108 108) u116 116),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1478,Z2671,(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7113 u28 28) u44 44) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1825,(R u63 Z3024 63),(R (R Z5374 u22 22) u86 86)⟩,⟨⟨Z715,(R Z7257 u82 82),Z715,Z715⟩,(R Z2135 u97 97),(R u127 Z3259 127),(R Z6194 u82 82)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z7631 u116 116),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2380,Z3620,Z6616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6742,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1273,Z7734,Z1273,Z1273⟩,Z2454,Z3703⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z6912 u44 44) u82 82) u108 108),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R (R (R Z1547 u86 86) u90 90) u96 96),Z2806,(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z7165 u44 44) u108 108),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R (R Z1920 u97 97) u102 102),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z5399 u22 22) u86 86)⟩,⟨⟨(R u79 Z752 79),(R Z7500 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2179,Z3352,(R Z6358 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6796 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1307 26),(R Z7779 u116 116),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3764⟩,⟨⟨(R u79 Z335 79),(R (R Z7017 u44 44) u108 108),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1737 u33 33) u38 38),(R u49 Z2932 49),(R (R Z5281 u38 38) u102 102)⟩,⟨⟨(R u15 Z621 15),(R (R Z7208 u82 82) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2035,(R u127 Z3166 127),(R (R Z5757 u38 38) u102 102)⟩,⟨⟨Z951,(R Z7524 u88 88),Z951,Z951⟩,(R Z2236 u108 108),Z3489,(R (R Z6432 u44 44) u108 108)⟩⟩,⟨⟨⟨Z148,Z6841,Z148,Z148⟩,⟨Z1393,(R (R Z7848 u44 44) u108 108),Z1393,Z1393⟩,(R u49 Z2597 49),Z3868⟩,⟨⟨Z397,(R Z7088 u88 88),Z397,Z397⟩,Z1808,Z2994,(R (R Z5345 u22 22) u86 86)⟩,⟨⟨Z691,(R (R (R Z7235 u28 28) u82 82) u116 116),Z691,Z691⟩,(R Z2107 u33 33),(R Z3225 u128 128),(R (R Z6012 u44 44) u108 108)⟩,⟨⟨Z986,(R (R (R Z7560 u44 44) u88 88) u108 108),Z986,Z986⟩,Z2349,Z3572,Z6536⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z6887 u88 88),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1492,(R u49 Z2719 49),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R u65 Z449 65),Z7127,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1834,(R u127 Z3049 127),(R (R Z5378 u22 22) u86 86)⟩,⟨⟨Z719,(R (R (R Z7285 u44 44) u82 82) u108 108),Z719,Z719⟩,Z2143,(R u63 Z3265 63),(R (R (R Z6214 u44 44) u82 82) u108 108)⟩,⟨⟨Z1129,(R (R (R Z7647 u28 28) u44 44) u108 108),Z1129,Z1129⟩,Z2387,Z3639,(R (R Z6676 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6748 u82 82),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z7749 u44 44) u108 108),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R (R Z2501 u108 108) u128 128),Z3716⟩,⟨⟨(R Z295 u102 102),(R Z6948 u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 (R u120 Z2840 120) 127),(R (R Z5195 u22 22) u86 86)⟩,⟨⟨(R u15 Z525 15),(R Z7173 u82 82),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1978,Z3124,(R (R Z5404 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),(R (R (R (R Z7507 u28 28) u44 44) u88 88) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2183 u108 108),Z3378,(R Z6380 u88 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6803 u88 88) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R (R Z7790 u44 44) u108 108),Z1341,Z1341⟩,(R u49 Z2544 49),Z3794⟩,⟨⟨(R u79 Z344 79),(R Z7040 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1758,(R u113 Z2947 113),(R (R Z5315 u22 22) u86 86)⟩,⟨⟨(R u79 Z646 79),(R (R Z7215 u28 28) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2053 u38 38) u56 56),Z3199,Z5779⟩,⟨⟨(R Z965 u81 81),(R Z7532 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2241,Z3498,(R Z6464 u28 28)⟩⟩,⟨⟨⟨Z164,Z6847,Z164,Z164⟩,(R (R (R Z1443 u76 76) u90 90) u96 96),(R u113 Z2633 113),(R (R Z4768 u22 22) u86 86)⟩,⟨⟨(R Z404 u88 88),(R Z7095 u28 28),(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1814 u97 97),Z3005,(R (R Z5353 u22 22) u86 86)⟩,⟨⟨Z704,(R Z7239 u82 82),Z704,Z704⟩,Z2112,(R u63 Z3237 63),Z6130⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z7573 u28 28) u44 44) u108 108),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2358,Z3589,(R Z6558 u116 116)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6892,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1497,(R u113 Z2733 113),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z7136,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,Z1851,(R u127 Z3057 127),(R (R (R (R Z5383 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨Z723,(R Z7309 u88 88),Z723,Z723⟩,Z2153,(R u63 (R u32 Z3271 32) 63),(R Z6232 u82 82)⟩,⟨⟨Z1171,(R (R (R Z7668 u28 28) u44 44) u108 108),Z1171,Z1171⟩,(R Z2396 u102 102),Z3649,(R (R Z6686 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6731 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R (R (R Z7680 u28 28) u44 44) u108 108),Z1181,Z1181⟩,(R u63 (R u15 Z2417 15) 63),Z3670⟩,⟨⟨(R u65 Z232 65),Z6900,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u26 Z1507 26),(R u113 Z2745 113),(R (R Z5080 u22 22) u86 86)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z7151,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R (R Z1870 u108 108) u116 116),Z3071,(R (R (R (R Z5389 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2159 u44 44),Z3322,(R (R Z6274 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6761 u82 82) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1294 26),Z7758,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3745⟩,⟨⟨Z300,(R Z6955 u88 88),Z300,Z300⟩,(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R u120 Z2888 120),(R (R Z5204 u22 22) u86 86)⟩,⟨⟨(R u79 Z556 79),(R (R Z7185 u82 82) u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2010,(R u127 Z3152 127),(R (R Z5417 u22 22) u86 86)⟩,⟨⟨Z922,(R Z7514 u88 88),Z922,Z922⟩,(R Z2188 u108 108),Z3434,Z6410⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6822 u28 28),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R Z7831 u116 116),Z1370,Z1370⟩,(R u49 Z2550 49),Z3830⟩,⟨⟨Z366,(R Z7046 u82 82),Z366,Z366⟩,Z1765,(R u113 Z2958 113),(R (R Z5321 u22 22) u86 86)⟩,⟨⟨(R u79 Z658 79),(R Z7220 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u120 Z2075 120),Z3211,(R (R Z5809 u38 38) u102 102)⟩,⟨⟨Z971,(R (R (R Z7541 u44 44) u88 88) u108 108),Z971,Z971⟩,Z2327,Z3519,Z6494⟩⟩,⟨⟨⟨Z183,(R Z6866 u116 116),Z183,Z183⟩,(R Z1469 u31 31),Z2667,(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u1 Z426 1),(R Z7104 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1821,(R Z3016 u90 90),(R (R Z5359 u22 22) u86 86)⟩,⟨⟨Z711,(R Z7247 u82 82),Z711,Z711⟩,(R Z2131 u97 97),(R u127 Z3256 127),(R (R Z6188 u28 28) u82 82)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z7596,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2375,Z3617,Z6598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6736 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z7717,Z1235,Z1235⟩,(R u127 (R u79 Z2443 79) 127),Z3697⟩,⟨⟨Z244,(R Z6904 u82 82),Z244,Z244⟩,(R u32 Z1516 32),(R u120 Z2781 120),(R (R Z5086 u22 22) u86 86)⟩,⟨⟨(R Z510 u90 90),Z7159,(R Z510 u90 90),(R Z510 u90 90)⟩,(R (R Z1896 u33 33) u38 38),(R (R Z3096 u28 28) u44 44),(R (R Z5395 u22 22) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z7490 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2170,Z3328,(R (R Z6332 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6792,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1298 26),Z7765,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2530 113),Z3760⟩,⟨⟨(R u79 Z328 79),(R (R (R Z6977 u28 28) u44 44) u108 108),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1733 u33 33) u38 38),Z2912,Z5275⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z7202 u82 82) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z2028,(R u127 Z3163 127),(R (R Z5754 u38 38) u102 102)⟩,⟨⟨Z948,(R (R Z7519 u88 88) u116 116),Z948,Z948⟩,(R Z2214 u44 44),Z3462,Z6426⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6834 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,Z7839,Z1381,Z1381⟩,(R u113 Z2575 113),Z3863⟩,⟨⟨Z386,(R Z7082 u88 88),Z386,Z386⟩,(R Z1789 u33 33),(R u26 Z2981 26),(R (R Z5340 u22 22) u86 86)⟩,⟨⟨Z688,(R (R Z7227 u28 28) u82 82),Z688,Z688⟩,Z2084,Z3222,(R Z5976 u88 88)⟩,⟨⟨Z980,(R Z7556 u88 88),Z980,Z980⟩,Z2345,Z3553,(R (R Z6516 u44 44) u108 108)⟩⟩,⟨⟨⟨Z190,(R (R Z6877 u44 44) u108 108),Z190,Z190⟩,Z1479,Z2700,(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u65 Z441 65),(R Z7117 u28 28),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1828,(R u63 Z3025 63),(R (R Z5375 u22 22) u86 86)⟩,⟨⟨Z716,(R (R (R Z7260 u44 44) u82 82) u108 108),Z716,Z716⟩,Z2136,(R u127 Z3260 127),(R Z6196 u82 82)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z7638 u28 28) u44 44) u108 108),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2381,Z3632,Z6624⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6743 u44 44) u108 108),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1274,(R (R Z7736 u44 44) u108 108),Z1274,Z1274⟩,(R (R Z2477 u16 16) u44 44),Z3704⟩,⟨⟨Z275,(R Z6915 u82 82),Z275,Z275⟩,(R (R (R Z1548 u86 86) u90 90) u96 96),(R u63 Z2826 63),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z7166 u44 44) u108 108),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R (R Z1922 u97 97) u102 102),(R (R Z3119 u116 116) u128 128),(R (R Z5401 u22 22) u86 86)⟩,⟨⟨(R u79 Z755 79),(R (R Z7501 u28 28) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2180,Z3357,(R Z6360 u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6799 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1308 26),Z7781,(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2541,Z3765⟩,⟨⟨(R u79 Z340 79),Z7026,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1752,(R u113 Z2940 113),(R (R Z5283 u38 38) u102 102)⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2037,Z3177,(R (R Z5759 u38 38) u102 102)⟩,⟨⟨Z952,(R (R (R Z7526 u44 44) u88 88) u108 108),Z952,Z952⟩,(R Z2237 u108 108),Z3491,Z6434⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6842,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1429,(R u49 Z2598 49),Z3874⟩,⟨⟨Z401,(R (R (R Z7090 u44 44) u88 88) u108 108),Z401,Z401⟩,Z1809,Z2997,(R (R Z5346 u22 22) u86 86)⟩,⟨⟨(R Z692 u16 16),(R (R Z7236 u28 28) u82 82),(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z2108 u33 33),(R Z3226 u128 128),Z6016⟩,⟨⟨Z989,(R (R Z7561 u88 88) u116 116),Z989,Z989⟩,Z2351,Z3575,Z6540⟩⟩,⟨⟨⟨Z194,Z6888,Z194,Z194⟩,Z1493,(R u113 Z2727 113),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u65 Z450 65),Z7131,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1837,(R u127 Z3050 127),(R (R Z5380 u22 22) u86 86)⟩,⟨⟨Z720,(R (R (R Z7286 u44 44) u82 82) u108 108),Z720,Z720⟩,Z2144,(R u63 Z3267 63),(R (R (R Z6216 u44 44) u82 82) u108 108)⟩,⟨⟨Z1130,(R (R Z7649 u28 28) u116 116),Z1130,Z1130⟩,Z2390,Z3641,(R (R (R Z6678 u44 44) u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6750 u82 82) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7751 u116 116),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R Z2503 u108 108) u128 128),Z3718⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6950 u88 88),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 (R u120 Z2841 120) 127),(R (R Z5198 u22 22) u86 86)⟩,⟨⟨(R u15 Z531 15),(R (R Z7176 u28 28) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2001,(R u63 Z3127 63),(R (R Z5407 u22 22) u86 86)⟩,⟨⟨(R u79 Z793 79),(R (R (R Z7509 u28 28) u88 88) u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2184 u108 108),Z3380,(R (R (R Z6384 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6805 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z7795 u116 116),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R u49 Z2545 49),Z3799⟩,⟨⟨(R u79 Z346 79),(R Z7042 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1759 u97 97) u102 102),(R u113 Z2952 113),(R (R Z5317 u22 22) u86 86)⟩,⟨⟨(R u79 Z647 79),(R Z7216 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u120 Z2062 120),Z3200,(R (R Z5791 u38 38) u102 102)⟩,⟨⟨(R Z966 u81 81),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2295,Z3500,(R Z6472 u28 28)⟩⟩,⟨⟨⟨Z173,Z6849,Z173,Z173⟩,(R (R Z1444 u76 76) u90 90),(R u113 Z2634 113),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R Z405 u88 88),Z7096,(R Z405 u88 88),(R Z405 u88 88)⟩,(R Z1815 u97 97),Z3008,(R (R (R (R Z5354 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨Z705,(R Z7240 u82 82),Z705,Z705⟩,Z2115,(R u63 Z3241 63),(R (R Z6150 u44 44) u108 108)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z7577 u28 28),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2360,Z3613,Z6566⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6893,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1499,(R u113 Z2738 113),(R (R Z5075 u22 22) u86 86)⟩,⟨⟨(R u12 Z472 12),Z7137,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1857,(R u127 Z3061 127),(R (R (R (R Z5384 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z7313 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2154,(R u63 (R u32 Z3274 32) 63),(R Z6240 u88 88)⟩,⟨⟨(R Z1176 u88 88),(R (R Z7670 u28 28) u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2397,Z3661,(R (R Z6688 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6732,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1187 32),(R (R (R Z7681 u28 28) u44 44) u108 108),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u63 (R u15 Z2420 15) 63),Z3680⟩,⟨⟨(R u65 Z237 65),(R Z6901 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1510,Z2753,(R (R Z5081 u22 22) u86 86)⟩,⟨⟨(R Z507 u76 76),(R (R Z7153 u44 44) u108 108),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1871,Z3082,(R (R Z5390 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),(R Z7400 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2167,Z3324,(R (R Z6276 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6763 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1295 26),(R (R Z7759 u44 44) u108 108),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2525 113),Z3756⟩,⟨⟨(R u15 Z308 15),(R (R Z6956 u88 88) u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R (R Z5206 u22 22) u86 86)⟩,⟨⟨(R u79 Z557 79),(R Z7186 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2024,(R u127 Z3153 127),(R (R Z5464 u38 38) u102 102)⟩,⟨⟨(R Z939 u17 17),(R Z7516 u88 88),(R Z939 u17 17),(R Z939 u17 17)⟩,Z2189,Z3437,Z6412⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6824 u28 28) u44 44) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,(R (R Z7833 u44 44) u108 108),Z1371,Z1371⟩,(R u49 Z2551 49),Z3854⟩,⟨⟨Z369,(R (R (R Z7048 u44 44) u82 82) u108 108),Z369,Z369⟩,Z1770,Z2961,(R (R Z5323 u22 22) u86 86)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u120 Z2076 120),Z3212,(R (R Z5810 u38 38) u102 102)⟩,⟨⟨Z974,(R (R (R Z7547 u44 44) u88 88) u108 108),Z974,Z974⟩,Z2342,Z3524,Z6504⟩⟩,⟨⟨⟨Z186,(R (R Z6869 u44 44) u108 108),Z186,Z186⟩,(R Z1470 u31 31),(R Z2668 u56 56),(R (R Z4792 u22 22) u86 86)⟩,⟨⟨(R u65 Z434 65),Z7106,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1822,(R Z3017 u90 90),(R (R Z5362 u22 22) u86 86)⟩,⟨⟨Z712,(R (R (R Z7252 u44 44) u82 82) u108 108),Z712,Z712⟩,(R Z2133 u97 97),(R u127 Z3257 127),(R Z6190 u82 82)⟩,⟨⟨Z1063,Z7604,Z1063,Z1063⟩,Z2377,Z3618,Z6608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3699⟩,⟨⟨Z247,(R (R Z6905 u28 28) u82 82),Z247,Z247⟩,(R u26 Z1519 26),(R u120 Z2790 120),(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z7162,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R (R Z1918 u97 97) u102 102),(R (R Z3097 u28 28) u44 44),(R (R Z5397 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z7494 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2171,Z3333,(R Z6350 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6793 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1305 26),(R Z7767 u116 116),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u113 Z2531 113),Z3762⟩,⟨⟨(R u79 Z331 79),Z6995,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1735 u33 33) u38 38),(R u49 Z2920 49),Z5276⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R Z7203 u28 28) u82 82) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z2029,(R u127 Z3164 127),(R (R Z5755 u38 38) u102 102)⟩,⟨⟨Z949,(R Z7521 u88 88),Z949,Z949⟩,Z2230,Z3463,Z6428⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6838,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R Z7845 u44 44) u108 108),Z1390,Z1390⟩,(R (R Z2593 u82 82) u116 116),Z3864⟩,⟨⟨Z390,(R (R Z7083 u28 28) u88 88),Z390,Z390⟩,Z1796,(R u26 Z2984 26),(R (R Z5342 u22 22) u86 86)⟩,⟨⟨Z689,(R (R Z7229 u28 28) u82 82),Z689,Z689⟩,Z2096,Z3223,Z5978⟩,⟨⟨Z982,(R (R (R Z7557 u44 44) u88 88) u108 108),Z982,Z982⟩,Z2347,Z3564,Z6520⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z6884 u82 82),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1480,(R u49 Z2706 49),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u65 Z446 65),Z7121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1830,(R u63 Z3037 63),(R (R Z5376 u22 22) u86 86)⟩,⟨⟨Z717,(R Z7264 u82 82),Z717,Z717⟩,Z2141,(R u127 Z3261 127),(R Z6204 u82 82)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z7642 u28 28),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2384,Z3633,(R (R Z6636 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6746,Z35,Z35⟩,⟨Z1277,(R Z7738 u116 116),Z1277,Z1277⟩,(R Z2478 u16 16),Z3706⟩,⟨⟨Z284,(R Z6916 u82 82),Z284,Z284⟩,(R (R Z1549 u90 90) u96 96),(R u127 (R u120 Z2834 120) 127),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z7169,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R Z1923 u97 97),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R Z5402 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),(R (R Z7502 u28 28) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2181,Z3372,(R Z6362 u88 88)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6801 u44 44) u88 88) u108 108),Z88,Z88⟩,⟨(R (R u26 Z1311 26) u28 28),(R (R Z7782 u44 44) u108 108),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,(R u49 Z2542 49),Z3774⟩,⟨⟨(R u79 Z341 79),(R (R Z7030 u44 44) u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1753,(R u113 Z2943 113),(R (R Z5284 u38 38) u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R Z7211 u82 82) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2039,Z3194,(R (R Z5760 u38 38) u102 102)⟩,⟨⟨Z961,(R (R Z7528 u88 88) u116 116),Z961,Z961⟩,(R Z2238 u108 108),Z3495,(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z6843 u44 44) u108 108),(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R (R Z1441 u76 76) u90 90) u96 96),(R u49 Z2610 49),Z3875⟩,⟨⟨(R Z402 u88 88),(R Z7091 u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1812 u97 97),Z3002,(R (R Z5348 u22 22) u86 86)⟩,⟨⟨(R Z694 u16 16),(R (R Z7237 u28 28) u82 82),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z2109 u33 33),(R Z3227 u128 128),(R Z6036 u82 82)⟩,⟨⟨Z1004,(R (R Z7565 u88 88) u116 116),Z1004,Z1004⟩,Z2352,Z3578,Z6548⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6890,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1495,(R u113 Z2731 113),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R u65 Z452 65),(R (R Z7132 u44 44) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1845,(R u127 Z3051 127),(R (R Z5381 u22 22) u86 86)⟩,⟨⟨Z721,(R (R Z7291 u82 82) u116 116),Z721,Z721⟩,Z2145,(R u63 (R u32 Z3268 32) 63),(R Z6220 u82 82)⟩,⟨⟨(R Z1154 u31 31),(R (R (R Z7655 u28 28) u44 44) u108 108),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2393,Z3642,(R (R (R Z6680 u44 44) u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6751 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z7753,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R Z2505 u108 108) u128 128),Z3719⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z6951 u88 88),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z2847 127),(R (R (R (R Z5199 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z550 79),(R Z7177 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2002,(R u63 Z3128 63),(R (R Z5408 u22 22) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z7511 u28 28) u88 88),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R Z2185 u108 108),Z3395,(R Z6396 u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6813 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z7811 u44 44) u108 108),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u49 Z2547 49),Z3800⟩,⟨⟨Z349,(R Z7043 u82 82),Z349,Z349⟩,(R (R Z1760 u97 97) u102 102),(R u113 Z2953 113),(R (R (R (R Z5318 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z648 79),(R Z7217 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u120 Z2064 120),Z3201,(R (R Z5792 u38 38) u102 102)⟩,⟨⟨(R Z967 u81 81),(R (R Z7536 u88 88) u116 116),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2300,Z3505,(R (R (R Z6474 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨Z174,(R (R Z6851 u44 44) u108 108),Z174,Z174⟩,(R (R Z1445 u76 76) u96 96),(R u113 Z2635 113),(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u1 Z415 1),Z7097,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1817 u97 97),(R Z3013 u90 90),(R (R Z5356 u22 22) u86 86)⟩,⟨⟨Z708,(R Z7241 u82 82),Z708,Z708⟩,Z2119,(R u127 Z3253 127),(R (R Z6152 u44 44) u108 108)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z7583 u44 44) u108 108),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,Z2361,Z3614,Z6568⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6895,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1500,(R u113 Z2739 113),(R (R Z5076 u22 22) u86 86)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z7140 u44 44) u108 108),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,(R (R Z1865 u108 108) u116 116),(R u127 Z3062 127),(R (R (R (R Z5385 u22 22) u38 38) u86 86) u102 102)⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R Z7315 u44 44) u88 88) u108 108),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,Z2155,Z3317,Z6256⟩,⟨⟨(R Z1177 u88 88),(R (R (R Z7673 u28 28) u44 44) u108 108),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2400 u102 102),Z3663,Z6713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17310 ok17310)
