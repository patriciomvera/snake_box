import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 94566321913900) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 7231952420594004721684) (lf 981897982089117834) (lf 981897982089117834)) (lf 1990771)) (node (node (lf 92918464454789) (lf 756690501989793816) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361732267) (lf 14227767348) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995510293) (lf 1507384) (lf 51132995510293) (lf 51132995510293)) (lf 9445854497302812360888)) (node (node (lf 44531361882121) (lf 14227767320) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 116556554731584) (lf 1499191) (lf 1499191)) (node (lf 123160135106716) (lf 107764488110136) (lf 123160135106716) (lf 123160135106716)) (lf 3350935)) (node (node (lf 14429905047) (lf 8265096193911231774748) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977645) (lf 1114120) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642313) (lf 120960372670546) (lf 66528037642313) (lf 66528037642313)) (lf 3547567))) (node (node (node (lf 1597587) (lf 1597492) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 117659287601196) (lf 352291) (lf 352291)) (node (lf 936862535504150670) (lf 134150351650836) (lf 936862535504150670) (lf 936862535504150670)) (lf 68727329415221)) (node (node (lf 11476787339) (lf 92366493253656) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 100063074844726) (lf 11611234445) (lf 11611234445)) (node (lf 1098995421161226388) (lf 111063828348996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1130536563082215610)) (node (node (lf 936836693155233928) (lf 136347764326424) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558581) (lf 963886874261880904) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 127555697705016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 12550643867) (lf 11274715176) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664571351072) (lf 8560172030501967134728) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 7449976939) (lf 3490127))) (node (node (node (lf 1220741) (lf 85771570872336) (lf 1220741) (lf 1220741)) (node (lf 96218610196615) (lf 113261375242286) (lf 96218610196615) (lf 96218610196615)) (node (lf 123709085573265) (lf 97867943788586) (lf 123709085573265) (lf 123709085573265)) (lf 2023543)) (node (node (lf 95117487743115) (lf 4832264216) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218677297294) (lf 9150539923744552026166) (lf 96218677297294) (lf 96218677297294)) (node (lf 12765696388745191309338) (lf 127556905664586) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056879)) (node (node (lf 14161436819) (lf 85766739230748) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 14227996756) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 120958896275516) (lf 7852630117) (lf 7852630117)) (lf 3227943)) (node (node (lf 85837127663781805736280076) (lf 1008898681950699560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358554259650) (lf 93467883945996) (lf 125358554259650) (lf 125358554259650)) (lf 68727060930661) (lf 3490145))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 12482723892) (lf 11342766217) (lf 11342766217)) (node (lf 133604958691475) (lf 8117504234619358806058) (lf 133604958691475) (lf 133604958691475)) (lf 66528440393833)) (node (node (lf 5301723147) (lf 12482723864) (lf 5301723147) (lf 5301723147)) (node (lf 133053390676114) (lf 954865383906115642) (lf 133053390676114) (lf 133053390676114)) (node (lf 53332555816989) (lf 6936804531906789441586) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801)) (node (node (lf 117108525670533) (lf 954848888547180572) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001260109979) (lf 963883578277150798) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 134153572876356) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 8117288054694580748428) (lf 9150512894450206359592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 93468420816916) (lf 40136939708425) (lf 40136939708425)) (lf 7449731119) (lf 3375473)))) (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 4362346525) (lf 7822257251347178405932) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 9002839851673342902292) (lf 1695823) (lf 1695823)) (lf 7718199347)) (node (node (lf 92368641532038) (lf 85766739034136) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082649227) (lf 16643981364) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 134152767569976) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410180968632)) (node (node (lf 10035389081661512712200) (lf 917528) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957911) (lf 136347495825472) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088807456) (lf 9002893914660080746552) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3244301)) (node (node (lf 31337759285257) (lf 774711499179786280) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 134149546344456) (lf 68723839311917) (lf 68723839311917)) (node (lf 108807456308923179341512744) (lf 9003074072938827055186) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 589859) (lf 1409359877) (lf 1409359877)) (node (lf 15369347205) (lf 11543740460) (lf 15369347205) (lf 15369347205)) (node (lf 1712209) (lf 101166210285606) (lf 1712209) (lf 1712209)) (lf 68727329169461)) (node (node (lf 13624500363) (lf 819749693805658136) (lf 13624500363) (lf 13624500363)) (node (lf 12684992653) (lf 927841584031531062) (lf 12684992653) (lf 12684992653)) (node (lf 1540295949585793046) (lf 127556503011396) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 68727329366109)) (node (node (lf 1812111379) (lf 92369446043676) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 116556554731592) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 9003074058645175894072) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 12550627467) (lf 819747495990444072) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (lf 16040960235) (lf 3424597))) (node (node (node (lf 1006706695) (lf 756683910557270032) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 7822347324439237607470) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159329751184) (lf 108863060230186) (lf 123159329751184) (lf 123159329751184)) (lf 7986667575)) (node (node (lf 95118293082253) (lf 7516618776) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 12482773050) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 134154378182736) (lf 138003542139083) (lf 138003542139083)) (lf 1720445434587955310)) (node (node (lf 46732801122323) (lf 85769423585308) (lf 46732801122323) (lf 46732801122323)) (node (lf 136351858475176) (lf 14362312790) (lf 136351858475176) (lf 136351858475176)) (node (lf 16443580645) (lf 7674737355146901635140) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 121506572230805) (lf 11274879016) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 107761535320076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13429788191944845590572) (lf 3195235))) (node (node (node (lf 13745036271623) (lf 1116971880478736400) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 524340) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 108863597101106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515448)) (node (node (lf 9731956871) (lf 116553870213144) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 136347495497792) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057749) (lf 134152364916786) (lf 68725987057749) (lf 68725987057749)) (lf 8657969217)) (node (node (lf 116558232961156) (lf 1008892084880998428) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126003273486385306) (lf 116556554960980) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15638257831) (lf 9003074065242245660740) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 8117414157133615890572) (lf 963862687556223016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 107762072190996) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 1008900880973955116) (lf 6509830169) (lf 6509830169)) (node (lf 12322920481182758518798) (lf 7748515297854340235284) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16443662515)) (node (node (lf 2885787659) (lf 92362466721816) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422538) (lf 116555749425204) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 117112149942421) (lf 114361826410556) (lf 117112149942421) (lf 117112149942421)) (lf 8389615707)) (node (node (lf 88520417976457) (lf 113258019799064) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 14227767368) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709823778976) (lf 8707755016679445807160) (lf 123709823778976) (lf 123709823778976)) (lf 3375377)) (node (node (lf 10330428900450345598984) (lf 783718698434543656) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570810909) (lf 8560117987306438590472) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904835915945) (lf 9003074085033454960744) (lf 136904835915945) (lf 136904835915945)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 79168327057424) (lf 4630683653) (lf 4630683653)) (node (lf 15302197380) (lf 95662343880750) (lf 15302197380) (lf 15302197380)) (node (lf 62128917192783) (lf 114360350015526) (lf 62128917192783) (lf 62128917192783)) (lf 136905641320661)) (node (node (lf 24740152582149) (lf 954857684640038936) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 100063880216630) (lf 1433647) (lf 1433647)) (node (lf 135254360342726) (lf 114362497499206) (lf 135254360342726) (lf 135254360342726)) (lf 114852675792889672658419804)) (node (node (lf 10134659219) (lf 774704902110019612) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 136347764326472) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 8560172059089269456956) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 1286173) (lf 9150404808059149271080) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (lf 16040943819) (lf 3391835))) (node (node (node (lf 4765048839) (lf 79169132593168) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981128999046) (lf 100060390408244) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 50033483997203) (lf 120957688315946) (lf 50033483997203) (lf 50033483997203)) (lf 16712130743)) (node (node (lf 774704907479523466) (lf 100060390408216) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031319405306755432466) (lf 1008908577555415098) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126020867820241098) (lf 1900648) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2056439)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 15033303136) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 8560226106682844512324) (lf 15906676933) (lf 15906676933)) (lf 3326251)) (node (node (lf 103914654638229) (lf 116559507521576) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 129751768203276) (lf 127008023109831) (lf 127008023109831)) (lf 15906717868) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 9664593936) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160329) (lf 136347495432244) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 127555295051826) (lf 1744981) (lf 1744981)) (lf 136905775554793)) (node (node (lf 13892706443) (lf 8322023448) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 14362001472) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890978005) (lf 103366441533496) (lf 123709890978005) (lf 123709890978005)) (lf 3162371)) (node (node (lf 1677910023) (lf 113260167282716) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026797) (lf 93467615510536) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 120959567364166) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 221199) (lf 819749693805723692) (lf 221199) (lf 221199)) (node (lf 12101532530700077023240) (lf 1212436) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 62129856946281) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 548888) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 1116987273641525292) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300559) (lf 115458653700116) (lf 114912858300559) (lf 114912858300559)) (lf 16846315699)) (node (node (lf 9597722763) (lf 11274616856) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 100060390490166) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206549) (lf 127555966140476) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707)) (node (node (lf 720655664502898824) (lf 116556554731544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986675685277846) (lf 917576) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 843877) (lf 8707800052675719594040) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 6107144219) (lf 783718701655769128) (lf 6107144219) (lf 6107144219)) (node (lf 12685099164) (lf 8560136001704948105224) (lf 12685099164) (lf 12685099164)) (lf 1117020816129425576) (lf 3293515))) (node (node (node (lf 13221568645) (lf 1008885487810838544) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137479) (lf 11677466670) (lf 56628540137479) (lf 56628540137479)) (node (lf 53331750363153) (lf 134151559610406) (lf 53331750363153) (lf 53331750363153)) (lf 136355885498580)) (node (node (lf 9887652997286160605194) (lf 954858784151683096) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1360147563759845390) (lf 8265069186607118663734) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1794139) (lf 129755660517446) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276)) (node (node (lf 12013723795) (lf 774704906136551452) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 13825441870) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876069) (lf 114361826410556) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 51129237020685) (lf 92363809095720) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868501719538221060) (lf 6789068428839538032652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15772246187) (lf 3375457))) (node (node (node (lf 13355786375) (lf 819734301314039824) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 100063074762804) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 101166478721066) (lf 133605092925651) (lf 133605092925651)) (lf 16577781943)) (node (node (lf 1140973579) (lf 1116992771199516696) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 119859250413626) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126020317460381850) (lf 134155183489116) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8658067577)) (node (node (lf 83418980840614172431630340) (lf 7822257242551085383708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 1015920) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876165) (lf 9002956971651933814852) (lf 1876165) (lf 1876165)) (lf 3162419)) (node (node (lf 121506572181645) (lf 11275206696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 8117396131735627300876) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584211051) (lf 3244397))) (node (node (node (lf 79791760605869319544422404) (lf 954842293356625936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 116553870278708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 108863999754296) (lf 64327135158341) (lf 64327135158341)) (lf 141303956283577)) (node (node (lf 7600842263877932630150) (lf 7516782616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 16643981376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123160135155924) (lf 9002857885863061717048) (lf 123160135155924) (lf 123160135155924)) (lf 3227907)) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 107761266884616) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243913) (lf 8117504252211544850506) (lf 62129454243913) (lf 62129454243913)) (lf 3440961)) (node (node (lf 1319063) (lf 11543150636) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 134150351650836) (lf 120410416439435) (lf 120410416439435)) (lf 13577312605488510992464) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 87971266216078) (lf 819749694476828716) (lf 87971266216078) (lf 87971266216078)) (node (lf 1053955576127045770) (lf 7748461254658811691028) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7852679251)) (node (node (lf 756683911430455428) (lf 774704900767711256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431499) (lf 14630469684) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045589) (lf 120958627840056) (lf 64327672045589) (lf 64327672045589)) (lf 1153058410315284664)) (node (node (lf 10035389073414974177288) (lf 14362001432) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512781245968695318) (lf 117656066375744) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843297) (lf 8117450199120411656248) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 963870385950048390) (lf 954848890426392604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221977629) (lf 120955406614536) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642281) (lf 129756465823826) (lf 66528037642281) (lf 66528037642281)) (lf 3178821))) (node (node (node (lf 873778601320824964) (lf 524323) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 417827) (lf 123156845821996) (lf 417827) (lf 417827)) (node (lf 1071971074416656526) (lf 9003001981259928535060) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727597867093)) (node (node (lf 13624270987) (lf 1116985074618007576) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 1116992771199598646) (lf 15906218155) (lf 15906218155)) (node (lf 9003002017000365523092) (lf 114362363281476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727732084845)) (node (node (lf 936836693155217544) (lf 756690502795198492) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772813337) (lf 1008922871206674504) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 8707854095871248138296) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 14698127515) (lf 1008898681950601256) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865304096) (lf 7674737322161552801800) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 7315742795) (lf 3539279))) (node (node (node (lf 13221666949) (lf 756683905725431824) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 116559910174766) (lf 127005338443943) (lf 127005338443943)) (node (lf 15034097870) (lf 101166478721066) (lf 15034097870) (lf 15034097870)) (lf 8121147479)) (node (node (lf 95118293049483) (lf 426008) (lf 95118293049483) (lf 95118293049483)) (node (lf 130853629149350) (lf 1008906379606097974) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733439179) (lf 1704016) (lf 121510733439179) (lf 121510733439179)) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 10469408796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 136353669906516) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 127555966140476) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 85837127663781805736230924) (lf 92366493450280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561454579844) (lf 97865930522636) (lf 116561454579844) (lf 116561454579844)) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 13356032135) (lf 9664200720) (lf 13356032135) (lf 13356032135)) (node (lf 15637749927) (lf 954865381221548084) (lf 15637749927) (lf 15637749927)) (node (lf 120410953375891) (lf 101167015591986) (lf 120410953375891) (lf 120410953375891)) (lf 66528306077753)) (node (node (lf 5301723143) (lf 102262903357464) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286643) (lf 589888) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605909) (lf 101167015591986) (lf 68725718605909) (lf 68725718605909)) (lf 8658034785)) (node (node (lf 85771907383428) (lf 85770228989980) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 1117005965608026190) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16040927463) (lf 9003002007648207601732) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 8117414157133615939732) (lf 8265096200508301541416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874311) (lf 97866467393556) (lf 57729796874311) (lf 57729796874311)) (lf 110620845065368920025317422) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 94562832351276) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 7674692292762348781588) (lf 44535523139655) (lf 44535523139655)) (lf 16577896691)) (node (node (lf 92368641532036) (lf 10469212184) (lf 92368641532036) (lf 92368641532036)) (node (lf 837765199746654346) (lf 1015860) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 134705007206611) (lf 107764756545596) (lf 134705007206611) (lf 134705007206611)) (lf 2056315)) (node (node (lf 79724190736521) (lf 16643981336) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 8322416704) (lf 135802102669491) (lf 135802102669491)) (node (lf 141302345474257) (lf 7674737348549831868472) (lf 141302345474257) (lf 141302345474257)) (lf 3260685)) (node (node (lf 10330320810210796666888) (lf 94569274638376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311901) (lf 6936804508817045258248) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751456828358694338600) (lf 134155183489116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 589891) (lf 4630585349) (lf 4630585349)) (node (lf 11544100996) (lf 954857687324721196) (lf 11544100996) (lf 11544100996)) (node (lf 53331750412361) (lf 103365233573926) (lf 53331750412361) (lf 53331750412361)) (lf 112434676557187077582389332)) (node (node (lf 7453250302387237781643) (lf 94562295316504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349229) (lf 954863182198407222) (lf 15906349229) (lf 15906349229)) (node (lf 135804116164807) (lf 129755526299716) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366077)) (node (node (lf 3422724115) (lf 7822176177757792567324) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 117656066375752) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 7305793462074738245692) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 14698111115) (lf 100066832859176) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 8560226073697495678984) (lf 614467) (lf 614467)) (lf 16846266603) (lf 3359063))) (node (node (node (lf 1543577607) (lf 774698305577123856) (lf 1543577607) (lf 1543577607)) (node (lf 819750800968704134) (lf 954858786031042606) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15034097808) (lf 114360618450986) (lf 15034097808) (lf 15034097808)) (lf 16712130803)) (node (node (lf 95118293049477) (lf 136347495333912) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284441139) (lf 954865381221597242) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 1720402) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 29139004497941) (lf 85770228891676) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513974) (lf 123159932829786) (lf 16644513974) (lf 16644513974)) (node (lf 15638241477) (lf 108864805060676) (lf 15638241477) (lf 15638241477)) (lf 3195179)) (node (node (lf 103914386186381) (lf 1008898681950765096) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1146892) (lf 1630279) (lf 1630279)) (lf 13429788193594314358828) (lf 3228003))) (node (node (node (lf 40133315338247) (lf 79173159288848) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416524425) (lf 116553870213172) (lf 12416524425) (lf 12416524425)) (node (lf 8929188018558074372242) (lf 114361155321906) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872496543863466164280)) (node (node (lf 11745239183) (lf 123151745286168) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299827) (lf 8322089024) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555767837) (lf 7231970454783723536440) (lf 53332555767837) (lf 53332555767837)) (lf 8657838145)) (node (node (lf 954848892909928580) (lf 85769423749148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126002723126591642) (lf 1117010363654537302) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911047) (lf 114362497499206) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 270359) (lf 1008898683024703528) (lf 270359) (lf 270359)) (node (lf 44535120437257) (lf 108861583835156) (lf 44535120437257) (lf 44535120437257)) (lf 16040911023) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 94566322012204) (lf 4362346513) (lf 4362346513)) (node (lf 12322920480632667160590) (lf 107762072190996) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16577880275)) (node (node (lf 5033271307) (lf 819747494782369816) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 116556554731572) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 115461338054716) (lf 134704470319253) (lf 134704470319253)) (lf 8389615675)) (node (node (lf 114908697043081) (lf 1008922871206674456) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418967) (lf 14362001480) (lf 135801968418967) (lf 135801968418967)) (node (lf 140752589652128) (lf 8707773031077955321912) (lf 140752589652128) (lf 140752589652128)) (lf 3408145)) (node (node (lf 10330428900450345582600) (lf 7600842277067709333544) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570745373) (lf 7231970428395444469768) (lf 68723570745373) (lf 68723570745373)) (lf 136904835899561) (lf 3424585))) (node (node (node (lf 9463472261) (lf 819734300642705424) (lf 9463472261) (lf 9463472261)) (node (lf 15302230148) (lf 11677368366) (lf 15302230148) (lf 15302230148)) (node (lf 53331750412305) (lf 1359910) (lf 53331750412305) (lf 53331750412305)) (lf 136905641205973)) (node (node (lf 24740957921293) (lf 1008900880973791256) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211594469526) (lf 115462009143366) (lf 118211594469526) (lf 118211594469526)) (lf 114852675792889672658419772)) (node (node (lf 10403094675) (lf 774704902646890524) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 116562057658446) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 7674737350748855124028) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 15944730714125) (lf 837761893963087912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 129751499767816) (lf 1663171) (lf 1663171)) (lf 16040943787) (lf 3440987))) (node (node (node (lf 9597689991) (lf 79169669464080) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 12214255668) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63227623530515) (lf 127554758180906) (lf 63227623530515) (lf 63227623530515)) (lf 16577880279)) (node (node (lf 774704907278172292) (lf 12214255640) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 1116994970222919738) (lf 102816619585683) (lf 102816619585683)) (node (lf 990912328639266970) (lf 1933420) (lf 990912328639266970) (lf 990912328639266970)) (lf 2056431)) (node (node (lf 46732801187861) (lf 837755296893321244) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104750433446281258) (lf 136354475212896) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1941733) (lf 115461874925636) (lf 1941733) (lf 1941733)) (lf 3391789)) (node (node (lf 103914654638221) (lf 117659019165736) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575865442498) (lf 134149814779916) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 130307833233580) (lf 3211625))) (node (node (node (lf 40134926016521) (lf 9664692240) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 8322023476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 129754318340146) (lf 51132995625029) (lf 51132995625029)) (lf 136905775554745)) (node (node (lf 11745222791) (lf 589848) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 14630469696) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709890977949) (lf 8117414170323392626744) (lf 123709890977949) (lf 123709890977949)) (lf 3187075)) (node (node (lf 3691192343) (lf 116558702215196) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 97865662087176) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 127556637229126) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 188431) (lf 837764092583641132) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 120956211920916) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 1597464) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 94566322077740) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967751) (lf 8117513229723985657876) (lf 131405666967751) (lf 131405666967751)) (lf 16309182643)) (node (node (lf 10403029131) (lf 927833887449874456) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 12214337590) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470204565) (lf 129754989428796) (lf 134704470204565) (lf 134704470204565)) (lf 16846250203)) (node (node (lf 7674566190327676371080) (lf 123152819290136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107986675685179542) (lf 16643981384) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 876645) (lf 115461069619256) (lf 876645) (lf 876645)) (lf 3522833)) (node (node (lf 6107389979) (lf 9150368779262130241576) (lf 6107389979) (lf 6107389979)) (node (lf 12684984476) (lf 7305793433487435923464) (lf 12684984476) (lf 12684984476)) (lf 136355080093864) (lf 3342667))) (node (node (node (lf 10000375941) (lf 79172353589264) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 95665833639982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843385361) (lf 101166210285606) (lf 62127843385361) (lf 62127843385361)) (lf 1117027414004498644)) (node (node (lf 9887652997285959254020) (lf 100059182432280) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 927841586313281590) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 134153707094086) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792886373586534460)) (node (node (lf 14161207443) (lf 95667980976156) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 117661971955796) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315726437) (lf 8117504244514963456060) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 51131384569877) (lf 11274813480) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940559313576148996) (lf 7231790286609372577804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9224444023324234301610) (lf 3408225))) (node (node (node (lf 11208351879) (lf 8264961079325340647440) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 1116992771199516724) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 118211795902611) (lf 8707691958588081111082) (lf 118211795902611) (lf 118211795902611)) (lf 16577650871)) (node (node (lf 1140973575) (lf 100063880069144) (lf 1140973575) (lf 1140973575)) (node (lf 102266796662930) (lf 123157785346106) (lf 102266796662930) (lf 102266796662930)) (node (lf 1810525) (lf 129757942218856) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 83418980840616371454885892) (lf 837755300919853084) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393267) (lf 16644014200) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449944167) (lf 120959433146436) (lf 7449944167) (lf 7449944167)) (lf 3195187)) (node (node (lf 121508719730837) (lf 136350717116456) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 9002893890470824935436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211047) (lf 3342701))) (node (node (node (lf 79791760605869320014209030) (lf 954842294161932304) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532266470469812234) (lf 123151745351732) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 111063023042616) (lf 46734814781461) (lf 46734814781461)) (lf 136905641238713)) (node (node (lf 1187857) (lf 136347495497752) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1015872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008927827197329564) (lf 7305793459875714990136) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3285391)) (node (node (lf 14429642899) (lf 10469900316) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 108860778528776) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243881) (lf 9003074068540780544074) (lf 62129454243881) (lf 62129454243881)) (lf 3473729)) (node (node (lf 1319055) (lf 954857684640104492) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 6936777493816350752788) (lf 129206509461643) (lf 129206509461643)) (lf 13577380161132323242064) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 819749695013699628) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 101165002326036) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7852679219)) (node (node (lf 79174032212100) (lf 819740897712504856) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167038635) (lf 15033172020) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 127555697705016) (lf 64327135043605) (lf 64327135043605)) (lf 1121531563521933496)) (node (node (lf 10035389081661512728588) (lf 14630469656) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11437512781245968597014) (lf 123152819290176) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1585337444088905760) (lf 8560172056890246201400) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3293449)) (node (node (lf 13745439023113) (lf 954848891231698972) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311925) (lf 127552476479496) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129453998121) (lf 134154512400466) (lf 62129453998121) (lf 62129453998121)) (lf 3195205))) (node (node (node (lf 1089541) (lf 548928) (lf 1089541) (lf 1089541)) (node (lf 11611218053) (lf 11543642156) (lf 11611218053) (lf 11611218053)) (node (lf 1071971074416623758) (lf 93469628776486) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 68727597867061)) (node (node (lf 11476885643) (lf 92367298560024) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 100063880151094) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653250196) (lf 1605700) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727732019293)) (node (node (lf 1204243) (lf 756690503600504860) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 116555749425224) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 9003002001051137835064) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 12550627475) (lf 92367298658344) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865271328) (lf 108860778528776) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 7315742763) (lf 3211601))) (node (node (node (lf 1613957) (lf 92368640737296) (lf 1613957) (lf 1613957)) (node (lf 100616656707719) (lf 123156980039726) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027440272) (lf 103365502009386) (lf 14027440272) (lf 14027440272)) (lf 8121147447)) (node (node (lf 86321394720901) (lf 116553870114840) (lf 86321394720901) (lf 86321394720901)) (node (lf 130853629149326) (lf 1116992771468492854) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003542139091) (lf 127557308317776) (lf 138003542139091) (lf 138003542139091)) (lf 1007727)) (node (node (lf 1220629) (lf 954848888547082268) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 14228095060) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852564549) (lf 129754989428796) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 86322065875085) (lf 1116985074618204200) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 101164465455116) (lf 125357547602052) (lf 125357547602052)) (lf 13429734148749317144620) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 79173159223312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 102262903357492) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 103366038880306) (lf 133605361344659) (lf 133605361344659)) (lf 13872528070710259515496)) (node (node (lf 5301985295) (lf 4832362520) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 116553870278720) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398294557) (lf 9002857882564526833714) (lf 51133398294557) (lf 51133398294557)) (lf 8658034753)) (node (node (lf 954848892909928580) (lf 10469572636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450858) (lf 963886876006727764) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16577798375) (lf 8707908145663846449220) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 954855488301465640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453641) (lf 101165002326036) (lf 44535120453641) (lf 44535120453641)) (lf 16040943823) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 11543248940) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139599) (lf 103364025614356) (lf 44535523139599) (lf 44535523139599)) (lf 16846332147)) (node (node (lf 1006739467) (lf 1008892084880637976) (lf 1006739467) (lf 1006739467)) (node (lf 1053937981860438154) (lf 981901273039798324) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510330785941) (lf 108864268189756) (lf 121510330785941) (lf 121510330785941)) (lf 8389615731)) (node (node (lf 114908697059469) (lf 1015832) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107859607) (lf 136347764326464) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890896033) (lf 108863999754296) (lf 123709890896033) (lf 123709890896033)) (lf 3293453)) (node (node (lf 10330428900450345598996) (lf 774711503206318120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661785629) (lf 7231952413996934955016) (lf 33538661785629) (lf 33538661785629)) (node (lf 108807751488355205487591464) (lf 134156257230956) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 1597512) (lf 1409392645) (lf 1409392645)) (node (lf 15302230184) (lf 1008900882047959084) (lf 15302230184) (lf 15302230184)) (node (lf 62127843434569) (lf 107763280150566) (lf 62127843434569) (lf 62127843434569)) (lf 112434528969722038816768052)) (node (node (lf 1155085) (lf 94562832187416) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 1008906378532159542) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 134153572876356) (lf 118211661586583) (lf 118211661586583)) (lf 68727329235005)) (node (node (lf 5570207763) (lf 756690507627036700) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 1117015860944044104) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 7674728343549600366652) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 14698373275) (lf 7822239234749645635624) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 115457848393736) (lf 680003) (lf 680003)) (lf 15906726091) (lf 3424599))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 1116988373421981742) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728595) (lf 115460130095146) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 702640716170477700) (lf 8321925144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225610018867) (lf 102262903406650) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855819) (lf 134154512400466) (lf 138003407855819) (lf 138003407855819)) (lf 2105591)) (node (node (lf 46731190542357) (lf 819740898383806492) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513960) (lf 14630649946) (lf 16644513960) (lf 16644513960)) (node (lf 1908965) (lf 8560181070686570725444) (lf 1908965) (lf 1908965)) (lf 3244331)) (node (node (lf 121506572230797) (lf 92367298822184) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 120955675049996) (lf 47834058006599) (lf 47834058006599)) (lf 15906717924) (lf 3309923))) (node (node (node (lf 40133315338245) (lf 116557896908816) (lf 40133315338245) (lf 40133315338245)) (node (lf 15637881001) (lf 123151745286196) (lf 15637881001) (lf 15637881001)) (node (lf 8929206032956583854226) (lf 115460666966066) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259417144)) (node (node (lf 13892722831) (lf 7516717080) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 13825065024) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 7453331383668640809016) (lf 68725987057693) (lf 68725987057693)) (lf 17249018081)) (node (node (lf 116558702747780) (lf 1116978477548503068) (lf 116558702747780) (lf 116558702747780)) (node (lf 1548349) (lf 136347764326512) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 8560226107782356140102) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 270351) (lf 1116985074618597416) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 111060607123476) (lf 57729259970569) (lf 57729259970569)) (lf 16040714415) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 11543314476) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300615) (lf 8117450179329202356244) (lf 114912858300615) (lf 114912858300615)) (lf 16577880243)) (node (node (lf 2885804043) (lf 92363272028184) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 123152819290164) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206597) (lf 1540156) (lf 134705007206597) (lf 134705007206597)) (lf 8255135803)) (node (node (lf 114909770817677) (lf 116555749425176) (lf 114909770817677) (lf 114909770817677)) (node (lf 828762948696850582) (lf 14630469704) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1153045214430625952) (lf 8117504242315940200504) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440913)) (node (node (lf 1269787) (lf 7895990182247599030312) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 7674692286165279014920) (lf 103916399599773) (lf 103916399599773)) (lf 136355080093924) (lf 3162443))) (node (node (node (lf 10000343173) (lf 79169132363792) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1008901980485484590) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 120957419880486) (lf 62127843434513) (lf 62127843434513)) (lf 1117027414004498644)) (node (node (lf 9887580933094851559428) (lf 95661806960664) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1360147563759878182) (lf 123157516910646) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 135254360342678) (lf 1622086) (lf 135254360342678) (lf 135254360342678)) (lf 114852675792889672658288700)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 123159127523406) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 108864268189756) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 18143888187405) (lf 102265856147496) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 134149546344456) (lf 1728707) (lf 1728707)) (lf 16846250187) (lf 3490139))) (node (node (node (lf 10134560903) (lf 9664102416) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 954863182198259764) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 129753781469226) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247)) (node (node (lf 774704907479523460) (lf 954863182198259736) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 102262903472186) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126020867820241050) (lf 1998964) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2023663)) (node (node (lf 83417800140907063963435012) (lf 837755297430192156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104750433446281242) (lf 15033401440) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443547845) (lf 8117513256112264724548) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 121506840682637) (lf 119858042454056) (lf 121506840682637) (lf 121506840682637)) (node (lf 963883583311200390) (lf 7231925394598193938444) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906668716) (lf 3309929))) (node (node (node (lf 40134926082057) (lf 7822347307946563190800) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 589876) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 103366441533496) (lf 64327672045651) (lf 64327672045651)) (lf 136905775456441)) (node (node (lf 13892706439) (lf 116553870278680) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 15033172032) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733455517) (lf 8560136028093227171896) (lf 121510733455517) (lf 121510733455517)) (lf 3195139)) (node (node (lf 5838675991) (lf 117658213859356) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 101164197019656) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266164902) (lf 129755660517446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 1288047087359016974) (lf 94562295382060) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 12175328513094792527882) (lf 127553281785876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 111225898279995991999184976) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 11274616867) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 113261241024556) (lf 15100813457) (lf 15100813457)) (node (lf 114912858267791) (lf 9002956945263654748180) (lf 114912858267791) (lf 114912858267791)) (lf 9224480056519836713138)) (node (node (lf 11476770955) (lf 954855485616750616) (lf 11476770955) (lf 11476770955)) (node (lf 1351112876580225036) (lf 954863182198341686) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1098999269653364932) (lf 134153036005436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846250171)) (node (node (lf 936828446616682632) (lf 136347495825432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 1015880) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 827427) (lf 9002956965054864048184) (lf 827427) (lf 827427)) (lf 3178773)) (node (node (lf 10537361555) (lf 92363272126504) (lf 10537361555) (lf 10537361555)) (node (lf 1441187618913452064) (lf 7674728314962298044424) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 136355080077480) (lf 3359055))) (node (node (node (lf 1155205) (lf 79173158895632) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 11677532206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192721) (lf 8707691956389057855526) (lf 62128917192721) (lf 62128917192721)) (lf 134706416615636)) (node (node (lf 9887652997286160605188) (lf 102258474123288) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 8265096208204882935862) (lf 131403384971431) (lf 131403384971431)) (node (lf 12765696388745191374922) (lf 1654858) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1056891)) (node (node (lf 12013756563) (lf 837755296490618908) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 119860995244116) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852597349) (lf 8560226102284798001212) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 51131384569869) (lf 927833887450071080) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 81373255860236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 3440993))) (node (node (node (lf 13355835527) (lf 819734304535265296) (lf 13355835527) (lf 13355835527)) (node (lf 1333122668064743432) (lf 100063880069172) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605361361107) (lf 7453331375972059414570) (lf 133605361361107) (lf 133605361361107)) (lf 9150697582724241866934)) (node (node (lf 3154255887) (lf 102258876825624) (lf 3154255887) (lf 3154255887)) (node (lf 133053390700723) (lf 12483166266) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555817045) (lf 134155988795496) (lf 53332555817045) (lf 53332555817045)) (lf 8658067553)) (node (node (lf 83418980840616371656237060) (lf 85766739329052) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001394393259) (lf 8265096221399022469198) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274567) (lf 127556503011396) (lf 7047274567) (lf 7047274567)) (lf 3227955)) (node (node (lf 121508719730829) (lf 11275305000) (lf 121508719730829) (lf 121508719730829)) (node (lf 44535120453701) (lf 134149814779916) (lf 44535120453701) (lf 44535120453701)) (lf 7584211023) (lf 3211631))) (node (node (node (lf 79791760605869320014209028) (lf 79173159616528) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816082665643) (lf 8322089012) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 114361557975096) (lf 64327135158293) (lf 64327135158293)) (lf 141303956185273)) (node (node (lf 9346855575561) (lf 8322088984) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950764785684) (lf 113258019799104) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123160135155868) (lf 7674728341350577111096) (lf 123160135155868) (lf 123160135155868)) (lf 3318163)) (node (node (lf 12282159239) (lf 136349911810076) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 111059801817096) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227529) (lf 8117513262709334491216) (lf 62129454227529) (lf 62129454227529)) (lf 3506497)) (node (node (lf 1269911) (lf 1008900880973856812) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 97866467393556) (lf 129207314768011) (lf 129207314768011)) (lf 13577380161132323209296) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 102266124582956) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 8117396136133673811988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986896947)) (node (node (lf 92368171745412) (lf 85766202163224) (lf 92368171745412) (lf 92368171745412)) (node (lf 129204227498123) (lf 917556) (lf 129204227498123) (lf 129204227498123)) (node (lf 12544308438262509879364) (lf 129754720993336) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153058410315186360)) (node (node (lf 10035389081661512728584) (lf 15033171992) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957927) (lf 123153624596544) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976316379168) (lf 8707746009480191049784) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3178765)) (node (node (lf 18143619751945) (lf 6862963506918730334248) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221912093) (lf 129751499767816) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500509225) (lf 9003002015344788996178) (lf 66527500509225) (lf 66527500509225)) (lf 3227973))) (node (node (node (lf 872488965) (lf 1597504) (lf 872488965) (lf 872488965)) (node (lf 15369347241) (lf 136350985551916) (lf 15369347241) (lf 15369347241)) (node (lf 1071970524325265550) (lf 97867675353126) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 66528305913909)) (node (node (lf 13624369291) (lf 94561490010136) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884139) (lf 12214403126) (lf 130304812884139) (lf 130304812884139)) (node (lf 1540295949585891350) (lf 120959433146436) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 70926889558125)) (node (node (lf 1543675923) (lf 756690504137375772) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 1117009263874179144) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 9003056044246666379320) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 14698111123) (lf 819747495453573160) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 8560181037701221892104) (lf 565315) (lf 565315)) (lf 7181262891) (lf 3162451))) (node (node (node (lf 1105927) (lf 9150341744470226436112) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 11677859886) (lf 127005875314855) (lf 127005875314855)) (node (lf 123159329751184) (lf 107763548586026) (lf 123159329751184) (lf 123159329751184)) (lf 7986896983)) (node (node (lf 95117487743109) (lf 123151745187864) (lf 95117487743109) (lf 95117487743109)) (node (lf 130853629116558) (lf 102259413745722) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733439131) (lf 129756331606096) (lf 121510733439131) (lf 121510733439131)) (lf 974959)) (node (node (lf 46730922074131) (lf 1008892084880834588) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416630952) (lf 14362214486) (lf 12416630952) (lf 12416630952)) (node (lf 15906709733) (lf 134153036005436) (lf 15906709733) (lf 15906709733)) (lf 3424553)) (node (node (lf 103914386186389) (lf 92367298756648) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 103363488743436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13429788193594314407980) (lf 3162467))) (node (node (node (lf 1122313) (lf 9664266256) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 4832362548) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 107764085456946) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 113643749955258445950943288)) (node (node (lf 9731956875) (lf 524312) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 7516782656) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605853) (lf 8117504239017405317170) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249)) (node (node (lf 116558702747794) (lf 954848888547246108) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126003273486450842) (lf 1008922872280514644) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15638257863) (lf 9003056050843736145988) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 963862686750916648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 103364025614356) (lf 57729259986953) (lf 57729259986953)) (lf 16040943791) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 954857684640202796) (lf 4362346521) (lf 4362346521)) (node (lf 12322920481182758551566) (lf 9002857866071852417044) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16443662547)) (node (node (lf 1812045835) (lf 85769423388696) (lf 1812045835) (lf 1812045835)) (node (lf 1053944578930204810) (lf 1008922871206674484) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 134704470319301) (lf 111063291478076) (lf 134704470319301) (lf 134704470319301)) (lf 8389615723)) (node (node (lf 114908697059465) (lf 954876376337989656) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 13825065032) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589652176) (lf 8560181064089500958776) (lf 140752589652176) (lf 140752589652176)) (lf 3326221)) (node (node (lf 10330428896601853558792) (lf 6715398561528040243240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810925) (lf 7305739390291907379208) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807751488355205353373736) (lf 9003074078436385194076) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 702640708586242064) (lf 4630618117) (lf 4630618117)) (node (lf 125355869667460) (lf 1008900882853265452) (lf 125355869667460) (lf 125355869667460)) (node (lf 44535523123217) (lf 108862791794726) (lf 44535523123217) (lf 44535523123217)) (lf 112434676543674628493180980)) (node (node (lf 15944059559947) (lf 11543085080) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763674252) (lf 100063074910262) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804116066455) (lf 111063962566726) (lf 135804116066455) (lf 135804116066455)) (lf 68726792364093)) (node (node (lf 5570453523) (lf 774704901304713244) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 123153624596552) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 107764756545596) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 819747498674798632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 120955406614536) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 3359067))) (node (node (node (lf 4764803079) (lf 819734300642934800) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583082487942) (lf 100059853537332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 50033618231379) (lf 1392682) (lf 50033618231379) (lf 50033618231379)) (lf 16712130775)) (node (node (lf 774698310208405636) (lf 100059853537304) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 12482838586) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 1802332) (lf 120410684874907) (lf 120410684874907)) (lf 2105583)) (node (node (lf 46730922074117) (lf 819740898920677404) (lf 46730922074117) (lf 46730922074117)) (node (lf 1531963) (lf 14630748250) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 114362363281476) (lf 16443613413) (lf 16443613413)) (lf 3309867)) (node (node (lf 88521223348365) (lf 113260972589096) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 127552744914956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130307833233580) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 123154966773776) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 7516717108) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056095482002) (lf 1458226) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872528070710125199416)) (node (node (lf 11745222795) (lf 136347495432216) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 14227767360) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718556701) (lf 7748479288848530505784) (lf 68725718556701) (lf 68725718556701)) (lf 17249009888)) (node (node (lf 1237015) (lf 85770229055516) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 81372987424776) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781959) (lf 115462009143366) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 221207) (lf 1116985074887098408) (lf 221207) (lf 221207)) (node (lf 57729796874249) (lf 114359142055956) (lf 57729796874249) (lf 57729796874249)) (lf 1076488969238724782) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 286744) (lf 1138823) (lf 1138823)) (node (lf 6510092321) (lf 963864884029227052) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967755) (lf 9002893894868871446548) (lf 131405666967755) (lf 131405666967755)) (lf 16846315731)) (node (node (lf 5033517067) (lf 92363808899096) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 8322416692) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330671253) (lf 120958896275516) (lf 121510330671253) (lf 121510330671253)) (lf 16846315739)) (node (node (lf 114909770817673) (lf 1117009263874179096) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107986675685277862) (lf 15033172040) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140752589553824) (lf 8560226100085774745656) (lf 140752589553824) (lf 140752589553824)) (lf 3457297)) (node (node (lf 3959660571) (lf 8264925063722461151272) (lf 3959660571) (lf 3959660571)) (node (lf 12685099180) (lf 103363220307976) (lf 12685099180) (lf 12685099180)) (lf 128108541542568) (lf 3195211))) (node (node (node (lf 1122437) (lf 9663873040) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 102266258800686) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192777) (lf 129753513033766) (lf 62128917192777) (lf 62128917192777)) (lf 136355885498596)) (node (node (lf 9887652990688889487364) (lf 11677319192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1360147563759878158) (lf 12214730806) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135254360244374) (lf 127556637229126) (lf 135254360244374) (lf 135254360244374)) (lf 114852675792889672121417788)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 13825343566) (lf 66524816023605) (lf 66524816023605)) (node (lf 1089999768121016514) (lf 8560181066288524214332) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3408159)) (node (node (lf 33537050976269) (lf 837761897989619752) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910847266882) (lf 81373255860236) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16846250155) (lf 3318163))) (node (node (node (lf 11208302727) (lf 79173159125008) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 1008906378532012084) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 7674647268860702900266) (lf 120410953392339) (lf 120410953392339)) (lf 16577781975)) (node (node (lf 1171471) (lf 100063074762776) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 113262180548666) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126020867820175514) (lf 129757136912476) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 140754267586798)) (node (node (lf 83418980840616371656237074) (lf 102265050841116) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11585104750433446215706) (lf 16643981424) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 2007269) (lf 8707809066472044118084) (lf 2007269) (lf 2007269)) (lf 3408175)) (node (node (lf 103914386137229) (lf 123156577386536) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 6936804511016068513804) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 8265096187314162008080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 113254932742196) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 107764488110136) (lf 51132995624981) (lf 51132995624981)) (lf 141303956283625)) (node (node (lf 13892968591) (lf 123151745351704) (lf 13892968591) (lf 13892968591)) (node (lf 11363464596172608782356) (lf 917568) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709890928797) (lf 8707709980683172020280) (lf 123709890928797) (lf 123709890928797)) (lf 3219847)) (node (node (lf 5838921751) (lf 119857237147676) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504365) (lf 103363220307976) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908841) (lf 134153707094086) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 1319067) (lf 94562832252972) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 129752305074196) (lf 129207314800843) (lf 129207314800843)) (lf 13577380161132323242088) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 11274838056) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 129752305074196) (lf 131405532717255) (lf 131405532717255)) (lf 2007157)) (node (node (lf 13624254603) (lf 1008898681950502936) (lf 13624254603) (lf 13624254603)) (node (lf 12684992683) (lf 1008906378532094006) (lf 12684992683) (lf 12684992683)) (node (lf 990909030104334484) (lf 108864805060676) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846119099)) (node (node (lf 936836693155233932) (lf 8322416664) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 954876376337989704) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 120958627840056) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 10537361547) (lf 92363808997416) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865304120) (lf 107761266884616) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1925227) (lf 3457359))) (node (node (node (lf 13221601413) (lf 702640711002193936) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 954858784151896110) (lf 100617059377319) (lf 100617059377319)) (node (lf 12396716465226540187664) (lf 108862791794726) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 136355885383892)) (node (node (lf 86321394720907) (lf 4295393304) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 954863184077553718) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765696388745191374874) (lf 120959835799626) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1056887)) (node (node (lf 14161240211) (lf 85766202359836) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 123159530176596) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258181) (lf 9002947960054632546364) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 954855485616947240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 91268860657676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727060930667) (lf 3473761))) (node (node (node (lf 11208417415) (lf 819734305340571664) (lf 11208417415) (lf 11208417415)) (node (lf 12416524455) (lf 102259413696564) (lf 12416524455) (lf 12416524455)) (node (lf 120410819158163) (lf 7453367404769078444074) (lf 120410819158163) (lf 120410819158163)) (lf 2039929)) (node (node (lf 5301739535) (lf 102259413696536) (lf 5301739535) (lf 5301739535)) (node (lf 133053122240658) (lf 12483264570) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057755) (lf 134156257230956) (lf 68725987057755) (lf 68725987057755)) (lf 8658067521)) (node (node (lf 117108525670547) (lf 10469507100) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 954876378217087054) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 129755526299716) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 6936696433977169445004) (lf 927833889731887144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 91269397528596) (lf 57729259987013) (lf 57729259987013)) (lf 7584210991) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 1116971880747565072) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218878664843) (lf 13825065012) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045637) (lf 115461069619256) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410315284712)) (node (node (lf 18143082815497) (lf 13825064984) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716799950966136852) (lf 1117009263874179136) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510666338460) (lf 7748515317645549535288) (lf 121510666338460) (lf 121510666338460)) (lf 3326211)) (node (node (lf 14429642887) (lf 10469998620) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 114358336749576) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 127557308317776) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)) (node (node (lf 1269903) (lf 94565516607532) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 6936804515414115024916) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13577380161132188991568) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p23883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xecc1ff4467876a119a237c3b508dd11a61da846887b30ec41ec43db87620f6a1ebc3b107ad0f4e1d883d287ab0ec41ea44038766100a202c3b3080911b61da846c9b570ecc6d54e7d876239f2117c553045d3a4e2ab8e2a8f33010c3cc4e918a9218da02dc12100b6093a747c7bd0e4b1fec3924083858203cc07580828e6f1cdc0fa4e8d80620ef2745c52d0c6d1d1e3fd87468ecf1fec3b34e898342077a125c24b049a003c29182309d0f18b41de87f38f161fca742c12b11b13a0e39087f29d0315c42b486809cff1b5c15f82029cfb018c2b983da9ce303cc0778022877b0e9c1de4d878dd6141260ccbf3192e06dc5e64c13983211f423c8c12983330642428d529353361c7388897065226a2738c33d1ce1361e4728a99065a26e2235c3b508d535560cb81be954711f46aa47338f021cca467c21715450f1e01c83c6912b1ef43fcc7fb0ff1224e4678d87112a0cac4494d8786820cc44d348cf86860cbc19f88ce9ac7308c6b1847b1b0d23661d3803102b2390c1de446b8c3611aa451c8d9114533366568bf908f63332235c14108d52a8e37585051c020e8a4d8c3b30b7214da117c03d055a08ba477c03700ae020a3a8c7730ea1236646c833d065226c246cc9c5065a2a8a451c8d911460c9c4774e7b826e11b273cc5710ada1b5a73bc27d06c90b3e11182ce9ceb0ed409b846a9ce70ed42354e7191a20c9c47247d58aba013c2c580790f2b1f54382c7b70e091d563ca87549cdf037415c4e6d8b7202a41474e6b8db2189435a4e698432032408f4bd18aae08ca5e0cbc1178e0a5c5e84e678a7e162a6b9c2c31abb17ac2f3853687730e9c1dc4a718442024413d4a5b94b635741f38d4a8e930a643a44a5b87da0f846b94a4f87da14fc1de48cb84be0c6412948bb9b6a22ec4658a4f0682296a465c329066229c245dcdb5119622ec19588be9ccb01040b14e638da21b2c3434e61969a2d6426f8b509cbf1b6c35a4e5d8c1a18441b54dcb8756169c6e58e569cb700bc7284e598c1a18441b24e578442025c13d4e558552391a729c6390c1e127a728c543077d1d262a185a5074e0884048802f04f61d241df478b8f6e1e2a727c559008a08c2726c5570c6d1c863db87209c9700f41154e49868618b2723c03d046539162a786369c871e34391c7730e45390629285270d4138fe22080ed084538f62ef80dd056d1f8e40288070fc538ee1c483a29c731b7c1d04e378dce10f42834d9b8192030c6cd805b004538d61d38543077538ce5e482a9191537ae0488dea9c63150435585c89c1f08747074e2f8cea19f436b4e2d812e09e23acc8010eb1048e51185c316a9047609181fb023938ae02082309c5303b408d4e27828211ba712c7030f09388e2a6822e9c4300ac1dd4e1f8762017407b83da98af08841118c5685af008c6e082d70631387601e822e9c37027c2004e198baa008c0ce82029c2f1dd470ac80f0ea9384e403872c9c2317f43ca879c9c1f03ac09040d58b6217ba068c0d100220352706c09f0805382e0f881049c1306642604dcf81ee373a703c09f0809117634b845d09a9381610b8dff1c07141c700c77d0f831f0c3e04dff842e0e926fec03b1ba2008a6fdc4f70a2537e634f86d6878b010c1e24df78462011402084a49beb186c0a082de83d3182c29b864d0c75079e0f381f703d11f5e29087d70b9137ce17684850256056a6f8c33d065a2a6a6f7c0a50a5e14ac14881a500451c0e40187028d1300ec0b146858d121b343424c3b84ae30ea6f6c6a90b9137ae0138101016d37a6294852307ad1f5e3eb88010f8d379e14f8c588a371aac28d4de5877617246f0c7870fb31fd43ec47499bc21d2237dc6fb0fe218ba6f1c65b03020c626f0c8010f05377e00b8011010937762a28031090a0efa6edc6190d3e0b826ecc65b030212d238fc7df0e3d375633886770dad1ff601f83c48b9719b439387c30ff905b60fd81f9058e1b5418d41678a9a08b2045c16d0026059a044c08b001e02222e3c3b31ba9146e2e5851b0b8d375e6e881629bab16e405484029ba71a741b247458a6e17bc30686d6800f001c00287449ba304cc09882029b9f17b42114dcd8bda109a6cdc1c5039e030c1018131019a008c0e281cf1b351d1630282ce8e031c043a24795901e1f823c7c8010f291bce379878e8f330ebc3cc4c5f90021d223c8c7910f2d1f4e2d285a318bd1bde37b87d28f231bdc3c8475b8ab208ca39fc73f10061d6a6e5c3f50dfa1d3a6e4c6db0bf9371e401873e8f33155424d83c88ebb0ebc1e246fd8dfa1e6239ec8010e791d363ae87f50e9937163df87178fd21c5a6e1c219018a07822eac17b02fe008a2e8c5d50a4a17426e0c17d02f2008a6dfc0ed01d2008c22f84d509a616d42014dbd834613526ddc0dd020d36e609a82de9b6f01fc04080228c7f09fc16246398c7e149c31c4db59b6a36dc19d8325119d36de6da8aa3064623ba6dac33706420cd446c437786ee2b2a6d9cd0108e6346a6d8c1351b5f184416f4dad83f207f40f24dab833e068c2024da987be0fb45d24da7826a008c29a82e09b4b31cc1718da3993617cc64c4c7398e617cc6384d9f9b3e2cd46d0cb17087a219a59ac437085a2cd26cfcb5110e210e458c4d9d80b6366e02f82029b3300fc1e44d97807605aa6cac29b052e2f026c9c2170741) (q (ReplayFast.packedGroup 6 0x1a7c26a4fa38dda1a0a7d0c0e701d2008a7cfc4f71f3b1bb474c4eb59d6a0e927cdc1970d260d527ccc65906391f1637684450a2d05de32481770609129e0ba8643094d1da62848f930ed21f127cbc5d5096d1cbe3f3872e9bfb02746fe4f95813a034a7c9c33102e61914182412382462d427c8c5c30d753e3e09f813b04053e3621384429d1f08447474f8b801e005c0694f87841e3e1a7c4c21b09ee14427c3c3850dbe0cd41d04f858342080a7c1c1a106d13e060388f209eff1fcc3154f5f82ee3d7a7bec1d11ba13d261ab876d0eed3b367a483ba9c1716bc14646958d2a3b322cec6110c75166e2cd85230b39371610387190e62382a082cdc502093dee22b84b49ee33dc40d382da9ef3013411e4f638bda3d8a7bbc07103213dc66fa8f7105b93dd60a58205037d3dce34886b69eb33d640df4e758da2195432d8e7509a93dc630c84d49edf05e418a479f8f3e1efa7b6c19d02be07827b5c2cb06a93da609a82da9ecf060425b4f659ce20b1a7b1c0f7058d3d860d081e29ebf19241814e6d9b9e39b47164f5d8032058a7adc73303813d6639887709eaf093c18d472d89da1cb27aac6f70f913d4e11f82c305821b54100831a9ea3115c6ec4f4f84fa38b607b8e2c9e9b02dc7a5c70f0f193d262c58f478dee1e127a2c067046a15dc1394f438d3a0a141b44f41806a014c0114f3f9a8e30342428d2e9e7b07fc0904f3b80720f0a79cc7250ef20e9279bc56f07b13ab610b8eac9e6b04d40b44f3381ce047a798c5250a6218ea116c55704593c9e1418f269e5f154c1194f2d8f621eea795c3a303823ca6398877c9da71b4c7694f2785a6008a792c19d033e36da70cc0c51c313c1e0cb8f069e4706740cf80229e0f0dfc7834f2182e606426f6c58500e637b278fc19d02be078a78ec2631d253c6e32986d69e331a641b38f178c2a1b5a78ac5e1056d3c4e02082329e2300bc05d4f0f8b6e0a42786c69d06d13c2e1c586df07453c2636983689e0f1a4c1ab4f05842e1bac2844f038dbe0e8c35b8f018fbe1dda77fc071020d3a6e74d85fa9d1f142474781909dfb00fc1e14ed18dd23b4277dc2c1058e179c1474ef98e4a1c5277bce150e213bd604080c702393bce1d0872703213bc66e0831a9ddf03942084eed8d3e1362775c0c70182008a774c3cd1dcf19240bb84a89d5717747554ee581be10441f385fc9dc7004c16f4ee181ba3b7276fc03b01993b761d18eb502093b6634c8ed89db703a40904ed9834a0b641b54ed78bbe3b4276ac0eb1da709f41624ed19d72202e75185fa8e571ebc39547379c261cda399c73310153b3e07681209d9b066c2604ecb81d639a2764c057049d382e70581c09d8f15a41274ec58436145a761c55304593b060d184d69d7f17742074ebd8ae60f6275dc1ff02351b0634884c08bff06b434f84d68bf317fc36085f89d73082475b4eb19d621f063be87c10a113ade37483a29d6b1c643be4eb381d60b12758c6eb07453abe01b82309d5b1bac70183a29d57037c2074ea98fce17f2753c09f01a53a962ee83cd08213a8e3bf87ec9d4308742894e9f806e366a74ec21d0a2d3a6e74385088e4f1c9c3be4e998436144a743c7c10fd5394646581069c5b17b41624ccd8bc20ae2609cc13199938861548e4a9be7152c1e04ded820e232c2fe4deb8d2212fa6f2c77d0f82361a6e5c78b0e7136fe3a8873a9b7701046cdc54d0461293e6438c4318ee1d245e2405380a6015410147cd83ea1f32465c71b0fd9228e2a28e869127037c0834815806e08aa409c1410c360b82408c03b1b35203e0738dbe901b232c12748078a9e1732402c3a71bc91f561f387d4900715046f648018056293a3fdc0971b951fd644988a28fe30e9c72847e9874e38823e1c5a71c591ede14c8dea8f6b00c46f9427b844209ea13cc22104f11e061098dba847b087c11e423b843e08ea1fac3ab07e90b4611182d087770e9c1dd43b7874e0eda1dfc3a7077d0f3e1d483ce8e6b1e0439a477f8f021dfa3b4c7810ed11ca63c087288e371e0438d41f58f8607d2398c7c30e611e863e187a08ee71f0c3da47198f861c62393c7c30e4d00363b9800c8e1f1dcc38747618ee61d82386c7b70e191f9e3f487e68f3f1fa43cf47a98ff61ea23b1c7fb0ec51eb63fd87ac8f271fec3c947df900e20123d8c8070f611db6403876c8ea7201c3a947cb901e1f2a37fc80f0dfd1ebe40787ae8f57203c3d5479d901e1e723b5c80f0ed51d9640787648fbb1f7c3f847098fea1c222f1c8030bc51e9640187a48f8f20043e346f190021bc23d3c8010f4d1b2640986c88f9f204436447cd902a1b223e5c80d0d91178e3ee85e28a431f2c29047c98f9214823e3c7c70a411cee3e785208e731f3429041f58e7207d239ac73b03e91bfe39a81f4801b1bfc00646f98df2003237ac6f500191bc6378800c8e5b082c28387bb100e1cb40cb81bf100a1a4c35a87b9101e1dac17683549cf7010c24b83c888ab0eb422a4d87842e361a1e3c3af078d23be13088ee9b330ebc6cc4e57876a39ea71bc2151c6d37fe3758dfe9c37169c72b43b38766386a713c61b1c4d381e1d98e069bbb0e9c6ee4dfb843637ea74bc0591bd138361d98e0c878b0ebc1e247fd875e1ff274ac3b31b310f0e1d783c287930ebc1e443c1875e0f02203c3b3080d10061d9840087ff) (ReplayFast.packedGroup 6 0x2e24c6c02b1319410e02c871e9c4b00bc8218e5a931b01dc4c4ce250fd117d637086450bea19b43fc87e48f7f1efc3f385f4930f26244c68375130d42c607590af84320482856c09d019d42ae5148a0706ea2832854c1f703fe0462853c21903bd429620b8e0c9367271c1be89b2a14701641eb50a18c0a04ac16845898b120eea115c0410455427e10c81189dcb04ac167480f83fe203a6dfc43b1dc90eae1d58dbe9f5b35747d642d78a6a0b5a402c543100914862a18520a03714ec80d50258a7640927c8c6db1f213e061068f809daf1ba476b4ee184263b82396c37b0e5942762a183b6974f158c5d34105842a04127fec53b1ff93a962168ea484f30a6413c4ba182fa2e827bcc2571ef13e6e1bf8f9a9e1708247854e5b874e396a400c3a710011f0e11087c29b271bac6c94d51806e354284dc1f703fe047a84cc39720cf0e6c0d0836a9d4f14fc833403f807e3a9a84bc5591ca909e604885a504f14256261840482cb01040b2416b9ba205aa7b3c65b1ecd424e2b185650dad42462a58fbaa11f1914181508d8a9a09ca711c27d206535b604e8099058935461378e229a93086c288452f8a5e14a42ca4bab80c20f525d2cba507d60f946a54ba5974a0f745cf4ba78b52151c29b4ba38ad60f5a438c05d040521be4378439086e21c2437c86f08762d425d0c2450635104e07285e108252e7610c80e904052e6e5cd8b9d17560f9c5d34b9d97362e8c5ce83e317412e6e6a48b9a9a9b09ac0444d49975635245d34b9b97462e6a6a4cbab07de35225d3cba71aa12eae1f583ed07c235b25d3c3ef07ca35325d1cba717560f7c5d14ba787d20f745d34e9f84de3a7a845c0ed04054226107818c905f0824109820f105d421e843908914d6052c474508982a6053445f5087910e24fc0a8896085f70b2c17d4ee58bba037c3be877b0e321e843f38ee5020d42162f28536820b037421e81051c6d38163758e04a107170c36d85fa96cf0274147462d88162cda197c53d0cc60cbc31642cf8c0a0b3a5afc6110c6d21e62ab825f046110ce5af8b67086621e2840c26b010d36662aa8d98a0ff09847db4f9380620ef43c1875902560b3c7c988d88ba714c429385d2a0fb027414644bb88e612ea83dc5510ff941e60668e649fb7088429d8fdaa0ef0b7c1b550758e4e0e82384cf471ccd148601783a70b4a0a6411085210f8e1f5c38487831f9a13bc72d4803874e11fc4018de11cb541ce00e816aa0e300740b1506f8f1a1c3c7f0506d826a058a835c559078141a620583cea0cf0fb43f44de5842e1bac6f283a4a0cb3d2c1dd5063806a0994830c057010d417e308905d826a0b82153c54f054d416e2ab9059806e08ca3f8cfcd1e961fc21e7c0510ac20f3a44ac8950cd9415e154904e8df71bec3c45055950a250c2708a8290070a6440150538a6211ba80ad0150f19414630882e081c710c448440e181c2038c378504f8aae391a826c359072d412e18e834a9e2b039478a504986360b72823c04117a1411675483a49d0f3a1c2fe50439e9640aa37cc7090df14106374839e9d533aa43bd503f9e021ad281ec1351cc9389e1da8e269d870aac761503b855640e62a98f12a06f01641ea50358c8605d43728341074a1de439287ad0ff2064425483e70cd940ce34f81ad06d13af60318ebc8b133d1c2c44ebb83ee3aea11dc051047516667178598a063173429585ab0b5238bc7ff471f8ace0f5a385c71f0e1512ee25d8b3c854f16bc15385d2a05f0a4c2e845cf8b5e173a816c5b9080940ae04980b6a05313e40d18500a04f13e428081a309b140962f985c4a04715741f3804f079d3fde2ae83e71fed40862d2829914e1407e18382509ef3157c7bc501d8aba0f9c2c5501b87de17cc2c4501988820f5a80bc30705bd40563918158a0271494291841507ae404600b8402a01f0a0c0d48362a01b0074069500b803a033a804cf0b0dfe1dd2795c2091e55401e2a7863c8017002c16850058dca19a41d290038efe1ffa3b0c7610e751c06380878c8e3b1bc438e5001802e033a066c013003a03327ffc5470b29200e2d288029fef013c7fb4ffd8aba17cc1f185889ff701dc7fcc7950b113fde20583ce8f2315742c4474f8f220fd2386c74f0e1a3f327fac1d701a53fce01583bd1c4a01da6dfc5a71b7e386a7f8c5231c8d3d563028f549fdf14ac2e6416583b605927f6c5310b993fae26184669d0b12147424fe98a6218da7f3c47107793f96007801902d13f8e00c82529fc3024405b4fdf8b7202a41484fdd9eaa162a7edc5a50f8d3f662d383f49f8f3f1c2c54fd78ae6018c1294fd59e5206fa7e9c05907b13a0e2aa8e828c6b183c31a4e83892a3662724c5ad0b991c863f085fc8c5b06243ea432f8c0a04ac19782cf0ebe1d6439087ef1c920562197c32d065e0564741862c9fa3154c1568e469f9f0dcc5324fcd812202ea7e5c49903b2022a7e4c01d02d124f649f893d06ea252a7e3c65f06950f1e2aa83c69f8b159c1ec4fc389263f0609b81689f7f2944460832914cd3ef60d883989f7700e43ae4fb98c0a18b27dbc0371f6b155c1184fb39f66299c1ba8a5e9f670dec1c28ac69f631ba476ec2131db93c5e30c8f168c7f008c738863e9f5f15543fe4fad858a0b1c14082430a6d3eae2ef843b0bf93ea636785169f4f16bc2e64fa5835a))) (q (ReplayFast.packedGroup 6 0xa6464d4c55852a365462a51af95ee2bd421b8ae29d531ba47548eb8a35b25ec2168970967b138459e51ab9a160fa41f18cfaa22f2d04275897aa0071b9480183a49d0f445c2c08e86a35316042fe4c1b8daa15ac8989162982b306c23c8c14a34f1ba41d24aaf88622c3a2fdc6e90bf52aa65578431155146966678ca5197a12ec66551a387c60fa464f51a195860ca448d47c18f8237fa8cfcc81233b33443318cd49d371b9c74d4eb1842e1bac758519b8dd217da8cccea31d6d465e0fc8201023546560a084a0a3271a440cc84e7097d46460d2917f06d5423e09b861c960b069c58243558a9e2d7a0f7d08f03de0d5274cc4f31d31463e1bd8ac8a007400c335405180a208f21bcc37906f6258a399c3910e6546363fe8a5a8387052c0e15141a2822bea41fc20f040a20fa8c5c5a90b9946260d0839506cd461e8bf8022a30b05042365183826e12728c0c5a5100934866868d2107be3402563c379158d45fe09c910ca2fb0a0c05550f5835243d28bdc21d01da110408f517984d6098418d51778632099418e5175827a36da8b9c56b07b52c168b984d8884303b421046e38dc61b94582517389ae117c280517181d201928b7d03d072a417261fc04f009a30fa3afc33b0ebd44165ac84ed12f52ea66a18d2f07da2e5a5d2cba5220a2ea26bfcba91a9e0fb46bf516d8a9244d28b5c54b226945a610c80c90231459e00e82e0a2cb3a8422151638ad60f4a85ec1f9217905f6074817d00c917be29185eea28b005c00782451b82019287dccf917fe0bb467042d797420b5a7cbc3b51f2d256e1b78383070a256a794c1f921f50e86308914483870e0c1d08f290385458615783670521455e09a9156a2bf2bdc57a843115d9457636986cf212644d42f7c5250bdd455e8ab8fa0a2b7139c5a551598a86263229ac6d30daa14d430e84610045455e29a82dea2ab0dac1cc51538b62100a8a8c0ed0885453e3088e4c8133026c04c8202a29b01741eb4bb18c860f345d884a89107026c441514b814a080a8a4ce7904a5451e0e280d2911b22340a988c69e7b07dc79e5145914e1282764c1f91d91450e1a08e388e671a4427381990e6544b631286e3225945062738af2a27f170c545513d885a2ce2501c323140543262b590c8a277158c2cb43a184120e0c1d051398a5a14c42f7513782960e0c0c6c205031a0e8271cc14d041e0e2c2778e39031b1de43be87250e620632399c1bf0e6639aa282c6dd0296141287dc20102413b26100811e88b3116425a47bb89de3b223afc6d904161eea382c0770e0a1d7a282c4ed0a091eee1c891368a0b081428287bd0f761c94709818da1f6063289bc4ed0c4a44b689685049f373e6c1bf81971eb144d62b18594a10b17a48424931872224c2899c23f068a09ca898c4b5096205fc1eb48b194160ca450243b5876a0ec425848a7876a186c29b416d847e05b2441c1cd01a51afe01980868cdf37641a340b98172229c4588153110519ae33786bf0cd544be321866ca25b1ef43dd87f90fbe19a43618e6aa2570cd45444703896e1c0c258512981420a32313cb311652189c53e512796b6189c5454d6b9afe353c1ef8d6aa24b27440a889a0a2471a440cc8ec98d6a1ccc0df4d178c522a221a9c69306a5342e68b8d0b07be33f202dcec900b544862ac85571ad1447e0ba818a8df31be405d4efb803a006407c4a9183020c724c1cda91df52526548898312912a460a5814d1521260e0a889828173447c05c892ea23f052c0a689fa8beb16042fa511d869a320288dc1f709a9446610c908a9c0713b41c58d868f7f08443df470382f611b237ac0770e061bd26c9c6eb1c06364a3b4c6e304221da288bc6e70a1144560b9818c976307cc2084a5b94b62ec23c8c04f21721e42889cdd1030544462208e9ca21f1914198866c8f7f1b9c3df85089d1f1bac7475075841e052c1c19075031d443609e820293e30cd419489f0a2171abc3558d24a2131bac77951078d461f2a882cd6b07c2353a881c1ad034a11b2880c181063543fe311866e8477158411d50fd84120e2c71c50db8232436c08e47b18f621dda7d4cf8f08d93d6e0cc8f5b1ee535d65d98d5f07c235d20f5c21d1f51064e2148516831f064c0f5818ea1f707bc0df472d8dba1cb287cce7d1c3e0b027a3c3d701e60b02733c30d00c617b45d143b79cce3d1c1db50f791e62b8c1a08b1aa1eb06946db50f391763202878c1dd073543be3728ef2a1db22844e18329135d3bce1078ef2a1d7204c18e50e980720212873c26b102943965a085c31689438e2e18afaa1c3170c58e50df835a0daa186c063049d017e02f830ca18b170c4ee45cb8c8a172c7c04da981de43125d8cbb11b522e7a86ec2110c8a05cc37185090f7a1c943b387f9211e06341768668a1b7087422150d98d9e1b5434350d78db2189433450d58022005c04347cd8c8a05cc3e650bb841e10ac85d50d380ae015418e50d18dc6433e1088508a19b282c19a88ac861b0c3412850cb8d9e1b5433f834aa193106c03183d6912b1b8c44a50c783b6022a862c09d0581430e0ee84a4a1830f3425450bf842e42ea85ec2010231361e6c38e011b2542ee37587c11b2542e63ca8076a16f013c4c650b59f1e11ba859c6cf0daa19fa44ac8950a1124de11f831a817b0d0445740b982a224da001c0bd0006) (q (ReplayFast.packedGroup 6 0x28768bd8f33080102f650680bd144d11a629585250b29113e6a484f70436145c367923302ba38fc6a890371e76113c23384690c1e04dc8d191eb1621113e2e88b3903b628745898b11142a2c6458a90e1089e360a50eca1d1ad62d248ee8b5907122bda5a4cd6b23ba44f4216838915d92ce693385d11ade2ce450eca1d169228926b7cb4116662d262168d6a96733fd459c8b4d166e2d1c22783cd1add2ce62e18b4916b62ce489e8a0ea4cf17445888a1516322c742e18ff4a4cb0f541ec8e3f0a561012931cf67061a4402886c179221a49863288318a4bf3c8c0ef51e79ba200d40b44ff5983e357c23d8d82846f0c9c11b8c289fdb16942e44f4da3ce2edc0dd8bc69aef25cc5a284ed167d01160228fec8e17088404886f082b31c2c0ac47f79e9a1fa23b2c03b1fe9180e6bb84791add1156096847d0c0611520f7c3250596191434981ef0fee435a0f7c7650ed607ba92ec30d01ee48b292dc6b30d8a17da10ac2151c02469a92cc1a3043613cc0f1525780e2062a92ac03b1e69494e32784b0a4a318cc31885368bd717ac36b524f843203240f252438ace0f4a0d5c1ab24854936298863ca497087428843a39e020e8a924c14b151d491e2808fa4835b06b434f836683870cd40e152458aaa0f02921c1a7004541c600890709c53086471445cb8662172a920cfbb02393bb60d68eeca47f1a5c34d8536a47b03b4212523b826e3d02734c0ed1cd141ce0089072a47315943298536a10300f4118450f8dda143a3d2c03721011e5e3d28796a46f1bb475a523580b2021a919c4f31a91146e14d851a9fdb15643ae4e0b8546382a3adc0450eb5364e10b8d929c8b153c7f68e44a463194436b51fd8dd247f2816c0a9205948b6031922ca45f03b43678424a017004c80548919b3a094a421c84300e22242429c8c100de214a916c57307ad48ae03a8073106148a63128a18a44f195c25b52259e2e0b72313c6271a2e29e43128b269eb3065c7ac8f069a2f188c68b52238c2e184c36b5221968a2a043128b42a43f15443ae521d853e486290dcb1116660f3459d521984da059a90bc205040e20da90ac867139201bc47952138c1a182c36b52118aae18f2907c2131c7548360af81611ce133360728ccca4171b1c33647c18dd2085c21b87c0a41319343258536919710ec374878111963eaa903c3a503e61de43928f76a40b084c1948f391f0119a61098668a407196c39c4eb58c9e19fa334ceb5020d129e0ba86430dca0e943bc87250f5a1fe484484a708fa19a27bbc20d1eed1c9e39391a6842b1b9c10a520187f2109a284c6c70bf9085610a843d0a1137fe1a08dfe80fb03b4857407b8c9e12da000c07d000201ea8ffc33520e947f62ef80dd1bd91c0e291852722621c0c236801907ad47ee5c08cd107da32928b1c3d322c647e62b786d6a3533ecc8d451f79906321c3548c88a3eb3af416385ed22c547ce3768512a3e3084c8e351ef86f60e1456551ed84260e8a8d4caeb06de2b525d8c6e12351283e2ee86e10b0217f43f287eb0f5a1e845d84a098ace16521bbc377141e27ec1b78a08941f0e041b88a6286ef283c1bb8a6aa3d746fc65249f7a3d627dc5058385143547ae8f58a67071229f28f5c381071e2baa8f4c52d2299474e8e98ca719b212145f94fb1886a3ec27adc207072602cc7ad50eb80860f0a7c3c3850dbe40fc7c34e878b6a0ffa405c5dd085a17f23cdc6e1086e3a1a39cc1811ece376418690ea8dfb1b2c368867e8b33085c3e0415d8dda145a0abc6e910160e7a002c15d000a055a229c5670b2d0fd62a3852b0b561662006c3ad07ea1e6c37e800d08a61ce2814d029214e14028f3c1b9037a2f9a8d5c6e70dba2c2a890c5850bf1342e68591ab1a0a0f74687483f841a20fa22cc65308b11b8e37086e29ddf154c89045e18bc23bba880c65b22010c362b9830ca14b16c485250318a8e40c26f6c43b1bd9399e2b68e66a3cb106c5d14d1d9a3a478e8f291e315f1479619f834311cd41be83783baa3c70cf448551e180260064043454b8ac6152c2cb51df898e06ba8edca1d144610c4512425b84b61d1c3bc4b35a3b62cd42158b36a3bb350c1f48d2ea3b72cd45a84d3787ba0fa469b51d98aa23eea8ebc1910e4e0e7220fc56b083e428a8eac1fd09a9133e05384cf035d46b68d68964a3a7474c5fc847f17d1474e24184811959474610e84411c51473e07581189d473a8c8d351cd891241aa2fdc5fb234d30ee5ba8c3b190926ae44c89bb065226aa8e5c14d03193a8e751919aa39303ac08d51c78bf63ada8e2cc8518ee0fb45ba51c380ea064281ac20f20692abe5578b188bf73a8c2fd4fd9812e3f6268ec89913b60d044dd4c039802302423c8c0299ff33fc242847b1a3933fe684847d19fd47062f98b86a37f33542428bf0a01b004c80651bd964a2c7c2188b22a37732d465283e1170146d68da8cc2a37332d45c083e719a146de5c08cd104ae30ca6bfcd7f236e0fa41f78b78a36f2e141f58ca897333ca479e8121211645325cac5870b0a2d5a5c9d1b717322e4c1f48b94a36f46dc1f783ed1a5946de69883eb1a7946d65c083eb1949035620f80d4914700c424288a2a30b186c8c251b398ee31e41f08b748c5b334c65a8cd1198632f42f9862ca36332d465283df19a1468e6b591a319520f7465b4d95988a) (ReplayFast.packedGroup 6 0xe144bf528389da38127a6c5a50056201260ccf4d18314a06940838507062612940ca930716251293fc18917010e76417839ca08b1ba4822527d802a18c43198faca4f736fc8d35089841e1c9c84452798a8a0ef293bce8905c133ee1f38cfa8b331bac2cc4b8f971e0f7c5c84d0f87c20fb468752758ca245e277bc7811dee39ba804c199201149ce328831aa4e300ac03c526f8dc216042e5526d841e469a8e5c6e50682472a896c3e709513f5610c80c9239d17d607585f49aab08d46664d1786fe3552304c5dd1a2d04be304812e9c37110c22580ed084d357e25c84fc904f1b7c3344821879a17823edc6e90bf91d367ea91ec8a5308240cc81be875f1a4436f86b485a3194418b412f825e0d44168874d1c3500862a285411abd006e0d08362802b14a400a801b0461007e1548c9480370ebc010801b003e00543ed882710410ebe1d7826b19013f3e69a83df1a85256e7e7895a905b13f477683988763098c12843af875e0ec48dd882c904f0cd441349898a860a642e28de10fd101e64c480788ac31b44365868280a31584028473782e61cdc7ba4d8b842244b23ddc1530c521eea6c0cd811ab611e46c5526b83ee144a6e6c0f71b9949a677e90eb03c1380e70189d6a4bb49741624fcf871624f24adc93d12b63f3a1a1c4ef12f10cfe1a1833f11e12e8e7b18ba3058d133636b84cd244611b2744c3951d11499e933831a9c0724a470189dca4cf15bc32d8fd2a2fb06a48be49bd932217844de5265843a0572926c5a90b561b5a7f7c21d09b61442464c5231fdd223e4a4888f02a6232291dcf230432080c08f80bf1b8135260ec8d488b8f3d8c8a985c69fd314947f44ec5952229be0a08dd88b8f171c16148ed8dda3b1246bc8d711da0ca41918a6ea467116c910c17b1e714776307846ca303087408f48dd91e20dec46e48ed91920c844765125814e080a566c3911599430e89288989543116c2504a59a0ae430a46bca5911ae0cd4550514b853e2f42145c28d051644f62db8366a24f15bc32783daa23b09ac7db51138a0213f4872c4c309412c1658284fc9d9714c4765507381da039c2014d278a8a14fc69350258c0a0b422c4c53f0abe16226b6cd6d01a53fd606190729fe70a8483e400b86a2002c13d4fb18d5646027d4c6ed0c9e1a1a7a4c0eb058d3ce632784b49e671bb48884f2da4a23ad22fbc7e30bed31561b68c5517812a4632d8a908e130fb43848ea68e1b1c348104f2b850a3c8634e836a9d970a046b94eb9882a2eaa264c5b509921012729c415245938fe8168e2d0801028e05184190801382e29685270b2936d62648e869b23125c8754d83882a0f5a2fac23f058d0cc619885f49adf14949264d6b86523c826a5ce530c6d254e24d808a927b24f44ad837912a50b3e2a385cc84731d6410f860502561f1c3788239059d34c61738a889a5711c404591d29a37149c2e64d17886a471a683c4a5212a12820d3c1a708be134a680c3670d3218f267fcc4318c60d4463a4cfd813e07ac71f41098432078a081c10303da0422284c6e10ef21dec3fc87e70a1219b239ac1730e69038e48380e311fd338e36f819909ce3caa601c0df1f61141e2838f2d09812f6e1b98eb9032e3d225eac53f07da3fca5dec5230a5a18f20f7c37b03dd2eee07b8b39a4463ea2514c28b014302848a54a1d8ca21a1a503c4c508cd206e67f8c028feb488468b91268fb7206c01147d38fa644ac48547d3866e0d04461418f831e083c79c44a7841e129a39cc8e715360c8c53443e39a6234b41f18d2a8a2f16442c98536876b444c10140b5805e0eec7a580b484e3352413881d90e710d261a48a2906ea281a1a4c38906e22b7a138c21b02ba352427b8f3b04e218e42e891eb0a5e334a138d2331a9213dc10d85170d9a00dc1388f3b076a057406483490fa61f6c25a84b7230a338c07386391a021fd45ed8bd505da2eea3fac63917ba48842428bbc8fb7032476447d38192352439cc21b0a2e1b3401b827103923b241da84b5040604dc7d043498436145c3668271076a352427b83490392479c10080e7247612d21a4c0c90436145c3668271076a00dc1a490a703fa07fc25a8ce3096d0d2659c8d4909ee086c0ae8d1b0c72032476582932466145c36682711e7603ec0d88395053e000c7648a1d0e1e1e343ed8d4b069245e439c43499d3e35ac3fa83491a0e341467e87d3204935ae1358db518ed352e74f8f3b005e342c8f583be9673086c28b86cd006e2ce41384d1b8192086c7998d009a17150c29f85451b2134066a484f70436145c366803704e23cec1da815d0baa3e5c25a8059004604dc31c91eb1501338e02c8f23095a080a62cc02f1c692ce606483b5023e0aac764909b1f42429c09b84b48c07340468d847b180914ce68e911c8a5f439450f444f8c06352a138c0370436145c3678d492466057422780c9021602fc0e680530406499491e84010d7e14bc6e0853304e243ca299c5d10c5914be2e8852f0c59113e01b821b167214cc22791e11f42047a227cd49167214cc22780370436145c36586cd09ee057403f917b023e40dc7d0811f01ce3cec155909b1d923b2c853813506ce3a7c70591790f4a22ec6788c591a16338c1a88ace8a6714cc29485cc9693148c1ec4b39843648cc8bd811f206e039c74f84010c59113e10d9233089e)))) (q (q (ReplayFast.packedGroup 6 0x21c41ec530584320782981cfd714b54c06292875ca5ff0c441858272a5fb1b441ad831ca2af01048ab52fb822a043410152f9913224a40a589a0a5ef21c41ea50dda01a1a22128ce7904a1194e6fa86529e3712046084a9f982212146b148eb94da2a7c4754ab18b561a6429b484f965e213c59848519e36195c29b484f94fa23f486e8ab0906321444188329109d2cb60f78b2c9c3f3b641b58c1f8d3a14da43bd1f91c3d21d643a843110ed2ece60f8bb2a15b00f48564d25a44634267c78e72865f00a41974d039a0612042418d089a07340c2428d24a5eb11fc60352f3a3f20f5a32cc6590caa14da978c5b50dad4bbe7d78684a5db1bb428a4f7d8ce619e436b45af8b5e14da69ec01d030534de0a18e709a6b3df40e881c725bd34ce69a8d2e95332a6419188e4895f018425743e39b6e3e8405543df87c634dc69e83df1a654bae2ea8baaa5d343d41b44ee39dc608ca973c6510d01173e2a985ce983f062460f52e58406370444842699fa2047202bc26900ad078e0ff81fb03c54b8e36886cb0d014b7697192dd12b94b8e1c4838712dd07560ea81cd04051e461f38790a5c301649168ba2a5bf060c10145198a321e1202bc0570d7d0b6616c8536a5bb0e4c57552db80263c5a7fdc04d0abe3fea96cc099019d4b5e09a8022a5ab1aa43578c9ca0a3414416e817915754b4e0d584d4885710dc21552d1850a16ea268d23f09a14b0e09c8182a4bb14ac1484abba4e60c6c2b28594885710ac55d51318baa12ca659c64f22610eb61d483ad1965490692892c29fc3333c3548cd48e0f3f8438587069e2f3c5c16f50d184b60e92815d23f09ad05660168159205541ee0d48f37834a008a37bc6830c960b7a28cc6f70a3112be2578f369a6b2e5c1f08d34a0cf2e747c54551a0f615449204b9997322e92782c4371e09380683383649bff43447008dfea3cb08647c24721885a1eac3904f09851206a478482c4a02b12ac26284c70dae21c48f24ee58542413a746c02b2029399e2a28e8c98470bb477247b5890a1ed47219278983b399c92e830c982f12d40bd8168982b00d46eb4c11982a305c60e847f1821305e2398475182d305660a8c22a59f037c2ee8deca59b2854870d0e116314b2e20184010b6a13526fec1151bf94b261018f231bad4b1e088810b2582080a962c4951be542d691190b4a587461c34152c1838a375a95fc87107ad4af609481b302b54aee29685270b2d3a162a28e8491b3151446c52b9854241f42928e46a56f0a84725463b8a5a18ea7aec26d069920d60078f5c906720cc19088348fe30a643f84e8585da3a1295ac54d04c638aa1d8c56907614ace2b383da953f0c8c54f4897912e0ce419988e4912f225c19a89b8a56300d40b152af8ad2165a80ac1010fed37766ee803120292d7621a8b5ca55b083c4834ab5956a0c8454247d38fa62be4473833b14d14aae59e897f09be25da5a7c90d09be241259ec4e109da2d3a26ec4dd09d62cf226ec97709ba25ca800c00f200137a61e183c1001e37a25ddc5ed17751ad631484ef0d694a661868f668fdf153494c400b8c0a150435585a50c5e1fbc62f875900154aa62ac8f128ca7194c0bd84b2a54f1c1c7e652a58c9e1a0a7e3c73d0dee3de41808fc6a5471a44273903e9eeb06647ba52a182e6475a94fc6e70bf9141e2738506a1af190c19d90d68d2f052c5f844658d2e11946de487180c221c27adc4e71eb54a7678081e0a5373c8c0f040f581ea008a87ec1f303211eee7c581188f631a4c3dd4507833237ac3d890fc841706641058506a53309b4715465389623d9c32982dea28f026c8a352978daa1b3c340525f89e2144c0fc8f7a9ca308340388e51176148ee0218137092205a22c7c5690b1b152433b8dd5242616dc29b45198b1e14642c651f98ad647e200ac01524753d9600a8f649d9700547654f2d802a3cb228bc0150a2d494600a9250a47f005491f5239802a48e20d5c0150355483600a925ea41300549064e19802a3862791c0151e45461e00a92089de300547785145802a461a793c0151e4d43d600a90f49e4b00547925085802a45127d6c01521092e9e00a8ba68c7f005431f4fa1802a3e827a0c0151f5937f600a8dfc9abb00546ae4f01802a3d02775c0151dd535ce00a8d729023005440841e9802a07a23a2c0150e89370600a8dc0901f005440745d5802a17526dbc0151b6d008e00a80228a6f005429b46b99e021ae2747c1751d1d4a5630b84c508dd475e10791d68743149c1d051778dbe45da35dc3890d751f6e2ef87da877300bc1dc4ce38716338a67ec44119f9085610b8214a3fb084c8fe4a078c2e281a949c213234d46ae37591aa9ce30054738432f85da0cba1d0c52d0741448e27391228387083c0e142d78caa0b5a89bc335226d14161c88504a1ff1b6487f50ef868243ba1d5c22107550de61b78378a1f338b487c50dd86764372948cc97251f324c2398c8a9eeb139c7ba47bb832e1eea946cc6b06a2312a907c6df241d4a2e107833d208949ee10986e924f54a267cf834c8c13084c304517786ea47b28bac6db0b861aca860c01501da060432d9177211645d404d811e9dbf086c27b81e08d7b19441a346bb8dbe0e7a35cc6bb0d7a1ae23d5c3cd0f3a1eac20886c72181027e0ec809f1dbd4a1e3268574a07f1b7c81f839ea50b) (q (ReplayFast.packedGroup 6 0x29ce0448ec9213600e4316911914e52abe5f58cbb05ea323253fd361006200bc5db4a73a3d6444c252890112e635dc5408a6782962fca44bc5f319a518b659a8aae886329fc5438431150917ae90d889726b2299a210d06314e60c72128cd6f100d017e2f5805f1cfd02de91882508073022405b8b5d00721084848862c96bb476405b4a73806a2d74836438787260e1c53940b7811203ec6618bcb197a024c74f8ca5179600bc66893370a7e0eec3c6870f016e0a4c40a51958fa6320289fc13523292c262db85b31ef9161e2c3913f16114b6e89f89c2926724cc50551538dda19fa2e3c5c71e011a6e8a9840308021a6c7be4fdf8a5614942cb44e989d613a44b74f01a05a06b47ef4d85992a0a6c5e54aaf955e2c5a44ec4731b090cb644e92db153a0cb44744b5d84323c024d5d273130b0c9c4d5496199aa329423f8cce92b325644c2837512c110f621e8b5ca6cb3eb421253639aba0b1a9b0cbc9005a2fa295ec9c91636160c58c51678da21b4c2ba513f8b0a16044e250ad8cb23bc2804c97b16b20e2c57b4d1b8a62346a746c4a5094213c42374dfd99aa0bd45f847b187d63a32270c10d1bf9082e270820a80170bac005437b86f61ec235ac3910d693c26104900894b3075c52c4931a27e27e21c6c38d12611ed601887b49d9700b495e4eab8a4a3b2a405c6e91015283e2168a0e8fe300bc3f843a18a620e822e7c2a121590a8e15185ce81df03bc784474d886a3aaa147c3590a4e0a7c2929167051d081e103874c8e6f081439b47f780561fda4c4c5a5131134060d08d00911f11c4447470d85321c32405c58510153d661bf8f5887eb16a41fa535f9376226419a89a0a6bb3474640535b95f22bec3118aee85b3069416c535199a631bc66a800b189d34fe8198e269a5b128425284f508dd1d266698ca5189e1d245e54c0b9a7e34b42428c0a9be318449a847338e6629d24d1d23f09fd0c9e6f883268e672c7458d896511e62c541028732913f268c19a8333113d268e463833d13454d6619e88c09b4f256c6d34f1b9b820c626d3cfb315d5141659f890112e614145a24d598082369a23bc4771e3635628f1d1e32437225c4cf513796020e444b04d878c36440c40947f58fea3352371c6e3226d2cb66c38b2c9a1b486c686433b86762bfa9abc337066a245a9aad22309694d4e14f9154a5bf15547dd4abd85060daa475cab511d523467df8321066a23424e5c32915790b6616c8368935b4b7c4e58d93137122764d6889c864f239c19388d2a5b70cf419388d4a257069497d50778c2248424e6d2db0461249e49389cd071626e271cc01d035241da4b6c9a1070a277211bc23715c513b62768b1c928332141f48c7683df25040f7896c95a32d544bc8e39167d199e36c86250ccd2b365688b2e85b30a1416c836686f30de45664d638baa12d2551c2a11cb248424a7c21111cd07be4aa896f03de253a052c0a505212a7e6b18a9f1546304282cc5031aee13a4275897ea087435491f84049db71c7c8218eda942741648804a01868244aa4fac117021e080a428c8510dad24e69168a5a925f280449789f4926324e44988a1285b745fc16d53518c1e050a1eeccc3196a0f74652534f814e10029a6cd9d049d4d2e05f80c500454d2679491e5873647941cb5347873631d29a2c209074924be1c5892e9267286c1c5893292730e141c18938972f2e5c6a183ef1a710e7e372839ea687288c7588a0ca68339e4126529997564a6299fd1f9260d4a661868f9907a53ad694c8a90887f14f421f42d585aa0d1a247ceb5091e3ce296fc9cd139613b4493411b843a046a91ac1e503ce00d479141ab8356134a877c1fd0156370249fc38d127e0e244a5506986d2069478b8364969737040118203027a0c724b3c4ed12cd1af635e867e935b26fc19489ac93df014c96f44e595de3ac459f44dd89ba2d2c59f84e512f127a627589d093cb27bc45289c713ca27a4253c341094d00e601c92349ff7195c2ba4b2d965a2bea701c17521dd344e70189ba846f28f44e48237154d2e465c883ef07d634125c8cb8d07d22e423cbcdd11f1e128221fc2571ff5102e205843f0f2e3f62688c4a5187b47ac6bb8cce8b4f30f46888d130b4e025c205874f20d14cf60be8022a6770e6c64d4e87a1be3a1a99cca9120b348b47b34d95962e2c744b284ed162e3ab45714c5599322ddc12b8c2a97832c6c3128b1c86fb31546ca8bc086930a4c1a48ac906fa2bea74bce9720b142562ac87fc92c74254609438d87020e341c78962a66f33441f48ca49ff3467c54440019ff2000299ac53f0a7632aa999cfa1213d42de85b8c78a6632cfc7028aeea65f2b8c2cc8b16a64b0444992532d8cb20c622c7c58f0d054cae32c831ca653423472a4ddd890a3772993c0a5051d38762a68e1ca64b042c6e88db6a6470dac34c8c1ea64315249098636a63f153478951478076451a98ec54d1ca94c6e7a48de38daa1b3c3414a6f94de378a913c567244d4c6634c836aa62b1b4498a5317a30e19fa740ce810d0219441294e19817e386298ac5bb0cb14c4e6e0834aa1bf1a7c86f53118aae1a12987c64d04a54c362ba8536a61702640694d3d802e34f2399c14b0e65362e6f18ebc965b29a44738d8b15f12b465688aad165a29ea97fd2ff1e2d25264a4888f12294c269098e4ca60f) (ReplayFast.packedGroup 6 0x3f5a8f0ce2d245a35cc8f482c09a8b010479a4ca39a8a0de430b84768e13328c6628b7f0e1230c28e4cc9916ee322c3848c2aa35319648b247018e023de28b2d03d1cca04c418e512784a60d14127510b9fd24cac1a54d37858207fc1008d36a20742a485e811d0432422c22150ef8c4e335261ec501187929062ef85dd1481423e0af81612665256e37e836a927b0b0c6b982c10daa1b4c7388135211d238e73882c491bb36540b48dc1026a0c721bfc8dd06de0e14471437986fe24f44ad8378a1cb36c46fa849e9b432a142cc8a6881eb03c407a495586de2552437c86f1b422c62808d16508893f261e88ffa9327177c2ee899290a3214425a4f7fa4f215147bf4fbf8a8e114a6cac0111f91360605585d49ac30dd481f46199ed236e430c8f829aa7370418e4ce586ca0d8c365926a9603006480f4aff925213bc4ee489d913a3602570d1ef16020dbc570489d913a11fc57f489d913a358245ec8bd119a0dd445f4617a06646141b283630c2e440a62ec1732111133e09f84ce86ff2a2c4a1837f14c1303e233913923910fd61fa82ce81773f3405d809318b9214636886d510a12bfe23a8d5295832b2c6ca435f81520d7c14845c5839e4b621ddc3bb0b890cae91f84d8864b0c94195833706422b0203cc02b009a01e2192c32b153a0c9457f49ad83fe4cfa493c92713590d0e82c834316a903360668d9686572a24535832b14a92fee60782f305ce2fea607cce5181d3c6600c8fc499cb0b946724de19e3246a478c90e4922f245c4748337118920ce41988309a1f0f4c1ea852b20212e3e893868692674b744994b8d971a343c5c74ab58a9a391a54cceb1156923467df88d1153134a64f88a0c9a47442c69486ad1a4522c645888ac9a0b327464d86a9192d340e5db810117dd33ee5fb8be105322eda604d08d1c8d171e05485c69803340c60092f518112e366828cfb17190eee6f083ba92db25b44dd4e05862e0c5432c82010b5a43ba6dec20121dd27a60fd920903c10d261a490aa93c7057c0e28871004526fe22f8dbc925724ac4df89e313d238128efc0cb01863bc28ecd2270a6e48e49aa51c9a446119a8d4c2850a6d018e0318ef0a31f00f46cd41af803206ba89bc21d23912eae9168baa895f45fc16f4427895e109a88ecc8124fe2fc2889c65906352eae88083d3175615bc18d50e59e1a14da6cec0170032477c43841af802e06bc6ce45b78cb20c5a2aac555121116ce2d985b71ba9438e8718af69eb7170c36d8f5aa1ab1dec3f385f8a1a7075c86e50c5a18a4d72384c55f0e1143160b3822d0d0915562e1890c892b155424a83c0a123152495745f98b8617e2830c07117013ece2ef8e9a9f6345fc1704f0985be37d49104d7da18a27626bcd18f15f52b7e1b7838515bd3516940913714d525be4b78aeb0722257202ac6792426015265ecfa519792b2e58e895995c60e2c4b2458395d2160c573437386e62564580837f159525be1c2838312dd31867d991a914f92b466a28d430be634e240acad1120d0dce4ac838b06e62b8235fc863086a2bb2299d17d00450f760ba8f08825f35f46308d79025e339a11bcaef168a0e14540408382a605444454039807229a44a1838b151501563508f7c807300e457d839112bd00e61c19284806700e435f8055011200cc9638045102a14cc044803905261afc02a8059022600cc83083dd05520a840418fb124e608da7d8c039045e1afc02c808902260f7488e8ca517e2335464a8c4f19a600c47d84e1f834a387a83ad23f09a9418e2f98cd6a0bf342460941d3992233246358c4b0016331a0e5c1d30396080a829d17f1edd3ede36a93149d17148c7454e8f85da3192608d35119a60a5c6274a9f97ce322c64e87b518c911de54f8c11090611da590c6ed0c7128763768a1c900f0d341a386ed0ca219fa2c3cf63088510860d18420898f161c96d442189ea4c1219cc333098d00e686a8038810f493440340538b620ffa01cc03906724d7401cc05323c24ac401c8089021e045c01a808700aa3e140b4834d068e1944869842120be417440981c90a4e3eec24e432d9ba205a2029ce4f1f6e2c8402991eb065a0d1c590c53306723a7c18f91eb0a66194402980390852019c33f86ed164201643d24b21a3623d9c59088f516463a3c572432d865a3202757d1b11621131e461833d14d1014e74f8fb723c214cc01c8089022e129425086851d5e1e94293805900aa014c03d84c69a0f12842528d070986414a6d7d17f1b5d2e5695e8b9513b216044ed44c7898e11ba821cbe519120bb46314e7f8fe2310a6edc985190132f66de839896bb18e466a40399986393c01c4b358c2218f201cc0391d3e320499b85ea867300dc6cd93111d5d0cce19c833311cd29ce87284a48d3718f42dad139242516c62d892f0883f118c79c4039868e0d34328808921aa478484d8ec90842107c9328fdf0cf600e48488d0723d62cfc5a084cd886e2c4220fce4f00720d3404490d524ca29cc34d8089068e3b2484d908b04320d3401c90d524ca478418f8067235e2d7420f91a31669107e33c8651083e3df426685b51bb2101475e8ddb06392d768f090d501120d1c1a686330c623eb47be923d0b6a410c20285731bb63e62539c347069a194404490d523c2426c764842114e52cd658b88f3163229d44b286e720e9))) (q (q (ReplayFast.packedGroup 6 0xb45b74aa18a8214ec66e4505814642f4854825f0a0a087408c839b0732039c0748227044a0a7c011913f1542387c9a9936122cd141605184a1215214141a286fd1bea1b8e9a9839a8a0b028c25284db0dc5028e8358d112152141498290a7217a086484591cf173a0474835825f01463634279850b1a6e1bf48a992f30c9e303c7f54d37872e0d2c97e8d3692b7256c1a54d8da152141408e906b260a136c214831f1b19028e8548505214e4c1484f811d044e0a7c3fa86fd2166440c93584f3014616ea282d06b0a0a344605d85d08a0b1414835825f04aa03ec3fa914d023a41ac8548227055e344410e844124d614ac14292bf06f2296c93f8b10a0532ea45884d11a05234428a6c38724fe2b1a6c6d1eb2661205640a8d40987b47ec5654505a0d60c7c61e83451b1a14141cd4feb98263aba282d0b30dfa04748358227053e141410e84410dda49ac08c90110cfe14ac29885bb0c9e45347f58c1321df296c58845058dfa41ac85493531bea304c2828a809b1b02ec1cd4c3d987a0e6a69bd2f314b6189c9668d8c987b30f410e811920d6097c1128fa11a6e42e610e90bd26c2296c877465d895615bc309865c987b41ac61e458ba172162a8fccead14d1362631392cd1b1144f612f8e4aa2533bf46bf4a29a25244f45144f99a59a326a4aed1f907b10f6e5488f9907b525564ae838312a934560d6925d0655339e6738d1505c604ba89dc25f05420b026b4c25918ed1c8607287208cd716043354c9397ce324c23d8c8a9acf324c64b8c8b0976323a6b2c52307a5342e2f7913a8c77148c31d4bd397a62e1a5eacd0b17aa359c2a08d6497ab14ec29e8d68958f2ddc615804d07192576563895c871b322c5bb8bd519310e1e1c683869f8b35fc7e28ba4a6cf46ec7e291fa925f142c3774387870e24ba9a7c315063215c402d44cb89964d3a8f0c4fd23c11bee2a286faa6c342a496e5151a2a20472986cfa507312ae62168ab88a1316042845151a2a204622c1c4c70b05441e77590bc9af31b4c9864cab9dd6046261cc5f1220d309e6568c4718ce002c6554b2d984e30dc61c800b18492b7e6638c9118960a5c0e949b795be35e2371c039165a2a144bc8b5315ea1b8c483437186e20e244db4bd396e22ddc5c4800b16e5116e00e845b1ac5194e7b38652927f08fc7b14387870e24fa5e1cbb717a60bb45e14f0387123c0a97fd00b25811716068803b0b89134e96584d290ef21dc16348e38032238a417c82f110d397672e8398a58300ec0b452aba55632525f2cc6318ea0ba45f252ab97e20ba4637505986462a9256cc6930d222b62807c3791a812cf659e92ab12f13cde1b1900f1e6d205682c881515e9419e8cf82ef151140064c28c74819b07640664fc99b7a49ca551caa3209d2d568339000967b2cf45aa400b852e002a4dfc5e91f910d7e2dc835e89eb13d44df4e3b8dbe38ea950c4990c71107e0bd841e965b1f4c59651598d9a4bfa828c61120a11c862ee872084730bb411c43e381020f8a551c2a9154539460fb92c09b0310ec7284bb987d6456243ac329254110f62ec85db0f8d10ce219843d10e92ac65588f82837b07f41008d8083772ffc0de81bb17713c8e79181e4a6b305840af80229dc7154c7714bff97fe33cc0dc8bd6a6ab36f418c5351847e4402946d28d192129865458a6906ea298297ac163003a3c6a8a0cab106d143ee6b185d525e90bbe177914097f72fec87d533f917631d299bc37918e9456e020816a85d731d464482eb18c52fe6123831a85df456c5fc82ef1939456e17882f317cd450663a8c8905ea2f925aad15b16a91afe35f8af6935b45044af419f83f626b2055c19f0155314622593368ff731443fd8cbea66f21bc6614dd3808a02ea032cf0d1ba607dc0ff81a9061601945a55333a0da4cca747c2411d1d18fe120863ea43f02ec021921e9b3f367c661533382c60e640998f20a65741e498bc15f102144c609b913081774c5c01980ba9f9f42cc9434d2f9f9e34ba80fc013202e14b480f531784d602ea1dbc55f0a7e0eda98ac37919294c4613f8e70a5eb1b3442852f1a66e330a8f3d1e703bd40c61328032817740c405d52dda1164bda96dd22706f14b660758e2d21b54b1e7628fd6a533099c95751f595224a628f0c49d176a11ba8c1c567237502ee8fd80ba9d8b38b47624f8da3ea03cc07b83d49db335cc76c8e709e8f0de45d44ec5a3c248b42918f469a6f3b141a54635891618d24f1c1cf13c51d567ec8b7088d31d5471e446188c234da1fac469059d02ee05d83f504da02ea6a3c10d1f192ed68c184a4975b2ed423c8bac94f73b1c0078d9a8ed31da453d4bfd97fa351c61082e919d111866b984611ce339c41604e8f857a18fa528cc31198a095c5bf476991822a243b48a50946b177c51a4bfd97fa0bd47474bfd97fa0bac6064d2d8f2e34b205dc2ab01753d2e5bb8c991856095c8e440bb855a02ea30bc617182502ee2a982a30526173472485ab257a3e0c0d88c61178e322c5bb8c99005e02ec753cf4b1d4d4af601c8c94a50b129424e81371cc92b865708a80a4ff11c40458f3ea4d71bb498b524d843a473a91cce2d1d660b1422281fb02b9332e716902d1b9911ce66584731949423e854908f214d489e01d868920da04cc1b1521b8d1247be83c813102664bea8f4cebd1bb2) (ReplayFast.packedGroup 6 0x2e02554c0dd0bbe360254fc175238529b610680710dca0d0490386688f57037c44987ab0e21294e2bb868692d7022c5f8494f80fe00ca47cc0330239231e0198120917f12347e04317862e184429b433986724d7a3fac02f20ca3c423ddc33523ad1e568cc87da8d6f1adc9568af48d6f085c4a7465595ea241c19a8a848857038c8af83290caa10ac554465581c60ca48d08ab915591726194833514a5171e36f86b683d707ac7a4453581023e846db809d2301141687b8c80892f36cc68f443f8ace360a1e2c4f108ae497c28986d122350e3635785c8854b0bb4850428d87a212da145cd7d1315072607487ba81770c348fa40a381921742021c0a30086487c81c404381461fbc0e4811d051602ec02182190392028c06481c51e52422c6a48d7f117d0a2e02181c90146075c08e40bb83920474051804301924aa2021c1c90176028c021811d051600ec83680ad24ca0a3426d888f1afe0de458b8a7515a246ac47c8ae7038625aa146c08b176a1a22145c34520e200ec0698689026641b414540438392047405d81c90146022c93284970dfa48ec02181630266135459e906d20e20d14069828b06ce403a145c2a5087d072612a80a301760d1414683c5071a08648e785050a6a440c7cf8fe51b2a1bb432f86fd1f3a19fc8a481c90c9636e4145836723920df485545358a0a0e3414680a31b22086485481e48a0b0a3405d80a303b63e7410c838d22a101de03b879520390e361e2828d0432028c12a80fb0076043472880bf03ae374497d92c100460184238804725520e3452d89f6878b0a3410c80c922a2028c14680c9215242f45aa916901da03a405d83450cbe095491b90eb07aa0f1412f91570a0a47241edca5b18c10f1614680bb0146076c7ce428d81460a341e2838725522ea47cc43c587360a3605180bb0116486c41a9071215242f414683db04be0abc02082271cca40f409b85c7078a345429a84970ca914d6732808b0dfa2c1494243db8176028c90d90a9068a40f414f843e851b02ec051921b2152022c2388835068a095407d924d0dda19fc75086fd0c9a192c24b91491b72089c732935305b20a321e2c0eb1e9214d49b141d583aa231c1078a6c8177028c3f780bb023a1fd41ed8471078a02ec051825501f6097c954908f070e2b1a1edc0bb014642a485e83db173a2d2484f43db87360f16051921f0176028c5ab825f044e1fd48478e65207a0f6c1578137211e0f1232acb3d1a8214141bc43c58b8e41c485e90a908860f141a58f63063a2a4468a865523c10f6e157903d0b8e399409b883520e242f485491d1249a0d2c1e28d1507b62a7a5abc0bb01462d5c045821922a2028c5ab808b06960e547f28d95017643ac12f8d59152242e25abc0a3017642a485e8b55053e089c12f804106964ccc8d44b55973a45a45a4c0e726b12a7e52d8732817702ec3f780a28c4f3edc18e40bb8c4e17443138b490175189e5a480a3153e43740ec80bf0432451c01d8f2902422d548458fa126b204dc77e92cb09a608cc29192bf17364b343138d891dde363c25d8d7a953f028c0648a9f05424b6c64a4b49814600ec08681152436394410180bf26250dde1bb8a14953f028c4adc1d70552437245fc62d13ee34e244ac3871929223e0d684fc814709b405148839bca46ba231c46309fd205610e80ed088204823aec6c71129185e4bd843712f115465428437150d119e5a4875c887f256c1cc40d581aa17fa05dc551017503562b580d486ef288c21b8a24830701840c141d58422085c45f419d96b6170c5ab41098ca64b0a051c0a31fa204242388d8d04be095407d81d5033a1d6c6bf89f7158d0a361bc8ac683ab04246c680a3007a097c12a810d022a06743ad82330a4e11c407d8ac7070e02fc25281d50baa34b20cec0a3007a089c3ae80a3019204242388d8d04be095407d8c3d158d04266c680a304be09540ce8f3d051a042421f875b06ed10fe79e810901f60a848358882851b06746c680a3007a097c12a84670eb608cc2928377017e42c4146843f0692185c11b443f81f6328c5c98c0b1b4632645f38c2b16ee3274014843e86ef09541c3837688cf02b407d80c9054213fc835903306f238cc5f38ac7090a32721bbcca31816368c4478be6833b3634051803d04be095418f906b08ce2a7c1198527102a34ac0849259033a0684236847706ee328a695c3871a56328e07d8ac6902b00f411985270a4a20540848dab033a068c0d0846d08ee0ddc6b34815870e205254fd06b04be095407d80c90542220e65191d3158d119e83580a3022a363401e8e070466220c291852725f62a7c22092bf1c3e02fc92c85d508ce304c8fd8b109c3f0e1c79f90ee953f00f444192fb0466149c8358115021a140427c81b1017e17546e08d09095e06b4609837717522a7a703d06b01920a8427f903306f23cfc8144d8d9c0e36340518f29212e0aa48f280ed249635fc31692cd198d381e6c680a3212e12940518d8d1caa149c2929097055200f408a810d073647941cb80bf0baa34247d28e072349363605182a921e1028e02280a28d5b1ab496a8cde9a6f335c3558cd89a232cf46a0450586ce1b4437e904a814703ec12a80a308e2097c2828ac7211e00e2282c0a32152141410c8edf22a11f5601487d48deb0ea402786f48a0b01142824c0f804e)) (q (ReplayFast.packedGroup 6 0x4c7c725875b0076171480580cf00f2097c04c801b25fe11c424e805f095a060c18081d3192901e60058c81208e4c7c34287d280bf296c6308c94808f319464e82e718e9002e02f822705420aa401d800b0fde09ac023807901163cd47e080cb013e47ec06140cd88e6333a061cb1114ea2b8c567836f252101e60668047855a011c66940658f063f1c3c2404780161fbc668801f00be002c13587ef044e0a84154804720f200ec06189e319da463463040478a7609ac12f87ef044e095415082ad05520a4c01d8301068a4b6c0ec81cf01863c7c9ac89e3210a03d402380650abe08f403c874116e22e0c3ec85a5071901966e0853b08e230946178c35044216941d4855d0d5e03cc032910b165903ce30087d680f30aa415092db018600ec4f183010a7611c43f7821f0abe3de43a18dc70f16200407980650c02186c1d680790f92169462440f388e20a84156803b03b207140618dc11aa6189c36686d525964c242488c2680f30ea41e582a1007614ec3f782a9207a019430087c90b4a313a032c309061641740328d791f05002e83c81e90016298400580f305420aa403c41e9801603cc15082a9136e01e600d81e91545002e079879903b2187c00582a9007602b463a8c9719160afc03c8fc30fa61ce49478917262e2bba03cc2a9055a31d402f8255015a0cd441b89090dd20cd40a291ed0ef21d8c17e82c900f23b8445b40799936150c21d8da51d3e4ad45bb807918550afe5198855150e29a406e86e91dba057e21d8a7481e70ab415480f318ea326c64e815f18ca0b9c83c81d9192e4b54545415f80be089c15082a9007649540af813500be00ec7b482e105ae030c83840f3807603cc79a80f303d304d402f803b03d23da4170837901860b5a0f4c05f044e0a84154803b02bf40f40e280c30c324c5c78690ac81e70a8415480f30036489a079c2a9055a0a84079847105c63042079c2a905c603cc5318a6b06ea2a4a079c05f044e0de40ec80cb12c1027e5df836280170aa4150800b057e41e2005c2a11c5a0ac402f822704aa0aa4149803b001624f47558d73058639c46d4860f03d214b400c8133013e101c0798c45191e30ac3e1874b1b8e08ec6468d6322e503ce00582a100be089c01d8ed906f20a8401d805f044e057c49e400b80be0a847a98e2d044e0ab4154803b04c609841218f3501164b047e08ff501e607640e280cb02624b2c04f8d6705e222ec31c800b19110bc671683db1e7239f204fd23f09b2027c26a42bf839e076401d93171e3e39c20afc03b1f860a8471682a903b2071406184d30f324b2c15f815f262e0bc20afc7991ce2057c178c4bb092e08da15fc05f05423d4c45d82bf11de09bc86c82c2857f017c1508f5311761e640ec8e2d057e09cc33b8ec520222e9446842bf80be0a847a988d711761e640e7803b055236c40798fc31c5a0ab478e8243262e20441969211057e484c3769221088e43e48d18c6115a1002e6218c8718c631dc63f84790015017e74982a1055a0aa4840852700be36e483c81d919da0d1c4c286a905d633fc53241d397a6309c596802b077e1e0c39e8f7905e1017e84085231c9e3a4c15082ad055200ec02f84331a3a1a8438481d3262e40f497a470980761b44188836520f207640e281cf01864c5c3548e75269a3f0471f84bb136e2a2a350c4331a3a017c18090810a72393c6dd80331d260a8415682a9015a440461d884716ea32246438c851852471463b86ab1ef200ac3a1878b1fce2792219c05f1b763a4c34241d380763cd47fa8f1a80bf017c995805f069a194432f8e4f1b7600cc8b29289089621bc528870880bf0d3432890810a4e14942918e4f1d260a8415682a9052600ec79a808b25823f047fa8fe511ba07640e281cf003604c44068e2d09a61a8402f86ed113a10cc22381d285e331c466d8c5300163372171c2eb05c60bc4674484796ee31d464c8c9d04b2198c4f689c5108e368c3748ee11806266c71689e081e73cdc0798ce6986f09cc9638a5a8d53348c67c8cf30d5233da616cd53063a031c85e4bbf83ee07fc0d0915a82b700c40ad8e43077d2d9e4c6804d1851194e329846a918f03ac46341df96ce4c9c0ef47f1986e30945df87f1185912065f88481199d2a168fc8a849a3f319c5f482ed195934561ca82d899df2c74571838514e933b60d0861906c51bde6d886f68a67010c1a6430fa2fe0c3c2998fb0861f45fc187912500450dc61b88986964f304c2508b26813b34f4050409981320274184861899cf3b4c73b425b80ea083c374858504b62ae2163cf6315d902de73190d9016d029619581ff058e3bb40524ca39b7a3edc18d4c3d890a399a605c08b019209441574be784c64aba5dac34f1f7929ee1318a7a973709b46cd499d84d600ca492c26b0085248e491839107162672491c923070a249250dd22914352a26064811c922f19448ef8dad24e50cee48b8a8926ae0cea544ca89068229aa5c9c01307850f266738d3a8197032c1e44b5b971a2c425abc07110892d564318a3915f22bdc55488e69693321c5e28e7f18ed109e10084268d7b010c35e834c9603149c2918b01202d2ce66fa8fa51ee112ee6768cef19e612ec6754a6d887629b2258c4b10dae131459c4b058a124a4a573c2351e912ae619e83a48c87083c3218341200901be0378aad8066) (ReplayFast.packedGroup 6 0x4ae41b1805b0002012403b80ed021a039c064808b025e499474e86cd06f23c6c99f412f826a4ae4218847115bd01de01e8fa1026e04d4076810d01ce07ec0ff904720ae0324150808b0932144496584d320aa10c41e4405b809200f47d08137026a000407680eb021a039c0fd81ff2572016c82390571f96032428892cb09a64154218812f192d016e01e8fa1026a042c08680e703f6016a024c03d1f4204d4085810d01ce07ec024807700b7010c11582310a46016c1a385330ca230b203bc03d00922e6c07592b91f4204d4074810b021a03ec43c90471d26415c0648f3704aa022c3cc84711afe25545634049807a3e8409a8049028601dc24e414381d64ae401e8fa1026a03a4823905701923cdc98a404981d64ae401e8fa1026a03a4085810d01ce08040fd81ff256a012482390571816126c0648f371afe255464a4049809201de154804785c6011a024d2b50eb6391c6bf8523112249843b290f705d500060758293007a3e84259913d09b2096482b80770002425c8698007821604346bf8201000e4984014d0f72085001e1698396800303ac0768293007a3e842598077227a00045378e7c8003043407580ed02160a4c01e8fa10966096403b84d9227a08d4073820103f6050c9a7876504aa080407d810d01d603b40858293007a3e84259825900ee44f411a84d902864984180905706da07fc0008029000e2e142ae8b7a805333142ae8cb0800f03ec0038cdd17ea32dc638802918460f940278704800f157465c8c7919762fac2f981890cc62472000c4d9227a01242cf8001044614746348c7118d6001c5b94001844200045c38b7f16f62e245b98aa11ffa0ea47aa40018002331c6588c7d19922fbc550815a8443336c66e838317ea32dc6388aa118460ea43b0400180022a8429e8cde80030fbc0038cb918f22fac2f981890001001e0038c8719be2fdc0adc1890cc61f52003c5f320361e443e880290eb230840038be2809341f4024414386da02b416990971afe28c453b8a5f199a09dc3ab875305390126092804880ef07ec0ff8ff1112101260a18049170e2e145bf8b7b17122dcc5b88aa10b4a0ea47fe82231ea901260248cc5198e32c463e8c6b1992315c6258aa10b4a0ea47aa82fc809308846bf8bd500920a5c03b8be917ee056c5f5429799be32ec656815b809e2ee203bc02900ee12140ad82a518c501de63b8c9f0cc601da0adc48502b60a94643404999ba2fd46298c71009232a2110ce0d239a0a5c6608bf5196e314c04b802907ca088437a4297852e17cc6399063190e337c5fb8cb909060cba14bc3ef05720a5c6218c79081631ea15cccdf17ee32e429e82b8852f0fbc550901b00021f440c486f317da3fdc5f54259852612cc26c810b021a0a5c648825916ed13661318e1c84b344f463a8c9b1932368c1f782590eb6413c6458c9d005638d43318518852f0a4c259913d01d64ae414b84bba27a00f47d0810b01d6043410081fb03fe392c3ad8e4704c635fc291889121ee49841698348852f321c14b8c4289670a4c01e8bd1093b042c7258e470a9a1246492827288e70a4c55a4447a42e20fc41743eb8d0616520aac53f1d990136026802b0a7e157c1f6858a825704ac0aa43578dd24d12182c0e71b6e00ca17fd2b11b2a076c24e42fd8cc6096480e42a583120bf20c3c255030d08e606482c3260906ce84082ae830f48540398075106d012624283a70c0a00a409582230f6a3a1461e88a3088e061c3c186d90eb2012461182a5032e11ca0adc3eb012b15043028029088e30f445186a70d461e0c04a8784811b121401883a70c0a04ac17f8e5b1bba056c35386a30f061e2410281b30eb21f7461182a51f7205cc78386450ede1dc43b6876703ea1f3c182808d0b4208e2159c03d05423e52070c3eb162102563da8e85040a1d641528197184618140958223090a00c41d380e106ae16943e3804908e6156c3e640498092025437840e18c8a05cc095822300620e9c3b787710eda1d9c3fc81f50f9e3e4c88780e10ab617c42d082b30bc511e62388a07182511ce39a87ff221d116e62a8ac6888f1bec93c438399ba1814638407787ce013c03b430b92c6474a17fc5410c5e1fcc72d42b980521e4213cc5df057106d60a5838305fd049e6d38c748097098401940278122150c3d883a70b4a06d40d98027100a0c2c3f487f70db61e0c07e8c5f04f2177c2fe87eb03ea049c025870a886747bc6cb405b918e016a213c20f15710f6e009845a87771b54213428d8cae0a32078c0f1240106a60d48abc875b2d7c885438d8daa45621bfc54920a10dbe38f8b8e8617150c1dd43098432386217ec2f311b10bc64db8a6085af087427891f285873c9485442bf8dda1a1c50e930e847b1b6432286c8843f1b8436d8b3083d3010c1a341bb9246271c4d28383125906de0dd8bff17b206dc60341d98bd6249a0ebc0eb26c5074e716827517b5073e58e84df162907160758f40830712d4259856f07ad038e071833522bd04a65c28101198903d6094871d1d9503ce07986e90dbe2d62079caf70db62bea067c54d17cd0026004898c81970ac48f440c38ab23eea04fc37f1179026653a833511e501e668286ad1a6d017e68c85a718b5002e2e7800b263e392c823805f04d61a148ca405f8016411c7e8907903b2075c0e78f130a72))))) (q (q (q (ReplayFast.packedGroup 6 0x283419a859889db13b44b244e989d22cbc4b484ef164513a62748967165114d60c183d4898f318400d8aca88af362c963416591922e9c2a48fff02ca14da215c3c50d9a1b2c22b4349882a01641a4442589e6068c10d81e082cb16ac6ea4137826e05921e3c6ed25490d262218db50a164bca0c5c0710a323be40c54327930a498468e432582463ac4871431992622a1a127c32704aa00cc10c831f1a3a194419291691faa032410080e924e60c6412785230a5a08c4715801324ed0cee7c28fb0864b095418f90c485b744348428eea85830d246b342898d964262133cdd30ba1098686a920e847707cc28c42178bae10920f5c16f00f5068687e866881c321c438f403f82f63baa01dca43007600cc0708aef007e20545a089010dd2109c3bd87e71666202c588403f807e03ac01d803322d2022c2808d7703422fcc0efc913249226020d0cd7712020384577833d1bc904962ee928a81c300ec4e8403f807600fc4e840018002048202dc2c9152100fe5a08aef007e049402d80e0824b085c107891281c324045888aef234e1de43a380750b0a097201fca1f15de00ec01f88b9149628fc107833d0066469c40a877b14921f9c405403f807e016e19e8900807f00fc02d8125041e03843f6877f0d762462092cb11234e1dec3f3880b1665038647a880b121d016e48a8b25041e03843bc872500b62a7c5b2405b807e016c48a820f01c21de43928b2500ea131c7b38abe80b703ac02d40e19c762da202dd22d043a43141a38181152237646c38202807f110410e88c680772bbc521805b0076038401f8b11190203ac09281a11e920b0436a85571dca16741a590bd06390686133924523f5049633d906b23f5038607080eb206201fc5d18b11078e3a7c8d840e1990200fe82d904f239e0c7c0b683b08077016c5218aef05b607ac01d815b007e0c7c0ef8288807f00fc7b1862d124a31f201fc261023900ee5778a4300b6049416181a105b607ac11d823f008600fc916803b18fa2dd463c83e5237900ee215803a807f0ec46e7803f18fa2dd40708c76847703ac15982c0824b2bbc521805b03d60b6c0d080eb04aa01fc040811102d609847b18ba3130636a43169145069e36dc6188cc918d632c45f7812505da409439f823a83d70b6c0d082c31c1e0c940f59031268d0c960d082db063e383c0408e9f01d646048068d6d0a6a4a5c7a9832485b70cec16d43b18b16235419088c48677240417ec33515010b6e16d844101d632040218e9f1e764b8475742db85860b6c02190310b0d0b6e64084290076077e11f931b067500ee758803a8343077c0d0839685131a1419241df83420864075803505123d2416085e703bd0a2610c80eb006a0684161823f04820b6c14482fd213e010c1848efd17f63e344628a790b1646ca17ec2191e4a044c8f34289843203ac11f82db048600d48588e6d1e763a7c81890a307be2fec53c41a1834209040758289213e0c240218241047e01147c683b116b6296c468428984c2068610c80eb1e920b0436a86cf0512068417e8e9f0ade432c340855885fb427c0219328834303ac16082891e921b4c0d0821906ce45fc6db909f00860314846823285870b0c1c0838915250b0e515838513f5016e52182fd06da016c1b980eb04323f5406482c323cd0bf6521858305fa09847ea458b866a0ca452a42fd8b0609845218583048208fc1d8808b1486160c11f82fd20d6097c342858b056630dc588458b81d6089c7a086110c1a14c411290bd215237c43718e8f0815160e17e8a430b0603ac1608f630542436a2c1cf491d3e09ac86c455b810625ca17eca4305fa08fc1a585598676320217eca430ab23d2436a82fd0ab60d2a2acca4301d60b0419d85588adf01fc0408b4a8ab7089c11289250b3a354a2acc29f18e900ee4e58912806b0cb401a803b023114fe74f80430b3514f6075922d1d8a3d245d1827d1b3a306a27dc2791c2e0d5a22bcf7b08ae47521f0c4dd09f635046ad8baf1ae20f84565404f809e49c228ece732272488a28cc20d1dfd137e60c837d12690ae679982b8898f083c6b544bb9aba3aca07ccfe501f20cb2259c583098e26e224ed32500651216102911484230844102897889071e6c2c084370eb9118e376858f1f510bf600882fc88170abc11385cc87b72be443185cb1535056612f8227044a0562104c20911cd016e075805a8793230c19088d28753172439c43838d0e164c920432f8dc60aba17ec01d26210bae31f8f64810706c417589010106230a175c14b029a2a02171c3db08c612d2169c70b254d0ae61a28a12854b424c73c8272853b1054687429b869e29c214bc37900ee0e1a13bc44b26c9096612a8033236d088614d8e308383097c5808230834b3c9c122812e82b73a7c08e405b84fa0b14369805a82b309f476c414389ce1a440cc82090efa1ddc39887730fbe14a40e086c1097e171c735812d0b860562097c285050642b2077c20d0e4e3dda03bc27d06c607fc673405b84fa03bc1b481a5044a008c1208e70809319ec8b640078216415c00380431c41001e82b82a9009200f47d080eb03f607fc98e90971caa12742918891000e0aa400089f88093256c02d8001009201dc01e8fa1026a03ac08681ff25720d8c097931f093a27cc4ff8cff251a12ec6d1412f807a3e8409a81ff01d6) (q (ReplayFast.packedGroup 6 0x174403f808108e213dc7cf8edf01a60f8c144835b07be4b4c91d846c87bf1744019808107fe4c042364289872e3a1c84c41e5a3ce13dc0f240d389ee3db204dc033043a01fc089810b09d2026c27b934b0a2a06448bf82888137044c2749265043a3a7c0198081070e0e6c86e80d32616026c67e83030eb60f7c97b84ad257e3a2c25044e98216044c74f85d1006a14241cd84e88a13044c13844e9870e3034568894889cb14cc64044d19b6e042c8bf41c7838e074410144bf91ce24349518904885713c42154187a42a061c5ab889889572d54571449787362252241d22b1085107620e8534885f2c544b284e7163905f610c929a82f305f40bc9106884f3bb42558df886e30dc44d98986883f244457e8b63206a2d821f2cbab21090f860ff89e887273d9c6ec9015230a3ad45dd9338871f341c73943419a36059219fc74f20450c0e2e88f9885730c64669425b864222a210bc33f114a0d044e3419184323c7c9a581e702c23c8a0bbc5d1115e170c0248393267505760ba820d00e20572024c95f111601244bf83e112f50126024850302ee185c4b2417792be222c02483030b31057621787aa809325f44bc888b12f601240ae8965108225ec4af86e9067a083c8fe825b259e24ec11a8f6312e105764af86e91116109c3bd87e712ca202c7998970809325f44bc888b12f6257c10786e91252125c4b282b90592012418f834524da250c4a887790ef60b2c0b987250f5a1f9c4ab815d12ea05dc7738ee903220f2c1f289710bfa1104076821682bb222c4af926d0eee1f7c4b2820f0dda49947998ea1085225c426d85dd208a15dc91b861f092a250c4af897f00723e1c1c783af0d1624d44bb81a9083e36dc8fd40498dda05744ba864f254a3ea49328f331d4216442c9804919661b5c24589a282bb25944bd895f111605742bb848302ef05d410783290c9249b43bc87250f5a44b40c8415d85720b24445897b12be083c25f8951065249b40ae8779208a1d9c2eb85df02ee2b9c49d44bf92ca222c0ba895f0dd21bb4168823f12761c8488889708573257c44582b906070cd44a142b992f612fc4b2888b12be083c93687790efa1dec39287a10fce0c0c4a882b912ea05d40c8806702ba13442bb91331e6624ec410897089a341143ed85d70bea24ea0aec21d08520572181c88b12be49b43bc8767041e05cc7af830312ea1b1c7d492650aee10a482244bf9116257c10786ed063e0d14936894312a21de40b987671ebe0c0c4ba86c30d8e4994750842909b641142bb92370c3e3e1c4bf4497925225ec4be897910822594445807112be125c1a2803910ea254224bc88b12be1ba424b893b097e48144a844bf92be194449b816f12860cd40774497911601c421d895f0dd2037446586690aee0ca4241ca1d12a111ae2e18f0287c3197c235834107c22592235c20f12fa0d048d3877d0ee61de43fc86db12ca160487f903514da1424887866d12e625d44208429235a254436180ed043a492c0c08dd91ea2080c26d844d12ee065425f43eb8db61f94404925a871f420c1c787e31f210f864bc82110905063e372818e85b72c542838964858311ac8808df483930a8c759417f809205fc03d84291d3e072429f859b226a423486487d323664cba0e4ce9f009205fc03d84291bc60c7c221841b23764cba024c07b0092179422140498da61b3c8b6854900f6158c36a92510a6e183c0e480350092172c81340358116086401a41c981da03ac3a240498ac63a7c369916d0a9214dc307861124a201240bf807b039242940868ee509a20b6c8b490991c020b0216dc5631d3e45b42a485370c1e01ec0bf80490392429426892511dca137416d8e59201d0b6e8b68e9f0da61b3c2c585630a9201ec0bf80490392494499490c9237613a20e4c5370c1e184492886cf08521b4c85490bd260a1354930885109ca0f841b6849682ff01ec0bf80490a96110c2f285ce82ff3a7c2a5916b0d9e1b542f1407b9d3e08742e381c9043a110436782db0c36032403d922d02fe342c29e851282ff158c36786d51d3e010c84683ea80f7072430d80c1018e043416d821d08821b5474f807b1bc6166c705913522ba3e5c84682b10482189c6e8817e80f7072430d810d0882032416d821d1d3e010c29f92bb1a1601ec15886271ba21a22313c21d0c4e00ec3cb8e8c8c4f11c482f461b85b6087422086cf0daa3a7c8e78d0b22ba178e021868285b7072410e84410ac61b4c3678e9f0a9201242c5916d0a26178c16d90bd019e2aec30c42db821a0b6c30cd1bb0bcf2344640417f9dd604641128fa080f701ec01fd0bd02fe00fa2f1c6cf07ae0f4c60d80190916186a0e4c21d0882158c3678e9f0bc6179c289861907ae0f4c60d8019039237ec30dd01523b9186674f91bb0092411c88e88f28bcf179c2a691348bcf1b3c90c86d50d05178e10e8e9f0b8f45ac2a585c70cf6010a2e7c5630d9e1b548b583831be5172e20b84428b8f47cc9628de280c7005c03143fb8b620fec2e2c6ed088513a62748cce8b4f1a049718651268112062408ca48b4b1b44327895c8b433aac856459d93ea043c08b90f51f6111b63e98a4e81ab0504409865301aa11b22c7c33513f1162e2a490930b2d139620d83d2892f162c24b84e48b172a6439c4587a5ae3c6a032c55f00c9160e1a38c808adf) (ReplayFast.packedGroup 6 0x2ef485191b0832f24340a1890102ae239c47f8193118618a41c280c9121210b4661821d22d203a40cb82391d12109426d8ad9207e0c7c3e98045072e1c7c8dd4197a1d601047e080cd03b632520c9c9090bba243444c851102ef1614216880b1d521fb4024877f049e41020abc90d121222bc2e1814312021b6c47381770712055c48586230b020fac3fc86650d861b1c2fb86b282af086c3768193121a22bc1c489090b8617440a18197106e3ccc47f85dd02ae420c8e38df31d3e1fac0f687a108220f2c6ba4157921a0e2448485c30bba420c8e381570fd607b418f87a11d4a3ea448141978dda086c48688af071224242e185d10286240436d8213241e182413091f10eee23fc2bb86c50bae177c3ef846b0d6622dc26d84e30c3e11fc23a80f7120a48dc0d18d2524d2355a0a1c90d1212050c122883711ce065c14982610b02242c7cf8176832f09743e98197115e091441b88e70426050c484890d0db63e7c0248f0b071636fc47f8319116e03dc1cf8ea90d8a24247a781d311c10e7e48485770b0a1a1493e88988633239c4868f9f00923c2c0cb8245106e24248fe8515113109766408197915e239c122883702862434484831f252649ec3ba877b11fe1dac3f383191f3e01241c5839f04ba230c7688ed722421b1445b819711310e7e473890d1f3e01241c586ed063e050c48486410d8e3aa42bb85850cfe226430f8345097e234c1e2864912050976473890d115e0c7c18c8f9f00920e2c1228837121249ec47f92930eea1b6c461825d0aee30e42f883ff097e1f2c278868b0d4a3df466c425d91ce243418f83191f3e01241c58245106e242494987750ed61de43a3927b11fe084c0a18ea90f2a1b1445b81971132061c12e4197868a3d3c469819711c101ae03580db0cd10c6612288371212239c949877b0fce1de43fc8143121a242c2c08bb10d8e199c461424591ce24242a5844111fe17740a1853d063201247cf890b141e2ec448187ed0fce1dfc1cf831f1a3a22ec9a88244863314f4484854b088223fc2ee8143121a1b6c1048f0b1d521dd42bb858112161bb416b8ea1120a136c34883190f96187c2a8c6410cfd152e0a18cc28a7b2434288c3851185050e21488e702863e2402441438852242421d883724ca242c10e8471121a3c2c1c58143120a13c428840838092022c041453588762c1228ac43b0ef61f9c3ba8e150efa1c6437485df1cde3eac7a287808a270b5498c42458856241448686911e1608f402488d31f123d9c9319101048e091480c4343868635da041c0831809143619c8c808a1723241ec45098b4a19fa0f3cc1903ce0122253ca271442287c50684a7115d132e20a8443099636d4286850b10e24bca19bca0112420cdc46644d182221342274c11d21360f8a26fcaab15ca0c8453c44ad90b610dc42e43c995ee10ec43143a98e720ea41e444799e42437c20244498892367a1a0cd8b05a10c0e1a08fa285731bb497341ef83de2b343b482b9060511b6142836487ff42cc2f285e924a10f7e045821906590ebe109831887471b5c731858d0d050e5e3428e63248a110c52d8fa90dda458a0bcc17924e50df63288ef086ef18c47d68dd486b705d4844409585da02521a4c349066a28321a4ca250f82283218cc6df07460eba189ce4b209e2492182c03300fe1e92181c8df15aa1d7c56942b98a061cb44274197832e3daa144c4291d9e476a101ce0b1d21079641e807510d5075686c928682fb01148da41238c1e4842084c7011001034e5d280b98a9a282204dc47123a6395c44e4053927e28e200ac09b0ba200548718cd2802b026c87380350ba200cc03380b90212086400a8c8721c2048c2aa90bb217e014c21b9109166e10a48608175168d005608485d121ce026c05c80d3072e00cc01a807f010205f418c81d5085218b42a880ed002a23420eac8c3065207540198cc708863ac452b8a95127e28d48e3417d80663c940408335064205f4214844313ea234c6e086551d5a136c5a783f90bfd05f62aa803300fe0204663862d11e603b400a805311d5042605c809b21ce17441cd80d398ea326c2aa8335063102e604d83810ba20ae204dc0350ba20ddc04d88af0ade0ae204dd0e7006a17444fe8a1111660cd451686e906ee00cc03391ff126a3c945178123070a3464779816f13e9014e0338437235e242455b8b59071221d201ad0e7006600d4040805307863e7c8ca405380a645ec0198e9f0ba201fc04d87d30dda0dbc8d88a1d11a1026e64392cd1d2e3482029c509006b0e6c1c380330102087401a809b181a014c024409ba0da375c0b1813103fe03ac514405387360e1c2e88053029624340bb890880a70c6464d4035806608742e8807f0102026c01a838707360df449a805303fa07fc9648c0d115e052c4fc4053806a026c2e8839b06fa0e1c181917b00663a7c0408053060a4ac41f19181181a02e426f834909e234bc98083fe80a7007404d85d1006a0e6c1be83871d3e014c0878ad11449014e01a839b070e0c0c04d917b043a3a7c019808104064bac3ad8d2e806b026c8bd80331d3e087403f80811e4a09c408789f503ca0e5c06980351e7605f4212850b00a602ac1f18dbd037a4bac8c88e630c7222ec23c8d0c80a70d24144805306260422069c21d013600cc7928271021e07941cb834f22f6))) (q (ReplayFast.packedGroup 6 0x17442d582ab06ca0ffc24c920d26290ffe91a92bc87f3153c724803304ce0a8c04081130ca236f49aa86110b390fbe8bf916087d701047e043e987d2221c190888487d30cd4191894c85872d7c7f482c287cf234421b88ea87bf0ea4301811e878b1644338867705fa16cc1c143c3911a05340a88946819b033402b439f8fc237221cbc0411bad0bf633d8202858716dc45d42b58bba384475f42a78a92114a13cc267190108de49f81eb1f1a3cb41a541eb84863d8a0e7c2a722a9063e379878f031e408c3aa8b7c831f32bc7ec8c4882ab157c0aa412ba17a3ce208fc0af15de0bf46404057962202bc5a2805710da2d045778a81066a055a02bcb4115de1ba40e7803b015e177c1078057063e0e943be877b0f421f9c540812b046e047c064917b166610b40728ea50bc241145d88b3b07960f9c5a181eb0f7504ae57780af041e2d043748057063e0e943bc8725025601242ad818f068a1214559418f95de02bc1078b410dd2015c18f83a50ef21fe40958b430cd6063c30f80670085047e57780af041e2d043748057063e0e943bd87e70076177c0e7852f072e466c214858124ca2d0a02bcaef00ae0b0c02b8b41073e10b4599842915de39a4940405796820e7c2168b3301da10a457780af041e00ec2ef81cf043a04ac75b87751c2a09e477a83c5023e20541e1823500ae03048d182b5040a09d422b427984f207cc57780af041e2d0475b877b0fce0e7c01d85df150214bc8cd83ef0f7509e609581cf073e2d042168b3300762bbc057820f1d6e1dd470a8279046a0f1400a8814878b03b4214821d1dea047c40a83c30182081474f8db712823dbc1d4439f8076073c6618441166608dc07281cf198611045998aef015e083c01d8b411d6e1e543be85770b021e845a18ea51f522cea1cbca1f15de02bc1078b410076177c5a2852f0712471a1c8d26f015d073e0578aef05fa2cfc2cc81cf1bc90e2e21a8892825727445888aad006301d4057400580621c8c0958c6f07161c8c002847120ed0e2e3918005028a46fa1bac8d118e90dbe6fa8813220234fa1a9c21903fe039c074935903c10cc61c98346832b47045c241758c9618720b7c16f087210ec48d416f907610dc41c4139a1ea46444f740639ea609fc2d0406188520a8c76283cb00c222844e18999041e018c220821d1756277c4d780e50bc21e8c39a819511924afa031c2a31d8a01844e188a108520c344f586eb219e1ef43d6806321da3202031c8a1079644044f3817509521904031850a80c300cc21482a31d8a0c341e585bd015e05bc4c885df0662270437390cf0f7e1ee4259879d137a03b46ed9273068207e40308138866302bc22083311756269a0b7c5bd05463b140b74139827232aa198c4291f7e16f422089930662276c7d488c907a505be1e580af041e10a4186816f0882264c5d589850bf505be21480af02de083c4cb85df113e17ea0b7c20f1e0a37fc7d985991d361ef44ed83290d8e1eb44c79273220205bc254899486333a743668ebb23a2465c95f84b683830704007901e861f1a4c6b0420b951a25145478a930d221b7410543098b6a484217dd23300450b4e8bc8032859726ac68e428980020a2213dc00b04c30324189425d975a2e7a127c01d226109161f485888287050c72542398d3a4b42104c3911ee9013612b804c840b134401941ed8d3a11b2031c00f00c504de24681368347081410441238926048a0cbc5b50a6d03d618784ae811f023c07a41938dda0dba0c8cc1d04b105ee0bd8191086e44120c8c4ed02f7065c0e785030c5a03b40c984db0852068c10c823907f205ec91e86d309ea07b44a7812082f7140c316842909b6064c0cb80ed0472073c10c81a310e206441fc935902f607b42108dc308ce117c82b84a28473108c3698ec083db4d2c11c417ba23203b40bd83090471073e2818193032e073c0d181ec8473086494e8e2883db18b488c84291cd210a400a8f28839f012488b84eb0999065e281886e8327140c0e784371cc105de0fc82011f61055e21d8071104e07cc07741498906214c4cf414385524adc81940af815e239c03589070a7a3ac2057c06b120e242421b88f280db187c36d85770aa230e2035c06b11e50006000811c80d7242448686db1032050c48081570526239c0bb88370876084c0578193032e22dc2ef88c3070a18a48f687951dc247c43bc877d0eea14542c087630e32385418f890b0f0238f4035834500da1c3416988d302920bea0cbc19302ee242441b843b198611144738157121a24fc7a78e2d11a6238413a837522ee1dd43b583530596230a0c9c177121220dc21d8cc3088a239c109890d0db622640c3858523fa22dc7b1823506724342057c177121220dc21d8cc3088a239c0ab8143120224341c584ef121210ec785877d1b8a02bc3bb87df0db6064c35a88c28327243478587751c2a0e2c484843b0526205c40c86c50d261a3c3468ed11d5223842e085791e9e1cec45b875104f638f20bbc14302ee11048bd88151dfa3a7c978417791ce050c480890d121223fc2ee842d1986064c02484ef1e160e2c3bb81771d521f7c44c85770b02242c376819703a747ec6f491b8832f0874040810f00fe3cec0b591eb0c3e397c34592f32361064e48488ff085a330c47381431202064c0cb80811d3e043c79d83df23d6) (q (ReplayFast.packedGroup 6 0x2fe03a80a1085215dc17e80450942051405b834d1f3e08748f984db063e02842208429015e03cc02481a3017e2bdc804818c817f29042fe90450fca26ec5788725153d01d602b80a1088200d421480bf0aee0bf4022924304ba02bc05b8075089e273c1e689d2816f02bc05b89c8817f0d3437680a108820c2440340b7947a2b8c58c85df2515028601d821d006a473a01dc0a1007602dc0638b9a8143028470e803b806a02fc8dc8b19016e09840578049016e0c4c01a80bf23722b8c01a80bf2372110458781170dd2028401d8035017e46e405684290bba4a2c5ca82d7085e03160e18a748077031c08b8259046a00d405f91b9016e0c7c05084411dfa10cc062803b163e2b9407284fa822f00d405f91b901422722062cfb523d502fe05b831f01421104916825913b202fc0648125022e220444d80c506ad049622080a1245a09644dd411788820284916825913b202dc18f926d139e03163bd87e708521104050922d04b202fc06380c125d600d44ec89c90bba2ec44ed86ed018a47ec3fe848f1ac9031622080a1245a096401a81d3139102fe220922d04b202dc13380a1021a087408b80c5017e0a2c97581cb1f0a0dc464d4117888248b412c80a1006a27247c583d70a461ff48fd40b7814208bc05b411394b617aa05bc113022e15dc97780350882028408981170aee04945ba86ed0cbe03ec63b804d185200f48628e6321b2287405b82a111c64d02092c125237228744d441259f521bb47319162822f334408980a1088200d40228127022e46ec01a84410142044c093807b0dda26a491890c50ac242440bc4117888200d421480fb190e46cc63b8543022e02bc5878ae3024a2c62093d243054e0f1a089d35d014300d408980a11812049c05084d8824f00d40898045014209542208273245a3f44723904f0a7203ec52d8127022e0ae487b412791a24b34643411796ea42dc63b4113862602860868441006a032406080c70142010c17e8faf022644ec1548227022e1bb434d803501f611c48fd8acb08b5045e1a58dc10759044e06380a1006a21e402140a18192110401a8045014209cc15082a9245a296c0898a1d0dda398c86c88d120d2049a089c273245a296c28240a1819e01ec01a8045018e0304064810d0882423499482b3055a028400c83e5022640cc1d98239022e490c8b881fd06c60da43658f16822f43ec2ea91d906de1b2c1b24113806a4ca406493148143031c06080c9043a3bac05092b322fe414c79b81132376369a089cd3306e9043e6e4872f1a2d0236176808c81eb1d343cf8e3681570bbc60c80791295029e1f388d6814b44049b340a1818e205410e8cab0baa3e3c0c14081a0860bcc1738be2806b00cc01a8925010200d474f86848103012c040834b21e602060898015014200d40198081021e045c05382ab04d6011411380ab069e0e5405287488157440408980a100660204651829d022e043c8298db7006a3a7c07a85b70a620ff423780aa81eb00cc08b810f20a636dc880829d006a3a7c40980aba33e46c417f8b26814f00cc08980a10102043c08b82af0816099c68d85530b56414c70292e905c102860508014814b11c40b591ea814300d40198e9f0142249434240a18fa6030c01a80330102043c08b80a108e20cb48f540a1806a00cc087811700ae1e5c6db828305e20a7c1358c74813b12846098056806b00d40198557009609ac1618c80806b00cc0878117006a2ef4053807f1d3e02741a2910d21b228746db80a9014206041ec8e1a813b043c08b8daf006a35bc0198081065a2ef4053807f02263a7c00a826b0096155c908829f21b23d243078f01241a029427f81e6806b00cc74f8633013a1bb401a918704d61a1a01ac033013a00d47cf80a725be01fc74f852b16120a1480c8a1d07320de407a8374813b18c431980a71d3e267486c809d136202ac92840f587320de469740ab806601fc04080151c360a1c17d8fd2813b02ac74f899d1cc6436431880a700660fe403f80810226043c08b852b01ea04e40f580151bde06f40ea829f073602741418fb106810e6e1f78022837b00cc96f8e9f048e15cc8d888d082733a7c81b804b250d03d674f899d21b2029c01992331b6e02a407a85731c3503d674f81bc8157267464040a7814e35bc0198081021e045c1968bbd25be00541358227009648448c383170c1e0f7a053c0331d3e03d4919864f1b6e02ac05383fb13ea49440c081391f3e012c0dec9bf088504e601983f902263a7c2088631073238e41358e62815700cc6db80810226043c08b83e3015606f487a8c15096a0e6424581e681eb11c401983f925be020408983ff01ea06c479289f5027236f413583a9169104e60198f2513ea01fc089810f022e3a7c75c813924a20e6c1da8d3d084210121cdc345048e075209cc0331e4a27d475c81391a7a19441fd413980663c944fa92df010210a474f8dc1075246c499740f58c6218cc019807f0102044c08781171d3e04e41a2910d0ca243647318db708460e641cd90f5035245f44fa80f51d7215d41fd853688470fe40898410827300cc135803307f2044c08781171d3e398c09c839908230abc00a43ff80660fe4089810f022e3a7c7cf8035055e09ac1cc8e63143a04e21fcce450a9e0a8c019807f0102044c087811707f236bc68d90070b9a) (ReplayFast.packedGroup 6 0x3561488b390359028600e902d015206340bc816d006a42a405081e901aa0c1c12481b681ab00d40c6801d015240b4050853303d214b40bc816d217a011401d842903ae459418e829106be03547d240a18a5a05e401a816d2152064459c80a103ae06de14881ad8d3e1b8c0d640a1808a26140368293006a03ec2b4856d04963b541cc83791c5606dc050419182f200d40b690bd00c24cb418d903d04920a441ac80aa8227011401a8a5a81ab050480b831f1bee03548e9892b1c5e096200ec06d031a14b40b68061055e0e6400e90df22de3e940a08b390d3e05e401a90bd032218dc08981bd868a2fe2089c6370c7a011401d8035085208c4008840306ee3eb420a8a5b02263df488e809883233e942968045006a00fc118801108060a341c7403f80862fe200ec18d02f21014838801d0a5a026a00ec179080a41c400e818d0a5a00ec31e819108de00fc1e884428323011424f418d82f20184036816d006a42a429b818d0c1e41d48168e5d055d06360bc806100da05b429b8035215201140c6845d205a0abc1cc9323114e40f4251418d82f205b4045806100da14dc1f980352152011401d8429031a06f415783992646229c923847709ba082c0c88c82837b01840368537031a022c14f80aa831b00d4854806d00c20c7c021818d053e04641bc869905aa0d9a08cc08b007610a408c8c0c831b0abc289839882f300d40b690a9008a00ec214852b0a4a14c40bc831f031a16c42dc86ef0cf219f425d80431bee08c4715800f1b86474c89382591255063629885250a5601b401a90a9008a00ec81581bd1e560bc40e1916906a635bc0c641c3873234420bfc06d006a05fa0dec035215201b4292852b205614c401d8429037a41740bfc07502fd06f605785311e860db41ca916f009206be59e8a67150905e60b6853100da05e401a90a91e563d0c8b781388137011404d84a500ad064666c82f317e505e6298852500da14ac030816d006a42a40228179055e0e6410c916903c20d4c90883eb20ea063604d805682f314c4292806d02f2071401a816d215200ec14385b91e1e135c178829f249e34420bcc5251c5614940b6806d006a01d4118817902ff0e640f341798026003c29885250a5600d40b690a9217a01b41428f2b09763d5c16f416d80da0aa403680c9257904661a1811882d714c4295806d01920454086803b1fae12bc12981ed035e110c1fb8d46823304646c99086827f19446ed403f896e01b401a803e8277320475e8a5b21ed04e688e80ae825731dc5ba8c871e9a310a093c03509c904661e181de80db00ec03681270256195418f803b085202bc1d486b706721f4c8718af70ca22e847d98119147104ae03680af066a2a2c036803b0caa049c1c484291d61049e057806d0b1e2832036c06d007610a4997406d807600d403690bd22a207ec10c91e5112901b6093803b00da02bc1a48a2280db049c0308313190e438c1c0806c824f00ec2148da08233018401a80eb1ea605b45d984e1023104962658a5a822f00ac1de40e585fa010a030c5d100c2039429582ce81cb01842a3817f039229ec13380351fa242f455d80bb21520aac151914106f2099c070c3a919e101867e88045006a038403091fb0bd5018605d80e100c2099c7618acb18e901862e882a304ce011401a8b8d03220182070c279006a0a8c96c85d104ce0aac1398553215242f401d80e111a243dc12385cd24c245042d485ad102647a470d40e18ba200d405d90a90546011407082670aa60aac139824722823d1a070c03505464b641338273008a4c0a030c267008a00d40308b8c817f086401d91508177086401d803522a1028667a8b8b17ae33ac001cea7000501b601d842900d9026647e888911ca4a0c47b407b815e052c0244075843245a406481ff03c101b69a18293064900ee01d803521520874220806d01c201148dd807a80db110401a807500da01ec1398045127101d603a806d008a11044c28bab00f600d48dd407b80da2b8c04c8c8080eb3204036c03500da010c17e803b043a110403a807b092a028408b8a5a814310a422080a100da00d4021861f00ea095418f80af162620a44158a3d161e2b8c58c820f24da190c2ef80e50bf61de43be8b1b208a14ec3b387a1068a103c2f08aa714ea168c2ae8f5f059a3f7203dc04305fa08748f98ea10d9618e47458fe907a6436c854907306a6135c8dc873280eb01d401a806d008611041a5914f267101d601a806d0086028401d821d08821bb433991f300ea1b5c03d848b1836494a03dc5ef0d3501d602186ed043a47cc339812b09161314381869a80db028410e8441069a01b403a807b1c5e0d1c9018f6701760d840704075869a08748f9806d0dda48dc337848b066101b610e834d23e6028401a807500da01ec17e8e2f0cea131494a8e27003204ec76380b7863a07a2036c441043a0d3437691f300ea049405080bf09b60c7c01a842914b602bc07980b7139228f45878ae316322c4c58e857f0bbe0394107926d0af617ec3be877521c21e8470a806d081e0adc18783ab0d1a191c3e54125a2c64bdc09f9294817f12245c9851c80eb08741a691f3017e01d424a880680eb049405f834d00ea0b5c7cf80a1088200d4057804914b628f45878ae316262c7458a80e507b9049601d821d088200d408bd0a925ed)))) (q (q (ReplayFast.packedGroup 6 0xc08e40179986000e00b8023007619c4327856500061b44366806d008a00d401f819f07b245a441a809c807f005c011803b0cea194402280350c3100ee01180170daa00d436693210a664652011c0170daa1b440368061007e013403a8083012a008c01d8ed5035201040b18e2b026604c489585250dc6458204ac0ab010700fc00b86d50d9a182c98480a9027d01d601f80170daa1b3403a93090aae19444e6407580da013481e803f002e1b543668061008a00d407d8bd5007619440f48985244a3b542d391c518ee2dd412c8b668077013401f8003008a00ec01a834d1a3a301404191c5191231dc63f84a3187a1e0c3d38d5f08a9013601a806d019202fa01fc0170da21b340368045006a00fc0218491054a013410c80c922d23f5485480e911223a04066404d813200d400b803f00861244022804d00ea025463b4099806a005c36886cd007e010c152849100da089c30a8311071a07147f14095806a005c36886cd007e010c152806d044e1b5404a836d06f20a5c6f081ed06ca3fcc8544095802e01b401f80350922010c02680750132301402280031036018405b82a919f233dc5c58ce119ea0fb404a40b7802e1b4401a90a90dc631d204cc01700da0894113803f006a124436886cd00860a940268075207a058c09986e305b24cda03ac0350086011406688ba809b00d401f80430d0900fe0368227002e1b543668045007600d4214860b261202a40e286510c9a09cc1298fd701d2296c8b488d1013220d488e4003807e01b400180c9002e184c36a86d10d9a0aa41508e4d009a008c834814306ca196c713404d802e1b54036800305423acc30982a900ea013408681151f1e030406480c70da21b340308035054a0e34139822706ca4b9429b84cf0b7501d601f800300da005c2b2918f044e1652026c03f002e1b543668035261214ca01fc0170d9a00d401f86730cea1af201fc0170daa01b400180c7021a04547c7804d05d61b3432790b50c26342432880c9072e1b440308045006a0aa41508227230e16ec01f816b04e5013600b80030d9a194432f86d1008a00d407d8347130a01d49a08c2918ee2dd4026918f190901d6001806d0192005c36a8ed5036d000e00b86130daa01b401a800301d63f5476a82c51e920e641bc82810ae214dc2ab8227004619440f4900080470de41cc80350a66347463a4003816e000c68e80228007000c01a80b70a6601d403690a9002e184c36886cd008a09cc15282270a6e02ec066c65b027502ee11a806d008a00ec01a84290cba37d445d88911e562e3410c81ee816f01d400180ab806a005c32881e90d0901d600b80750ca219d46ed801700ea19446fa867500da00d485486130a2e3cac05d839906f2038203ac061000600d4299935d002e01b485490bd0c261b5402280231176196c131854d062a444c1608e27102608e47a1916f14e5008e0938003802e184c00186711d21000e01a80170c264844249806d091601d401190a900c201140548003015626143288d1c81571b5436886cd054a4c242ab86511362439419740a98ce63932001c035002e184c9088493091601b4149804501f6301463b8bc516ea321464181b90005005e01a816d017e005a050c52d0ad2412201fcdd514e500761cc83791819005e214803b002e007426d8039009202bc34b8a84803b005c02088bf207a022c24c9071003a132430e803b09fa20d40b68035217a110c01f83f701420c7c19385170d090286640804120e220d40458017093200fc00e803b0b9613240228035085238bc0928ac081370e6464a403f806a00fa00ec06d0082005c0458471117e05b41498061008a00ec07d8039105a322c64d8bc71c4a323a00bc16d00da0a4c0308045007603ec00b801d00460104045816308e2069c59e8cbf194e335c7128bcc8047012401c80af007610a40bf85ff035d007603680352152011410c916903c20d4c1f580cc802f05e4036816d006a42a485e8017043245a488c81e1249e2e740738353080e010401183eb08ca484465e801d007f14cc2c390f2803b484437e85171b75005e0bc803502da42a485e806d00c2011400e85230a4e00fc050854d01520abc1cc834f0156026c94b92e31d660dac81e8017080a2ce418d830d022617ac6008a4e802f005c7ab8e38813700d401f81e902da42a40bc801d014202a40368061055e0e6411485270076110c80984170136101423c930d02822c0499e409ba0e203c404d40ab806a02aa054c01d007e028401a80a9015714cc9ae40a9803a153401f86fd00da0a7c816801d0a9a00fc050803502da42a485e804509aa02a47118379102602ac7a48e5314b617ac9428118815700d415e80b7252d02a6816803502da42a426a806d053e02a400e854d007e02840bc8061008a00ec21491611bea035481e8061060e02aa06ac25903762ea40ec40a1844e01b201fc557003b05e40b6818d003a02a4816803f014203540c88b39130a06b40dbc399266d06b601a90a90359064601a816d217a01b418d85690ae6044c14f8acb0bd631d206ac52d0c7a11c431b902d015201b401a804501f60bf433c834701aa096414f81bb08b503562b682491bf20a42050c52d0c6e05e401a816d215242f403681c5037a035201fc01d205a02a40c6852d02f200d40b690a9217a01b405081c5007e) (q (ReplayFast.packedGroup 6 0x31e00080d0818b000441d40c38002215a060c001108902fe000884c8147000441e409d8002212a044c00110cd0216000887a80ff0004434407d8002215203bc0011091017e000885e8087000443f403b8002216201ac00110f900be00084448047000443040178002218a00ac00110c9001e000887280071124000c0230006492c0008023000e13dc279801700063a74366803b0e060f0404e40018046001c27b805f043200bc1338015000604740648001094d008e0018015023a001c10c80c9017d005e03e8007805e005401180070086039403b801701122d440578211002a00bc00380430c3e0c7c03f8b5315ea400c2c0803480ff00bc00a800701ca010c01186330ffa027200bc089005e0c7c00b817b110501de6cc809c800f00bc0118097092e001c061802f068e028c12c830700fe01dc1bc8085006901fe05182590112000c18680c1245e01fa061c023005e0bf47d7809c818300bc00a86bc817f00bc1338017002a000c14440a3811200bc18f8d12813b00540018d7f006902260018089249500d601a8b1881130054001811d0076022401a802f002a000c6bf8e830086201a044c0150006008c0448b19007644a2044c023015a13c40248af716b2338c5a64085802a000c5cb403b805e000c17e92650a7d00d6044802f063e005c57186e9006a2c7404285f3259a00ec057805f009249b458d91430ef2015c3fc842b225e2c4a042c089002a20540448ae3006a017c057820f005e0c7c00a8003161e17747518085142a0e245ca80430c3e3fbc04e40858006499401d8049015e087400a800316362e548a18ef500ae0484278880e807700540018a88806b2b8c3748089043a00bc18f8003010a2c7405180af162a2c3c107926d0d2217743be87750eee3a8c3e58e150fbe02fc50a803b019200d205fc38908d645d426d866125da2c6a01acb15043a00bc13380150006046c75d80e7080233bc7b9803509b60d4c93440a3a1c24b340428ae3005e0c7c00a8003015e2c3c936877d0eea3854544803b8ee61cc458a8691015e083c415802f063e005c00a80fb085e01245658e0919c6066428381bf081a02b4016812d03ea00ec0b88706810b0214044409d8d724102044c0170c5a000c00a811d01da005400190af002e46bc58b86e7015a005c057817b018a012203ec003002a01f2017c007190200bc00a8003017e086404480af0ba200046944089817e086404e8c810112005400187d3014619440768e29174244349a540bf992a00bc1c3409da18a00be04e8045005d028e00b80e30861027604480171632008c05680c911e625948d786e9162e05ec0624089808a0054001811d0112005c00a809d017e2e4458c8007002e321463a85f3190e028c49940bf813a022410e8017002a000c07d8e1d09b2174440a8edb18ee2dd46438255187e2ee204ec0150006027406080d3017d030604e8089043a02fc00a80031c3a16445cc40bf80064bc404ec08921ee027482782b911a102260019265002a000c08e8293055a0324150802f21ee001c00a8c7512b204aa042c0151029016605f8015006e021402c808904de01148d840bf809600546a680371bbe02fc1be85e6817f00546a6850481330a7c04c40bb8a5614c41ec8276816f0e9c6e58c58816b181c3e540ab841a2392054c0030895029e154800701a2001c82b82a900161d6c0ee91d314b2047a03fc62d002d001e00a8003023a01fc1548007002a000c9a4407f800600541344061876223a454e832314d500be00a80032369008e01180158066095403f80a9002a005c1498e9f01f6030c182804b00c231dc6428bc5128230a4693802f007e029c62182a3190d01861828003018600cc03f8ec91d3e01848d188d124ea43da03fc015002e3a7c088810b129e030410280c305520c140258eeb093a414c03f40a98152005406082051f5e253c00b8e9f05520c140258eeb093a3dbc03fc3a912822f9453a4061809600cc03f80031d92005c9338061117502a60018017015618b493292df1d3e4bc487b80a8815745ec74f800325be4bc4764801711e646bc05490f706522a9c32882d281530c1464040a78be6091204ec0030a9a391c0ad4005800a1e32013c0910a86009c3fa4099851e08ca04bc03d1735025612f81c081073d8c22440759b2a03e2036c4ad087210ec5614019803248cc1ec406785e2006c01c406385be3c2478c4061814e45ec0c9404d844a089c11f8062807f00bc8374035806a2b8c00b804d007e2c5a026c003006a2b8c057820f16323adc3ba8e1522f62c3c030820101d628f478a8275009a019c47c84e900be2c6c7018b131d3a492c13886cd05c5017e0019264809b000c01a917b161e2b8c057820f16323adc3ba8e1500c203ac51e8ccd046a3c5413a820103fe087400b87790ff2013496e8b1324ca2b8c58c86e9015e000c58d90f7225e190c2f98b950c3e249402f404d800600d48bd8b0f15c602bc1078b191d6e1dd470a806101d628f466682351e2a03a4100804d0efa1e843bc87a924ca43dc001926516362c3c10e80af01f63a74925818306321b3c26d8b1d089a148c7fd863507962f54209809700da015c8e58623090e02d45ee406d9f1213c416d406180064602026c00302b500fe0bd88ce8077000c2048f150c5a44dc51e40358006056c00192f08047) (ReplayFast.packedGroup 6 0x130c649803d013e008c1a88adc807b00f4623409f813e319a011cca5007a008c1a8809f98da11ec5f1402387e602b4011403d989a11ec5f0402395b6008c07a810515ae38b451b401b807a0aa406b82a120ee007c04f801b15c1027e1b9903309fe339201ec00b007a012e8358480807b035c74182a90542012c01e91fb20ee046201ec0d7007a0aa40058b9b223a2a8c04f8c948097155c4ce804b006632041378b21018e436445d8f310c76021a06bc05720d6002c8f540d58832039a063d213242102c606d810680eb074403a401380260342037c5e50b75014e0578017802e003403789ba801b014c57c8afb0db20034578800115ee01ac57180e5141e1604576893f01c5014e5718017015e03c40298a9b016228e406e85190e2a1c941d48f808163000400b800d15e202bc0ae8aed00e202c406386ed0bda1b441218e2d074609945c040c7802e003457880af02ba2bb40588ebd048217b407b800115ee01c457d86ed0dae192c0638a0d1e82164c8d880ed1701031e14985c30ba2334a058c017001a2bc4057815d058d014e00b800d15e202bc0ae8aed00a619441a28017000202bc07980f115ee1bb406e85df0a321c643f58a530bf9003600680011bb211340588049015e031c02b842b14d22bcc57d82090e56464a063c127016300340c08001043602c43768f9f1f3a23b479c8e99230a49841a28392816302c49ad8b5c81632be400080af002e3e2457b8429016234740928ae281630004006818108b213dc10d80e5047e4d44548833b24120f8406381e2801b2b8c54d8001016201ac0b98017001a28e406e80d51f3e23b402b8429023e054453440d5801a0392058c0df00922bcc0cc89ad002e003451c80dd0279003654d8001002e2bdc00686ed15f20e44571400d81aa04ac57b8a9b002e2b8c006811b15c603c45798cc3005e02c4665400d80022b8c07880d515e600340968af71536005c6fd821b00d62bec02b820d24de01c428c869109c62be41c580d703e213043278f9d11da2bb43d985ed0282132c25840d58002035474c804881ab000421580570362049a006c00d01aa2bcc06fc001085604ea06ac0d5001a012400b8aed01be12e40cc89ad009204f654d8a6900721cdc05740d5801a0fcc0958af71536005c57180d502370e4457c40d5800237342f6804903462bec07980b115e610ac213805715920dec53440b18002005c57d85ed0c9e1b5c02481a315ee12e42738f5b141a3d3c7b18e2d1592390413a828102363d6494c8237210d00361f98001025604b457b8a9b1046005c0d88dfb043601ac57d805701aa10242f68dcf02822b8c21487b30fca49bc038851902062be40f880db01b23e7474c84db15e62eec6f5922108a204f484185f9016217642ed857d001904f64118825141a1be401282ea81ab005c000806b025a2bb406a80df0a322b8a096c7190fd61c5c388871502562a6c000801715ee04b402b806b15f603cc1068173027a1a4409f83f302822bb406a80df0bba1bfc2fe9083047a066c2bb8a0d15f22b240ac8fa8828305cc3c987250002005c6e68dcf15c60f2c214926f00e20fc47bb8af90aee0c7c7d4413f95f61a442718017041a03cc57b87130fbe1c443d7879d0e2a1c943a68695097a2bb45648f4f15c6283492b90e308fa1ac209ec001027a01ac57b8a9b002e2bcc2798ae324de3e7457c413d825a04ee0938056825b04ec02480af000210ac57987131c2604b457d413b80022bdc54d80171f3e01ac57c926f15c504b61048a68825726142c1402d829a06140a5802d0dfd049e0248a6902a611c44b541258b021b8409287ed0ffe482c5d841258e361ca428c81f31eed0176100805c8157084c05540138026093a090c26719a5019612b8064823f08340c5408d8a820232047c1350ded00b6016808e823b0bf41bf405d80ba107208dc64f08c5045600d888e81f70cd40da40878cb20c5a033cfe51f3e20d2014c001010e099c08d80290a8e03ec7d183c70c9619342d781150556019c64a4115808a04540148e9f04ce4c7c797911d001e4d9c460411b87ea00a208ac26701f6174404382ab008d00a604382670d0a3fe404382670d0a03ec02c804523f6011c81d8028810f391468d816504ce021c08d8112810f00042a7918b1f4e094491c86ed010e17342d58d1b02ca3e7c72488c9022a03ec133824d04b206ec08e81f703f2073c1658c74823b099c06483bb0596320208dc54f1f4e045496385d11a36059407d907f0556011452d8119898e325208ac2670002346c7228165143903ee0008267023203ec50e83551a36011408d881305c2417460981148237174415588c90aa6046407d8267143a0d541518ab1207a419a08ccd1b02320aac2a982df05ba04f47a185cc8233174c7714115a27e156207dc26707ea194418140d1808205a201dc0d101f60cd4191803a82270164139411184b2329466883b7186504363068c1e82170aec7a040c7818e01140ee827b0902296402b40c78552031a000c00118a102ee00080ba810700040414075800201d207dc001106503e6000814881e300041e440ed800243a2075c00102dd01b6000806c81d300040f240e780023bea072c0010955038e00083da81c30004223400b8002002a06ac0010d7d034e000818681a3000441840cd80020e72064c0010f89))) (q (q (ReplayFast.packedGroup 6 0x3e7c003896d1d6e27644e48057103a207c21d805e800f0194003801993ba276406080190876272200cc00500a602bc10780c10376262c024881f103a276475b877d0e621de43b1877500e200646e2803700d203f401685291a2e27544da827d21be00bc19c82c905ed00de02980af041e01ac06089d91d6e1df438c80650dd2041c0f88037040d006602980af041e03040dd804913b23adc3be87190ef21c940328aff09ce015c4ea842b13a62724069810303720062038c1bb13b202bc060801701ba014c1078eb70efa1c644e4843b0a3101ae06089d9015e276c0298a6d1391019601780af00a60cd402989d9018208544eb406399a22e04652825f022e01946194019841a01c488f40178032005a012c0a91f89006600c8a47017e020451e80251489017e3be87190ef21c94109805f00c6055a012c06b148e02fc37480710049020621d8a3c804b00bc19a802480c706240a3814f020e040c0588062802f005c45a400f808a003a03ec00f005d01ee2b28177014101b6075832300d9015664a8055199d01de5128a0b11624224456407399422de45e48c9f0b46024c19f406381b21be202fc20d0476495a01fca03115500e610d80c8805f29a4545805f13422a1c01c802f146500e601c807c805f29d403e8a87007e330c057802f127e17240ab405f950e017c01f807d0dd2095407c866903e602bc0778a7480bf0cf405740558d5e334a028c27d004d00fe0af807c807302bc10680dd0bbe29a43748a7500e210ec6f686691dee232c18f82350aee044c4d04037a5f23e7c861402780160aba011c6e320f60e62010cd4f112e32a2002d02f0042001401180971901008e66990e100b2001484a91fa804340bc669831f0042008c8ce86850339008e0028293209d00862398005852600dc0029047004e2fc2002c293006e4c7c14980371aa2486488e8bcb190233545f88c0f205e011401082f3194a47ac0118005077d00de1498bcb007240bc6698299189e00fc01b90e720b602646408685233e33546988c6e80870b94637403fa05e334c149875b23f6438201ccbcb1b0a325466982950546313a01ac25f00ca2f7a013c293028a48646a88138804702cc011902f19a5008e05185c30189000e71680028033140c00040158016392a003c0190046001c0218b6d161a2cc43748071087600945b68043166210ec038831f067a0ca44ed8ac5002a2d8c49f8a4d0bbe232c77b8577046a044a00acb6d008610ec038820d02ba224c5b5871126a2440470a8d551499001e0118019000e2c2c00a8aeb155249bc21d8a3b154a049418f821726a224fc20f815d1605009610783a50ef21c940d04007800e2d640118a6d1639008e4788019066e247c47e80a311e2006429a89208033006447e8aeb1f3e2ca458c8a7d02a2008c595864f17e201041f58c168047054419a835a80333e7c0128019123201c40424019804a0064013831f068a02bc0388023002a00d402f815118b9009e640802500d601c400a83350185009602c8b80804729a40618a9714ba05cc077401980662c7400c8033114a418403b4019970201cc074400999a6150c661817d0be606545e7812900121ec2006c99d001a008c045849b237600646d3809a8033008c4ce82fd001a46ec5658557008221e441a903d02c641ec64a81310dc60eb436992870219003600080231d260384091808b0082058c099849920e2051430f831f0032134c02480f3001a02bc01c80cd0ef21d8c07d8a8b22462a0a00cc0230116126400c8e8b0a1e15ac7be865f0a5620d44a990470526048c0208879133a0bf42048415035600e402a91fb1e960d3c1ae842f0ff50066011808b0082155c0b1813110f200641d64023804605842498499093611c413d81b105fa099c4ce88790aae09640008f9f04363a2c1a583ad060237640fe8dad22964c1c8dc8cd30fe2009402887430f164274652402596f632dc0848c9e804718e40008f9d03b632541788557166a340200fc9f104b5006e00d8be0801f3a7c03182c9001e0bbc053801f004629fc0258cd50b7a32041798be916de33ec5db803f17c1004614c8026801f47ac00784a100ad003e031826d04ce153490c80110366003c409839500f500460079219053e335417a8c94801f3354090854124320a4c5cd80250022003c0318095012e0b2474f804b17d22dbc5db8bdf18b21e0c3c487870de61f743ec803f17c20a7c606851b04421aac28f859f0b46001c5f68bb70aee012c66a810101fa340c21f830b155e18ac1e786e1056900fe62c87870fb21e34387878318be1504401803f20423f347f680ff1f35018e74f8577009633545fe8d1f01024c7490e83a70a8a48640908a7f17860a4c62c87830f1a1e1c62f870f0fb2018c5b78be317c226241118605100600fc8108fcd1fda1edc21e80ff021d018e1768b73004e3102025ccd5007a3a7c031804b0101018e01e8e9f00960bbc00f854d005247ac8da91bb0ace02e42cb85611bc6018c1d0805680c7145c03185bb082a2eaa025c54d04da460c2cb403d80b247ea011c02919a5007e14f904c80370234620400b80160aa400d801f000200e417884f704363d8200dc0d7007a008c00d8501039a13e42ab9211177a183c195403d80ae002c025402381ae41dc02b801b0aae0a84154800b1d2a120426d84f9022a) (ReplayFast.packedGroup 6 0x43ad805923f6097c1338cd3194a04442a191eb02a2413c01a4003990200040178007008a001405e90cd000619445d0805904c60292003cc810002001405e868500b2411c09c40038002007c01f40018012000c74980010b36002c5fa8059170a00bc727802919a6001c01882590022478c1748c85012a31c2004c0090002000c2cd802f00162f0466e400b800600045ca40098002000c2cd801d0066000e0008009005e002c7ae8203008e0004113800b0b2a3d7470580090052009c001804100f606946dc400b801200a4013822700060104000800b0f32003409186391fd2044c24c800f2362015458e400b801200bc014822700b2000c12a803d163a01e473d800b0006002401e802f00522c7458c8cd30002087c01380410226467c0238cd5046a04d4355801b0101002e12f80128013005c067829f0556000c00580090002334c00a92a10f3239343008ca519a22f2c6278cb5199e1574290401b800201fc58c85df1cde38543ba91ed15d1005e00a8003000200341018112802b00bc02c8009000201148dd8bc119a9002600480030002003410186390226124c065829f01090026000802f00b202e400480450052334c8fd8fe11639002600080b9044e002c02c802906da000c12a84db03b604dc73d91fb1632002426583991dda0192009d1fb194a33545c08cd118661894015815480070114001400f81963af403590fa8007000c0178227001e00045af92aa801f003c12f80290002000c101805923f6002c12a8b19001208941138bcb1a960004101836d0052334c02c91fb00222d7c14f863908e202247458fe9125e4c2404b8417083610240c780730f060ee2007c02f00520004001820306da334c02c91fb00224cd41138b5f053e09541398457223a013c0218c808007011402c802f000609b466a802919a61504025806280070004007911d008a467c02588fa8003000c0008e93005e000400982fd008a000c051801718ed004e029802f002a0c7c0098b1900022c74014800319a616fc2e08e4f000e002c36d861f070a004482085f10af61de43ba876305f22f2c111801b016e329200dc68d016900560018e4f000e016400a801780262c6458e80290006334c2df85c100160a4c02980a3070a2f1463a80911bcd00566548d6916f1004e00080030026011495d8fdf0a9214dc2b38e9f2375004e00180590039000600980031b761a1440380008027004c00189c9000600bc72791eb0052334c00b802d002600546fe801114fe0c7c66a8b190cbe0a4c12c857b012a347c5e18bfd074e3164010829f0f0618847ed801a802f00bc00786848027000c009801700661fbc00ece4f23f5005e00980410006366c3424013805e000c727804a8007000c01182fd002600943388041002e0072012c00304c6002c01186770ce20bf4009804100521644022801708e20f1492880270b623f2446880508047004c00187ef04c6008c6a282d1002e00bc0238029008a0fac8638b1d113a137c8fb40238026000c3f785611bc6010401780010dda019c7cf9231011e008c0234021900a147c7bf4013800601640168138800701140148225044e002c02c80171632095432f8003068a097c0048021004a003437e8fcf007205a47f283eb1e6a004c0458d1502ea318429b8f4b00fa0a7c69a8075013e01ba01cc003004a003437e825f044a00bc00b865f00023e7c02c883512de40f40118f4a8043095400b8b1900b2002c01480090006097c1128227004a003437e8021011a05a47f283eb1e6a3654045813124420f54284805d2312071c37680bb00d2009a010c039000100261498009004100e63768f9f106a1422012c00304be005c017802919a6002c58c865f163a170401a805708e20442001c225044e005c34280a1000635bc8c3801d9fca36542c385e68007028408990d90d0a089c31880030002019c04940038132026c0014017802e09b401e4017990200f42c88593010e00bc0148027004a005c038918704c6013403b80830dda00e41c183e9011600740a98060804b021c0178029004e09d401e857704c6089401280490076235c053843b1c7a177c02f40498052009c2c9865105a204bc08e8fa2804b021c0178029004e09d401e8577004a00ec46b806d08d20122012c26300b20092043c03d0b261644000829f0552098c11283a90dda19447e485b1010e3e8a012c65122022e840228024807b011401e40a7814e0cd482c40a791e20c8446d4091812231643fa87830362317c14d8398811b003437e80d107d6488485980770b8a0232051c333000d028602c8138809f2dbc5f4804f17d5004600580591a860a7c0084063a3d6018a01ac05916de2fd45db8be9006a3162028c00b053e2d245da8a4e802332a45e78bf5170a0044629401780a2005a001c003002d027e15880d480eb0ac403a409ba472005a04cc10b002d013602680168107020c00b40978562065a049c2b1057d023643b80168113118400b40859d8a005a040ce8f002d01f6755801680ef3d8c00b40718502005a035c27f002d01a6158829080cb2c745718089162a2f041d7405780ae054405740318062001a02fce15073d01262ef87db1b924a7c5834037940a01dc0b988ac80330c1c00c402d85fa01143f7807c80330964003c0af13b20014029820f00ca01ac06080190362)) (q (ReplayFast.packedGroup 2 0xbb40048347003231ba004c0030a190006000822c800f000411540058002059a001c001000648640008003063e0014512802f00b2097c3ad91fb1416027405588ad234e1de43b187f9000e0d2c50c8b1d143627dc86b82f900b6285a003c001000600bc3ad805923f60014456865f068a001c0a28036800f) (ReplayFast.packedGroup 0 0x178003000e000466a800517e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23883 : (runProg 6 (evenMask 217) (s23883,get4 s23883 0) p23883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R Z5339 u90 90) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),Z7108,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2912⟩,⟨⟨Z179,(R Z4904 u76 76),Z179,Z179⟩,⟨Z1053,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1053,Z1053⟩,⟨Z2154,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2154,Z2154⟩,Z3119⟩,⟨⟨Z366,(R (R (R Z5022 u38 38) u76 76) u102 102),Z366,Z366⟩,⟨Z1341,(R (R Z5737 u96 96) u126 126),Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z7647 u44 44) u108 108),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,Z3328⟩,⟨⟨(R u79 Z557 79),Z5174,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1511,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1511,Z1511⟩,⟨Z2664,(R (R Z7833 u44 44) u108 108),Z2664,Z2664⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5384 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u111 111),(R (R Z7166 u44 44) u108 108),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2972⟩,⟨⟨(R u65 Z232 65),(R (R Z4934 u76 76) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1108 82),(R (R Z5605 u96 96) u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2186 u108 108),(R (R Z7523 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3175 u126 126)⟩,⟨⟨(R Z404 u88 88),(R (R Z5056 u76 76) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1395,(R Z5768 u100 100),Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R (R Z7679 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1629 u31 31),Z6845,(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R u49 Z2701 49),Z3686⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4759 u38 38) u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z949,(R (R Z5473 u38 38) u102 102),Z949,Z949⟩,⟨Z2065,(R (R Z7398 u24 24) u88 88),Z2065,Z2065⟩,Z3018⟩,⟨⟨Z276,(R (R (R Z4969 u76 76) u90 90) u100 100),Z276,Z276⟩,⟨(R (R Z1176 u88 88) u95 95),Z5636,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2319 u47 47),(R (R Z7543 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5105 u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R (R Z7723 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3501⟩,⟨⟨Z695,(R Z5264 u96 96),Z695,Z695⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6932 u24 24) u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2764,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4840 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z999 82),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2119,Z7470,Z2119,Z2119⟩,Z3073⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5692 u126 126),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2352,Z7567,Z2352,Z2352⟩,(R u63 Z3269 63)⟩,⟨⟨Z503,(R Z5141 u96 96),Z503,Z503⟩,⟨Z1492,(R Z5827 u126 126),Z1492,Z1492⟩,⟨(R u49 Z2610 49),(R (R Z7762 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨Z719,Z5290,Z719,Z719⟩,⟨Z1822,(R (R Z7068 u24 24) u88 88),Z1822,Z1822⟩,(R u63 Z2826 63),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z5356,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z7117,Z1977,Z1977⟩,(R u49 Z2932 49)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4911 u76 76) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1063,Z1063⟩,⟨Z2167,(R (R Z7511 u24 24) u88 88),Z2167,Z2167⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z379 u24 24),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1370,(R (R Z5750 u96 96) u120 120),Z1370,Z1370⟩,⟨(R (R Z2479 u44 44) u47 47),Z7651,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3375⟩,⟨⟨Z579,(R Z5197 u96 96),Z579,Z579⟩,⟨Z1515,(R (R Z6805 u24 24) u88 88),Z1515,Z1515⟩,⟨Z2670,Z7842,Z2670,Z2670⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z909 82),(R (R (R Z5389 u38 38) u102 102) u126 126),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z2030,(R (R Z7308 u24 24) u88 88),Z2030,Z2030⟩,Z2984⟩,⟨⟨(R u65 Z239 65),(R Z4939 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1119 82),(R Z5609 u100 100),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7528 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3194⟩,⟨⟨(R u1 Z411 1),(R (R Z5064 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,(R (R Z5773 u100 100) u126 126),Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z7687,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3439⟩,⟨⟨(R u79 Z658 79),(R Z5237 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6864 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2727 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4783 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z961,Z5481,Z961,Z961⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z7402 u24 24) u88 88),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u63 Z3037 63)⟩,⟨⟨Z287,(R (R (R Z4976 u76 76) u90 90) u120 120),Z287,Z287⟩,⟨Z1235,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1235,Z1235⟩,⟨Z2329,(R (R Z7551 u24 24) u88 88),Z2329,Z2329⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z469,(R (R Z5112 u90 90) u120 120),Z469,Z469⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5806 u38 38) u102 102) u126 126),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z7734,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3517⟩,⟨⟨Z704,(R (R (R Z5268 u38 38) u100 100) u102 102),Z704,Z704⟩,⟨(R Z1763 u102 102),(R (R Z6949 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2778 u38 38),Z3767⟩⟩,⟨⟨⟨Z146,(R Z4866 u100 100),Z146,Z146⟩,⟨Z1006,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1006,Z1006⟩,⟨Z2131,(R (R Z7492 u24 24) u88 88),Z2131,Z2131⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z331 79),(R (R Z5005 u76 76) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,(R (R Z5715 u96 96) u100 100),Z1294,Z1294⟩,⟨Z2360,(R (R Z7626 u44 44) u108 108),Z2360,Z2360⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5153 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1497 u95 95),(R (R Z5851 u120 120) u126 126),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2624 113),Z7768,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨Z723,(R Z5302 u126 126),Z723,Z723⟩,⟨Z1830,(R (R Z7085 u24 24) u88 88),Z1830,Z1830⟩,(R u127 Z2849 127),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R Z5369 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2002 u47 47),Z7131,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4923 u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1075 u81 81),(R (R Z5569 u90 90) u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2171,(R (R Z7515 u24 24) u88 88),Z2171,Z2171⟩,(R u63 Z3127 63)⟩,⟨⟨Z390,(R (R Z5035 u76 76) u126 126),Z390,Z390⟩,⟨Z1382,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1382,Z1382⟩,⟨(R (R Z2502 u108 108) u111 111),Z7658,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3392⟩,⟨⟨(R Z590 u44 44),(R Z5211 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1519,Z6826,Z1519,Z1519⟩,⟨Z2682,Z7852,Z2682,Z2682⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4737 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5421 u90 90) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2038,(R (R Z7313 u24 24) u88 88),Z2038,Z2038⟩,Z2994⟩,⟨⟨Z259,(R Z4945 u76 76),Z259,Z259⟩,⟨Z1129,(R (R Z5616 u100 100) u126 126),Z1129,Z1129⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7532 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3198⟩,⟨⟨(R u65 Z434 65),(R Z5077 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z5788 u100 100) u126 126),Z1404,Z1404⟩,⟨(R u113 Z2534 113),Z7694,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨Z671,Z5245,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6875 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2738 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4815 u90 90) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z967 u81 81),(R (R Z5511 u90 90) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2090,(R (R Z7407 u24 24) u88 88),Z2090,Z2090⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z297 u102 102),(R (R Z4981 u76 76) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1260,(R Z5668 u100 100),Z1260,Z1260⟩,⟨(R Z2342 u111 111),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨Z475,(R (R Z5118 u38 38) u102 102),Z475,Z475⟩,⟨Z1452,(R (R (R Z5811 u38 38) u102 102) u120 120),Z1452,Z1452⟩,⟨(R u113 Z2573 113),Z7751,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3525⟩,⟨⟨Z709,(R (R Z5278 u38 38) u102 102),Z709,Z709⟩,⟨Z1808,(R (R Z6957 u24 24) u88 88),Z1808,Z1808⟩,(R (R (R Z2803 u102 102) u120 120) u126 126),Z3793⟩⟩,⟨⟨⟨Z159,(R (R (R Z4873 u38 38) u102 102) u120 120),Z159,Z159⟩,⟨Z1016,(R (R Z5540 u90 90) u96 96),Z1016,Z1016⟩,⟨Z2136,(R (R Z7498 u24 24) u88 88),Z2136,Z2136⟩,Z3099⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1301,Z1301⟩,⟨Z2375,(R (R Z7638 u44 44) u108 108),Z2375,Z2375⟩,Z3317⟩,⟨⟨(R u15 Z517 15),(R (R Z5157 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1502,(R (R Z6779 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u113 Z2635 113),(R (R Z7787 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨(R u15 Z732 15),(R Z5327 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1843 u44 44),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2860,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z5380 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2007,(R (R Z7158 u44 44) u108 108),Z2007,Z2007⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R (R Z5598 u96 96) u100 100),Z1086,Z1086⟩,⟨Z2181,(R (R Z7519 u24 24) u88 88),Z2181,Z2181⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5041 u76 76) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1390 u95 95),(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2509 49),Z7671,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨(R u15 Z622 15),(R Z5219 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),Z6836,(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,(R Z2697 u100 100),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z937,(R (R (R Z5455 u38 38) u96 96) u102 102),Z937,Z937⟩,⟨Z2048,(R (R Z7319 u24 24) u88 88),Z2048,Z2048⟩,(R (R Z3014 u90 90) u126 126)⟩,⟨⟨(R Z271 u38 38),(R Z4959 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5628,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2295,(R (R Z7537 u24 24) u88 88),Z2295,Z2295⟩,Z3202⟩,⟨⟨(R u65 Z446 65),(R Z5087 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1408,Z1408⟩,⟨Z2541,(R (R Z7713 u44 44) u108 108),Z2541,Z2541⟩,Z3465⟩,⟨⟨Z689,(R (R Z5258 u96 96) u100 100),Z689,Z689⟩,⟨(R Z1734 u38 38),Z6889,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2745 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4827 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R (R Z5518 u90 90) u120 120),Z990,Z990⟩,⟨Z2112,(R (R Z7429 u44 44) u108 108),Z2112,Z2112⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z302 15),(R Z4989 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,(R (R Z5675 u38 38) u102 102),Z1280,Z1280⟩,⟨(R Z2347 u111 111),(R (R Z7563 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨Z483,Z5131,Z483,Z483⟩,⟨Z1478,(R (R (R (R Z5815 u38 38) u102 102) u120 120) u126 126),Z1478,Z1478⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7758,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3553⟩,⟨⟨Z715,(R (R (R Z5282 u38 38) u102 102) u120 120),Z715,Z715⟩,⟨(R Z1815 u100 100),Z6978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z2808 63),Z3813⟩⟩,⟨⟨⟨Z165,(R Z4886 u120 120),Z165,Z165⟩,⟨Z1046,(R (R Z5544 u90 90) u100 100),Z1046,Z1046⟩,⟨Z2144,(R (R Z7503 u24 24) u88 88),Z2144,Z2144⟩,Z3110⟩,⟨⟨Z349,(R (R (R Z5018 u76 76) u100 100) u120 120),Z349,Z349⟩,⟨(R Z1310 u18 18),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2395 u102 102) u126 126),Z7642,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3321⟩,⟨⟨(R u79 Z550 79),(R (R Z5161 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,(R (R Z6796 u24 24) u88 88),Z1506,Z1506⟩,⟨Z2653,Z7799,Z2653,Z2653⟩,Z3616⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R (R Z7094 u24 24) u88 88),Z1912,Z1912⟩,(R Z2882 u24 24),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5341 u96 96),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1920 u102 102),Z7112,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2920 49)⟩,⟨⟨(R Z188 u76 76),(R Z4905 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1057,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1057,Z1057⟩,⟨Z2155,(R (R Z7508 u24 24) u88 88),Z2155,Z2155⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z376 u24 24),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1364 u31 31),(R (R Z5742 u96 96) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2454,Z7648,Z2454,Z2454⟩,Z3352⟩,⟨⟨(R Z562 u76 76),(R Z5175 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1512,(R (R Z6802 u24 24) u88 88),Z1512,Z1512⟩,⟨Z2665,(R (R Z7835 u44 44) u108 108),Z2665,Z2665⟩,Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4517 u38 38) u96 96) u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5386 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u111 111),Z7169,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2977⟩,⟨⟨(R u65 Z233 65),(R Z4935 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1109 82),(R Z5606 u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2187,(R (R Z7524 u24 24) u88 88),Z2187,Z2187⟩,Z3182⟩,⟨⟨(R Z405 u88 88),(R Z5059 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1397,(R Z5770 u100 100),Z1397,Z1397⟩,⟨(R u113 Z2525 113),Z7683,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420⟩,⟨⟨(R u79 Z648 79),(R Z5231 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1630 u24 24) u31 31),Z6849,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u49 Z2706 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4770 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z950,(R (R Z5474 u38 38) u102 102),Z950,Z950⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z7399 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R u63 Z3024 63)⟩,⟨⟨Z281,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z281,Z281⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5647 u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2326,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2326,Z2326⟩,(R u63 Z3237 63)⟩,⟨⟨Z455,(R (R (R Z5106 u38 38) u90 90) u102 102),Z455,Z455⟩,⟨Z1414,(R (R Z5800 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R (R Z7724 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨Z697,(R (R Z5265 u96 96) u120 120),Z697,Z697⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6946 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2768,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1000 82),(R Z5525 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2122,(R (R Z7489 u24 24) u88 88),Z2122,Z2122⟩,Z3086⟩,⟨⟨(R u15 Z318 15),(R (R Z5001 u76 76) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1289,(R (R (R (R Z5708 u38 38) u96 96) u100 100) u102 102),Z1289,Z1289⟩,⟨Z2354,(R (R Z7573 u44 44) u108 108),Z2354,Z2354⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5147 u96 96) u126 126),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1494 u95 95),(R Z5837 u126 126),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2621 113),Z7765,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨Z720,Z5294,Z720,Z720⟩,⟨Z1824,(R (R Z7082 u24 24) u88 88),Z1824,Z1824⟩,Z2829,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R Z5363 u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,Z7121,Z1978,Z1978⟩,(R u113 Z2940 113)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1070 u81 81),(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2168,(R (R Z7512 u24 24) u88 88),Z2168,Z2168⟩,Z3124⟩,⟨⟨Z380,(R (R (R Z5027 u38 38) u76 76) u102 102),Z380,Z380⟩,⟨Z1371,(R (R (R Z5751 u96 96) u120 120) u126 126),Z1371,Z1371⟩,⟨Z2494,Z7653,Z2494,Z2494⟩,Z3376⟩,⟨⟨(R Z587 u44 44),(R (R Z5199 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1516,Z6818,Z1516,Z1516⟩,⟨Z2671,(R (R Z7845 u44 44) u108 108),Z2671,Z2671⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5402 u126 126),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2035,(R (R Z7309 u24 24) u88 88),Z2035,Z2035⟩,Z2986⟩,⟨⟨Z244,(R (R Z4941 u76 76) u96 96),Z244,Z244⟩,⟨(R u82 Z1120 82),(R Z5610 u100 100),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2229,(R (R Z7529 u24 24) u88 88),Z2229,Z2229⟩,Z3195⟩,⟨⟨(R u1 Z414 1),Z5066,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5778 u100 100) u126 126),Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z7688,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨(R u79 Z659 79),(R (R Z5238 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6866,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2731 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4789 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z964 u81 81),(R Z5491 u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z7404 u24 24) u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u127 Z3045 127)⟩,⟨⟨Z290,(R (R Z4977 u76 76) u90 90),Z290,Z290⟩,⟨Z1236,(R Z5656 u96 96),Z1236,Z1236⟩,⟨Z2330,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨Z471,(R (R Z5114 u90 90) u126 126),Z471,Z471⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5807 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2570 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3519⟩,⟨⟨Z705,(R Z5273 u100 100),Z705,Z705⟩,⟨Z1765,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z1765,Z1765⟩,(R Z2779 u38 38),Z3769⟩⟩,⟨⟨⟨Z148,(R (R Z4867 u100 100) u126 126),Z148,Z148⟩,⟨(R u82 Z1010 82),(R (R Z5535 u90 90) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2133,(R (R Z7494 u24 24) u88 88),Z2133,Z2133⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z334 79),(R (R Z5008 u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1295,(R (R (R Z5716 u96 96) u100 100) u126 126),Z1295,Z1295⟩,⟨Z2361,Z7633,Z2361,Z2361⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5154 u100 100) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1499 u95 95),(R Z5862 u126 126),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u15 Z727 15),(R Z5307 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1831,(R (R Z7086 u24 24) u88 88),Z1831,Z1831⟩,(R u127 Z2850 127),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z5372 u96 96) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2003 u47 47),(R (R Z7132 u44 44) u108 108),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u1 Z201 1),(R Z4924 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1076,(R (R Z5571 u90 90) u126 126),Z1076,Z1076⟩,⟨Z2172,(R (R Z7516 u24 24) u88 88),Z2172,Z2172⟩,(R u63 Z3128 63)⟩,⟨⟨Z392,(R Z5038 u76 76),Z392,Z392⟩,⟨Z1383,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1383,Z1383⟩,⟨(R (R Z2503 u108 108) u111 111),Z7665,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3393⟩,⟨⟨(R Z591 u44 44),Z5214,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1520,Z6829,Z1520,Z1520⟩,Z2688,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4738 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z5422 u38 38) u90 90) u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2039,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2039,Z2039⟩,Z3005⟩,⟨⟨Z261,(R Z4948 u76 76),Z261,Z261⟩,⟨Z1148,(R (R Z5618 u38 38) u102 102),Z1148,Z1148⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7533 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3199⟩,⟨⟨(R u65 Z437 65),(R Z5078 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1405,(R (R Z5789 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u113 Z2535 113),Z7698,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458⟩,⟨⟨Z676,(R Z5247 u96 96),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6876 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2739 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4816 u90 90) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z969 u81 81),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2093,(R (R Z7408 u24 24) u88 88),Z2093,Z2093⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1273,(R Z5670 u100 100),Z1273,Z1273⟩,⟨(R Z2343 u111 111),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3254 127)⟩,⟨⟨Z478,(R Z5127 u96 96),Z478,Z478⟩,⟨(R Z1469 u31 31),(R (R Z5812 u38 38) u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7754 u44 44) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3528⟩,⟨⟨Z711,(R (R Z5279 u38 38) u102 102),Z711,Z711⟩,⟨(R Z1812 u100 100),(R (R Z6958 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z2804 u102 102) u126 126),Z3794⟩⟩,⟨⟨⟨Z160,(R (R (R Z4875 u38 38) u102 102) u126 126),Z160,Z160⟩,⟨(R Z1021 u88 88),(R (R (R Z5541 u90 90) u96 96) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,(R (R Z7499 u24 24) u88 88),Z2141,Z2141⟩,Z3101⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1304,Z1304⟩,⟨Z2378,Z7639,Z2378,Z2378⟩,Z3318⟩,⟨⟨(R u15 Z518 15),(R (R Z5158 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R (R Z6793 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u15 Z735 15),(R Z5328 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R (R Z7091 u24 24) u88 88),Z1871,Z1871⟩,Z2871,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R (R Z5381 u100 100) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2009,Z7159,Z2009,Z2009⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z225 65),(R Z4929 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1096,Z1096⟩,⟨Z2182,(R (R Z7520 u24 24) u88 88),Z2182,Z2182⟩,(R u127 Z3164 127)⟩,⟨⟨Z401,(R (R Z5051 u76 76) u120 120),Z401,Z401⟩,⟨(R Z1392 u95 95),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2510 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3399⟩,⟨⟨(R u15 Z634 15),Z5220,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6839,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R (R Z2698 u100 100) u120 120),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R Z5463 u96 96) u126 126),Z940,Z940⟩,⟨Z2049,(R (R Z7338 u44 44) u108 108),Z2049,Z2049⟩,(R Z3015 u90 90)⟩,⟨⟨(R Z272 u38 38),(R (R Z4966 u76 76) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,(R Z5629 u120 120),Z1167,Z1167⟩,⟨Z2300,(R (R Z7538 u24 24) u88 88),Z2300,Z2300⟩,Z3203⟩,⟨⟨(R u65 Z447 65),(R (R Z5093 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5796 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2542 49),Z7714,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3467⟩,⟨⟨Z690,(R (R (R Z5259 u38 38) u96 96) u102 102),Z690,Z690⟩,⟨(R Z1735 u38 38),Z6891,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2750,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4834,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),(R Z5519 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2113,Z7432,Z2113,Z2113⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4990 u76 76) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5676 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2348,(R (R Z7564 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨Z484,(R Z5137 u126 126),Z484,Z484⟩,⟨Z1480,(R (R (R Z5816 u38 38) u102 102) u126 126),Z1480,Z1480⟩,⟨(R u49 Z2595 49),(R (R Z7759 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3555⟩,⟨⟨Z716,(R (R Z5283 u38 38) u102 102),Z716,Z716⟩,⟨Z1817,Z7000,Z1817,Z1817⟩,(R u63 Z2811 63),Z3817⟩⟩,⟨⟨⟨Z166,(R Z4888 u126 126),Z166,Z166⟩,⟨Z1048,(R (R Z5547 u90 90) u100 100),Z1048,Z1048⟩,⟨Z2145,(R (R Z7504 u24 24) u88 88),Z2145,Z2145⟩,Z3112⟩,⟨⟨Z353,(R (R Z5019 u76 76) u100 100),Z353,Z353⟩,⟨Z1311,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z1311,Z1311⟩,⟨(R Z2397 u126 126),Z7643,(R Z2397 u126 126),(R Z2397 u126 126)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,(R (R Z6797 u24 24) u88 88),Z1507,Z1507⟩,⟨Z2654,Z7817,Z2654,Z2654⟩,Z3617⟩,⟨⟨(R u79 Z744 79),(R Z5333 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,Z7096,Z1913,Z1913⟩,(R Z2883 u24 24),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z5342 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R (R Z7113 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2921 49)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4908 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1058,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1058,Z1058⟩,⟨Z2156,(R (R Z7509 u24 24) u88 88),Z2156,Z2156⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1366 u31 31),(R (R Z5747 u96 96) u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2477 u44 44) u47 47),Z7649,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3357⟩,⟨⟨Z567,(R Z5177 u126 126),Z567,Z567⟩,⟨Z1513,(R (R Z6803 u24 24) u88 88),Z1513,Z1513⟩,⟨Z2666,(R (R Z7836 u44 44) u108 108),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨Z35,(R (R (R Z4519 u38 38) u96 96) u102 102),Z35,Z35⟩,⟨(R u82 Z902 82),(R (R (R Z5387 u38 38) u102 102) u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z2028 u111 111),(R (R Z7293 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2978⟩,⟨⟨(R u65 Z237 65),(R (R Z4936 u76 76) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1110,(R (R Z5607 u96 96) u126 126),Z1110,Z1110⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3185⟩,⟨⟨Z406,(R Z5062 u96 96),Z406,Z406⟩,⟨Z1398,(R (R Z5771 u100 100) u120 120),Z1398,Z1398⟩,⟨(R u113 Z2526 113),Z7684,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434⟩,⟨⟨(R u79 Z656 79),(R (R Z5234 u90 90) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z6851 u44 44) u108 108),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u49 Z2707 49),Z3690⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4775 u38 38) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z951,(R (R Z5477 u38 38) u102 102),Z951,Z951⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z7400 u24 24) u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u63 Z3025 63)⟩,⟨⟨Z284,(R (R Z4972 u76 76) u90 90),Z284,Z284⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5652 u126 126),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2327,(R (R Z7549 u24 24) u88 88),Z2327,Z2327⟩,(R u63 Z3238 63)⟩,⟨⟨Z459,(R Z5108 u90 90),Z459,Z459⟩,⟨Z1429,(R (R (R Z5801 u38 38) u102 102) u126 126),Z1429,Z1429⟩,⟨(R u49 Z2549 49),(R (R Z7725 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506⟩,⟨⟨Z702,(R Z5266 u96 96),Z702,Z702⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6947 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2776 u38 38),Z3764⟩⟩,⟨⟨⟨Z139,(R (R Z4858 u96 96) u126 126),Z139,Z139⟩,⟨Z1004,(R (R Z5531 u90 90) u126 126),Z1004,Z1004⟩,⟨Z2128,(R (R Z7490 u24 24) u88 88),Z2128,Z2128⟩,(R Z3092 u44 44)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5002 u76 76) u96 96) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R Z5710 u96 96) u100 100),Z1291,Z1291⟩,⟨Z2355,Z7587,Z2355,Z2355⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1495 u95 95),(R Z5840 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2622 113),Z7766,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨Z721,(R Z5297 u126 126),Z721,Z721⟩,⟨Z1825,(R (R Z7083 u24 24) u88 88),Z1825,Z1825⟩,(R u127 Z2846 127),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1981,(R (R Z7123 u44 44) u108 108),Z1981,Z1981⟩,(R u113 Z2943 113)⟩,⟨⟨(R u1 Z195 1),(R Z4917 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1072 u81 81),(R Z5567 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2169,(R (R Z7513 u24 24) u88 88),Z2169,Z2169⟩,(R u63 Z3125 63)⟩,⟨⟨Z383,(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),Z383,Z383⟩,⟨Z1375,(R (R Z5752 u96 96) u126 126),Z1375,Z1375⟩,⟨Z2495,(R (R Z7655 u44 44) u108 108),Z2495,Z2495⟩,Z3378⟩,⟨⟨(R Z588 u44 44),(R Z5207 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1517,Z6819,Z1517,Z1517⟩,⟨Z2672,(R (R Z7848 u44 44) u108 108),Z2672,Z2672⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5412 u120 120),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2036,(R (R Z7310 u24 24) u88 88),Z2036,Z2036⟩,Z2989⟩,⟨⟨Z247,(R (R Z4942 u76 76) u100 100),Z247,Z247⟩,⟨(R u82 Z1121 82),(R Z5613 u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2230,(R (R Z7530 u24 24) u88 88),Z2230,Z2230⟩,Z3196⟩,⟨⟨(R u1 Z415 1),(R Z5072 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z5784 u100 100),Z1402,Z1402⟩,⟨(R u113 Z2531 113),Z7690,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u79 Z660 79),Z5240,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6869 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2732 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4804 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u81 81),(R Z5508 u126 126),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2083,(R (R Z7405 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4978 u76 76) u90 90) u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1239,(R (R Z5662 u96 96) u126 126),Z1239,Z1239⟩,⟨Z2338,(R (R Z7556 u24 24) u88 88),Z2338,Z2338⟩,(R u127 Z3249 127)⟩,⟨⟨Z472,(R Z5116 u96 96),Z472,Z472⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5808 u38 38) u102 102) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7738,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3521⟩,⟨⟨Z706,(R (R Z5276 u100 100) u126 126),Z706,Z706⟩,⟨Z1770,(R (R Z6955 u24 24) u88 88),Z1770,Z1770⟩,(R (R (R Z2800 u102 102) u120 120) u126 126),Z3773⟩⟩,⟨⟨⟨Z154,(R (R Z4869 u38 38) u102 102),Z154,Z154⟩,⟨(R u82 Z1011 82),(R (R Z5538 u90 90) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2134,(R (R Z7495 u24 24) u88 88),Z2134,Z2134⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1298,Z1298⟩,⟨Z2364,Z7635,Z2364,Z2364⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5155 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1500,(R (R Z5872 u120 120) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2633 113),Z7779,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u15 Z728 15),(R Z5310 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R (R Z7087 u24 24) u88 88),Z1834,Z1834⟩,(R u127 Z2852 127),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2004,Z7133,Z2004,Z2004⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4926 u76 76) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1084,(R (R Z5581 u90 90) u120 120),Z1084,Z1084⟩,⟨Z2179,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2179,Z2179⟩,(R u63 Z3140 63)⟩,⟨⟨Z394,(R (R Z5039 u76 76) u120 120),Z394,Z394⟩,⟨(R Z1388 u95 95),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2504 u111 111),Z7669,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3394⟩,⟨⟨Z618,Z5216,Z618,Z618⟩,⟨Z1534,Z6832,Z1534,Z1534⟩,(R (R Z2694 u100 100) u120 120),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4740 u76 76) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5427 u90 90),Z917,Z917⟩,⟨Z2040,(R (R Z7316 u24 24) u88 88),Z2040,Z2040⟩,(R Z3012 u126 126)⟩,⟨⟨(R Z269 u38 38),(R (R Z4955 u76 76) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5621 u38 38) u102 102),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3200⟩,⟨⟨(R u65 Z440 65),(R (R Z5079 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R Z5792 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u113 Z2537 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨Z682,(R (R Z5249 u38 38) u102 102),Z682,Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6877 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2743 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R Z5514 u90 90),Z970,Z970⟩,⟨Z2108,(R (R Z7409 u24 24) u88 88),Z2108,Z2108⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z299 u102 102),(R Z4984 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1274,(R (R Z5671 u100 100) u126 126),Z1274,Z1274⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3257 127)⟩,⟨⟨Z480,(R Z5128 u100 100),Z480,Z480⟩,⟨(R Z1470 u31 31),(R (R (R Z5813 u38 38) u102 102) u126 126),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2575 113),Z7755,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3536⟩,⟨⟨Z712,(R (R Z5280 u38 38) u102 102),Z712,Z712⟩,⟨(R Z1813 u100 100),Z6961,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),Z3799⟩⟩,⟨⟨⟨Z161,Z4876,Z161,Z161⟩,⟨Z1023,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1023,Z1023⟩,⟨Z2142,(R (R Z7501 u24 24) u88 88),Z2142,Z2142⟩,Z3106⟩,⟨⟨(R u79 Z344 79),(R (R Z5014 u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1307,Z1307⟩,⟨Z2381,Z7640,Z2381,Z2381⟩,Z3319⟩,⟨⟨(R u15 Z519 15),(R (R Z5159 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R (R Z6794 u24 24) u88 88),Z1504,Z1504⟩,⟨Z2645,(R (R Z7789 u44 44) u108 108),Z2645,Z2645⟩,Z3614⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5329 u90 90) u96 96),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1894 u38 38),(R (R Z7092 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2880,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4217 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R (R Z5382 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2010,Z7162,Z2010,Z2010⟩,Z2961⟩,⟨⟨(R u65 Z226 65),(R Z4930 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5601 u96 96),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2183 u108 108),(R (R Z7521 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5054 u76 76) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1393 u95 95),(R (R (R (R Z5760 u38 38) u100 100) u102 102) u126 126),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2513 49),Z7677,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3412⟩,⟨⟨(R u79 Z645 79),(R (R Z5224 u90 90) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z6841,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,(R (R Z2699 u100 100) u120 120),Z3680⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4750 u76 76) u126 126),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z941,(R (R (R Z5464 u38 38) u100 100) u102 102),Z941,Z941⟩,⟨Z2050,Z7341,Z2050,Z2050⟩,(R (R Z3016 u90 90) u126 126)⟩,⟨⟨(R Z273 u38 38),(R (R Z4967 u76 76) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1168,Z5634,Z1168,Z1168⟩,⟨(R Z2316 u47 47),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z449 65),(R Z5103 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z5797 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u49 Z2543 49),Z7715,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨Z691,(R Z5260 u96 96),Z691,Z691⟩,⟨Z1736,(R (R Z6896 u44 44) u108 108),Z1736,Z1736⟩,Z2753,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4835 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5520 u90 90) u126 126),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2115,Z7436,Z2115,Z2115⟩,Z3068⟩,⟨⟨(R u15 Z308 15),(R (R Z4991 u76 76) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5677 u38 38) u102 102) u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2349,(R (R Z7565 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3267 63)⟩,⟨⟨Z485,(R (R Z5138 u96 96) u100 100),Z485,Z485⟩,⟨Z1482,Z5819,Z1482,Z1482⟩,⟨(R u49 Z2597 49),(R (R Z7760 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3557⟩,⟨⟨Z717,(R (R (R Z5284 u38 38) u102 102) u126 126),Z717,Z717⟩,⟨Z1819,(R (R Z7030 u44 44) u108 108),Z1819,Z1819⟩,(R u63 Z2814 63),Z3820⟩⟩,⟨⟨⟨Z167,(R (R Z4902 u120 120) u126 126),Z167,Z167⟩,⟨Z1051,(R (R (R Z5550 u90 90) u100 100) u126 126),Z1051,Z1051⟩,⟨Z2146,(R (R Z7505 u24 24) u88 88),Z2146,Z2146⟩,Z3115⟩,⟨⟨Z354,(R (R (R Z5020 u76 76) u100 100) u126 126),Z354,Z354⟩,⟨(R Z1313 u18 18),(R (R Z5731 u96 96) u126 126),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R Z2398 u102 102) u126 126),Z7645,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,Z3326⟩,⟨⟨(R u79 Z555 79),(R (R Z5163 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R (R Z6798 u24 24) u88 88),Z1509,Z1509⟩,⟨Z2659,Z7819,Z2659,Z2659⟩,Z3618⟩,⟨⟨(R u79 Z747 79),(R Z5336 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,(R (R Z7102 u44 44) u108 108),Z1917,Z1917⟩,(R Z2884 u24 24),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z5354 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z7114,Z1923,Z1923⟩,(R u49 Z2927 49)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4910 u76 76) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1059,(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),Z1059,Z1059⟩,⟨(R Z2157 u44 44),(R (R Z7510 u24 24) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3122 u108 108)⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1369,(R (R Z5749 u96 96) u126 126),Z1369,Z1369⟩,⟨(R Z2478 u47 47),Z7650,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3372⟩,⟨⟨Z576,Z5196,Z576,Z576⟩,⟨Z1514,(R (R Z6804 u24 24) u88 88),Z1514,Z1514⟩,⟨Z2667,Z7839,Z2667,Z2667⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z903 82),(R (R Z5388 u38 38) u102 102),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z2029 u111 111),(R (R Z7307 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2981⟩,⟨⟨(R u65 Z238 65),(R (R Z4938 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1111,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1111,Z1111⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7527 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3188⟩,⟨⟨(R u1 Z408 1),(R Z5063 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1399,(R Z5772 u100 100),Z1399,Z1399⟩,⟨(R u113 Z2527 113),Z7686,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R Z5236 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2719 49),Z3697⟩⟩,⟨⟨⟨Z88,Z4782,Z88,Z88⟩,⟨Z952,(R (R (R Z5478 u38 38) u102 102) u120 120),Z952,Z952⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7401 u24 24) u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u63 Z3030 63)⟩,⟨⟨Z285,(R (R Z4975 u76 76) u90 90),Z285,Z285⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5653 u96 96) u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2328,(R (R Z7550 u24 24) u88 88),Z2328,Z2328⟩,(R u63 Z3241 63)⟩,⟨⟨Z463,(R Z5111 u90 90),Z463,Z463⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5804 u38 38) u102 102) u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2568 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3510⟩,⟨⟨Z703,(R (R Z5267 u96 96) u126 126),Z703,Z703⟩,⟨(R Z1762 u100 100),(R (R Z6948 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2777 u38 38),Z3765⟩⟩,⟨⟨⟨Z141,(R (R (R Z4859 u38 38) u100 100) u102 102),Z141,Z141⟩,⟨Z1005,(R (R (R Z5532 u90 90) u96 96) u100 100),Z1005,Z1005⟩,⟨Z2130,(R (R Z7491 u24 24) u88 88),Z2130,Z2130⟩,Z3093⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,(R (R (R Z5714 u96 96) u100 100) u120 120),Z1292,Z1292⟩,⟨Z2358,Z7614,Z2358,Z2358⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5150 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1496 u95 95),(R Z5847 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2623 113),Z7767,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩,⟨⟨Z722,(R Z5300 u120 120),Z722,Z722⟩,⟨Z1828,(R (R Z7084 u24 24) u88 88),Z1828,Z1828⟩,(R u127 Z2847 127),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z5366 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2001 u47 47),Z7127,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u1 Z199 1),(R (R Z4918 u76 76) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1074 u81 81),(R Z5568 u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2170,(R (R Z7514 u24 24) u88 88),Z2170,Z2170⟩,(R u63 Z3126 63)⟩,⟨⟨Z386,(R Z5029 u76 76),Z386,Z386⟩,⟨Z1381,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1381,Z1381⟩,⟨(R (R Z2501 u108 108) u111 111),Z7657,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3380⟩,⟨⟨(R Z589 u44 44),Z5209,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1518,Z6820,Z1518,Z1518⟩,⟨Z2673,Z7851,Z2673,Z2673⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4733 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z5414 u126 126),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2037,(R (R Z7311 u24 24) u88 88),Z2037,Z2037⟩,Z2990⟩,⟨⟨Z249,(R (R (R Z4943 u38 38) u76 76) u102 102),Z249,Z249⟩,⟨(R Z1126 u88 88),(R (R Z5614 u100 100) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2235,(R (R Z7531 u24 24) u88 88),Z2235,Z2235⟩,Z3197⟩,⟨⟨(R u1 Z426 1),(R Z5074 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R (R Z5785 u100 100) u126 126),Z1403,Z1403⟩,⟨(R u113 Z2532 113),(R (R Z7692 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3455⟩,⟨⟨Z669,(R Z5244 u120 120),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6874 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2733 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4813 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u81 81),(R (R Z5510 u90 90) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2084,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2084,Z2084⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z296 u102 102),(R (R Z4980 u76 76) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1259,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1259,Z1259⟩,⟨Z2339,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2339,Z2339⟩,(R u127 Z3250 127)⟩,⟨⟨Z474,(R Z5117 u100 100),Z474,Z474⟩,⟨Z1447,(R (R (R Z5810 u38 38) u102 102) u126 126),Z1447,Z1447⟩,⟨(R u113 Z2572 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3524⟩,⟨⟨Z708,(R (R Z5277 u38 38) u102 102),Z708,Z708⟩,⟨Z1788,(R (R Z6956 u24 24) u88 88),Z1788,Z1788⟩,(R (R Z2802 u102 102) u120 120),Z3774⟩⟩,⟨⟨⟨Z158,(R (R Z4872 u38 38) u102 102),Z158,Z158⟩,⟨(R u82 Z1012 82),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2135,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2135,Z2135⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z340 79),(R (R Z5010 u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1300,Z1300⟩,⟨Z2367,Z7637,Z2367,Z2367⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨Z512,(R (R Z5156 u100 100) u126 126),Z512,Z512⟩,⟨Z1501,(R (R Z6734 u24 24) u88 88),Z1501,Z1501⟩,⟨(R u113 Z2634 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩,⟨⟨(R u15 Z731 15),(R Z5312 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1837,(R (R Z7088 u24 24) u88 88),Z1837,Z1837⟩,(R Z2855 u120 120),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z5376 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2006,Z7136,Z2006,Z2006⟩,(R u113 Z2955 113)⟩,⟨⟨(R u1 Z213 1),(R (R Z4927 u76 76) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R (R (R Z5585 u90 90) u120 120) u126 126),Z1085,Z1085⟩,⟨Z2180,(R (R Z7518 u24 24) u88 88),Z2180,Z2180⟩,(R u127 Z3162 127)⟩,⟨⟨Z397,(R Z5040 u76 76),Z397,Z397⟩,⟨(R Z1389 u95 95),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2505 u108 108) u111 111),Z7670,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3395⟩,⟨⟨(R u15 Z621 15),Z5218,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z6834 u44 44) u108 108),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R (R Z2696 u100 100) u120 120),Z3663⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z922,(R (R Z5445 u38 38) u102 102),Z922,Z922⟩,⟨Z2047,(R (R Z7318 u24 24) u88 88),Z2047,Z2047⟩,(R (R Z3013 u90 90) u126 126)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z5622 u38 38) u102 102) u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7536 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3201⟩,⟨⟨(R u65 Z441 65),Z5081,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1407,Z1407⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7702,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3462⟩,⟨⟨Z688,(R Z5257 u126 126),Z688,Z688⟩,⟨(R Z1733 u38 38),(R (R Z6887 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2744 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4825 u90 90) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R Z5517 u90 90),Z980,Z980⟩,⟨Z2110,Z7416,Z2110,Z2110⟩,(R u127 Z3061 127)⟩,⟨⟨Z300,(R (R Z4988 u76 76) u120 120),Z300,Z300⟩,⟨Z1277,(R (R Z5672 u38 38) u102 102),Z1277,Z1277⟩,⟨(R Z2345 u111 111),(R (R Z7562 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z482,(R (R Z5129 u38 38) u102 102),Z482,Z482⟩,⟨(R Z1471 u31 31),(R (R (R Z5814 u38 38) u102 102) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7757,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3538⟩,⟨⟨Z714,(R (R Z5281 u38 38) u102 102),Z714,Z714⟩,⟨(R Z1814 u100 100),Z6971,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2806,Z3810⟩⟩,⟨⟨⟨Z164,Z4885,Z164,Z164⟩,⟨Z1025,(R (R Z5543 u90 90) u100 100),Z1025,Z1025⟩,⟨Z2143,(R (R Z7502 u24 24) u88 88),Z2143,Z2143⟩,Z3108⟩,⟨⟨(R u79 Z346 79),(R (R Z5017 u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1309 u18 18),(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2387,Z7641,Z2387,Z2387⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R (R Z5160 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1505,(R (R Z6795 u24 24) u88 88),Z1505,Z1505⟩,⟨Z2647,(R (R Z7790 u44 44) u108 108),Z2647,Z2647⟩,Z3615⟩,⟨⟨(R u79 Z742 79),(R (R Z5330 u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R (R Z7093 u24 24) u88 88),Z1911,Z1911⟩,(R Z2881 u24 24),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4219 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5383 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R (R Z7165 u44 44) u108 108),Z2015,Z2015⟩,Z2965⟩,⟨⟨(R u65 Z227 65),(R Z4933 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1107 82),(R Z5604 u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z2184 u108 108),(R (R Z7522 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5055 u76 76) u120 120) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,(R Z5761 u100 100),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R (R Z7678 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩,⟨⟨(R u79 Z646 79),(R (R Z5225 u90 90) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z6843 u44 44) u108 108),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,Z2700,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4757 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,(R Z5466 u100 100),Z948,Z948⟩,⟨(R Z2053 u38 38),(R (R Z7365 u44 44) u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R Z3017 u90 90) u126 126)⟩,⟨⟨Z275,(R (R (R Z4968 u76 76) u90 90) u96 96),Z275,Z275⟩,⟨Z1174,(R Z5635 u120 120),Z1174,Z1174⟩,⟨(R Z2318 u47 47),(R (R Z7542 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5104 u90 90) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R (R Z5798 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2544 49),Z7717,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨Z694,(R Z5261 u96 96),Z694,Z694⟩,⟨(R Z1737 u38 38),(R (R Z6918 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2755,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4837 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z998 82),(R (R Z5522 u90 90) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2116,Z7445,Z2116,Z2116⟩,Z3071⟩,⟨⟨(R u15 Z309 15),(R (R Z4992 u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5679 u38 38) u102 102) u126 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2351,(R (R Z7566 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3268 63)⟩,⟨⟨Z492,(R (R (R Z5139 u38 38) u96 96) u102 102),Z492,Z492⟩,⟨Z1491,(R Z5820 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨Z718,(R Z5289 u120 120),Z718,Z718⟩,⟨Z1821,(R (R Z7054 u24 24) u88 88),Z1821,Z1821⟩,(R u63 Z2815 63),Z3823⟩⟩,⟨⟨⟨Z173,(R Z4903 u126 126),Z173,Z173⟩,⟨Z1052,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1052,Z1052⟩,⟨Z2153,(R (R Z7506 u24 24) u88 88),Z2153,Z2153⟩,(R Z3118 u108 108)⟩,⟨⟨Z364,(R (R (R Z5021 u38 38) u76 76) u102 102),Z364,Z364⟩,⟨(R Z1314 u18 18),(R Z5736 u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2399 u102 102) u126 126),Z7646,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3327⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5164 u38 38) u102 102) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z6799 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2660,(R (R Z7824 u44 44) u108 108),Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u79 Z748 79),(R (R Z5337 u90 90) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),Z7107,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2885 u24 24),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23883 ok23883)
