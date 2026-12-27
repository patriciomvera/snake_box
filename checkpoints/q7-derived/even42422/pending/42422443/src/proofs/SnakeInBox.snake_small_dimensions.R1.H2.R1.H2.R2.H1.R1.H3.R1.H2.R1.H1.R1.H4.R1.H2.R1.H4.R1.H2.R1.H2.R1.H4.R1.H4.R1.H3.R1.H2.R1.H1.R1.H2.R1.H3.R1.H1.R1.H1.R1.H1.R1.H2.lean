import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 9298113862040845713436) (lf 1466531) (lf 1466531)) (node (lf 114912858300559) (lf 891789698409218060) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091621) (lf 5460866824533992112136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723173) (lf 622636) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852499029) (lf 107758515421220) (lf 7852499029) (lf 7852499029)) (node (lf 1675403390463279188) (lf 101164465455116) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114909770817677) (lf 105564055797824) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953443865) (lf 138551351017536) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605909) (lf 13557555274) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 11140382756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888187405) (lf 95662612267032) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561454579844) (lf 122604673818632) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693605) (lf 936856481008582724) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 13556596796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 1062972117002059788) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 89619862126608) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 963886874261880876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 127550328922148) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 7674728317161321299980) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 117660831187030) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 16912449612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105180088500219139439820828) (lf 15838576735) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1056863) (lf 936849882931986468) (lf 1056863) (lf 1056863))) (node (node (lf 720662262378037388) (lf 14362001432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 860285394489851912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040927463) (lf 945864786217418822) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 129755928952906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 131952670539816) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 882810540257738772) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 101164197019656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720901) (lf 864783498371137576) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 138550143057966) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 1004418176765280294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985321) (lf 936830091722522644) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670547) (lf 117657408552976) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 138553095848026) (lf 516151) (lf 516151)) (node (lf 778319) (lf 882810542673657912) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 107763280150566) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 981902372551442456) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 945860934235734024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404841) (lf 990902975072010314) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227955) (lf 7453367412465659838520) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 9298239969427482083368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8043744303020015894674) (lf 1062954525352886292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332435) (lf 8707745983091911983112) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 100066497495094) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 9298239977124063477814) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 1004418177033715754) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 1098959680723976212) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410057) (lf 864783491727163416) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 1135039055815114828) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 107758515421244) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 8117504234619358806058) (lf 2105537) (lf 2105537))) (node (node (lf 6509830173) (lf 864776896805077020) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 76972189581324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1044950575089516626) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8117513256112264724548) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 10773348923201055662114) (lf 981870487116922908) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 113813078204559) (lf 1004413776973873164) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573168874) (lf 7453115184498247565320) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 92368641532038) (lf 3416479) (lf 92368641532038) (lf 92368641532038)) (node (lf 11068532865973856010252) (lf 14630469676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7852433429) (lf 122608834625572) (lf 7852433429) (lf 7852433429)) (node (lf 16443662549) (lf 114358605185036) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 14228414548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639145) (lf 1135012667535753280) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 13960208464) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 12348489764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 864793387331960856) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 1004379691844468744) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1004418178778546244) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 15838576700) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 8855274917277769089064) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843418129) (lf 122605478903828) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 74770817515528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 105564055535640) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 119853210615852) (lf 63225878470707) (lf 63225878470707)) (node (lf 990909030104334484) (lf 134153237332004) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023667) (lf 7674755338759085572108) (lf 2023667) (lf 2023667))) (node (node (lf 14161240211) (lf 92368640737296) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 138552290541646) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 16376389748) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 1044943972181000228) (lf 974943) (lf 974943))) (node (node (lf 990878240020267148) (lf 16912449560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081294923) (lf 105012487749640) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 129756331606096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 1080956277062467624) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 891794096455729172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507057856721) (lf 114358336749576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85771571798154) (lf 102265520603180) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443187379) (lf 9298023804341949300790) (lf 16443187379) (lf 16443187379)) (node (lf 5839167513) (lf 1044957720237375526) (lf 5839167513) (lf 5839167513)) (node (lf 140753999134952) (lf 91269397528596) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 954848892909928580) (lf 963849491537641488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 954876376337989708) (lf 1564855) (lf 1564855)) (node (lf 6510321745) (lf 909828286174543928) (lf 6510321745) (lf 6510321745)) (node (lf 1958079) (lf 120957419880486) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 1135039055815114776) (lf 1269903) (lf 1269903)) (node (lf 44535388921925) (lf 990866691188293640) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241449) (lf 1062960569982378058) (lf 15638241449) (lf 15638241449)) (node (lf 3522871) (lf 9002893914660080746552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 12214255660) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 122606686879780) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 8707908112678497615880) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 864793393975787578) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 116560715481146) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 12819251250) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 8707754996888236507156) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 92365419511832) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 114355585286204) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 12348522552) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 113260167282716) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 765688908842614796) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 1062972121699680338) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 8707908145663846449220) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 783718697226567720) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 1004418175020449804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 9002641686692668473352) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 113254932774956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 114355585286180) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 134149814779916) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1135012667535917120) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 14966997074) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345131228) (lf 13556596772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736230924) (lf 105558217064472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 105012487553032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676933) (lf 1044942872669577284) (lf 15906676933) (lf 15906676933)) (node (lf 3490067) (lf 114362363281476) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8855301938875533361192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716465226540220432) (lf 12819005460) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722695761) (lf 1062924286098178056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 131952334995480) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920815357227327522) (lf 819750796135940142) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1761367) (lf 14966636582) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 8707800028486463782924) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 9664036880) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 131955623329876) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 891817741525762098) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 1098992666072973348) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 6443073560) (lf 778273) (lf 778273)) (node (lf 99739700883462732043010058) (lf 1004410478170505224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 1062972120894373958) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 127558113624156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3424615) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 954855486422417448) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222074355730) (lf 936830092729516052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1085498367919587536) (lf 129751499767816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3154255887) (lf 10939367468) (lf 3154255887) (lf 3154255887)) (node (lf 16376070322) (lf 117659958689846) (lf 16376070322) (lf 16376070322)) (node (lf 1549291054145634328) (lf 11409285162) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140753999036600) (lf 114359142055956) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14429642899) (lf 85767007469592) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 1080980466318344268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 945857083193573432) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 11408998442) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 85767007600668) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 1062924286098661384) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 1004418179583852624) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 8117513249515194957880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 864793387331960876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 778276) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 7674512144379207122956) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512728588) (lf 981886984287633466) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 1135009369000869946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 778300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 9002920916466635718676) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 105557411594264) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 1135023662652194900) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 127556167467068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 114361557975096) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 131951865233436) (lf 12953329821) (lf 12953329821)) (node (lf 100344827939109294114947084) (lf 14966423564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 1062970471157170268) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211591) (lf 9003056051943247773766) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 92364077367336) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 1044940126306500620) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 666607515668217864) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 6443073580) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 120959097602084) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 8707691942095406694412) (lf 16443547861) (lf 16443547861))) (node (node (lf 82814444134824463330082835) (lf 1080977171206242382) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 14362001484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 15570821224) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054703836) (lf 15838576676) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521223348365) (lf 1135012667535654936) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 860280996443275272) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1098986074036666436) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 134153572876356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 116559507521576) (lf 57727112241189) (lf 57727112241189)) (node (lf 131955422773392) (lf 1004400583371014164) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577312605488510992464) (lf 765686707470549000) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000833945388945089052676) (lf 927831143905607708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 116559910174766) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 1004411579695415334) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 9932406804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 1080943082922672144) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311901) (lf 131955757547606) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1004418177570586674) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 93469628776486) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 113256140750872) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 909832137216704520) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040680) (lf 1004417079669555274) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391789) (lf 134155988795496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237576) (lf 8855401018067335692328) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953375891) (lf 990873288258060308) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 891787497708158984) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 131952334995500) (lf 9731956871) (lf 9731956871)) (node (lf 16376070292) (lf 1135007169977614390) (lf 16376070292) (lf 16376070292)) (node (lf 51133398278219) (lf 882798991828877354) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 828743699323617300) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 1134992876326060056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922744) (lf 119853210615884) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 1062950674377728056) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 114360618450986) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627507527822) (lf 102265050841116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 860268902083624972) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846266603) (lf 1062972121565462608) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 7674755369545411149892) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098951421958) (lf 3309941) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 33538124898317) (lf 105558217064492) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158341) (lf 101161445556260) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1098955282677268492) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 105564055633984) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 14966882372) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 8117513229723985657876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 117653515894808) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 1080981565830070358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 129754720993336) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 981870486714155036) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 76972189777932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1062977062656868447) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342663) (lf 9003074085033454960744) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 24741763391493) (lf 8043744272225569259548) (lf 24741763391493) (lf 24741763391493)) (node (lf 131405666967751) (lf 1004411577950584844) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063399416036) (lf 630578717038575624) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403915789) (lf 13825065004) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820693) (lf 122608700391460) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 9395732492) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114909770817673) (lf 1080969474624847936) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416639145) (lf 927847081589702720) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294557) (lf 13556768842) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 11408850980) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 95663954444312) (lf 33537050976269) (lf 33537050976269)) (node (lf 125357547602052) (lf 12818571300) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564549) (lf 1004417079266902084) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 13959299132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 7822239234749645635624) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 1099000914021089292) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 765686706262540296) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 1080953530431176720) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 116554675683372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 129755190755364) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 8117450174931155845132) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 131952334995552) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 117661569302606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121531399715726983196) (lf 15839518828) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007727) (lf 1044942872669356068) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 14630469656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575395639430) (lf 1004400582565707784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 945864779774967878) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 115462680232016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 138549740404776) (lf 57728185999397) (lf 57728185999397)) (node (lf 63227757764691) (lf 882786897200971796) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507192107217) (lf 9127297032) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 702640716170477700) (lf 92369916264488) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213598867) (lf 837769591349788726) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 990883183862710310) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985273) (lf 1044916484390027284) (lf 17248985273) (lf 17248985273))) (node (node (lf 10537312389) (lf 9664462864) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 16107044960) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 882806688410271800) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 108862791794726) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 117654187327512) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 945830694914506760) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257833) (lf 1004423676739420234) (lf 15638257833) (lf 15638257833)) (node (lf 3277107) (lf 7748515317645549535288) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 11677319212) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 1062930883168428052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 8560181037701221892104) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 927841589735833654) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 105565599039546) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 1062942977796333610) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 7748515297854340235284) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 11274616856) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 954876377143345230) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 108858027065404) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 11945869362) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214797329) (lf 8855301932278463594524) (lf 2214797329) (lf 2214797329)) (node (lf 59929625501773) (lf 122604942032908) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250187) (lf 1044950569250971730) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 9002956971651933814852) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 9298140883638609985564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405532684431) (lf 936825694683004940) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554371817700) (lf 8117197971152999383048) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 92368641532036) (lf 3473789) (lf 92368641532036) (lf 92368641532036)) (node (lf 1433647) (lf 786476) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 111063492804644) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007283) (lf 120955675049996) (lf 2007283) (lf 2007283))) (node (node (lf 936836693155233932) (lf 14362894422) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953526441) (lf 7896161332227578953792) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767885) (lf 13959422032) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719069) (lf 491556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 963872580610506776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 860268901815189512) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 990899676537126980) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 16375513148) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 105564391079976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192721) (lf 747678908379611156) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 891787497707962376) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 1335320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225610002451) (lf 131948912312364) (lf 63225610002451) (lf 63225610002451)) (node (lf 1098999269653364884) (lf 134155384815652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023655) (lf 8117477196528920117260) (lf 2023655) (lf 2023655))) (node (node (lf 14161436819) (lf 756683907336044560) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 117661971955796) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 860288695843356722) (lf 139103053717661) (lf 139103053717661)) (node (lf 909407) (lf 1098987168514752548) (lf 909407) (lf 909407))) (node (node (lf 990879889489035404) (lf 113254932774936) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829174317131) (lf 122604673794056) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 1044943972181205062) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 134154378182736) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 1134999473396219944) (lf 128105521160359) (lf 128105521160359)) (node (lf 102157552558725185994768402) (lf 1004411578487455764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347153) (lf 115457848393736) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85771370446980) (lf 105564055535660) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443138197) (lf 12214435894) (lf 16443138197) (lf 16443138197)) (node (lf 6510272537) (lf 1062972118746890278) (lf 6510272537) (lf 6510272537)) (node (lf 1153056760913526968) (lf 101165002326036) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1237015) (lf 981863890047156240) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 963886874261880908) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 1004413779926663224) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 127554489745446) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 51132727140427) (lf 1004423672310235144) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175145129) (lf 1062972121162809418) (lf 16175145129) (lf 16175145129)) (node (lf 3359035) (lf 7674737348549831868472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 100060658843692) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820755) (lf 105014769303588) (lf 6241820755) (lf 6241820755)) (node (lf 16443662515) (lf 9003056017858387312648) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 12483584058) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 12483035194) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 14966734898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 9002902902068126203924) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 1080956277062172696) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 963886874932985940) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 115455096930364) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 107764488110136) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 116558702215196) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 1004396184787566604) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1098993770618060882) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 9003056050843736145988) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 819747494782402600) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 990896930777956364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 666607514057605128) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 116553870311468) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510330785989) (lf 115461539381284) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549861) (lf 828739301277106188) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 116553870311459) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 9298239982621621616704) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 14765514844) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975724) (lf 13959299108) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86322065875085) (lf 963875879145439256) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 74773166325768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 1062957277017636932) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 120959433146436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 9298023796645367906344) (lf 1384489) (lf 1384489)) (node (lf 132505178595473) (lf 9932890132) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084186193) (lf 1098953083654012936) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 42333143965709) (lf 89620667007004) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920813158002606098) (lf 864786792409727022) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5839151175) (lf 1004400584578973734) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 9002956940865608237068) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 79169937834000) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 138552693194836) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 1004411580500721714) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 1062977062656868388) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 131948912148504) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 891817738707189768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 1098987173548294214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 129757136912476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3506535) (lf 4764852231) (lf 4764852231)) (node (lf 127555698237606) (lf 8855392010868080934952) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410953392339) (lf 1004417076045676564) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837136) (lf 134149546344456) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301739535) (lf 113260637044780) (lf 5301739535) (lf 5301739535)) (node (lf 134152768077972) (lf 12214599734) (lf 134152768077972) (lf 134152768077972)) (node (lf 1549291054145634328) (lf 14966669354) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140753864818872) (lf 120956211920916) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12282159239) (lf 963856087935844376) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 1135023662652096588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942183) (lf 1004418177973239864) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 107763548586026) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 954848888547016732) (lf 1826967) (lf 1826967)) (node (lf 59928551710789) (lf 1062972116733624328) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 990906273606893648) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1098986069003108412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 12482723884) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995625029) (lf 1826852) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 8559955859918876213260) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 102265520914490) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 963872581281824826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1826876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 8117504222524730900500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 360472) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565911115702338) (lf 9298239993616737894484) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876069) (lf 127550328922172) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 115461069619256) (lf 3326211) (lf 3326211))) (node (node (lf 12953329809) (lf 138548935098396) (lf 12953329809) (lf 12953329809)) (node (lf 100344827939109294114897932) (lf 860285394758287372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1062970465587028060) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 8117504252211544850506) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1080956277062205480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 1044912086343999500) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 7305577260705321746440) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 131948912148524) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 120952655151140) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 936825693676208140) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1135020366734786638) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 14630469708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 15570108511) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204256988) (lf 16375513124) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682645) (lf 622616) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 12818907144) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 1099000917779185732) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 114362497499206) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 117659019165736) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955422773392) (lf 828743701672427540) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577380161132323242064) (lf 7231889363602151653384) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 81000834017446539126980612) (lf 92369915838504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 117659421818926) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 1004413778718703654) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 828743699055018004) (lf 16577896681) (lf 16577896681))) (node (node (lf 10182981046450943836164) (lf 9664299024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 138552827412566) (lf 68723570745373) (lf 68723570745373)) (node (lf 794719) (lf 1044940128856637490) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 97867675353126) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 1080977167783411736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 909801897895477256) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 945866978798223434) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457325) (lf 134156257230956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 8855419032465845207080) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 1004423673115541524) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 909801896486076424) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 11678277678) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 891806191083634730) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 882786895388966932) (lf 8255332411) (lf 8255332411))) (node (node (lf 2214797333) (lf 92361929850904) (lf 2214797333) (lf 2214797333)) (node (lf 1153027620231119008) (lf 1135026961187029068) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 1062972119954849848) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 127554758180906) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 837755297698627612) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 666609717040283660) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1099000918584492112) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 8117477227315245695044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061028098951421956) (lf 3342709) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 59927477723179) (lf 954868679756480556) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 122607894986788) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 91268860657676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059465) (lf 927847087293972544) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 13289119814) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 8707908119275567382548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 6442811416) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 1135024762163822678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 134152767569976) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 85768350040092) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 882810539720867852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 1099005865245966440) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 963856088607408156) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912858267791) (lf 909832137485139980) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723149) (lf 14227767340) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852433477) (lf 108864469516324) (lf 7852433477) (lf 7852433477)) (node (lf 1675407238955302996) (lf 107761535320076) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 720655664502898824) (lf 1335372) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515703) (lf 105559559340096) (lf 1515703) (lf 1515703)) (node (lf 68725718605901) (lf 14966931530) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245805) (lf 936842186350477348) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 12214255640) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 860264503768612872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 945863686705791044) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 14764703804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 8855256902879259574312) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192781) (lf 105013292859412) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 9127100424) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 100066497314840) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1135023662652096556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 129749620613156) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 8707745985290935238668) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 9663873040) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 13825212494) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766869) (lf 16376127604) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007711) (lf 1062957271447273508) (lf 1007711) (lf 1007711))) (node (node (lf 990879889489084564) (lf 786456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 860288693024784392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1004418178912763974) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 120960238452816) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 927833887450169384) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 1004410478975811604) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074449) (lf 107761266884616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 702640716170477700) (lf 1080956280485314600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 105565330604086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1004423674323501094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 1062930883167944724) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108525670533) (lf 131951059927056) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581247) (lf 16912449632) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 1004410481391730744) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 111061815083046) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 1135024762163740696) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 1004418174752014344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175145189) (lf 1044946171204460618) (lf 16175145189) (lf 16175145189)) (node (lf 3326259) (lf 8117450199120411656248) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 1135002771930857516) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 1062972117538930708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 8707754990291166740488) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 100066497658934) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 864793388137316410) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1062972119015325738) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 8117450179329202356244) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 954855485616750616) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 963883576398102606) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 122608834625596) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 114361155321906) (lf 3162371) (lf 3162371))) (node (node (lf 4362346521) (lf 9298023790048298139676) (lf 4362346521) (lf 4362346521)) (node (lf 51132727140365) (lf 1004393985764278284) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250155) (lf 1062964973599031378) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 8707854102468317904964) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 1080949679992864796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 1004417075508805644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554573168868) (lf 8559919828922833928200) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 16107044908) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 111057050353700) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 127552744914956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233928) (lf 1335392) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581241) (lf 963875879816708160) (lf 1581241) (lf 1581241)) (node (lf 68725987057749) (lf 14094426194) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 13153894436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 1135009369000722456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687883271) (lf 666607518017028104) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241477) (lf 1004423676336767044) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 108864805060676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 7822284270745919422504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396716473473078771788) (lf 1004393986301149204) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946281) (lf 909801896485879816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 1597464) (lf 1155085) (lf 1155085)) (node (lf 63225878437907) (lf 138546787385388) (lf 63225878437907) (lf 63225878437907)) (node (lf 1098995421161226388) (lf 1004396186532397094) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023639) (lf 8707773006888699510796) (lf 2023639) (lf 2023639))) (node (node (lf 7748434236364146507923) (lf 7600815242275805528080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 119860995244116) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297944788) (lf 122607492366386) (lf 138553297944788) (lf 138553297944788)) (node (lf 115457138689183988937637950) (lf 1098989367538040868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 116553870311448) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 882810539452432392) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 1062958376529264710) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 129756465823826) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 927833888658145320) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 909808494965243924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9445818464107210014928) (lf 120955406614536) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85771571798148) (lf 1335340) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443187349) (lf 113261912113206) (lf 16443187349) (lf 16443187349)) (node (lf 6510256153) (lf 1099000915765919782) (lf 6510256153) (lf 6510256153)) (node (lf 140753999134904) (lf 9932603412) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 5838921751) (lf 864776894657298456) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 981901273039798348) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 936849883938816056) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 129753513033766) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 9297915703657241051164) (lf 1826971) (lf 1826971)) (node (lf 59928820162635) (lf 1044909887320743944) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110461608) (lf 1099000918181838922) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 8707773031077955321912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 100062001020972) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933445) (lf 122606955348004) (lf 5704933445) (lf 5704933445)) (node (lf 16577880275) (lf 666609713080860684) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 102265520750650) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 131953878499386) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 12819300408) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 8560199058696801173524) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 1134999473395925016) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9298122900026426048596) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 122609640030268) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 108863999754296) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 117658213859356) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 12818939916) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 1099000918718709842) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342661) (lf 9003074065242245660740) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 1335429) (lf 1335429)) (node (lf 30239321546759) (lf 864783491727196200) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092016033906830) (lf 990868890211549196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 6272559592575707807752) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 756694357259911184) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 117653516156972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206611) (lf 115455096930340) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549845) (lf 7231952416195958210572) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570207763) (lf 981897979403911246) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 13825065036) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 14764728412) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 14764703780) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 105559559241752) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 122604673597448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008067021611204) (lf 1062957271447494724) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195157) (lf 127556503011396) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 11274911784) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107839694) (lf 14966489108) (lf 16107839694) (lf 16107839694)) (node (lf 111225898279995991999184976) (lf 91268592222216) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 42334217707533) (lf 837759151358033948) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289920815357025861650) (lf 9298023799943902789678) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 882796792805621798) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 8707854071681992327180) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 927820693310373904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221912093) (lf 119861129461846) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135028616763703452) (lf 1004413779524010034) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105567) (lf 1099005860212703268) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 138546787221528) (lf 778267) (lf 778267)) (node (lf 99740291233316286277107722) (lf 891787499385962504) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1908841) (lf 1099000917913403462) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 134155183489116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 9298113868637915480104) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211795902611) (lf 945837291984273428) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 828737102253850632) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301985295) (lf 119857706909740) (lf 5301985295) (lf 5301985295)) (node (lf 134152768077972) (lf 131953610063926) (lf 134152768077972) (lf 134152768077972)) (node (lf 189121772027928) (lf 1004400584847409194) (lf 189121772027928) (lf 189121772027928)) (node (lf 8389615723) (lf 129752305074196) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 981870486713761816) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 981902372551442508) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 990893079467360312) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 108863060230186) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 9297942725255005323292) (lf 1564815) (lf 1564815)) (node (lf 42336231399437) (lf 1098983321566609416) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 1044949469739343952) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 990906273405468732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3195253) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 102259682132012) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 122607492284452) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 9002677717688710758412) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512712200) (lf 1080966176089964602) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 8855419042361449857082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 13154902084) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 8707800032884510294036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 5100634136) (lf 14698111123) (lf 14698111123)) (node (lf 11953868503918561476612) (lf 981902372954128470) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315726437) (lf 129749620613180) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 120958627840056) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 954848888547278876) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1004400582834143244) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1099000919389798492) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260743) (lf 8707854109065387671632) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 1134999473395957800) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523155985) (lf 1062954524816015372) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 7453151213295266594824) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 138546787221548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 122610311200804) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007253) (lf 1044912086343712780) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 1080980469741125716) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 786508) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 15571083368) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056891) (lf 891813885987192868) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 13825064984) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575865442498) (lf 9127583752) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 909835982755938374) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 114362765934666) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 119858042454056) (lf 57728185999399) (lf 57728185999399)) (node (lf 131955422773392) (lf 1004403881905946644) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577380161132323209296) (lf 8707628889501600137224) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81000834017453136196747268) (lf 819747502097350696) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550824083) (lf 11677728814) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951430) (lf 1004417077253636134) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 891794094777729044) (lf 16577896633) (lf 16577896633))) (node (node (lf 10182981046451145187332) (lf 113259361976336) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 14630518874) (lf 532543) (lf 532543)) (node (lf 778331) (lf 1062972119552196658) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 101166210285606) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 963886874261880856) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 1004413776705437704) (lf 129206509461643) (lf 129206509461643)) (node (lf 1621353597059760168) (lf 1004418179181199434) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3359023) (lf 7231952437086679138354) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 1080956277062631464) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361344659) (lf 1044940126843371540) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 1062924286098374664) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 837769597188259894) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 963870382258569270) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 909820589593149482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 936830091722719252) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893641) (lf 819747494782369816) (lf 1677893641) (lf 1677893641)) (node (lf 140750441922720) (lf 131948912312396) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990885) (lf 1098983324787834936) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 129753781469226) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830097) (lf 105563585773596) (lf 2214830097) (lf 2214830097)) (node (lf 51132727140421) (lf 1004384090159480844) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 990907373118521426) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 8117504248913009967172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 105559559241772) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 6375833636) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955417700) (lf 93467883945996) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 88520417976457) (lf 963875884313002048) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 12885688384) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 13288333382) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 9003056024455457079316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 138546786959384) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1080983764853325914) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117)) (node (lf 3440907) (lf 13153894460) (lf 3440907) (lf 3440907))) (node (node (lf 1368227) (lf 1134992876326453276) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 882782499154460684) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824868412175078228012) (lf 1099008064269221996) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195211))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 10773096719422698307588) (lf 9298122869240100470812) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405532717255) (lf 909804096918732812) (lf 131405532717255) (lf 131405532717255)) (node (lf 131957302051044) (lf 7305541231908302716936) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 92368171745412) (lf 3391869) (lf 92368171745412) (lf 92368171745412)) (node (lf 11068532865973856059404) (lf 14362001452) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5704818709) (lf 108858027065380) (lf 5704818709) (lf 5704818709)) (node (lf 16980549875) (lf 111060070252556) (lf 16980549875) (lf 16980549875))) (node (node (lf 7674566190327676371080) (lf 14227767331) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106115288719529) (lf 1080969471202000960) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398229021) (lf 13959299135) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180253) (lf 11945787428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569877) (lf 954863182198259736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026937276495052932) (lf 630578720997998600) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 945863680263340100) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 15570108476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3293529) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 102265856147496) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750395921) (lf 81370236092436) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 828737101985251336) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 102265520603160) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 117654187327532) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 129757338239012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 85771570872336) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 16375513183) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 1098986069003108388) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 16107044888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 1004403881100640264) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 990900776048754758) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 127557308317776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 92365419806760) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 891817739512496148) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303419347177) (lf 111059801817096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79174300680324) (lf 100066497314860) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416606357) (lf 7822284278442500816950) (lf 12416606357) (lf 12416606357)) (node (lf 6510272597) (lf 1044926379995160614) (lf 6510272597) (lf 6510272597)) (node (lf 17248886969) (lf 1098959680723779604) (lf 17248886969) (lf 17248886969))) (node (node (lf 14295474325) (lf 954842291477512208) (lf 14295474325) (lf 14295474325)) (node (lf 1564859) (lf 138554572243056) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 1004411580903374904) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 114360350015526) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 131948912312344) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 990896930509520904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388457) (lf 1062960575552520266) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 8707746009480191049784) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 864791188308672556) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 8560199052099731406856) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 12482871354) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1099000916034355242) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 8707745989688981749780) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 963862685005709336) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 8855401038958056620110) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 111057050353724) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 127555295051826) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 10469605404) (lf 6509830169) (lf 6509830169)) (node (lf 59928820162573) (lf 860280996711710732) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1062964968028889170) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 9003002007648207601732) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 9298239962830412316700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8191291231262545068174) (lf 945832893937762316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 16912449580) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 122609103093796) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549875) (lf 129751768203276) (lf 16980549875) (lf 16980549875))) (node (node (lf 936836693155217544) (lf 1597536) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515689) (lf 1080969471202164800) (lf 1515689) (lf 1515689)) (node (lf 53332555767837) (lf 14093639762) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 13288128548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663780156267462668) (lf 12885426200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504854511682) (lf 1004384089891045384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443613413) (lf 1044942878508122180) (lf 16443613413) (lf 16443613413)) (node (lf 3424531) (lf 111063828348996) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 864783493874843688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396644407632502292496) (lf 765693306889125908) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856946257) (lf 1044909887320260616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42333143932939) (lf 10939531288) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289668611578869858322) (lf 819750794793762862) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1098999269653250196) (lf 12819152934) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023607) (lf 8117504218126684389388) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 756683908678221840) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 14227865684) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510666338460) (lf 882803389875388466) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105595) (lf 990906273405468708) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 117653516156952) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 882780300131205128) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 1062958370959122502) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 134154512400466) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 7896161319033439420456) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 127552476479496) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 1597484) (lf 1171471) (lf 1171471)) (node (lf 12349489300) (lf 116560447045686) (lf 12349489300) (lf 12349489300)) (node (lf 189122443133012) (lf 12819185706) (lf 189122443133012) (lf 189122443133012)) (node (lf 135256306679992) (lf 107762072190996) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12282159251) (lf 10469212184) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601592) (lf 116554675683404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 945860937456959544) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 101166478721066) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 10469343260) (lf 1237135) (lf 1237135)) (node (lf 44535388921869) (lf 1062954524547579912) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 945870277333106768) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 7748569360841078079544) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053944578863022218) (lf 1135007169977434156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852433491) (lf 1564708) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 927843788759089210) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 138550948364346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1564732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8707773011286746021908) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 100059182366744) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 981901273442500692) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 120952655151164) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 111063023042616) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 10469769244) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 9396019212) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712109) (lf 1044956066809110620) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162439) (lf 8707908146763358076998) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 11274649640) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712209) (lf 1004423672578670604) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 81372987424776) (lf 16175194347) (lf 16175194347))) (node (node (lf 80396297311661228071944203) (lf 89619861700624) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 119852807847980) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 122609640030244) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072821) (lf 7453313345080875483148) (lf 2072821) (lf 2072821))) (node (node (lf 5570453523) (lf 113260637192270) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 14227767372) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556749) (lf 14967079004) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606910172) (lf 15570108452) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572230797) (lf 1080969471201902616) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 1004393985495842824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1062972120760156228) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 113260972589096) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027440272) (lf 801722103908155412) (lf 14027440272) (lf 14027440272)) (node (lf 13577380161132323242088) (lf 93467615510536) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42334217805837) (lf 864780749122306076) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 11677564974) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 1004410480183771174) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 9003056020057410568204) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187346) (lf 79171280011280) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311917) (lf 14362083414) (lf 68723839311917) (lf 68723839311917)) (node (lf 138553297895580) (lf 1004417078058942514) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105535) (lf 1099008059235991588) (lf 2105535) (lf 2105535))) (node (node (lf 778263) (lf 963883575726948376) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 1004411577682149384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621357445551800420) (lf 936859779543466058) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375405) (lf 129757942218856) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 963862685677174824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 1004418175557320724) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011597586640) (lf 7231952413996934955016) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9731956875) (lf 10939531308) (lf 9731956875) (lf 9731956875)) (node (lf 16376021140) (lf 1080963973643862070) (lf 16376021140) (lf 16376021140)) (node (lf 1794139) (lf 882810541734133802) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 134150351650836) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 85768349646872) (lf 14429905047) (lf 14429905047)) (node (lf 106115624272032) (lf 117654187327564) (lf 106115624272032) (lf 106115624272032)) (node (lf 106994141370981130044981282) (lf 1044936275599810616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 111062083518506) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 9297978754052024352796) (lf 1826959) (lf 1826959)) (node (lf 59929625469003) (lf 1099000913752653832) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 1062963868517261392) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1099008059235991612) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098481635332) (lf 3277173) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 12885426220) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 105015708942372) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 9395535884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 12885524544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 13154115652) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 9002947938064399990804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 116553870049304) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512599404548) (lf 9298140915524447191126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 891820491177246788) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 127555697705016) (lf 3260681) (lf 3260681))) (node (node (lf 319523) (lf 963856087936237596) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 828739303625916428) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 1062977068226936936) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 9003002015344788996178) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 95668786282536) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 1062926485121916940) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 8707529810309797806088) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 927831143100301328) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 113256140750892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 127556167467044) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549861) (lf 7453367388276404027404) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 117658683703382) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 16107044940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105181121531399715726983244) (lf 15839256684) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056879) (lf 909828284765110308) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 14227767320) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583311200390) (lf 14966390792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118569510) (lf 1004413780866187334) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490077) (lf 120959835799626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 11275075624) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107839632) (lf 81370236289044) (lf 16107839632) (lf 16107839632)) (node (lf 13577380161132188991568) (lf 97865662087176) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 86321394720907) (lf 837761900606865448) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308986035) (lf 131953073193006) (lf 16308986035) (lf 16308986035)) (node (lf 999917328870719638) (lf 945847187588923430) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577798329) (lf 909808493555646484) (lf 16577798329) (lf 16577798329))) (node (node (lf 10537312403) (lf 116557896908816) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 131956025983066) (lf 516155) (lf 516155)) (node (lf 778327) (lf 122607895019576) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 11140562982) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 1135023662652096536) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 936823495659749384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145191) (lf 990902981514461258) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 7305793459875714990136) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1134999473396383784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 1044916484390510612) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 1098953083654209544) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 1080963973644025910) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 936842187357421610) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 1044916484390223892) (lf 16980599027) (lf 16980599027))) (node (node (lf 3825410069) (lf 837761893560287256) (lf 3825410069) (lf 3825410069)) (node (lf 1153027620231119008) (lf 138546787385420) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 107764957872188) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 7231952432688632627242) (lf 2105585) (lf 2105585))) (node (node (lf 4362346525) (lf 864776895462899740) (lf 4362346525) (lf 4362346525)) (node (lf 59928820162629) (lf 105012755988492) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1004423677276291154) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 8707800059272789360708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124849165) (lf 1135012667535654956) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820741) (lf 107764957872164) (lf 6241820741) (lf 6241820741)) (node (lf 1675407238955417684) (lf 97865930522636) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 114908697043081) (lf 981890282822516800) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294605) (lf 14966898758) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 9003074038853966594068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944730714125) (lf 11677319192) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554259650) (lf 1135039055815114848) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 13288128572) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 8043735265026314502172) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 1004410478438940684) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 1099008066416705644) (lf 139104396091627) (lf 139104396091627)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p28158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40a60239028a26b187432a5133821a017c11642a1845208bc2d582a0a2630a7407180db010144be01c8378a25b43441bc47c790fe1f1a892d1250d0144ae30e864ea2531a04893c379224b1fac43c51238226441a890c1f106b9447e3cc8878a23b017c889822ca23716441c351198bfe18042b8511782f2022a1d2c0670b620e9288ac2010dca1b7c162511381c6037c012437986c20de2879ced31f0a060c7454ac588de12242428ee294432b14879896305fa2882879c30121e5444637185290e292b164c78ac505fe28aa887c34b01b640ea3d0c7e10f4144363728320870b01041c2510b8c32185c2b851098e621ce4388510786c200e409c90d106f13ebe7cc8ed708f63eba882c36d0bce15c2191c3470645440e0908464a20343ec87e50ff993a11ac64b4263858a00941318177064943f602d822e88bf150c2a2845ea1f716bc2d5874a856707ec15950f9850a39da231c36f0242118a87bc6e5064542263ad908886b71d741ad50f586de118a879c98505f6263a878c59900a216f403b90ef90ba1de641c8778a13307f42d3822a90cf03441a086130ea610ac84c863d0f7b219c3de50ed81a20a52192c347064943ae1a386e5064943a62f380a904dd0a8e1a582a2a1cf0d140f88356a1cb15e42de4625853e188631286210ae1135625984d486eb0d841ba50e19276279c0588a808f6709f43d94ead9d5a438475183d31d69438675690e107a23a92871c57906f143861eb8ead9d5a3aac1f48e9e9fb70f941f083cf1fb5437e765815d1c81437639c872f0da1436e01a90d6a1b307e404a8260a1af15fc1bd47b387da15fc2e9836103f2024401a82610f660dea3f5c8390fd5435608a803708fa412c869d04502711e6641c8798a1a31fb43cdc7d30f35407e2d8901ea19f221c4448868a19b1d741ae43538e9e0cf40f6833706a5432e3a88350a19314ec3a9842b0a95431e0f9835ca18b0d841ef857f06ed41ee2be802d20f5430e85187590e9543061b585470a8a0e9285fc6bf0d8e1d2a556c15d091204e23dfc8810f7d043e08785f50bee2d7a087ca990be62ab2084c10f0382042285ec0dd020d3fb685e85850b023fb285ecf250afa3c9a85dcf0d046e3d0285cc5710d0e180a85bc12b08cd42d63ba87e4805300bc0148ea0935b131c26589aca11f0cf484750b3805e0dda858c2e7203d26fe26384cb137d42be04f83c0a15b05c40b683c0a1571514306802502d60762848c33d0ea6424484c90a98faa429e44887bc9d933ae411b8ec88f3b22243ce50a590ce2022851c6e10dbe15c2850c1f3213f036c08640cd9e263d1c11b8e488193032400880cc845b07f4116509d813e0f0a80fc1fd203d426e7d483d31f390d7e1a2835ea133184c10982948823151c07384109fbf027c1e24eb1a1323f7c1f58eb0a1330fa41f78ea09feb3abc7fa83ed1fb9425e2c485db0c0d425629d81ed211e152c849c7dd1083210c420509186820bec847c1ed06a9423602190390049422e1a386ed2113185c3a543838a860d1c377874a8357011c1c141a9835206f40d550878922044c09d420d8af60832842c59d00aa0e52841c07521031e9c3bac8830ee941fe07f8084a0fb1874329507b83ea41e6140820ea0ef05f429a46d38dca1d2a367c6d30e621b3a83ac75b0e2141ce0fa820ca0df0f9c837507190c21ea2837c0eb0c6210c2836c245201541ae37983ef0bf941a601483e701d602ea833c7670fc541962af85590741416e0fa803320b5418e0fa8273041d1e5e2e9827d0bf51db63f4876d0f2e04ea830c3770bfa417e3f3886190fa218282ec0fd0185415e37a86828f67415c3d9505b8506083a82cc6b902ae0bca3fdc7fb20af22043f150558ff622043d24021804200441c1420b806a07e413a85870415414e00b801101fe020a828c56d0aba0e1a827c6470c821d2a826c47d022a04ea825c585041d412635c81570981411e09d90458f56410e43287968eff1fec440877ea0831aec360874aa07f01141c1503d8c36194a81dc61d0545022e37184ee8113022c00780888ee30db43b846578b4e092c1748063045d194632887330cad1dc62f380a907851dae2bb87750ef21dac3b8887510ba1a042a985bca073047408d81d8a06f0da42c883828823189c208503586960a8238dc5470c4e105238cc7190e5e1c6a819c54708211fde41c87f690cf224443347ef91021fea3b3c7670fdd40a61b49028a06322043d9502f8fe21ff2816c3d71f2520663b68818a05716641c948598ed621623e1c76d0f851fc63b587f0a053164c2528386a04f0da42c68382853b0d2c14e47c186d20e0a3dac7c110fa1ed2812c0f5107e1e2643687888c1b05440aa80248c1318342ad8608829f054c0a7802486bb0d141ae50238dc605c427750218ca6162432a501f80ce08ba80ec33d06a5406e03e807f0049406673e82831eb9405e73b8f1904fa3c0a80ac1fd052e09a2809c46b08fe3f0a808c1bf038e069a807c16d02e20f127e6d00f1f9a0fb47e0500f87b60f547e3500d838207240d3500b83ea082a803d0072006402658e842b1275401e58f90059686109c4a25003884a106c592500180be018c0ec4fff808a0e1a77cc46d08fe3be2736cfff200200a40168e6ca0033ffc70980331c013ffe0158031006e380a7fec27b05023c0a7fdc1ed06a1) (q (ReplayFast.packedGroup 6 0x46ae30880d30f1946a67d482811e2545b630d916c844f089c1608024a34f1d8c863416d82d605b480d51a5818242aa8bac16522e9468e0b5816d004946860b981d8a2eb0ccc8ba50cd83e64332405c82b1015467e0b790ea8e2f1cc439c8716a33b3a2c74283d11d0d466e12e8f50a3330f547cb51978d621d2a8cac3a9232718541fc51918dd20c8c337c66f0e95463e0f8876306b9463630a8292a31716f48c4c8590f4d461e01a80bca30b01740415183a3060fac1ec8f8ea3073e4c1ea8f9ea3031bb4192517f81a2184c3c6517d82ca0cac0c6478786721d4480e40f18f0e03c28bdc0d101e145e628a874f0a9545de0b291758db20c6a8b9c5dd04d545c62c98386a2df1d448b5516d8ec619528b5d01d0dfe45a642787d6a2cf01141c051658f5e1fb226ec6dd075213728b1c6ef09e5458627984f108a614da8afc42b2281457602180c4a2b740748a480f0a2b321c431d47a18f4222328abc05b045942ce859854aa2ab169c11651538b220dfa8a8c17109e1453e2d883a2a29b0724083507182ce142436b84dc8e3f41c42fe463f8262062a31cc63f0e3e18e28a5c755203945263c587dca28f036c81a51458eae40728a1c0db21b545063ab901d2127424c2a5513f90a218f289ecf9307c23a2a88ec09f019544061ef8e8490e31f7c43850f98eca1f8a876d0890109438e2a58841908221ba3c3c8090f0d436e30e9034a1af189c81a4faf8c2a0a52562cac51f5d435672284851ca5433e2c6837ea19720643f450b9a19e1bfa859c6ff109e20f284ac23f1e2d1df63f5877ca04b07ac21380b5204a152a844c05700b207623b7c76f0ef91cb60dd872c8f1b03c431d878d10e1421e30d8412a0ff160c894506b81a603ca831cf0d0b063c6a830c8510c75412e30e829ea0571f2c18c42638402098a7fdc58f21713fd61b09060854307f4150462586961892758c1fd22012ab60fe911c912700ac55648918b0a415a447c57d20d50cf619e909491133ac47fa488787da436a441c02f21c52206370908890ff0a0487c487d868643b243bc33d219521b60fa90d490d70d8486b486586c242ca42ac3632055214e01b904a90871614831420d83ea083241cc039210d20b601e907e855f07ec157420783ea081a1aac33d06a90a4e1a1829284c307e4130425f83f2097a1dbc365076d152e29d854a871f0d8c1c7439586c60e52172c34105c9086e0fb821a852b0d0c14a429186860a421d9c36507650b8e1a082e2841307d4104420f83ea083a15ac1fb05690ac60fd82b08fc30cf47fd4351867a0d421a7c33d069d0dde1b0837686e70d841b9437b86c20dea226c36708990e461b1839087270d8c1c9439786c60e5a224c367089111461b3845088970d9c22544dd8a7a13721fcc54107f11f7e3f087de8f931f843e4478d8fc21e320ddc8430375046642181188f3f210c3cf48079086201a3e9c84310591e2e421878a801b1f4c00647af8fa61eba3c2c7d30f091dee3e9877a8f8b1f4c3e2476f90721dba41ac8391069209e41c8826902320e4408478390721e0a40dc83910352146436886a8f7721b43dd484990fe21223b9c87f0ee5213e4448886905722244154805911220123e6c8890f991ee644487b8909722444254809912220223e5c8910f952136432887690672194419482590ca2092418c87d1061203e43e880e8fff21f43ff478190fa1e02410c88310412036441880c8f2322043c8476591021d92409c88110251cb6449872c9097223c396459f90aa167a424c8510b3d211e429859e8aaf212c2ab47a39092155a3c8c8470aad1e3e42785568efb21342ab41bb8f4606ea08cc79102311dce3c78118812f1df404b400d8ee600323b7c76f00191da63b4800c8ecb1d94006507983ea15f483c513b808e12841c34319867e0c6218dc33f0635136e29e84da87f715041fd43b186ca0ec21dac36507690ebe1b283ae889f0d9c2274ef9890e3be288dc3692235445e2a19116a21b0d1c886438586d20e12045c54301150d6e1a2835aa1fb07f487e4fff86d23ffa882c1ff220943de1a390f6a2070dbc88150b18b6242c2864c1eb2191423e3ab908ea1b3175486c50ad86da42b2857c36d215d42de33a90b69fbf0db47ef505b8b02416a832c05d20c942761b6909ca10b0d8c8425051808a41420d5c369035540fe1b4903ea0770d2c81d50238a52408a14fc34b053d0a961a582a4882b151c20a426983fe09a2136c1ff04d909ae0ff826a89d7150c275438186d20e021c3c369070d0dfe1b4837e878f0db41e343c186da0f021dfc36d077d103e2a3840e881b151c20644138a8e104a178c34905e10bd61a482f485ef0d2417b4327868e0c9a190c34706410c7e1a3831e845f07f4117422b83fa08aa118c1fd046109be0ff826ea02b028480a446786de119a230c36f08c108a60fe822887470dac1d144c58a8a1312261c545098513062a284c085df0d2417742f386920bca162c201058909c60ff827087430dac1d0439d86d60e721cfc36b073d0f0e1b683c2878b0db41e2446586de119225ec545097912fe2a284be86b30d141ac4357868a0d5a279c54309e513be2a184ee89db150c27644f18a8613c2807c36d201d0e961b583a488bf0dbc22f50e983fe43a289cc1f1219941262a29048a0b30d2482c5137808a409a32bc1fd0cad) (ReplayFast.packedGroup 6 0x34ec01d92630596378462e8d7108f60a0493d42ab855634625e3c09d04e11cfe04880ba85570aac6378cf5252e00ec39f8bcf1b5a48a4119820d17831e9c42c92428e7f1cfc68092c51782174c6674bc18e7e34043d186590cc600ec1a4834b170a08cc114822b24522ee400b856317821d9c1e287e309be0ddc1f48bc6970b4b1401d83490696322c5cc8bc104ee402c3d687eb06ee0de41f483ed08d22f1c9658b84991700ec1a4834b00b608c42b182ad20161eb43f58d0d06ee0fa41f68d1324ea2fb23d1c73f00760d845ef81fb0f461e3c3f887af177208cc1064bb9a52e0d241a58229045648a402480170ac62ecc5dc83c307ea215239fc3a70e7e2b0a5efd29706920d2c2cb85990462016c5d9473f8e7e0d1c3a4834906960ab42b185e90462005c1344ac387a600ec107862d8f5a1fac1bb42ad868e0d2c13b826b199d0aae0fd9297068e0d241a5862d04660914114822b18fe32146548ca30092005c2b185650b2e0d84017827118d6174c1558c8b07860fd442a87670fe21f8c3d188650cc62f7c64942ab8ba60d840fd834706920f4c04a83770fc61e443b282ad05562b0a316c62d10bb4a5c67d462d8c5a31fc2cc92c110ba16f25efc34906960fa41f68c9917be1254965c4df013e11941e280192593158c11852c1805e166402887f70ef21fac1ca807709920de2078c02f0f5a1fac43290c507da0f4c078462d8b324af20f1c02d258103c62cc80510f4a1eb43d387670ef2216442a807700ea16ec0f180d30c5a03c2963c02d0f4a0832962c34706964b0e2f380a904e14b0695b87eca57f16641b192bea5474a8c2c6859324554afe3b3879110aa17542e983f50786371a95ec5bd10be1ebc95452bb8d0248dc10652b3a5662c6295cc5d507654ade3d7820ca56b004c1c352b393364ac62658b1ca55f158c1e152a3995e0d241a592a30b4e08c400787c0a55b159416252a3869232bc1a5924525460e1c007830f04514a6e2bb929aa55720643fa518b8af6462c10652a9805a0832953c58520e54a96840900aa5471cdc3a292a18d3a1b2294fc15d00ed492e089924aa53b1eb43cc815d02714a6e32e9268a533206c3d6493d927a2c9420e8942a52f0d241a592958b62019c118529386920d2c1df83c12523158c00b8230a51f176c7ef528d8b1a06aa945c59103554a260419287802e0312942c16100ed4a0e01d858724f54a062c6913aa4ff024c3d68783017949f602384a1070149ee8d6820ea4f316641c75277808e0e0293ac4df1fbd49ce02e83a2a4e3164c1bf526f8f5a1e64935526d8b2648d2935c15f027149a62448680a4cb164c9324a71866629c292cc04524b1499e24f837ea4cb127c7ff5263868e0d24930c12b0cea0b1292fc5db0c0549762c69234a4b7081c3c080baa4b316243e052578006001413087b505694956219810ca4a70d1c1a5924ea4a30d1c1a591728f031e043d4524f813a09a2926c037249704e4822820ca49316640288394a48f00dc09c904520e5491639b87450da1490e2cc90e4a48316941d1523f8cc6045c226523d8e6e1d14366523b841e48e63409237909a1eaa91ac0410f8148ce2c98384a4631974340522f8b1a0e12916c669220548ae39b87450d9148a61a4834b244f016c11452258c2618ea843c433210d456e3aa81e922b5488e01d837324434594805521f83fe07f414f521d8ebe172c327466f8ce619ba90dc037040d48662c9903ea42f17743015215838e13ca8c9c0d52325484e39887410c9d484601682410b0a01dc8409072a41f013c0178077216a0dd28a4c0d701b200920b1d14906a902be0578163031948360b286d90631482e28a818c86af07cc1ab520984823c5a903c58706f147261868356a2ef059419991c922ed3dde7208f77048a3c2215cc14f004a0ae417952058c1a130a846c09d03fe42328fdc09d0195043e8fd810f155547fe0f991fea40714242818b70a403107c4f851ff86160d5a8fece8105063c228fdc10f16fe17e45ae41298bea1c0a092c129024a0762505c5110a2613e450551f98082021a8fbc453097947d620a8434a3e7051c0d051f18ec2431a4e4d1f1139217dc4da51f18bf217d44d951ef8a22144c2858a009d5b460c75651ed8022005c0434af58db21b5c57a51eb86161ccc1af51e9801e005c06551e782de06828f2c34702de07628f1c16f0649478639786e90dda40842b851df8c4e039c209514584ea31ba3e6cf0b1d0609d47a846dd84ba0ca436e8169228a0c6c3e687d6a3bb02743dbc5dd04d90a4e309832904ba0a1c3db87bb214e1f6c14981af2295476e0f69144927b1064213893ca39347240c650618a3a17cc3a681e1084a45e483090b2a3571d4c0f591aaa3b3114c26051cf8c4e473a8ebc29d039e0bda8eac6d70dfd062e8e4818aa3a700fc04151d182ae130a859c74f2165473e07382a2a39b05bc0d251cb882243a486b46a79076152a0a6c14d0d4e1cb23d0c7a1031947263cf87d0a0c320fc3919060a38f15e41bb51c58f421bf28e1c21d0546073c17a51c188a6412286bc0e721ad46fe3c287eca37b1c8c37f51bb90b21f928dcc045223546461a39190a36f00fc8448024a1db00fc87651b5839204328d9c041070146c62d683a2a28307b48a0509ba1363e42078c0f107f146be80e818d0f3e1f728d6d16506f1))) (q (q (ReplayFast.packedGroup 6 0xf0c10384d707ea3cac259805110aa4aac2254be787ce2c5a483c3db07651f0e2ad8559004e004400787c31df63bf47618e730cb6416c3d5884d11223b7a3e1c7c3074612c45f989071cd22f9c7fc4bf39d6e38345f3c15d17cd241e08a8bf302ba39ac4838e2e97e704545f38f3521a6416a5f3c1150cb61134436c81d0f3604e23e1c7c31d4e3ca47f78ff11cc60a0c0ae886c920f196c0fa8283089a4a6442947c3896611044838b171656267c0ae8e691cd638bc70683db05061f0c3d688528f8712cc25e84bf0e82073c3e183c3133e3bb40ae8e6697b311c42378efc8f87206c3fb83f5082a0e441c783c50012154c26b8450840f156c2ac83fd0742005c1e1400b840e153c10487a520621efc00542078562495c3e187ab040d098626f910280170ac4157855500160982564c03b240d2ad61e98c1c8f1f077c8d742a986f61fb43d7820e8433045c10c42718b0e00ec10742198cc6113a10bccef18de1df40788caf17f62fcc5ec803b0b0e044c67d820f0f4a1eb43d487a70f5e1efc3cc886110b20b3c16b8217056a154c3628c190472439210bc113042e121c09d4217862630945f3811306c20d241a58345030e0ccc1958c13043230743878ac9156a0aa410b421987a617442fe421781e207dc1a3834b0432085c3c787650b9e02341384cfb84e60a045f39251183932be6378cf5195e121c6184cd78bb6182a657cca924a6333a654c587007609cc93d4863909a218a651c54f06f131061f4886a9773449c341477d98de498c078877d0b0e16142c08bfb1b0a36646c982c905962f1c6a08d5f1882335c11a8037177209cc90d87ad0f32327e238926a9933007400980c69927005c0634c8b807a4a22642c013003a031263fc37918d7432c226477d8efa30c46358cf50efa31fc2438bb901e200ec11a926f20e52ee60888bb898ff19e417c82d898d733d43be8c3117da31ac69282c919d931ae01d926318d6083c5618d0c98d7494c667827319dd2b0e32d847d24711ef623e865b20ad1df667a82c701e200ec3be887b0f5e41cc11a8cec8efb498c1658ac3007603c43de82350ef92b0e69284791a191ef616387bd0cb20a9c5618681058e498c1538ac308f2353a630c48706f12f1e1a3834b0bba2f1a62ec2832015223e2e9888e988f01d487785ba984b2f9c9628c0497bf16642dd4bd5a05e0eca5e7d08124352b0e6ae82cb1a5518b6316907281e332bc1a4834b254603c484c824d158633d45e7803b005e2e425e7cc6f0b0e0d241a585a70462012484c8233049a41cc3d68779250a2e6a5dcc11517712f060b082aa97730d1c1a49263058a19ac6f54bb381d203125d6d0b506f12ea62ed8ba18b1219243034b99805e0de485a8074971700ec3be4ac386920d2c84c824b19d916e62b1860a88870d1c1a4834b04d64a4413441e38ef20aaa078d2a301e2078c2bd857918fd078e6c78587193d03c668c8caf254631bc07887370e8a078c365858f0d2e110c561844306920d2c01d9073055a1e9c42c85b900d62ee42cb8259045516e694b834906962f7c5d985b900b618ac1188b858ac6180a221c233048609149148ba483c732bc9518b85068e0d241a581e3061e08a41158443002e158c2cb8271175a2ee41228bd517422e6434e82cd17162ea4243831315d12ee601d8bb8975b0d2c6578349061e08ac2ac81e3254636645d68697048a2b0a5c2c73706921d141a586790d96078c187822b0b2e2e145d6824525792e1601d8b85177341cc3d3885921c92e1601d836103ea0d1c1a4834b04660914114822b2452110c5ef80170ac62e84138865d17322e143d287670f2217545dc4b85868e0d2c1388b9910862ea2561ccaf252e4a8c6bb859915861e9c42c85bb0c561822561c349069641cc0168bad0c16016c964485d8ab2158c30347bd868e0d243d1c11f058917c691287bd10f917b62ed909c8757124489142ab80a201da0fdc6690242127487a41e3849248a2078ccf501e217b442e8d190be2328c01d81e3179e48a411982aa83c700ec2cc865d03f60d840288245258e078c3b3879106f20ddc1c9848b08f20fd41d58df11bca371c26f92928be33464637865d068e0d241a582ad04660914114822b24521e8c00b85630ba609c45cc45ed81e217b464f8d3b0076498c2218de104662b0a2f6c361252e17b46428d311b5a07d401d926308863684119865b08f241cc3d287ad0f561fac426888310d61a0c5ef85f10f2117b66749263088608cc2f68ca31bca00ec561c4790efb46b483945ed888608cc931859906c20d1c1a4834b055a324c32d84790bda08c42b18565058a007408f8271184a31ac01c81f90ba61df41bc45ed86c20d1c1a4834b0092005c00c805b058a2e442b4888304e21f8c63581f9257d110e1a38349069608a4115801925590ab601d82ab978241ca078d297068e0d241a582ab18ba33a4156801900b60b142b2866b045636646d98bd5195237f4119802f01e241ca156cce919ea0d1c1a4834b04621594162811f045208cc93192970bda0ab46428da10886311a2f6cca31bca3184221c03b041a11ec8d642ad868e0d241a582310aca0b1400e85970ac608a41198c6f06c207d401d820d0f4a1eb43d380f10ece1fac42c82ad15860de41bb85bb1a0217b41e18b850f220fd4221838e98bb363c64f8dfb1bee) (ReplayFast.packedGroup 6 0x34c61ec8e01015a1cf40e281cd0a86362426c8d3116b2143c0d389f89d8738040568dbd1b8635fc1f5847318b707140e68543169a2d3c27e81a713e9313e70080ad038a07342a18c5b189e068c62b84d91d8611ac4ff4ec3989e316c7008c5709b20f6439e8d310a86143c5ac4ec18af600cc1074ebf90b216da75ec597218236a275bc76d06e93a9e2a18547215d39e62a1870f0a6537f693281c5039a150c8148dfc9ceb01542ce83929ce72cac2658b2e9c5f196c717904c9cd703fc21b4e69820a10da719c17d1c65399e39e87350a861c4c2964e6589323802731c5450a8e36ca2dcc5590b71397e2c8903e9c07150c7014e5d8e1e150c251852c9cb7164489d4e5987aa0dea71ec49b1bf5223e13e888e9c7315142a1854707820efc00e856908cd0f1e2a185470152179c1e34e338de214ca718c5430a8e0f041df80110ab60e1a4ddc419083e26ca4d5c9ab084a26ea4aac5450a8637c24a8c95712a22552717d11f0d05254627c89509c5b03548c64e2b89f22d2a714c3a9169504d686881349c471344710c8210fc938762a28b189c37151c2a28b229c2b15142a183a9166938460eb81c50b2248d481f81049c1f38341aa48418ea610ac86488410c79383689f87da9c1745a437e4e09a54a01ea703c46908da37ec6084e038e1e14b26fdc5450a8637ea700c66908bd37f60d0852e9bf704842304df798222fd46f8c36f216d37ae16d82b29807300c1d28be49bcb150c2a38de18bb60efa6d9c05d073d36b6377817b064936663a886d722d5364e8c1919c9b1f07f41294d8580ce453a4f4d20113d12fee24c838497b31d7c36846d38eb61b4a2ddd1bb0b75206e11e85bc896306f48a6437d86fa0104712438d8aee49a21becd851a820df42c2865b08d22f621becd850b0a35042348bfb03ea196c1be923910a50df601384b11b0a16146a0846917f630741c6865b06fa010440d858510f21a0c378860b1cb9206e32d84690f32206c226904d027202dc9584d5f80aa086a5fdc041008e385a3dec5a717f512c60238041022a385a1c6cd850cb635042348041008e009c1c681151c26161491c85851b1d0e366a08d851b26196c2348041008e009c00787bd1c2638740fa858501260e343d28d8e871b158c2e7836710261e443b2844d09620e346af4d8fa0b6083c70f82750bba38523decd851a8211a402080270f7a36646c78585183a36b43d788531cba09d42ee8e389b5b363c2c2865b08d221ec3404d8f8082158c32d80271b1e20743cd8d3b1c51363e2348041001e363c2264d9983ea07e471885dd1c451ef602080270afa1ef46cc81f51c5136662be85cf0cb60d9c6d68d990f2136b6013857d0f7a01043d28e291b430a0c4294d99804e15f43de8d930ac6196c2348041001e0d9c409844d09620e8c6cc8765071a39626ccc0931cb5364e0208047004e176c6c98e131c6215f43de8e289b2711a42c280270082196c2ed85e72472416c10782751c79363e25884b3074638aa6c2c0411ca535de2d283a0983b09fc60e4d718276113c40987929abf0e8c70d4d5d889a00241ca4d31888213d46984d4f84fe083a6a0c37d06fd34ee0c1904c9a6313ac26c83d9169933ee2ee8606995f1ad42b84c1d8306411c1074bf38bb60f0a5ecd23920b521561368563045920462f383c48aaf462480545358f5e416a1bec0450082011c0138011001e164c2c8837d0b1a155c2388534811f023c0dd47c381260f6c05d453597b214d42378e208a6b156c2b985590f8614d442a846f1d8e3bc412282830786402c1fa87a50f5a1d9c4088c251dd60ff48378ef697cf14b40b88536920f14b429b889382e213ca42aceff1d8a3bbc32d82450bf60f141e187a50f5a135c1fa876710261de46128ee907460ff42588ef508a203ac00480748a6b14d42378efe8bf7091495445358a6a11bc763453587b6174404982450506402c3d287ad0f521fbc3c1886111220ed483480bb017a17ec2fe83f509ae1404074817d0c561bc421c85351de51f0e2378e748aaf009c00887c30aae2154737857311263bfc76282450cb64aea449c55b0ae62f9c4498ec71d82241c75e820717e63afa483c65b162e0f6c75f83c50786135c1fa8c250fea2064259844891272f9c122828320161e943b388931dee2fcc77883c307fa0fd46128eea9127196c12282832472402a448c0930ba2241a42ace1f1c263884700865b20b61eac42688911c31155e2ad85730ab2009c008800f022a215432d88930aae38c47018caf102621cc60e4caf889e135c1e28bf31c59155e32d811506ce07d46578e0f19f6113422784b109ae0e8c1e28e071c1216642e884d90aae382c42690430d064134695c6f120ed33ee40988730d0132be0fa8caf103a1e6c3d7904d10a602dc58b4caf995e196c08a844d09620e8c2598e64995f196c82d87ab109a49a2449c573112530962cc80510725224e32d889310f249a2449c11511251ef63de818310f21e648264c1d8cb649a2449c79911252fee173822e90ab15cc013885517f6384260cc5990b792fee08a8e79048a4a74839485590aa3cdc542827f1fad21560138855022a38cc82d87ad0f3204ec0c18e5e90ab04542b9802700222154141824520161eb43cc877902ba2c5c03d80b302692fce1ed8b1690ab2f9c08a855b162e3cc41ed8f2d078a)) (q (ReplayFast.packedGroup 6 0x38ac5b446a7874a19862598d108cbf33e4155857900720de43f6879b025e15145cb865f09ea19842548e728cc3150c334854508ce04440ae813b030e2eaa32fcb970cbe0d9c0ae8bca8cbf2e5c1d28cf9055615e401c83790fca21643f188130ece15140ae8bc50966045459b81e7025a14e40ae84cb0b6e2f145c0838f089a184420f87530cbe198442586a6972f0aac34e899e966b00dc8239072952f42bc6bf47a784ee2faa1b4c3a50e6a15143a185b50f4e32dc54b82ab06d22e5c0ae899f134212cc66084990d912a5e2a285430a8e086461a8be51c7a3a9c6608cbb09662c8c59a83a916311e9e1d2812d0e6a1d0c2da8579152e1e9c61a8c6903ea2fec6608dfb093a1b225fdc363096611b41bc87e30ece204c6ae87910cb6198c66682cb19651e9e54b857905560de43f288590f4e33141d2812d0a8a151c2da85b70c562fec5918b37083e10d465e4bfb8e6a1d0c2598cc106ce1b223d3c5450a861e9c59a8b3709f22c623d3c4f5152e0e942bc82ab06f21fa4426812f06e212cc66087a70d3a12ba54bc03b18d1254600083788f4f15142a1836f216e37ec7008cb3186a4a6c6664477a372399a22fc15d12a10da602083690e6a1d0c2da86c90b26127c1c34369874a04bc2a281c5039a331422f8ccd0b260da45fd8be5034633040c284b313d9117e39a87430b6a19e436443699d4e32ec2a2854324ca164c6628bfb198212cc26c8b3485570aac1b484870912366a1b4c471055611a470084871b110aae15584690aba117c2c984770b22399a155c469070a11a41d285450a862a5c7ff82ab256a1182155c2ab178a11f46258bd6855704bc73682ab08e2325a155c57b048a057415587750f4e0da223bc4771bea11f46ef4477891e11dc6f64b498fee1eb254bc469152e380424184891be92a5e24184711bbd244e2a285471d790e962a2854719fe0e9465847938a8a151c6c645978b263ffa223c115193d0da61229072825b1d0c2da8735025a1b2209cc54d0aa6348a096cb4919e616642cd854d0aa6165c2a28543025a33941b790b7088a380424c8669185a36a42338039022200641bc910721821f8c0ae8cb9176e34cc3df8912825b111c2208b4919e616642cd854d0aa6165c0e981cd059a0b2454b8c2d025a00dc08a836902721e4c82187bf0f5641cc1228c9d1cc632e469989139bd631921b4c03706d21d1c0eb815d193a398c0208cb91aca07f4124805b22ae30740128c03013a40d2223c69d1b522d2467985990b3615342da8e311226111c2a68553022a00e488383790fc61fb4409879b089a113c09d84cb0d2e480a718c5431c62045401c83790fda1e6c09d817d0d2e14c2718c543043230d46018dfd833e14ba5a4c5990b3611a47188b491c0237f4672846d1b5138c62cc859b08de12042448ce512263b1461a4dfd88d216642cd85b51c023394238846b0432244c9328c029a4700ec8944cf38e8616d439a86d099cb15142a38cc1074a3692665c5530d0132762a28547176e0e945cb4c038a8a151c6014c65849243f261cc239048a2e5a5cfc5690aba182a54bc5450a8e3b0a54ac09d04d9223e1228b9e90c71dec3fc476f87ee3412223c2cd1869111624e8dfa875b315c6f88c3886cb1d9c842421986ca379410c4367892a380210cc36718520eb41b38365078e34746368a95193a08646418e3d192e43fc22384451955111e2ba865b111e218c3b74219888e32ac01a83ef0ba609f404885750a8611fc7fa83770fc61fb44098785059602f463a85090a2a08645b7849d192d2a561e38c6d0ba609f4048857519e6320c01a83ed1fea1bc4774476f8de619ea223c3610916223c82f8886888b129471843ad86ce329a1c5c65b0d010d9e1b28d1d075a0e2c632844506ce38e46f444458a8a151c2cd859919950d9e222857b03ea150c2a383670b9e0efa222c3c70bfa1e94760436786ce1e44331865b1a7a0b2c6ff438b986a33942e9809106ca0f1c1d685fd006634742bd81f50a86151c71c83c1077e344400b85630ab6430467f859907160fbc1f68d17227633e21c5c3670a8a150c2a38a9715222a54223838b088a1dba679c4a11c6133961b283c719a517f6141827519c90eb66f28365875a30d46398cf3006634742bd81f51a0a348c141905b07b617440498ec50bfa11a425084a306c933ce0198d1d0af6396c67c8dfd0fda1ebc6798ef584fe3b026fecec51cba37f46de8dcd08f20de2778c4351b053bbe21a8db89ddb045c15a4eeb87ee39d2774c5430a5a14cc234817d06f646fc05e4ebf9d7e1f921b2c3650f4a1eb43f58e591b12366c6d4865b0f213b7e3f788908f5312cc6a345fd8a861eb43d4878310c202f469585fc9b6315ec8364ccb9b620e946654ec78bba09ba762c4971bf53b0e2cd85991d7b31a41d28c889bfb0f541bb4c4b893e37f2616c5450a8e166c2cc8c2d074a312a6aec5550aa235726d4c5450a8e166c2cc8d8d996e0e946bd4d31807e092462dc05b010d2d262a28547199a0e946da43ad875a2d22627c04722352d2639a87430d91244e2a285470b36166466283a51b510eb634e8c4f20523b0c62d8d8d07aa00d468e85791c02377c04983650a8a150c2a38d3116962d345a4891306f6111422383ad0fc61d943c8804907163af2698ce0108da377a62dcec31a6211fc1ec80ad18b5) (ReplayFast.packedGroup 6 0xc3c34586caa32b130425e81550741463653b82fd14d146261b7836b0979460e100836f0cea15c2543c4cb150d0c2e185835ea2fb0c2c1ac517b807a021a8bcc1ff03fa3b0a691c50b0a1a2a72405c0a104d9137626e880b1a4545ae27981c70989457e007801703de032a8abc21104a545462c786c8966b045459a514f95162a0c20c8a80a267455c89941318262063a7ebc30f1fad2a7e2949150926b24d44998419126d2a465488a9f083a2a628a6c0b3139d2a462108427152144fe15b9058a253055c17b4a45884e291288fc1ef136d424e10e830304a53f3615b90f7038e0bda3b4c0750eea1da23f0c75721261f82795c30b1e553cb601d837a97bf01447968bde954b40e40ac4a93954a14445494e09805a382274cc12703b13a5e7e68e991d2a0f4c74b459d8b3a0e5a88dc3d310d543fe0ab82f4a1931ebc80550c1807641ca3c0c03b0f0138ee016803b1c75357e2ce8d5e905710d408447a190561f5a3c0d22118fd1cfe019873f0f02402a0d6c1670f4247520c8d0550769063e0c781ad032142de89080c8a16b0e84071829c8fef00041bb421b8b3a01543fb821aa10f2bfc56a82fd134d41de0b9901aa0df018c1174a2592d628c417e8a2494bb027c0634a5392d6294c2668a5ca0db2d442fa8b52a0d317d4584505f8bea17dc590505789962ce2823cb470bf22c7a817c06704590ba603182e8a04717d42fb8a4a9ff3189c21a4ff583de10d40864ff18e661d043684fef801e4a1a174c2e9045d39ce0088e72973301445cc4fd78e661d0434d85c90d951fde3d887f721093cc60e781049e5b43bc03a4f2b83e60d7a794c7330e821b2277fc3ff0ee13bf637a8a8e9df701746bb4ef7951a2a3c2f98a809dd305bc1914ec381b60a7231ac83f10a218d2760c0db1d7b07bc0864eb1813a031a739c0170105399e0de81c90209399619291e302ee032a72cc0ff007a031a71ec1ef0341286e50d8a490bf2298271cc3ff213938c602e83a09c5f298419b8a308b7716ec1bb4e2b83de0412714c11305553806052826c9bf71cec8f042278402089a6fac57f1fe930760198c1c9bd700dc92545f18c2617c2156c579055904a63a681289bbf108c8d54dc383c2482a6d8d2291d6136a62428c6a97cb16845f242a98b0e0aa262ec03318b9368601b90729b1b00d472c4d5d8af244ba369c3470da534ee0fa8da09a7300c469d4d2381aa465226ec16909b933ce0f4917a997307ac8af4c7f8b0e32e25bbc27d18fd054e0a98b76888b11a42224ce7805a36c2672c33324191e1e0ef8786999b07848bc488786c2221a429c1f510a51f863ab87e0999312749164cc581ba421a65ec54320450da61b48cc8997300ec1bb4cb1837a07240854c9f808a44721d4c47d075129165228421148d31fe04885d304bd31ae2c1837898cb137c1e24c2d8d72474260bc5a10b461d2a601c5271805304604e80992069300e2298bf497f700740098101033a03125fac17109dd2fae0e381bf03452f962eb85890ae12f2e1278088972f16a41d04b8180c207625bbc22305e92da6213842b163d2d561239208940707bc06c81d893ef0c14187822a938303c411b8b9a936f151c06e81d892a7179c05485290789223e30f857091071cec819433d8eae0cf2431c5f50e9a18ea1fdc0d3084618441fd46a7814e13941e242a980760aa232fc09d04dd12a63ac86c888bf1a74367444588e212242438d9b1c0236221fcc1df22f90ea601b8e2e872b37341e38ce685571974159405380a639941d482ab1896377a155c3a9074a0aac029812d0966164c2a281c5039a312c8148c3503460fe41ca9235179605744a943f9986a151491a8bcb02ba26ba1cacc17006202cc1ca923517950e56028815d072a218c03943a9874a0aac0298545038a07342a184f5075212cc81481a307f211145ab850716e911162a285430a2613f45aa43f98a8a150c4fb8a0309f228121d4c4f50556014c7328593038a07342da8c11043204bc0d181850a8648d422f8bc48557014c1d28e651a22164c732926520520aac61a8045070e3a9c25992350a8a150c1d48bbd02ba26bc4e084f913850ea62a2854309b22dd45aa85110d2a2dda155cc351d4e15142a185471bbe370c2599235179605744d789c1075226da029c2ab0b6a014c61a8445043233e42bc83a507f22fd46088be31c0e198c08b84b3007631fa1fcc2ab00a630d42228cf9186a0e941b4836319e634c41fc8c75192e197c2598663022e11b463543f9986a15e401d83f90fca21642544661896648fa1fcc54306f211a46fe83f88cbf2e5464b846d110512a6921888f18e50fe6236847f1bbd0aae02982cb1869014e67c8579055600e41bc87ed0f5e014c1fc89550952045464b820d04860b246a944a9855615e488343f980a633e41558579220e04441fc8115022634e21fcc5450a8619a4233405386d2197c02d8cf905560e942bc803906f21f9442c85450a86014c33484670026021c119924282b7016c0414053874a198435383690cbe016c67c82ab074a04bc2bc803906f21f9442c815b0fc61d9c096838f072a014c1fc84a9248608cc043803d038a07342a18695034214ca1fcc579025a15142a18b6916d616dc20f87530c22152c41d88091c520fe2353ccf9055615e401c83790fd2209409785450a8613d425486a7099e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c37d535d8ec244829adc75f22321aa434386caa6b31844211863aa6ab07a49aa47c38d5a1b223bfc7c30efe22429abc1e900e24d560b180f2a6a7105c32a53518d2a12a2388c7590e214d360f7843301ba4d34085534f803e0f129a6c43301ba186c819875b0ca64a3c34b9110a697037475e407b896e01941d140798d5a130a000c07b000201e29a4c58d070d3e667da847f1f314d1e2d6874aa5333614151862725314d1690f80252226016c151534383fa0a92099c03720e6411409953418aca4a22769d31b1f263ed42488ed2970b15645c2533f810a015c02e8412a2b7108c8ad533d8bc60efa99dc73b0e5e170432751598e5e1ce436445c78b8a16fc85145c18b82171c851405380a634721a7c75522b20d3a99cc5cb027b1d7c32a4137827a001409b5337830a4cd60c48ecca60b124494152f1968a2bf419c89ee98c300ac63043a98b0a0ea236ec1ed0db94ba632193049e67161c7994f77833e3dda96bc5eb25ad4b7e3ae917c9b5300bc6d44c5d8b02317223bd26508ed3ba63748ee8953f1b8c54f50ff8d7243fa817c5b1205d38e62ef8e388d1f1a3c96f4b9788062e5a96dc64125e142567bc8f6b07da3a027fed16520b51a3e84a8ffd0c32187430b92db0d1e4ba2999c0ff0ca14c3e0098019010d4ba639d87330e26425634b8ffd0c824ba280cc3dd07963e3a80bd017261e406413a8e8e954316842c685cc92ef25dc55184cb15413b5e84a8485090e3b5a998c4c7099a25e2966c5df077d274653c92cd13a14cbe5208a3f084a28d2996c0150036021a995c05d172d4ca678992831f214c9e2c486069163133445853258b2248d2991c05b25f94c8641887e69d530f44754436586ca1f8a316c587007618b2893c583007212448938684a63f25842668a2c9cf73a3411c8e7aa62f4c5c7c3531d87ca0fac7c8531ba6363b5c2458ecea637123c2468f98a6333c4c7d382391e8d4c5e78582391e7d4c5632181088b5716ac11552c1a5820d52871c75321c618ea984d30906a94c4e2648a568c6b1d4c31a854aa62329dc19e8a8aa5d728ac19e8a3e9ffb1cec3998ffd25d5420e2bd805121054c3e80b827720314c369868fb6a5b71cec39985e124964b6c906530d9ca2091478c52c190e24b02985ca2b142e0cd44e5514ba612452a94bd297237d4b1e9638b1ea61321c456a52b9812a4ae288bd11717e54c1e245907e86b707cc1ad53058b2246fa79ac5831e692d9e2658b669c6b090471a530384e2459463f530185b20b9c16b52ff84763c02799c57f0af23cca7f4c57b0b02161c7f452fd8b5608b297dc59b25f308e48c55063a0c616142c38f98a5ef08dc97050959f3212247674f778086125c9524e4f9e96393c97b8e249e973d2c84a8f009e97091411b8f4a96ab3ddc5aa8e4f048638925cccf0f17323c3297bc245047238d297ac65b0d054bce3fd83b2a5d71a5c38950f79f5209dc7ac469f82f643da347c69f0d1e480c4674ffd9ffa4bac978c5a10b121732977c24521054bb67ad8f8704e63c5a975d1bf0d3e4ba63a084a8a5cf28d4520841b146d4b9659b84c913494b269648b1ca5c7241448684251221253630f8fdf12992c9e20c8b26a5c3013c84152df8e661d049005083805a420c8394e9984023a6296ec039092241fa96dc2c90e251c7e141871ea56319d4958525b812209d492d52d98b0241ca96bc57f1fd94b5678982831d11480e36b92d49ffb1ccc3a092029ebb0f341ef8f8e932b26544ee8a77065e2b8a36bcffd1eba09cc78c42b98dae0ae296acf511f1209dc78552d395fe2bdc968c42515f94b3e27e8b4c932b265419a832b14e526564e7832913b10ae615c8994a59b0cac19a8a7495cb0cbc57252cb802a007c06552c9a0062d0a1fcc9ef07f22baa457c1ed03ca22ba1aac75506a91e062c38780a58f107c58a4ad58eaa18ea566cad5083e2b3256fcadf05fa271a960c7550c6d3b660ae8ed8a57f21c48a5473f84ea1cfa906d10d241a43da4abc1bf039e041a36bc2b903ca077c4ab44db8dae059c28484daa57b0b1416b52bba3b214ca95ac2e704b118fe28d863e9d333a6401252b182561192956c93d1275167602a859ca55700f40414069873601a28b5c73b0e8245aa83bc68f05760b4274cc7490e8e048c74c417782ee41da954c201024e406a952c12102914a8e19689d8929b0374207445d88ba19da15cc1ed03c2079c4a6415382a60ae294ec4fd0a1e2cb294cc5a907393cc60df8f30a52f156494b5205a3124812905c1bf241526564ca81db13c12c0e57f8afd083e109458152978ab618a2949c51d0a122d6293dc7490e761d1c399927aa523177c1e14a4581ba10d2496c09b01320762495ca45125a1064495528980c20e82943c0a503b149ee87d8230a4df064c06551b5837a46d2935c01d029149a60e48326a41306fc9045257802e0e820a5c14b05ed492e2f0826a9ff318747fc4ee9857e3ba28ebc1ff03fa08048eb48cf919e23342b8523f899a2a12916c1fd04a138061908e01064548360bb826ca417073c0865209839e042a045c1c70115480e18792018d2e1b328f0c5d70c0947560b782b7064547462f08a9499cb1cec3998712831733941998165031546fe2eb8606a3771a74366488f8c46223a8d7c2bf064529be17e8a6ea35b05bc87b51ab808605228cec7330e82) (ReplayFast.packedGroup 6 0x15a482e8c630072082a417d3ad102a208431b41199a4e003408c83e107ba0f245f7882f0aee082c01d8c8c905f15dc29c836d0bb64a3c84e86070c162c6400a802700864ec410b882f169249d468a4b498a7e14ec6ee8c550a4a12445b54b19a23a027c84e934d018d04666938577023121262a0853d012a17541db48478a7e14ec5798aa706622dea417c6070c16186c3ad86e30e961ac465747f38aee122401b8637103e20a441087670f5e21d493c939920e64a6c6bc8d43046608e49d447cf875e20bc67147c98a8214ec1e683af085a165640687fc801b00342c68591082e19442ca47738ebe1f0a2cac00d0b2a1dcc318853b16851e4602e80868ee7164469047658c6e120423784891be61ca66f38f7718c518de29f853b099d17be29d8b1c8b3f2c642298b1a8b2b00342c68d1a8ae741ec6b0455fa0aa0eda006c00d19ed06de5a49278801b349c00681b689cb0f7408c442f90264eb21d8c3df02310b961ee8df28563150429d83df0c6210b20dbc573036e0f7464d803b041714fc29d8485012e0de2006cd270ae60034046c3e102310036046800d1a4e15cc5f0820b08f24ec49d68027005e00e440a88190fe21fa493c8373079215842af855b0a722e0c5c98c27190e323402e819f013e4274012811b09c9082e693808d17c2156c2b98c9524ea32340fac3c90231000e3f987670ffe1f8c1d8800306ed06de2b981198a7e14ec2428373012f3884267408d801a16d46938595011a025c1e4857300764ec42ae8d030232303c5fc84df20ba20445ed8be9092232a208cc57300764ec42ad92751a1d025e9c5936f01d218ac304809701922fba04bc53d0a7614a45ac408d8ae600ec9d883e106ee1f8c3f687ef0f5e3bd40378d030a7a35ac26f8b1a80df150429e9396801b349c2ae855b0416346c2c491030fc61fb46b987ef0f5e00345e88b9307be0ebc01d886b17762f0c26f927520ba2e1c69d8b8c801b1f9440687e30fde156c2b985410a7600bc9d88d2107be0ebc217842d01d600345f08c9524ea3232006c00d00de18b2006c7e9104a14fc29d800d092218b403884d0801b14fc3f187670a820e4407487ef075e15cc01793b10fda1dec2ae800d011a484403b8233046e025c32e8637185630dc893809f013a337204bc7cf0a7e1d9c2a083910f5e41e40fa87bf06c215cc39587290e4a06d40db809704e209dc2f7831b0f220ac42cf87c905c9025e29f87670a820e443d787ef075e15cc9d8836104e207d43958729036a06dc0dc82770bde025c3c887650232211a006c0e9001a0236038862c801b14fc3b38541072207d43f783af0ae600bc9d887af0ef60d842ae872b0e5206d40db921100ee08cc11b884904e217bc3c8865d0ee600340468c2b224e30de6078261180d30ae6248c3b186e42c46155127833e457231bc7ed0f5e18da158c65d0561440e2b99103005e21949d890c52755440e5e88b93007643126b9c4850fd220cc69083df19c63452429c7e9104a4e72105cd2704160f7c2ae85730a8214fc6b9804900ba12141b987e30fd21d9c3f7881310660e441d793ad19c6368c6ce8da704c2214a82ec497220535ce82e91d310a5098624b826090a7214c6384ce38a7a14ec9d3485384160f7c9b788530bea449c619485398fe1fb43d78853186518de13b82708417417403585730e5606c40dc872126d600ec9d893ab271631fc9b787e30fda1fbc3d787671ae616246f393b30416318c429863710de1e2c076827f1ae9082e2b0855f0a8214f401f8121004a02341d88dc9013e02a460f8ce3041608cc04053b38a8214fc024805d072236ba6b9d36b18fe1f8c3b387ed0f5e01ac2a0853f1ae6317c9d9804900ba0e446d553b3807e0204119862c9ae71cac0d881b90e42214c31b886f0f1603b413f8d72a7570f749d553b188f24eca82ec48520b94eae1f083c927614176074857320ba0f841ee83df07924eac9d893b386f2432c9d653b18ab64ebc2c48c1b1bde371493a8de2a75f37cc60f8dc924ea379a9d6c53d0a7e196c22453ab80764dae68d8589194941762a0853b085e4dac1b944e5807a3f7c204809f09ca41740ec53a99a5e42c465a53a5813e0092435c53d0a7e11e432d93a510d54e9e379851ea74b432c22453918a7e14ec0ae847109a24e449d1c813103d4e8641287f4a73f026404f9032875f150429e85d1075d4e760ae84d0a4f3150429f9278a73720942685399848636829cbc09307614e562348380a727061429053918a7a14fc08a844a905f1fbc417538f824200929c6c05107214e2e2a0853b18fe4dac217536f8a8214ec9b753898cc60aca956c75d06b111ce23982a88fc307b43f0493da55a24f458e84211629492e92592c320654e1e3438693111d4e161a486af0e954e0e30e9338902302a44085381896e26da81dc43301b640ec9bcc06726f14dfe2e285bf0ae14df635686caa6f7005400f80c6a0034004118514d816a45329bcc5b107414dde35a84c2a6e3187481d9371053d48ee2c2923a81bf005c06f822f207519b6338866d0e954dd606f9034a6e7124c8a9537181be09ba9b7cc7f26d610b2944cd770b4a4a24033903aa6db169c117536b901e1f9a9b4c6670cca1d2a9b3cfdf0dda179c1925365866e40729b1c13f0286444a9b0c75f20f93ebe06a8faea6bf1aac35485708df7)) (q (ReplayFast.packedGroup 6 0x15c21a8d10b0ca90ac62d2839c82f3127c938417582f205d20dac03d2749003629d8541001a2c92046cd6f1ac2123461f400d801a105c046858f0b161944046800d0b16163c2c98b490a762d0c0da8b1d189220341b641b58562023604687310eca462420b8b49036a1ccc29d84e506a224342b883b92066037444143518ebe02320dac53b0cce0034334808d0e5e1cc429f853b036a13bc5fa81c706a20dac2608b6b140a14646ee847108da31648148d8a86d70234397800d0cd206d427781c70e6214fc29d84c116ad0d46348800c836b0034348808d001a1c2c39781b50ebe14fc29d8b7916f62dac334855d0ad22d5c5f386030be613cc4068de7205211c463141b5811a003433487330e5e1cc420b81b5186e40cc00692710e1615bc2b685690aca14ec3af8ffb165e2d0c5a28351163906d643a8412811b003420b8765036a19a4332836b16920234260436b801a06d433487650a72105c5c18407185506d6006836b036a14ec1b6c6a3165d0dae20b876516920dac29c853b121a0e6a1b5c36f06da0dac375439b911e13941cd86e70ae20ee481981d5098a1d2a333c53d167919363738571077213c231fd21b006e044c869440b8cce19a45fa43838b1e182a1a8c5f310190b960bd86ef064506d629f82e50a7606d44e143199bce11ec6ca41b585ca003429f853b0816281448f89210a7a2dd433c87250a7206d40d887210d361a5c345935d16f6223c586863f06a20e0c579864d110a22343e587df063221dc15382f906020bf452b8add270a0bc411286e68c9b1bf428b8b5686a31abc56e8b5705fa145c70583508c7f14fc29d8b7b066e2a9a205c53f0a7619e439281b503621c8434b8b7b0c7e0cec55344098b4a49ca172cb4905ca075429c800d08164da429d841708121314206836d121a19341cd4883963a250c2148b42898b1ce425a8c36881307540e78539082e1d2c262836b0732102429d890d0dce220c58e44c5898a139c206440b85ca073c3a0840b098532be56f8b0e8c7f146c8e2863e8f93188c1cc841285cb0b945a441f586da163c0fa42e5801a14e420b82e52066104c1b683b9073219343e48b83a6d219a433281d109811936006853b082e164c2c7858b0c9a20345c18d910c622d0a5c1c00d0b26163c40683df0bdd20366ca846d08fe379c26f8df285cb003429d84170c362e0c40685930b1e162c15884df16862c7462482e51b2931261ef86311b2120360068417170619a43a091890c3e188c3e4cca90ae10ac600685930b16220c62482b11afa364431887c885630ac41d78dc5191a18c49b742b18fde1f8c3fe880d056231fc6504c49801a163c6904883801a163c2c988831b920f246ca4b838e8230ac26084070119220e1e683df1af913962b2856707320e6a22bc48918bd0ec623487f282eb05d4012402789021392006c5410a762c945a4800d0a7214ec20b802706de1d9422b890d111e0e6c25a83990dce15c41dc903303aa03743a589430ebe2d0c2148b1c8737223c20684130772073c9bb8570804f14fc29d8027166d02360e381cf110613ca013cb49082e30ac01387410e76101c90a84c0804f105c615839906d62d24006853b004e243437340279692105c62481cf20660eec0a88c2b07360dac046800d1a4e2e0c6f183b1275a20643f48caf011a349c29d8d91121a160c1bc802700492e0e20b8c2b189212ec29c81d10e96073c819839906d64124006853b195226945698b1d0ebe2d0c86186c70ec24b445a2925f05fa2e0a657c53b163a26941bf81ab207e48d4601895713de250c0598bdb02ba2e1a654c53b1219312620b8c2b07320dac5a4800d0a76130439c86b1186e40cc1dc890d0ae130de0e4840909e530ae25f84bd039e1d042094bf9a69e15c25c1c5f31ab12d2629e853b16792c6691a8108876311a41d84875839e131242dc17b22c51bae8b5840c8dcf1b9c3758570905f186c81948238b0a11d437b92f4901f037420947f3808e0e1a3b5c58327611d9629f853b166d029e05383c48b4700540118148885f0044935442d8b461ac42b843b19bc60dfc23c8d90811b349c04683b10c62150429f853b0ed610bc3f9876507c61204216880f099d10be29f853b1b0e11bc21784ce8fe71dac0068d270fe61224237913b18a91fce693808d0c6215dc31b88251042216c43a8ccb0b6d1d966ee846f0ec91dae2f7808d0c621f2469383b107c60f9c3b58d7d1b162ff426f92750ad2417462187f319011dae04683e707c600343b58c1509260dfa3b5c00d207d0ec62bb83b08007150429e80028a4312046c5420b80de061440088330a4102366938577001a0234690820b10460e1c8dc8c4f004e01045f08bdb170e0914244815d0ed601dc00492469047208c234863710521ebc006903f170e17ec5f0420b811a082c411c00d2469082e046800d0356082a407c80f10451d964178ddc885f4e8c9d6420b811a3484693820b0eca11a4217863708d2207c41488130f5e4eb458c84930bf6326a58cc5fb192910be2348bc90c6e124c40f842f17851d9604691531a41167e2448b8c89cb122462c420b89ea0f948a98119095507d62ed8570823314f429f859e811b349c2bb8cf7011a33dc08c8d27183e07d423c93ad102a20843b241f58aee082c0fa8dc8841715dc27283a71bce15dc6f993af09be) (ReplayFast.packedGroup 6 0x34e069890f07de241218fd3d7063e23bc46481ff1142377c13d82811e0922860ff827904fe3c12396c8db27ae245c89888c327be248c3088541040207f40ff9179243e0a74450889f0e821ccc39d80cf039207048eb832711ca23cc18a830b12010c561a0820103fa07fc3aa81e91eca3d647a3831505c30c5c16f82e10e594f7e0fe81ff209544c646d81fd03fe412c46d93d722f24f7c898889f1146108448c513183fa236c0ff8233002a44c29efc8db22f208cc0fe81ff002a248c44f9131a262033247ec9011152132c47e489f91b64f5c9ef889f11414f7e46d93d70856108c48b53dd912e10ac46b4cb99972450444fc41f113d4f6e28a9140a7b34f64459832b11914f66194833511691f2e46c8903065223d218fc20103fe0c7c19081c90e761f2a9abc30126ad4f5e07386270f952b56308841f15a937ae0ae8deaa7ab07fc3e6539d884a4d5628991408e3b0c7c0de939d06411bbe0bd86ee8e071d5c9aa47018e061c74380418b83b614540af818aa7a7485476153d18b0e4bda9e7c5a7049a43f29e6c323063e4f2e2f28a94a4ab037492a53c9833e457604f915ca6ff190c3259368a5272d1494989ee8b7b166c2bd82390b7943ce2c385791e2d04d601c8134a03310ac2128932826b04d41bc4f9fa1e640647cf83c91f2543ce7ce8fa507a23e427f1c8ad0dd21bb49bf4fe1890a11bc7f04edd890211fc2358fe28ccf199c8794e9b9d363f540c28edca2a3454430546ef840207fc3778326a78f13cc27686e30a6d06be0c181aea78b3a1c7c783ed1f41383e3aa8e0ea7871624301517f8d2e14b2860c65b24724302706c1eb085645fa5b9ce0d20390ab678982ad1f212dae5b98b6aa7831cec38a42f58d5e0bd29dfcfb3186e3e7a3c7c7390e29141e347865282cf059c28383350f1d4ef634790b0a7771a3c3275189839e1052772cf4f1e1209dc7bc4ee39e9e3c2413a8e8098933be477284711fc1243e3088c48921711ac77148ada312242c456890ea77310d421f93b781ba105231ec7550c7918d60f0841f0c2218d2456c4cb11594ed61208b8aa767161c86050d98d5e0bc23dac11706260ad43da90d8a7630fdc8d787fb1121114629f853d08a1488e2c39222a75f1a3c8a346fd8d5e1bf29d5c58720154ea68338378a74f1ce439786cca4031d6490053a58e721c4a26ec4f909b94e8e175822ea73b1cbc1ae51898d5a462238dc0e70e354e6615b86faa72f15642b285bf0d4506960b5813f03494e3e80f91cea7170c1489f53898e96139c9a7536f8e1a1c1c3a552bba57614da9b5c3fd17e54d3e3368464a6871d6c2dc49ff883e28da285c4f90a26142c4ff533781ba10cc0854dc787da0f546e3532b8a2a078485952f38b5a1ab493952878e0a180a6dfc3eb07aa36fa942c69d0f8549ae30d932aa497175c2ec874aa44319a416b4ee18b0e3b8289dc61d2275468614b91a11d8d486e31085710bba40d2881c5db183a163c0fa868d0c153fa63828707095d3f4e3ac86d09e67175c2ee91469e4b121c5c5445588aa05460a890548d27038488145759fd23ccc79285751e451a1e34386930ae13b8601d922106f13b6e7e98edb090a3b827e9c48709123f4a90ad1cf0ee148460a884c0a38b09b413485e5064546be1f0803506ed465e3af8350a2c714dc299915b89be12b2893c5dd224d293604980ba8757160c1d5441d883a29328a6c0dd01ae0f0a89dc75b0ca944b660880caa2531cc43a08654a24f3b1c13580a10545440e1de90329717161c5c550d39f5612147c850b181b60a8a6a0cd41070141ee06e861b086640ca82ac6ad098140b62fb84250a26438a79ec5dd0cbd3cd61b587c29deb44b409b487f90fe3c6413f8e8e9263285c498807112e51ae635c91289d6b013c11d92849d6745344984d71892a35c2752c28b16ed138e2f184e3078939be2e2935e9cd7204486b83c09c6b4e6c3fa4e0b814610041e04d73845e426402f9034840f081c1fe87c1001e004495783a090db0ff41d0439b90da0e6a0f1c1e30f5935c6334850989be11920c6c165066606320d6c509035935be13480e1249535ae2c486490c05356626f8cc89a9f15148cb4cdd8cde0b12665c55d0c053126211914a8f1f02dc3c74c1d895e319425649bb8b0a353a4dcc1ef034906be08a8c1d0a9e35c207ac03f271d03be07781af01e926ae4d589c71362106c4dc49ab937626aa61fc75102ce14243c740d381a6456a61bc3d3205930ae37491ae97eb02dc2fc8288970716ac84c865496eb09a4050928696e708d411b8e4096d738d479e4b0d8d2e1b3a579c3e507c63a92578c11727112b762ed83c4954b170c2e4857094eb2a940ec4a578ad61584305469187be1a424e1c9c3153a0cb453a49c3866e0ca45784921a5623324168491f83fe405c468488da31213040ec8121229122162bc8f34910711b42428eb290ef17dc2fc8b72901b15ac2b086028f9707fc9a14725985a40bc87f46fd8b961d7c18486d08df71abc17946eba3460682351d10b0c9d1a661fe8efa8d230dc444483e107ba3ad2333d3371cde061c741466593ea2d4c28a8b4e8adb192430444ef8a8a151c15844e58ab60082262c09d1cb112362a38e6a88fb0f249798c7e869f1d442fa86fb069d113e08a847d0737196c227436fa05e039c9bc436d8d5a12f21b5c6990d12))) (q (q (ReplayFast.packedGroup 6 0x37ea113c8ad044d229645691b6914722b455648a1915a446244fc8ad2215098e45682628c4b22b4312489d915a430a44dc8ad1ff5226645690aa912f22b4851414f915a053a306c8ad0c192256456901a804b22b40124571915a15c2442d1690e0121f63b88e6b259a4dd2433ccb10155212e7ad82391e710d861b091af006a43e23ecd3811aed1f2e3568bd88f8f1cec32a478d89023f8231ec6130c791cb62bf93b08e4f0ce461f4691882e1a4238bc03b27551c0e18293988ddf270463746b9806626ea350c58711091a4e30f86928c1f0034628456f801a342a26ec00d1b0110860068bbe878700346ea435d801a374a1a1c00d1a990c9e0068cde863f00346484317801a302a185c00d1bad0c1e0068db685ef00346e742f1915a0a2c067911285df00cc92d42e3929a203a148c2452105030e5b58f011e1208ec7124081a1ee3c4a00fc4871de9006e06781ff0036007c8cd856e803f08040ff86ef221a007c464801b26f64f5200fc20103fe1bbc886801f052208040ff86ef221a23cc067820103fe1bbc886801f11ea2284474861311da006c0f6914b0bee232200fc20103fe1bbc88688ed0036030c00f856b269a469c47983c305ee23a454f88f109f2450200dc0c3040207fc377910d00360b8c177808106520a449a682f681030bc400d80c30dde0b8c040890111f24d3420c88fa85ef23cc477841911d90bc6450801a85df234406186ef05c6235c00d8425083223649a688d285c715bc171862b0ac215ac0ff860724050b8e00d820103fe1bbc88682e305de43343e542ef8036030c10081ff0dde443400f856b269a469c1e18a9f11d6033c19488f9120223ec26e88fe85c7006c061820103fe1bbc88680cf003e15ac46488d9269a235c46983c311a22a7c26e88d485c30374819429191ea23b421288f28103240c47c84251201006e17082910652006c04088ba8523006c18580811181006e18582e1019e006c148831711bd0a4610081fd0d72006c18588fc803708040fe801b05f24364183401b85c20ca417780cf01a2006c0fe82f1211e1f643ee87d50f8e1e2c853829105c60cf4679870309ea02b4035831f1c9e030c80886ef040207f4324871705ee231a18fc8b905c10b8e177842701a62382148c0d104260a4443e83130e4e0b8a18bc21308410bc6170832911ad0bbe18582e1113a0ca444b42e1840207fc377910d11362324476937b016a0a5673e82731ced006e06186ef2272006a147c429016a17dc3c6423d8ea63832040c6ef04021a5c18782d080370b8414a828f003607f400a823d05de23040408e4e847b08f4177c30f1b1d08f6377820103fe443417780d304790bbe10081ff0dde443406782ef11e6226c45f80d121210bbe067832905e2108211ec0cf03fa239446e8899117a1084068842b047a3d2c38142e18dde08040ff910d019e23d417088c50842084c06988e685c31bbc100830f05a21a8417042958dde0a3c10081ff221a0a5447a820103fe3d9c1898f5a852b0a3c377835d040207fc8868f671eb64bb418980d311d2237445382fd05290a3e061820103fe1bbc88680cf0b6a1a5c16b82d1028e0be4187830506ba0a3c17082ef12022274460886711bd0bbe194829485c3248c458891c852b033c30993dd1c1d0a3e06788f3113622fc47a886711b90a362b085670b99052e8ed90a90529030e193820103fe1bbc88680cf03fa030c46488b311ae05940f0884b0c1e3cfc18b828f051a0b84463814b11964334177831f11750b86067828d051e14ec1a1821305c222ec3ab872c909708040ff86ef221a4f6418588ca829714ec0678343040207f43ab91db0fba1f540dd814b1095030e193820103fe1bbc88680cf04ba22d400f8015112a0cd4139827911d243340618e76912b4b2c9ea472da5be232a193c6ef003e0054193872d219a225c06188b303fe39f405988d08e5b0c9c10081ff0dde443439688ca864f08040ff86ef221a227c193889511d10c9e10081ff0dde443400f80151142030c1938e7c913f07fc44f832f1ea1228686686ee913f2284194889e914307fc7a8489f861622da44ac20103fe1bbc886872da7b23d42377c56f03fe295c901456f8ade15842b58567119d1a9610081fd06124362307c2011ec5168e0068d68884308040fe81ff1e720c4c79d435d915e24040f388a882971a940a5430786020bec45242f1842622ea177c20103fa0c1c17882ef0e6206fc1af4327916a02c444d431f803607f400a8f0b1e7e020418ac2371c85033e46d81fd03fe3b0c067430ba6ba080418682cf05a21a742d140d3860a08040fe90d8819f033c46d93d727be10ea067c8db0e5a033c8bc889f0dde10849ef88a2819f1cb489888db019e08040fe81ff22f2487c825829d112a183c399873b114607240e083270616226c0ff889d03da225c1948f591e2609dc8a540cf819e44c446d81fd03fe487c14e87330382034c1ae88c081a7236c06788f7243e07fc0fe829d038247aa067c72d03d603a429d88db27ae07f40ff831f1142230c65c80d3243e0a743a0860f019e475c18a88e291870c7c45cc20103fe3d941898f5891434f7c488431f91b61cb418f820103fa07fc90f904b053a1cec93488f48ddf4f5c0fe81ff2096246218fc1eb27ae080418f914101a623bc377891509fa13ec45c91ad1235) (ReplayFast.packedGroup 6 0x2ec24d6c4ef135a2e3c2448c3c935b2e542c2867909de008468b8ec5178a196c237868110f61ebc4d68b4d972a008468b84771cb62e2482d8bd2935b2e545d8803b180513be5ca80211a2e11a45a68585089a2ec401d920725061f8c3f487bf109a13bc7628bc50cb64bd41638bab17460cc477644ef972a11a433c844d176200ec2568441177e1974601444d972a161423480211a2e12842498b8f178a00dc32d8115181a11342598bb7193a13bc68e812d135a462a606c4690042345c2a1881d10261e6c439904d1c664bd25a6c4690042345c5eb84a3093e2e3c5d88b4d172a008468b8bd706ce2f1408a920725061f8c3f687bf0f36303409d4c519a3a26b40294c0d8042345c1b38bc505922eac5d18bff865e198c15a43ad8a8a150c1d64bf98042345c64b8ec518512bee6b689551a592a5e0108d17088a2a5c6cd8c6708da3b146f64a97888a008468b848508de31147628d88935f00b48c540eb8e6a1d0c4d78c3d01d64a824d7c545131f4b944a0c4c7099a2682075c7a903ae07144d780ad01d604144a08943061e26940388a3e928300842a2833d124b0c34083cafb0996263a075c0ad03ae15140e2841701d6041c4a18941099624924d7c9111702075c0e2854717f226bc20b83f7152e041c49e49af935e44dc67c49af97fe26bc6064a978a86151c89b8a96922315142a3891097f300bc1b887a90d8a13ee2a285431a522fe432e865b09f530f62a28ba7965e2cac265899e970313bc67f49af83ae07142a391371cd11ea661e8ba718f6008468b8545187226bc1b38b811342354c27787a8987f008468b87350e860d9c3664c3d987e30f25c0cd1d00a62e042fd4c3f8042345c7628d5318f61cd43a18c3f0d9a1b4469f90cf1a8a11b40108d1725060a047018d5a987f008468b84a318731cd43a186cc98171a740108d170a8645fa3bbc7772086111a604c77b11ad300e5d8907f17ad2fe667c907f1a512f964aa8cd4977f15142a18ba31be22f125dcc28307da1e025c0d08112252d7e02d87bc922700b4027823700ed1ef612587bc89ab13544894b5b803a09ba5a9cc970966244a5a6cb4d007200bc5c74b4d988a00ac5d84b4b9be236925a0cc11004927e62d385cc93532d144fc89a8967700e475b4887896642121b2cc69194e32246418be3192e221c2598364955b00cc91d4a578cb6197452b8c96954f15142a18d351be236f2552c5450a8634f46f88de894af255463a44fb89f633aa48bc91713e527e62658b3a93eb08e463949c1a766161c8b28f2c935f05740af8ba6935b084461c823f172925de69a8d3707ee34ca27bc66309ed1ed601b92f889fb160c8928f2c89ef09cc3da402189ee008458e44fb9be2344227bc4fd09f613d40e281cd09ee051c34e81a30e6a1d0c2578501a26e1b22042c03d1926021227ec4fd0042279a27ec0210a8613f458d44f78042150c27b8b5916be14045a7494d935a26bc2668b4a89f713d439e87350d2e1c5227bc4fb0a1a13dc5ad44fb96a613ec5a646a38d4627f427d89f88d4713f428a8b5a8a0b141428792ce8a0b27e427b89f487c715a42ae8606804300842828547129a0f2c1e88ef107c600844a685050a8e10d41ec83cb0d450f8e01085050a8e10d41f140218a86151c6f28021077d25362828547129a35fc1ee8eee929b14142a3843507c636e472f83e5181114164a685470a8614141df8d04929b151c2a18505077e0f2c1ec83d707a225dc4e08649129a44dc6cb49c18e8e1cd44e0865292ef0f441ec83cb0e8e1cd43278cf90a8e397c4bb8c0c9383360c351ce5f1819141635185630ad215ac45085050a86144427c8b409377003c64945058d46158c2b585691142150c59e8505168925de70884368d471cd4010894d0d4625dc6e583d11b2d25de1f483d71afd0f8e4bb83e307ae36e24bbcdcb07963762351c55b0ad615a489b86a2929b253461083d91b9525361f783d7181100862ad85430a8e42bc1e08021129a365c1f78bfe929b0fa41f58c209247119433486df0e292476288833c92371d0439986230c3e246634d86cc922f4a8c4ee4915a266457c116469b8d361a2c2b84911964a2c8c265899c921f094c0444905822a11ec22649038b0e00ec23c8bb8920336b416248ff8b962c3247ec3ef1f2d23ee288914091f31ab436648f78f861cbc60148f583fa0954362825091e7114c25f48f192ee4cc44bd84c9154d23be0328b8091db02a42f3826c8c2318442fb914a91d7039401248e9866a4502473c0c11c79022e22991d90a4a022a472c04311c7026c93748e183c240b246fc7410e661b2a46ec49708c5236e2d381fd0b161b0482093690bca15c246cd2490ece215c92148d780564a7a2d4c5a9268d22b6456919691ab22b490d4687915a1a1a469c8ad272d23464568e6e919f22b479a40f5915a03d2465c8ad15490dae456836a836b22b40da48c9915a2fe2326c8ad0c991b9e45686e6885b22b421646a3915a1a8a0bac8ad02e91bae45686ea86a322b41a848c7915a4d12462c8ad2675230e45691a4918322b48d145c1915a17022e3c8ad0b8d22fe456935a917b22b49af48b9915a4d8a45bc8ad270d22d64568e9882ef22b40bb416d915a05b20a9c8ad02a522ce45692a8911f22b444748b1915a2f92457c8ad229122a6456908c8c4322b431048a7915a)) (q (ReplayFast.packedGroup 6 0x345c0bf83df0792372c73c84ef02fa1db4903417f83a602f423d854701d6014c77d803906ea1f8c3f6876710261e6c0bf8d9f088e221c3308d4b19762d7c69a417f83a600e405e811508f60dd43f6879b0f5e1f8c3df8b3b0a8e03ac0298efb088e05346a38c8904e20b246b28bff1a6505360e980bd08f600e41ba87e310261fbc3b381c509660fdc05d8904817b023c69480211a2e0d9c68840bb8aaa154c0a6408f838a074c0c0808f079213ec0bf8aa6811f023c0e98583007212441bc87e3017605fc67540bb8fde1d9c2a380eb00a63bec0e285450a8608041538df1154a36946f08589154e076c77580bd198217749e785a7057615c2047c1d30b0600e424883790fc61fbc2a380eb00a63bec2a28543011e060405d817f03b63a9c6fb41db838a105c2a28543154e4ae44bb83f7169505fe23b81d28177023c0e98583007212441bc87e9109a1fb43cd87e30f7e008405d865d0756044c41c82b50d06076c8bb40bb8302074c2c1803909220de43f4884d0fc61fbc3b3854701d6014c77d81c5017a0f1c55385d101761a0c2a9848d07ee05361d98007072502ee0c086f515f5023e0e98583007212441bc87ed0f5e014c69d80bb029a023c0c0854701d63bec0e281d318da0f1c553872d1911023e0fb81d30b0600e424883790fd221343f6879b0fc61efc22681c50a7219741d58113055620e416f82b50d06076c1a0821502fe45d41b0808f0fa106060e9865b25b9053605d81d30b0600e424883790fd221343f6879b0fc61efc33c854701d6014c77d81c5075a123439684d5279e0b6c7148aa7078e02f65f28ce08177074c2c1803909220de43f388610fda1e143f187bf0ece40c433c854701d6014c77d85b5025e07141b880211a2e151429c85430ba602443d9879704fa2ddc6fa833f0db218bc31980bd01760a2c06886f102fa06040bf884108460bcc2988b65029a12342568e291cea25546594053889a074c01c8d1d0aca471c3f3886108fa0f1c6f28ea700a608e40e98579038a31b45f18735194d014e23e8ea71bca0e9c0e281d3007234742b291c70fce21842bc8053088a37fc61183950e6b18c43cb44459a3a014c222847d1bca07140e980391a3a15948e387e510b215e409685b725ba18c432e8aa488fb341423e8d1d089a27d40e980391a3a15948e387e9109a014c6558a57071911f60e281d3007234742b291c70fc61d9c096844d04720e9402983f70726001c23e855503a600e468e8565238e1fa4426838d1a5115960e981c50792341427dc1d3038a0f841ef8de51d4e3082277c1c503a60f241ef85430a8e329c6f08c8e89ab32ec1e38cac889b1134639448d83a6160c33c87e9109a1fb43cd83ad1b4a255423b8d32889b074c9d987ad0fd6161c01c81c5218a46bc316844d18420f247538dca889b151c2a180211a2e37840e981c5171618b423484910792380c6e6444583a611e42bc8d5d0fda1fa43cd884d075b074c2488039025e0dc40108d170a86110482692f5095a34aa0e2c1d306e2008468b8445038a12cc2468d1106ce2a5c1d6803909f50eb60e983710042345c6888367152e3b142268bdd18ce0eb401a865d20fd123622281c5096637440e980211a2e0d9c76289551bb634dc62984778cba4b72222cb811a3a0e94246844508ed123673180ea88ef3224233c1d304722e2a226c48d01d511160e983710042345c54b846d09dd07162a28b370e6a15143a181c50d9a250434e8b2a85e7016c1269154838b151417981c516550bce1828e1b05e603ac39a85450e861a7436493cf124a00843a381d70a8a1d5c0f6854b10760a8c404919315750d7e19c87e085e7385470e41c583a60dc40108d170e6a1d0c54b846d088a0d9c62b82cd1ada1b440e28d5283a7074c0758c0b0e6a1d0c92e86c883a7302c07587350a8a1d0c2a185471b6635ec36686c9049e2f2c9878305279e32dc1af81d3134226144b184b304263624179897e86bf1cd460587430a8a1b2407586cd060a4f3c65b824f261e2f2c2a38db31af6150c59b8ad3147e12cc1098d89157a0bce233910f0aca15742e641d3860a1d1c0eb8545099628ec568821305462aea0e6cad304262af20e2c735038a1b141af873d0a8a07340e982f313260b2c34b8323138a0cb44c542f38a8a133459b41d38e6a07141af81d30a8a1d0c58589bd05960bf41798ada81d71ddc0758477176103ae07582f90e6a1d0c36684d500761ddc075844d046a32740108d1706ce2f1423692070fc61fb4409879b0cc2111c5d182cb171d11363bb84d50042345c2268b8908ee2ec47928b8b17721e545c744778042345c6258774889b1ddc0108d171d4e2ef43d48bb124ca11dc2268bd68f531ddc26a80211a2e0dc4792862d17162e3c1e98795952e39745e947778e8603ac17c87350eee1b323c9c65b12051dde0108d1706ce03ac26a8241005a1ea43c98469093e2e2c3bb479381d60be40108d170e86150c3ca47779b121e4c3bb8c448f5303ac17c80211a2e1d0c2a187a88f273ad45e0879289ab03ac17c80211a2e1d0c2a184d518521dd43d4c4a30f2b4804296477581d60be461c44d5972a00ac075816105f230fc64b8471088e1e543ba88211d6a1352277c3671b4903ae3d480eb135a2f5c2778b950d8a34740298c51025a16f48c587b510be00ec5c787af169a) (ReplayFast.packedGroup 6 0x49487a46b38d6e1acc2b84a578bc604b2527c6bd0d8604b2526c5dd0ae128ee00e8158820f041c57e494182c2250225dc0650975282e0e181d5021925561e386050d1e2552501c3c70c1527fe44a88af015527d6017857917bd270e4e18af6938b04140f78994937b2cbc94e89ea924f02dc05a8926935b04fc45749939fe248724c5c3c7074e182a4c2ce671c7925fe49287391fa525de04e93cd04d1259e2d793a292ab22a4302494182be386249aced91ca924b617e8ad69253084407880eb029e0d92492c69712231d643894905845e23040a780ea918f1ce439786ca911b231c44689dc918f0cdc19a89f2916706740cb80ea8eef006c06d88d50c3a450c8da82191e790f7e08088b2844f036c1a580c102de46b415a82270a8e18343bb4135890e057463081350fda002460441738c3a304401e88c70696006c79e83df02e6053c09193cf06461cbc32a4903829a098a477c2fd15ed238e1b382bb05ad236e01f82d89167010c23388e30a8d229e2c784230c15208602188a689ab16242ee8649049a13548f6826e884718043ad84230e0a2082454c8bd03a5229e76d8b8a818f011406348a5842a020a44ec2551491223619d8b008b7715e42dd4887856a47a2440c22d0b5e0b7c2dc4861809e166c62342c1807a016c54a809d0ac60b04134485f8ebe3fc432a48418d36237a41dc5cb0ebe437437e81db046120e61ba80c69043076c2b8481b97b21b3c2c788bc8583006c012823102e60b049e64809823e00923f3c6f30df23e2a3d9ca9112691ea696a8fa88f4f3c4c744827f1f051e5e34781d28f2b070c0ea810a8eef048c0ac47758b0a36823b7d1fd1ef11db610088b3112a048c075474b806629323a3d3a1099d1d0e41284ce8e7b1ab48ca473586d602ea0c8c5d103211cb651d8a3f0996258a369ce891e2609d47ac46a3868e3f8c0964683a19a43ac4ca44bb897646c2337c49924e10d061a091e88cdb3a147c883cf1f1d18ce3198651226e497408446339cbe164458c462fa1363d747d083c91f2d17f6219903c8ba736b495845a9901e4cfa2b2ca41125228fc40789fe8aa3161c796454780c6017c0754545839242b4807861f0825150e1228b8a8a73161c891453189222e2a27dc583225d13be248883921a231aa0e6c34b069207340784309a05e4a54184905889ab169c9e78647114e15c4359812c814b0294075448d861e1b3a23ecef720be411a23bcf1b1f72091472941538606054a233c10105551136226816102ba3aea226ce2702be384a104c5810411008601088ee888f008446d4445804216a2211c02126fd0f7e01091a0878f008492543b380424e221d6c021269d0e9e010936e874b008453a439580422dd21c9c02111190dde0108cdc86eb00844964369804219b21b3c02126d10d96010900086c300849c243418042280a19fc021182d0b7e01086d28577008433742b580424792155c02111510496010812484fb00844524271804243b210cc02123210856010908883ef008444041db804243ea0ecc0211b61075e01090be83a7008444e41c5804241020c0c021209d05fe010908a829b008481c412d80421d2a075c02103b102f605e80eb14a2132c52740eb899a4c4a05ec96512ce131c4b440bb917a1b32047c02111de0e82029ca0b0d4500862a380211a2e03ac0e98371038a014c04780ad006a086477d80bd025a17ac6148c891d8a1cb405d90c5191e0d943f183c705e640c47528c6c825b02f465380bd0a8e03ac029808f04323bec0e981c507c200d42a18de1017632245fc8c8f06ea12cc04983f70fc61d9c3f7838f0aa20eca05ec053186a074c0e2808f07c202f4154827519a624441e3854701d6014c04782191df607143b78cfe817b008468b8ec503a6161c0e2808f07c200d41bb87ed0f5e09c413f846d1ad9023e02981d3011e02f47038bdc817b11a402980211a2e150c6fe8c348177014c0e9846d17f1023e5f880bb1a3a023c0e98467171608cc1b480eb007a316a05dcb81011e074c01d92070fc61efc3b380211a2e3a9c05e8ec5017636f40968887197504b60108d171d8a3a9c6de80eb007a1d1c0fe805b279e0bcc16d8af11a6a047c5a040bb811e074c01d92070fc61fbc3b380211a2e02f40cf80eb007a07141e483f71dd64ae405d91fb195902ee0e281d30792023c01d92070fc61fbc3b383f701761efc05e80eb0e8e075c179903501d64f3c16d805b03fa00f404e80250222047c1598cea817b014c61a408f80a6074c047857f0b0630a40108d17033e008468b8ca71cf232aa047cea700a607140e980211a2e023c68e8c35025a3b142778c8f06e61f8c3b380bd074a0fdc5a9838e817b074c0478d1d00a613bc1b987e510b21fa44268bf9025a30d440d8c7b059a0e2c655408f8a8e03ac77d8ea7007a014c0e281d30e8e023c9e782f305b613bc6448c8f18522fe41b983f70fc61efc3f78af1257231d4636811f013a231a047c54701d63bec6348c891d4e07140e984ef191e0dcc8338eea80a7074c05e847b011e0f1c6f28ea709f6014c15485fd0f4e3082029c1d3017a11ec01c808f09f60dd43f190311d4e37941e384410a8e03ac0298efb06e231b41b28ca717c62ddc14582f2811f074c047854701d6014c77d81c502fe37346da83c9029905fe05e811503a611ec01c81c50042))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffc13c801b207627d43db82df0dca005c35843f78172399c79891a70f0a02e408482d304f21924219825b234e0b0431580e91e16390c7c385d7048a40ec1fb40b985a609e42ee8bff003616dc3ad860109aa16dc16986010eb602e413c85dd234e0b0442c8643020603ec2dd805b0ee21b9456888808ee31d6c2ee9173154e1c1c10189948b7709e416982c1221e1f922dbc0b9234e0b042dd81030b6d16ee05c91a7241232c43c240b985a609e42ee8bff003602e43ad860109aa0b4c05c93251efa1d6c7858e83006609e42ee8bff234e006c3158f8710b2105c21987711f020f544d68f7f0b3216ec6239317048613d423f88a718462c5c38a8d311fd126b616985dd058240ec61a485985a60b0489a87e5a3da1eda26ac64109aa2f5489340b99e163a0c01982d304f217748d382c10c5603a430585b90b1e16442c48f7d1f0e1f943d3843320ca1dc47bf8f810b320f5404985bb189605f405c47e59f0e3a0c78583e1146a4c5c12190fd184634c498047858036223446381ef1c7a0ad40a189ac8b6f10c444688c71c7a0d1c0a18c38840b290c51f85151395080e00d81a7035200fc46040b98406081463f87ed0fca1e1442c80b90b6e3a721d2c8c10749276e194833513b5288e21888c7056e4f324fdd19f1b5a272c0b38a3c8d7b1af44fd414b8792052a456c75f225222b42c786ca93f70f1c34d43e5945a0bf451143cb87ca0f2c1ee8e9e829305340a4450b878e4542281c50516b22d3c28189fa8a0b142c282491585a60b0497e891526861952443ca35110e2ada3c8c0410f21319e1a382c481ab084c06a4bd5917a1a8a430cf131e8e08d47b846539e8a3d0c0a58f388c2b42ec72245959d0a3c3413a8f52886322340b788c687ef28dc50f8a2b147e0fdc521423f847e21821fbce2d21520d4a169c75f182e0b4c329936123a2480a0a5c3f70862165495c40d581aa18540a545d58792175404a83f717aa3baa61fc05d22f52dd672882811c85221e1098aca85a70b4c44388fb860a034c62b4887a4060b4c3af864506c207fc2f28fe30cbe305a233cf691e120a047bc42d3982e04048e480ff0ebe105c16082d32256193c5ba91d10b561b5c7278a35145628fc47d8a4285a7480c3228c1701f204043af82c124a60b4c60b864524a607fc89b8101239203e407f875f058203a484c8a95249e15a42f286a3038a075c3569063187e0b64233814d23d2067c0a38a211eea43d47848f7b1ed61f9c3c98f7285a7443c22383df110e4db432f80190bca0ddc0eb82d298af1d7c46992130c9e1b2c30b869a98a71a749384c5197da347c1418c6e89cb09ac272826898972c7459089e70a2a311e58e914115ed221e2d3936d20de221a2ebcf0b1f0e390c12285d6988b3c2c7c382451c8530fe78c8f4d25ee394261ecccf1a3e09dc6374c39842a021a61ad1ed04d9037e06f826a93eb10cc81d89f48647231c1c1832297bf399446342279e7a17748ee809d0c1644b4113910e9713089461049f584d609a42b19256918f231c580833115c5240e3ad8712918f0cdc1948aee85830b042e58c10917f09cc71b82911ea920ee976883b04e64bb471d8f551c6e15ec5ef482180ce0844078801b1cbe4de47be861b086641ec92a939f0f8e176c0f78b950c16032c2c788209077389478789f51e19175e7858f871c863dfc2bd802d17bd0e0e44682bd03de030445782b48583006c160830f0b964ccc07f93390bae186446f88bf07050b061878c170b9601f400d825305824ce49c1920911be49ec37d858f0cd622b2160c5cb04a6305c13c85dd17fe1d7c03f807d0036040c07d88a71076231c365821d0d52240a0b9c17305811f36667827318dd10b678982731eb10a5607b80fd198a41ec2168b89081109e63e6829504fe09e478146738ce60b42216ccc520f610242ed842c97ff49445ff4c29820603fc00d816d23e5308e7b48e8104fe3c22481c2d912060b42610c5ff0c02225c5a04c1790fe3c2c74182831f1120ee2e5883a98230c3c12c4c0d8d5a0562605d21317b12c6e58d8ab7163a2bdc36e8ae68a0f1d6c2834c098eb61a3c32a4c038eb618041a84bff999e45145f64bf98cda0f841e48e8697e322bc715405380a64a4a5e5c0fd17952f960af81611c2d2f8e0e7865705452f7613793710b4e037a25ac4b502592f5e1e3932697a708548bd49058b4e151c4824bcb81ee053444a4bc58b06161c96b8f3686cb169c1b24bc1878e181a5dfc6ad24012ef614c825097731d0439986cc976f03d410b812497631ba437688ca952f0d1c096817f152d2eae4b18a3f099a28e25d1c8bd0d912e563ad86b1025920ee1298bd90e8a20ea5c7c3c91d5518161e38604918702fc4614b89807a027c0da860d024a13025c0c75b0c9d28ee00b8a3a8d6311141d186b111412dde1b490f496eb1d6c9dd47c78e5e1f1a5a6c44303822d325afc10101f203aa5a9c30304b12d36405856306c92d2e2bd813296831acc0964b3b86960a7c81a805f15752cae02f822e963325345a74b0b8182241200fc039003d2bee34d8f2895e31abc1828fd295b71d641b04ad18516033c1a5812d05461acc2d7822e954f0a2c067834b0c3a180455393709577076c1174aa7825a076c359822e954b3c8478e83f71e3d2a5e37485709523353c35a857094eb05840af8e1e8d6f) (ReplayFast.packedGroup 6 0xf847cb484195a6269417e8afc8fc322a4343923c824f049c0754205840a28fc3f08a2a87cb0f944b248218b7e1d7c410423581e208d4637483b9a3e0fb45f642fb86020bec4c3482191a224623f2c01b115d1f1e4e58a43067228aa3e1cf711ed60f847404785a36a0c92190c2bf064107360e68a3e8eef393c05e4771863a0b5a36cc60d09811ace1958aee8d631b9c8b0466583ce2642329c5c7120517f67268f49046e3c52287d1ef0a1d17b645584cd12110bce3af82f28a1f1994286850f13f916de288851313c90bce179864e858336fc609414b82963f6c5c740d58c021d6c45088971a9d02e606a80b90b6e02e4160875b0ca50e769bc85a521fe0e72160c0d501720b042dbc5cb142d0b062fe82c1181510ce08180fb01d50b0605c82c10bda10cc9bc81fd0b721d7c2db45ed858207f42fe8651173e22b2160c2c10b9617b2160c5fd0bda02e406a8257058210cc6c7875f18ae16e471885b685831d7c32a82c11b1e22ea34ac75b042203c40fe8b888ceb2a440964653844e0e0c34a87c28c67171c0eb46178ebe234a2fec30f0bdb035405c8a168b6f089c1c180790d5a233c0e883c68a172dac78443159e160c5479f442da5fe38921e4c5470459084e05f80c1004905ce0b98aa281ab0f2434780d50d5e0d241e481f7042616fc2e280d311510f2610980d50ebe02e41e485fd085a4de4191442d81aa02e418290ff07050f262e286af0ebe0d24501421381aa2bc406a821311f50c8e616838284271abc3af83490a1507660aa88c281ab1d7c06a80b9218e29da0bfd1ed03b21b9476340d581aa0d3405c817f082e089c1c186ad011616ea0bfc0d5046602e4191910f02fe089c1c186950d5a1dcc04585c50b7e1a3c28385ff0426453c1e442138eb641ec2f688c903861b7c6a7417f81aa4d3405c85d70425035606a80b902fe105c1e4c34d0791035611980d506471d7c0fe8b83228618749b08f33226a40845ea8bdc81ab443c0bf834d01720fdc05c8383044e1a743b985c50ebe02e406a907b19ae40f20bfc5b7064605fc05c875f07064a143af801b0c8a10b20bfc233017207bc2f6914f0ebe175c31986170b8a16fc7b886bf0d8a051c25682d70cea04ac8c1817f0589185e05c9135042517b699b8cc5187e49522dbc0b90b6e175e18082fb12dd16de191814703de02e42db816f239a479c27a852726ce41ec8a787e1151516de3af80b915160d340f68a8f0b6e29cc20b8549229e1b648b785eb20790c8e05c822684272a2c5318a691506423c10983228bab1b94481442d87061ab454786a308590f261e48a8b139e2a0428993108b770f245458a81151213e498845b787922a2c547891d150113564be851112e910c609f8143004910b61968a7287ef2a3c19c89ce879329dc180897281ab29dc5318a6915160354541438392e62a1c5454323a1523eba179c6170c322bea11dc0f105e608ec11a8b9085e703c45d2823718ed0b4e50a895b05fa284a160c6170c32210214ac2110456076e07881da844f25cc91f8a8a82e7348c549414b9fba3f6c75140b985a60b0431580e90036469c05c814b0bfe18040b98e5f052a089c32486410baa282c45491dd0b4e16941e4842c844f0a540b982d3029618042ff875b0172469c00d82c101d20c8c2198643020203e42f682f32286197c11386e5001e2b42179c6431cbe18043ad801b23ba4bb43e682f31c9e40bc45f8f0d1e220e0c2d781db05be262c3718b1b07a23c521c1c75b184208aa179ca2b147e28d4194875713f6289a14ac0b905a6397c0b9814b0c0217fc3ad801b19de0a5432486410baa22a48ee85a70b4a0cfc26a8cc50dc64cf214ac173058218ac0748f870bae16da0b9c2d3029618042ff80b9234e006c160862b01d203fc0b991431cbe0e0c3e6842d07ee0bcc14a83c9998a17b41e48af70ca60ca44438ae70d663f321fbc42d1cbe00f43ad86550f8e186c991926b1cca17b44ca83c9153e2c6a1c1c0b902e6450c07f803d02961d6c16085bb0caa1f1c99183f6864730240a5c0b9234e006c16983230c9210c48da920b0baa47740a588c707064f322eac6470b12192488785a70eed052e21880b905a6397c7be83230c923e0c78582c10c5603a48a18f510baa33147bf85ed02963e022eace4301d240bc9e88f3e87930f241398f0d1e1e3c442ea8f0087933d4c1e48f5688630b048d380b9064616ec0b987cd01fa10c45e945bb82e6450c17980b905a649643248cef052a33142f684d4852b0b4c2c480b900363bec02e829489ab3d447be8f831e7e3dfc2ea8f80864702e48d3801b05a60b0426a85bb24a2477404e80db221e175c19181010b72223421885471615175e88780b905a618ac0748f0b1c863e1c2eb8245104116ee05c82d31cbe13548d382c10c5603a48a192ed0b6e0c8c21981010b724bb42db87cd144610c4115808f1c9e20ea191c0b909aa469c00d87c7236a482c19145b79e16390c2eb857b005a40bc11f8f3e89ab05cc26a80b901fe1f1c01e91a717bd135605c8173228603fc3e3803d05820fdc02d891487ef3d4498b8a1f04ba39945134173817203fc07e82d323ba05cc88740b9a34e0b4c31580e904f202e408493150c9213542eb83f7224e40544e243f785a60fdc30080b904f2177498a801b117a0b7a26ac3f705a602e4084864b262a)) (q (ReplayFast.packedGroup 6 0x14341a9833711090a9e34b869d12da13340b0815f05f60d3c516418b92c604a451f81690bae13343968a390d5a1a7490086cd14864f0c3b085f514ea28840a3938b20b20a9c0c5416994a625ac34e84cb274e2ee491e8a590d5a48040968a610ec228945188e2f2716470482c835314522bd452d82a70faa05a4815434fa0b20cdc1658e1882530d3c36786790d3a1a5c05e8a530d5a1b443b0835512da04a498f435594a625a45288a5f145e17d40f28355066e1f5c42787010a2e291a1a7c5b5147e258c0f384cd0e5a290451c86ad0ea61a7490086cd14861d845158337069d1f6e0f28354869f423c3ed88510fae213c2fa890b258215248de4129a11e1f5c4278337069e152409445afa03e41bc03c44bfa092407c25e84bf0b5e41ba485c5f50c711c963928229205e08ac0aa93769113036c4054691a046286a2decef91892120c485454596422bdc19c89e687cf445438a43cb91121a445798fe507ce3a8a0a5c14b079615142de49bf878e4f0a20cc5f70831253653d833d1545132658c894d16ae13244d845a996e226fc5b64565902210422a2c3eb1d51106605b8286810f10641a48345010e28846764087883231bc043917b00ba022407f8d0901e21d2405c80e90a8a497468c82390ac9151663780ad19ea1df410b803b19d20b34692865d20fe4c1c23c8d131eee343220cc08722f601742a2925d00b2022407f80b9007a316c03c92191e521cb495985a9263226ac801841925911516043917b00ba016403c808901fe03f410a91e9032e15147cf92b2824f2c6c54041238246049a509d0cd141702e4304491992321822501c6af0d9127f62c783c7250d25b652a84cd12d90efe4c383be8a1331942b4850891fb27f474288fd1f2527f64fe83e907d63a3a4fecfb307da3a2a4b8c9712789177e2ef85e303ad1b2e3ac86ca93f73dac2438eca93d3456c25749878bbe295a47bc88f101d118626f84608b7b3a841ec8fd88aaf16f42bd8556919f3e447898fab260a3b423dac36115751e461a486af078d0a86304875912321b22043c089119e021c0208791054247e491a91ed18b601642ad93d300f209b480b83828543022446780870f22497415087b5079e03ec6298f2923e90f3e47b8987079e3a3a4c3c3e7079a3a1a47bce891f3a0f6c7d443cf879e3e82467d325010d106620c8b668d3f144c4f945bb8bae4f0a169c72322dd021e15085bb23da1a7c4b893c513ea021c84a80890206472460b832305a516ee3da80870b7502ee05d93c28b77182434b86c30d9d05fe7e98608810f05fc3da8087059a1a5c34e8c1708fa2a147cb84871da9021e0bf89e90b7600fc0438c1700b21ede03c83828b770a840bf830d060a25c49e2869f082e1edc60b88cf0706089c50b88f70b751ede8f680890f6a175c9e78c1d27a6251c11343f787ee29da0bfc7b5130e0c144fd91ed0112182484b875902fe4f4c3db86c90d5a09e41c149fb93d21a7c3da808901f6182434791f493d31a7c8f682a113d225c49e289f587fa4abc71849e980ba021c01f869f172e4c3c8f682a10f6a4dac6c9830525e6261c1f18609074e319c16b49c58eb21c5234fc2a1138a0224904879523da19b442c8bf3196226dc0f987b50d3d271604491ed054219b442c8bf30bb64cb44e2880f25b6188c57d49c5a3da0a84336885917e60c144e28add261e1ed402e8087007e261c1f187b712020b5a4e9c1c1082926b61a48b408f873f5475781831de51a7e84b86090d3e1f0c05489ac81771a5c3ac80ba8d3f182433687c317e62b7484b869f0f6e26b613c8af105a51a7e4e291cb056e1a7a4b8c9ad23323a3a467cc1722b23b5c4b8892522c6233a4d6c3d31359233e9e288cf135a3e5a4e2d38f23bd26be34783a6935b0f6c74249719dae12bc33381a913a5062e4b18a3f1396290c0c58a2685ff435c874871a85a70bfc169491d807624722ebc5630ab6173217fc5d714ce0bfc4b847718bca1dc413742a18542305c54046f9953a1be419e49919536406454c495f90220b9496146778e7619dc447494791da405a1f2d2c716390cb64af832d12d90bee1f282fb158e0bfc4cf491593d227ba47dc33915c510ae5a7894708562d422cacf99090a12047c942a18f6a1b0c1508b0d12290a869928089122a0c143ac817f23da1a3c85887b701d223ec34790b1060a16544438f0082ff02240bf82a0930f1a5c30446c38b1217342b193268d7b1b0c35e48fb9d0a3c347a982ef11f63e524b7c88f0825247601a8e769233163c3848bc0922b1ed430448fb9e8208e478642a1a452016c91380db054123562b48cca85e7006c17948cfa506233c78848d38af23afc1bc48cfa5060f5473b48c99ede3a041ea8f6a8b2b165498146a38ebe1a8a308c245135d106e20d861090cf035c43348c580362352375c01b0dd5052e20b814a852f0a5c5a648bf817246fa277c03909dd22b619d8bf491574f7c462462580361892190c6e9064108d611a8cec878b137c249855b078a00742ae846483b708440ed434f866e0d3a425c0b91fe920ae05c882a835f00dc0d745958b2a18b473d8275109522864958a468f6b02e4044459b8b361ed2336cbf90cda3e741ea8e8891032c2428a89de8797052c7f98eaf07aa3f720a5c3cb0295216642c8e8f22023a2242cc8591f220fb47d4485987ce) (ReplayFast.packedGroup 6 0x59c59e4a23948a0412470c60907c633ec511441b8c2623820efc1df083528c65188f90949b43cc786857b1f29291e78b8b8b1f290ab67d382ad1f3524e649c8278947b1f346774a3b8af20dca4bdd1cb200d135626a897a94730cdc8b743298652391214fd0db16560a7a518c4871da128be8699328945b14ec29f854116c916ce7d38f1304863dc20edc1db0461058e39885b281db07a40b180ec922705744894a298ef2002403b44238bfe108a1a0c341137526667f78998944b1d449b2461797fe314214bc1c9052d159e2b38616814f17840534809840220224ffc1ff1499255605c8954914f008c5db444383fa229a1efc44307bd274603f89fe8fb31f64920442383fa108a494c1fd1251264660186508f8721340c5427f9e1a3df413f8e84830f061c3e1418983123c4a485c90b13a124e62ee920d22e524de44082e505fd249e64c80c9233e0b122b2c92702590a962b282a4885310a44c840a3814628ec56e480b9e363e2c13f8e908537485447640a78536202a051c0a701462b72214c4292032109c49c4429926e10a4555492f8e6224ba511d0eb058912d624b84b4944310540e491809437004c02392bc941307543a490328c4740cc207862307450ea61d48fa2929f27bc4f684cb129d017e80f871b00bd258e7d586f71f49166e7688f131f4e166c7a34187830e3a6a350c9630d423c9c2bb8f2293bf00cc86449db861e021a282c4690a090bbe7578f2f05de3d824dec17509e526d621792a50db1266600d8c850369263e2428cf4931b435c415439f873e4a524c4ceb905523b3a312c24b13f10e7e86b862481c74a6407180e7073d189631293790ab242d23c9c79b026d06267d58f910f263e8a0c3c187031239c24b6c0f923e9245e90a92c291f725b48028429084a250a475c625205d0e960a183a4896b0da425a4439a39e42c421c4881a1ae204438d41419cce050471e45d39e1a3e541228e4487cb4b241f28425164d141616b85d3158913fe28284ff137916de2db88808c4b435c9bc862526820a72277c4ef227a3e92277d31d1d0a0f7474441459c2e391471f84ef1ca505060a0814517e11ace7898fa7048a3922199cf151f6209147264311922e1acc47d83110666245a2d5caff168e0ce44f8441f968e2d1420f8b2880bf40bc11485ab00be1052070c0e111d525d691b818a92db402458f496b8826038456e49698e664f022d9c7330b651e3e398878e8d4f445c6f044018d4e10024b2c19b032a03aa25ad05d09c212d449949638d4216142bd8fea92670da423145199dba1462359c6b3160101c64cf8a3900e224fa3c6c731126514663c68fe708da3fda281c1e50c264c2227fc50309fe146450449338e721d0433a492f8e721d043a28674814f176c05345d38ba64982495d2b1244211920a5cadd0a5e052a2a2c5451895178e2f1909c907303240a1819910710cbe197833b15dd249e2f2831d16b60dda279c6e709e5242e4ed8ae513bd08163e382048e27225c38940a5804203ac04780e10049028605080a4911b242c87043f7911a0fda485c9271d650ac615883a3002e039456e90328b83170483a4401880203aa482c97d14de29fa477cb0915b20bf44da48cd94f20bf453548a392f629f417e8a6c914346344b9488591de2b2a428c9cf066629ca410cf8b1f121bcc7c2406982aa01a2339c6730ea51f567248f131f4e150c7c8406981ca01a2051c0a301d5107620e88a08f47094405d42a7854e266419889888ec30b1493092108ea70b443d182d88e4b263c5d346858b1a1fca20ec92b083a24ba33fc70f0c11197e4998a1900e225d210cd105043243a228bc59124cd1436702837d1c9512e61e88fa0885b12e435b439d897610521b7c1ff07f61a6a094c0b91279030e05c8436817702ec09486cf0d3a089a05dc0c30b1204a446680bb0ebe10b20abce2525063912061c129142e030c09482270d3a0e0c35686cd0ebe175c90085a70e4a16bc2e68323073a44fc0ab858d06de435c8e5865f21d210fc7158a8125763ab2285cf131c9209047b84467a28229e2216c383044e1ab48dd42a58c4e039c152434f97ca437a194cb8b1c4909962d38d728253099434e8129069e04a400d82650d3a1d7c35d8821065210b428b9253187910b61e3823b17550ca635d875f0652405c62883fa86532ffc1e3426582521b3c3af86cd0d5a1cb43548bb9274e0d8405c85c50b7e48f4132842d157608ac80f805f1676231488293610e3610da132c12904ca1a74194834f97b21ab45aa80bc865304a400d826519da1d7c35d8821078e0fec772426582521d7c00d923d0d9e4e9c5dc86cd0b7e20841b086a90d5a1cb416c82d1023e0b14285822b065209948f1432981722aec1158fef04ca3b8a153c33706522632094c2a708ce04a4216850d0d16162c1a7801b025208ec2d385710a2f0fec901450d88ce04a4216850d05a20b6408f804300360d3c094823b0b4e228c901809d004a47a40c98199120914361a78c16885b2dac2164073805e01ca233c2a7069e119a05dc5d701750fee2f085e503890d568348b0686a7048c162434f8c12162490086ab0b990bee6d691e30a5d05360a691aa854f2d54094418b8d0a153c33f4169a6b242941fd4129825228fc0b4818b0d9e19e434e8697017a25b435685f50da21d84153896512c2))) (q (q (ReplayFast.packedGroup 6 0x47c011814d010e093c2e185c900a603fc05c814b02a31ab41c1414b82963a5c1ff801b03a5052e3ac8bd6823f047c0118087049e172402980ff046603a40a5411f829a0b5408f8749258a4eda08fc08704660544127824d0b861724011805300fe01f407f814d05aa047c911846903fe02a439d888f07fe2ee445b8669120e1af208fc1ff07ea02e40748cf51d2a00cc054861f07fe3f043bf874b1f8e1e0c44d87ad023e402a054c1ff276e0dbc05485e7220a245c4088025117a1ba4161845c85ab05440ff8023029a021c1fa824f0b86172402980ff00fa02e40748b9725e61a6416a8cf51d2a3f040e980330efe08047e342d5810e08cc3c0420191aa27fa0a8c087049e3c220a6c9cb0045052e784814b0f023d7a0a5c14b0b0e3daa0a5c73f1d01047e2c285871f91014e07f80b91dc633ec3b74023810e093c05c802300a60f947b84053810e093c126802300a6482417a91ff023e052c36988a0829702e44d58b0305fa2b3405c89ab05fa2b4a08fc11f010e014c3ca85c90b8602e40ff89ff0d521e5c46a411f80463bec029920900f202e41f287a90705014e08f86bb00a6021c03f869d0296006c4da87248297047c34e868b0d2e014c07e80f7015a008c77d80870b92170c03e82170296049435b846500f2071c00d81b50d61052e04380ad042e03dc07e824f0296048c167414b810e170c011811f0e7a02b410b86c10d760534100869b07f6052a0a6c087015a085c126811f0d3a03f403e807f049e43640ac837502a200920a5c69d04021a6c1e39203044d047e02980fd01ee02b401180870b92170c127823314c2053410b82d5023e048c04d809f013a0bbc562814a85df0b5405c918317724e9c2f4860915b623820a6ca6101fa03dc0438233247a05342348f1317163e420a5d0631f563c4c7c890c11f45047e07e80f7015a085c3b682d480a7021c1278053017e006c16c82d1023e2252040c9750ee9014e043824f0d76480401180b907ca02fc05680870b86182434e8151112a1a6c09f821707f602041134023810e172403e807f01ba014c05680fd02961aec177801d0046229c36c84090d1625ba177c053010e093c177889512364e7a177c14b0d3a05462f6890c8297021c1278053029601fc03e8151003600920a8cbb9273d052e04380dd00fa014c07e801d015a229c03f85c90046052c40781510811052e3a088b50ced014e043824f0f2a0eec1b38bb9010e0eec011801d101e1024979845500a6116c0a840538f2a17242e181d305c2037408581ef046602e407488cb220a176c1dc90170a6e052c0298a6f05dd0d9e01186bb0d820f2c1708367130e232a1e5c02312350eee043824f0b86172412691cf0ed2225434988cb101621b404388950466037408581ef196202e40748c17185629bc6b78867077614cc02983cb05dd21b604388950d261e5445486871771202e34980b9264d1da62b580b90c0e216448f46bda0263f142368fd08d43022405d462b8b4a21b22dcc24f010d15960928d70897700cc805443781c61c6a09cc437010b04e425d8bc70aca02145cd8a3d1261159625d89bb027203c410892ab04a912ee09c830f1a3203c430b8c6f0472285a09cc139086f19241f3c30f0d8504e609c830f011108a61f382d6827304e434b801b0b721af20abc399098504e621f864b140604e40ab80c9087e10dc321864b193226ec16b8377061e238c16b84bb12ce159411444bba39e47748ac91e28453017c86b928f04520064480427f911a09fa1d1cf671c7e09147834139827210fc321864b02ae006c81b843711c6003c2c88773060a1b243558ba30746286c4ff85db144104e621f862b02ae12ec8c781388977055c17c830f082e10dc25d8ed709ea4c4451b92eb04f21da4727930100bd04e67368ed7111a3a4473b8e8d1d0a04e4469422b85d608aa25dc1a9095e3b4c52f415782ae010c41c8a5d087e192c32181cf086e105425d86c882af0c3c163815684ff39dc70282451d19055e94586a102ae09fc4058485123a0de483f87ed0cba1ebc7b18e7f0d723c1a0abc93121aa055a1aac415126e257a194c3550bf20ca253dcf31020a036c1ca41df9c9e077a539c07521de30623f2c45300a5069e0f781a7027e050c3f24a6f94ce2a02478ca6311e129b605c89a7084a26924bbc97702de493a162c3e3058929ae19a8b0294d32bf419a89ee94cf2a342128a8a896307bc25881a08e4f2bfc4f88b3f0e4e2d1a523c06502b121de43b906c865317dc5894291948e0ca45cc8b8b05223e32531c6ad0951298605c83e48fcf1bdc3f38fba93d33ecc37a8fb48ed327a4408436386c601443b445bb9dae28da146c5d7051a162496d85bb117a0e9a3f2c7e512c91c7e2c0871f18b9111622283a2946f2be419e8b2e829714bc0a583ca88b311649e349cb817210d20efc9cb146e2904515930b142e077c51a4a5f8cce27aa52dcbc51fd929660fe80670049295e8ce8fd7111d29562c987f294a72c5c54285f7166127ce2c48435212e46fc20a49d98036225c4e2488181c62202428c9f113de10944f3469188fa3e22198c691142d01ce039802f17590cbe428832f13e60cc44ec485190a22a3a20dca35143e272c5208a3f0836285a528c0b9082e42f41f24a238172288c08449fd8e721cbc4fe467b8aee19ea522c9ef15fa) (ReplayFast.packedGroup 6 0x46d4084920b1822477479e83411d82428437280f30eb23ca43da4133820a33ea079d1cf03bd034678989c11f2102262c78cfa80ab04cc3614029861e022457b8b1f127607a43aa82330bd62c7447d843f1ee200a455b80d10c2608f491285f121c602b4437878b030e03cc7c8816108fe483a014c08915ee3dc458e81e90eaa08cc2f5828b04fe473c7a38b151bbe2b540b480ad10de015410d8d5f0f16061c26587b120d61de4014807684ff022457b821d15960bf44cd408986b218243ae917d142602241ac86c3146a18243ae8a13097e448413f435986b2284c260918f019210221acc763142604e41ac44c19426105c26041878b2206ac0c3851705b1061e0d4818713cd130649e81d122d912fe304875d216d12f644782e0897708cc0434257921e095a25cd1cf0b62477a22ed27509be15a4705846517f6049222dc60d20ad091e123816121e1116605c89ba88ab075c05d4437807a2972215c6490d85109e8b58893082a1ce443a440f881e147428889ee881f1a7c5a240599e5204f202bd2ab1916015c02c88b28813223474443fb8352273a1e5c1930086066400588a4874b20843f389e886930fa425c42ff833e1c62005c00b1a4a0d2417f898e869331bc0058d25015a0bfc3be8ce905fe33d42c3803b06264a9c3d5884d24610c4e11980870ddd0bfe00587370e8a1402005c00b059a491211dc2cd19d9002e0058349059603c436282ff047633b46748b9b05ba05844ae42ff810e002e16682ff24a608cc165801b0b861a6c2e78c6f01e233b46678ce919de0c4c16e87cd00150bfe166915701e104ee01c813b21a20dea12ec0b9139225ca0d3c9851cce3cc40d3422181b603ea10cc62f0855029e20680a7081d05261d28148806700cc11c855682f7006c34b865282eb0d2c2ff86010036190c0ba878d01c6192c86b91cf110210dc17f822102f60862100c93f162e109c59741d5856225ac6f041d18b9604ca0e6c78d097904ce2c481cd0c1604cc0c0801b0b8d0736099864701720f1c35f86a08303006c4688180826719242e58d0903a21d1432080b90b7e075410084c1026628242ed80f106920d2c0e685491a264dcc67a9275110e0f845f641339c6204ca100c4090265075668481d5082624f2099c0bb0d7e04cc2d286490c8e162405c801b0ae2176c1e38a09040226ec1d041338c82006c05d86bf0d46191c2b4813304d60f2c3778a17144e287c12e8cce879715a4320801b0b1218cc30542018c2e1bbc50b4133869608040718369097d01b6004806d02650eee3e187e88773124427d42498492021a1cec585005a0904839436f849a021a1b3c4df1021007e0ae801e86ab411409b408391b6020a0a0c01b02810c8e6728b80863b006c3ac85c30b921c4a17ac73127490bbe990837a85d7094c04342df82362d7a0ecc01b03b2404216ac03324fe12ea161c1cf0739041608282c284c71d4c16882bd063a098a160c42d01d507b695980b7129d04162c481ed049e0b040828608845729f458280b713c1041618781ed020a0b042c4822b1c9e4ef420d422ba19a1a3c17c81ed020a16442c785610ab2105c16a878f05d6259c11584f5203e005c06c91e9275e20ac1aa93b7058e440c2dd42d58b1e162425441ed8b1e16244ed86ce820b16241608609020a163c3c784a8820b0b0c16085910b1215842ac86090a560414056819f032e03fc06080bf042e2d7c127860d061e0ba43bb41058b12163c16182c10c12041471e922b0e0e1c340f78561027e050c34788af135e069c715821503d9041616181ef0ac20724082816d010d0b0e21f82c181721624160824f058600fc043815b04a50b0e2c782d9058302e409c424f84b202ea100d1cf251107b61b08c0c8187030c21a417586961d6c09682df112e08849b84085810a193a0a6cadb0dbe1b844658af0823f021c05d4103810e042207dc087021902a6457810c8047021c03f85c90f82021c8ff80a900462bda029d2bf0c79008e05492b3020603ec0548053004603fc20b808723fe093412785b521fe05348e7817503da184c08f88a083db02e449689b282eb2abc17e8980829718f443891da823f1d5443f8b72820702a404391ff02062c140f289b0820707b433240fb8152266c07d80a900a6021c8ff888481f7008c04385c90b86093412786a521fe10243578349017210d445f879724be4eda055c0b9195d02a601180870b92170c12780b9086a02a41ff80fb24be176c05587e081f7021c12680b9004610d48e780ff0152251c03e862b00a647fc19188a08153008c07f89710172182405480b9004603ec3ac932713e64bcc1e340ab8b9202e405540a9810e172405c80a9015715ac30340a98172008c21a8749276e102407d80a901fe072c055808719ea07444e884550206116429784ff0581040e01180ff010e01f471e80f520a902a604380b9004603fc2e485c3049e07fc0548cf5258a040c4ff85dd11aa1d243f041039b8e2ad460240a983fe021c12680b9004610d42e485c300fa01fc127811f0152040c45b8bb8820703fc05c91e112e102a6043807f00fa09342e185c9004602e421a811f03fe040c07f824f01520dbc20492f303a60804756814b02da1f644de8c290a59052e9d3853302ea458208fc62b1dfe02a2029c087049e33b408f8023010e093c07f90951416)) (q (ReplayFast.packedGroup 6 0x8c5de4617861e3f4a22ec5fb005a078a005c00b08b9015e00580568143002c0504605801618f208ec00b02390d4e00583528c03002c88f4149801605220d3c00b034d0b0600582c08303002c0c041cd801607320ecc00b03b1111600584448acb002c2b245ed801629ea146c00b05190f2600583c88147002c05145e7801624ca25ac00b0969177e00589648803002c20045bb801622ca052c00b0149061e00581868a97002c4df41238016048a10dc00b0435151e00585de8a5f002c4fe451780161ada150c00b054113e60058986877f002c1df44b980161ed222ac00b1231111e005863281ab002c06a4433801610ca221c00b0ce9108e00588e286cb002c1b243fb80162d7a1f2c00b17290f860058a4e879b002c21143c78016110a1d9c00b0a8d0eb6005898a8683002c1a043a780162552047c00b011d0e5600584468727002c1e3438780160eca1bbc00b07590dd600583a686d3002c1ca435f80160e4a1aac00b06ed0d2e0058374868f002c1b44345801626da19fc00b067d0aee00582ba824b002c092427d801609f2138c00b04e10856005821483ef002c0fb41d78016075a0e9c00b03a50cb60058898838b002c0e2412d801604b2075c00b01d50cae01f8c5a8043002c0c9843103320082189c5a10d350a660058299088d0b567c48e8307da3df2154d2eb148628d42888a3e852f002c22a412982520f92142c00b0a2d09ee11d8a9c84d31b442e4873484970414305423fa26a074483e423b8a2a0d7a11ac6ad23b1080645e8bd883d7305c33383fa83cf441425c88ec81df0fa415440b5840202d459980ef1ca2282c597874f162e144449f9025150903be5998b170bf22a1205ac00b082e2c5c0618b2f01de381405a80b91cce3cc45118b31133e447c0f989eb15f2144c19e939d05fa0cac567870315d102d658b893f016a2a12077c00b162e08048b38e45082e02b44848b2f03ce24fc21f803301de07ac3ad8789107e08d4371823b07a20fa42898e471ca227ac2ed8601197a19d464c8b768477393429480c8846b2cbc58b8b2d09f239342a5852f0eae44e457c41e780162cbc58b8201121203e439281e7165a13e4726852f1166055410d41e7817208040618b170dc6079c5298e5083cf002c597899f03ce1c9405c8b310402459c72284170bd6022486b8ab90c26438c1e887590d5a391c71c812c8403392458b8b2f0402109405c8b30842f08cc0438e4e8423060c1aa86b88397194480341c98016162436086bb0b860f1c3438604838711b45c540a7a3be23b405341c19dbe1e920b4c01b0eb22bc418e8791119503ce45888de81233de413d8f4e809f03dc05c92031112013c2eb809101e30c3c12840918172480c444804f0bae073c14b824b0df6036c90180d704d20adc14b404fa40622242b180db11da036407b80f901ae07040e480f1009e3c4c78c8f111e2e18c41e691c5012205a495a8296812303dc05c889c809f024407b804f16e902462c0857b1f6d013e90188890ac603dc07c81c101e6072c048804f03863d32048c09101e5072e07b80f901d208440e592f71e8d084601680e90c6208fc06b80db01b203c447680b9039609542dd8f44839722242b181c1038705a45a9829681e73edc1408f8681e308cc42a8e4e812303a4977403381e610fa005c09119da00cc69286c5001630c4637803701e24bec68c403398de002c61885850912070c68c80330eea1eac561884d1a1a498c9188ce8806700cc92e86ee838731bc0058c310b0a00dc0788239041a1eac561884d1a1a4a6c9318ce88017070c0058d248387024411d400b98de002c30b8bed012233b41638ce900661974556848124fa344a048c09105f248f2048c0911a320be40198347068a08d40e1925d173605844b08697065a33ba0e1c0911a320be401980f10422094434e922e83431a741c340918b6a0be492240338386185c5f68c6f012200cc07840918122068468c81cb0c822fb20e5ccf507aa0f846808ba91a1106860d081c3815a19020d0c091107633d2048c09119ea0d1c1a58cef199e4b0c680917324a609ac68f8bed0b9e15fc1428347068a0c4c63782d50e3e0ce453840918122096c0e181cb042e28f40d0409184b633d41a2800b062628f46378bed0e2e02443d68783230e05f42f641a1815a06844e785e71861190600582168c7b0cfc368462b9dce057473043b98fc60ee21cdc115073517c60c18e888bdb0d1c4858cee8bd30fdc38e832e8bcf060c67745c780a229ca172c81105ca43a22ddc3cd149115ae43185f50e9a42e2284c1ab05b10f161e28493070e0044009850889ff160440e88130f5e21cc27f820e8aaf00dc3ba924714521eb228bc11d2355090612092468a03057409b44ff8bf24bd225fd1b301fe12fa27dc52b0a524ac2260c17d0191015e07f805685bf1c2c29b411d823a0b7c64244bf828e322a216c793105110260058bca8443074440d4169844244ca069c0d302d10f7e0178eb486b3002c41c4187837e061a155c00b05550106020918485871d0416141578d6a055a158ceb1011302e4044427f86e218ba11ec5a50561086e0f788c283d303e41ef41df8aee19f20c3c1cf085905a63578152810b021432a40f38c36030a050c26b04de2f8c050408981e6276c04480f300461b3a079c1330bba4c9c30492510112) (ReplayFast.packedGroup 6 0x33dc141802704ea349c1be83db020a309c62c8119835e14d441b41059a4e09d4013828319ee0d1c1be83db0266110408c81051a761e943b382071b4e150429f828f1bde49749c68bc88233009c13a853b07de0462099cc8d1b8231340d781331a750f6e24d927686fb110429f853b09ea49f41e28105189a34ec3d68827099d0d1e67b8283004e09d469383471b764eb440e88170f5e20c40d78dc124fa313469d8c8c868f33dc141802704ea349c29f853b040e0f6c5a4837d06da2d5c1f783471b4e12ac946844e868f14fc29d85270a4a0d1a1bec53f219e46cc6a08de306fa2f0a227c28f1bdd0f6e3fc87f50f5e206441993ad035e04146ee8d3b24fa31521a3cb7b140a17cc0598b790172252208cc119169d0c5e2a0853b145a114c5b14283804e349c13a8cf70a8222444008819275a200c3d783db0506416c64a8493162d0a0e1ed8541112220044198ce3193607062a08282804f349c23483170382121401392771b15070623482750062349c1a38485038249f42278d7d09be098433889250a59113e2a08c810507224429a8802838311a424284890a82310c86783c5184e46cc22b8c4d0506167c0e08ce6868f0d1c2428664868f11a493e8489068d0ede2a0853f0b390eb61ed83ed1af90df69248da2868f350462a43178902349a147c53f0a761d1c93c427580623482105c49b0fe502060408d26835f0fbc6714105991a326c1e28c94818f1214693406f820a181a018c1af00de031c6938317020a00c467b8583090a19d460a83d1030e306c324820b0aa22f82105c53d0a761f8c3f487ef1066212413a851e830f14fc29d84cf1c4228ea018cd27018e01bc0d78317020a00c433e837d051e0c9c1d6820b17fa310c1db846908de361c1a388dd030e01e21dbc53f0a760edc66c88490e8620021dbc0890bba2234305852b0989082e1db8317020a160c1058485089e21245f481ff0bba199a227c5410a7e1ff43f787f10fc60f964a88390862f0c5c10584dc876f35e41058c00851f01bc67b837d020a0c9c69380c700de00c40d783b7096a0eb42d6820b181e220c9d6828f102e1bc43ff8b9f109227fc5f443b79886082c5ed437d8c961c3430443278c8646fa147cd27090a031c32d93ad1032204c3f488731b5219ec5c3828f1835082e2c184850ce906be33e8d27018e301c0378d7d006a020624281ae806301bc33e80c71a4e2fbc01880811afa12440d7c53f0a76134a040cd27018e19f40378bef035e15dc0408cf6835f06bc29f853b0912082c6038c1b0b1219245d08cfb237e17645f481d710922fdc400815f273509d65f486f1242d082e244820b1b8a19242c48ba1237e17640eb8d49064e359a105c20b0b0619d2105c0931b22150429e856d17421bc42e783b70f8620020d7c317060e13742c18081892219d2037c67d018e349c29e8591041609d4040837d060e01bc1ae937322a60bdc234831f035e168a1becd27018e082c33e8275025e4ba41be8ca1174217640eb82d886fb0df43ba82330856346a1bec37d0c92346a1bec7ab109a454c23486090de2062a040c3171836433c2b6842b17c211a43788233010109d613a928b17b509d62c885410a7a06ac3078c5f189a309c3248ba10856024c2c28cfb0b9e08cc61783b704ea277c401420ba51630cc69380c70cfa1a1c8a98469206e0054008800f0b2248d4974853d0a760df41f2848f089e32341058c9a891f14f429d8bbb1792082e1ec820a889f11a42fd87ad0f32113c6e081850a01113e29e87a50f5621343f7854101260edc2aa838c87cb15046038be1170e17ec3d287670fde30944248c0117d2177467d826f0c161b941f2437d9a4e031c8a98469206e164491a857726e60df45f08c0f091e2e1a1becd2706fa113c349c577192a09140ae8556889f14f4227881d0f361ebc69c85fb18f91a1e2bb8591062e0c1c992842100de0d7472d93730c1e0bdc18f848f958617ea037c53d0a760f640378801103220cc343860f091e4e4a343c7f3093611a49d682f68cfb15bc2ed8ba1020a181c325801b174519de29e853b15510df61be8bc28ceb0f5403787fb1b19199e29e853f0a762cf45978b37125e47da332c46f1b0d19666358543a0ce49e2269c09718d510b632c8260864f14fc29d818302be10b426941b1906a148a099c7af106d031e2b780c70266425c0d8853b01fe30445ce8d1b18e2091451f40c79cbe33dc68181b1064e03fc69380c7173a334442487ef0fc636a2262c53d0a762a7c5b743279cbe0c1c26e8d27064e122c23c849106ba0bdc7bb860e864f031c1938849100220cc40c88030f5e349c09986090de24eb417b84c506ba3ddc2d1860f0072210c18f44c58a7a14ec1e8851e836304cc30480c903622a7c2948e5f14ba10dc84b8d1519ee010c5ce8d1b2636150c63841338a7a14ec59e856f018e02e40648cf10c92192c8888dad108e04e49be40c79a4e04cc2b78089013a031c2628649056233dc5ce8c711a36010c61984910a8504ce099856e851f008c324843e83631cac29e81b103721c8429d8b591552252c1478b7c8cbb150429f938c8ca70f4c1d7464781fe10da320c8e505b118f608486090c67013c08643bf83de10c447382d702460092096c12d0dc60efa318ce171daa3b2419843038bea438a14ec0db043a0c0c84990b1053a)))) (q (q (q (ReplayFast.packedGroup 6 0x14fc29d84a3093a05e427584ed0e72071c8ec8b5682f300345f783d507d637020abc47f1aa904160ab8179020a17ba0bcc56f004e163c2ed8179093a006c3b281cd07fa030a0bcc0270ade176c0d1858f02f219a42318cc909ce006c221889f237d05e6013856f0bb605e40d1c58f0e12192c30141798ade009c0ab817907fe1d942ed858f03461c1400d8442834715bc01385db0b1e180c6b5801b059a08020bcc5db0b1e1a9c30541578a7e14ec59b856f02ae0ff40138d5906d9055e061856e820b00345f783ed07d637ca015c05d23a5003629f853b166e0034082817918862fbc29d89ef03063582006c10502f2310c0158bef0a8214f429d800d02ae2cf4592890d163a149c597802708e2361c33484df075a36542c7888f231201e20abc0270a8214f429d8b3d164a243458e83fd08060e641d68d95134a163c0af86e707c2350a006c17900562fbc2a0853b1b16003459283fd1afa0f6458e400d82f235e40828beb17de009c00685410a7a06e4390853b167a2c94486840b02e218040d189a5128607c457e935702ae163c2c58d951b2232040db8c5c82af055c32641798056041401385410a7a14fc29d859304ee05e427a81c1167a2c9459b890d081605c4326888f03460e644e941c1840e09dc27a8beb004e164c29e853f0a760dfc59e88f3166d05e6082802702f231640138593246a2f2433781c084ef09dc5f742838906015a13ed2b70ff109de0138593246a05e433781b104ee4cd462c4277830a2f240e0d3911bb906c629d89ee805704145f7853b09ba183c0d8802b06ba06144f741b1804e05e40d44187a05235e2099c3b70cba32d41b78bae820b33dc8148026818f49e432e8bcc8103198c08b8450808315e41bc40358a863572018c5d9038900ae0bc8027804e2fbc01a8045272a00d40228381006a00ac2498081008218dc41487af103e1fbc01a856f006217ec0638207191a32940828c9a818f18dc41487af0bf60a3c6434041806a00ac2498081051e031c01a802b092615bc0188d27040e01045e48bbb04fa2f42020c0350ade03fc02040c78ade00c4693853d0a762ed46d38daf01fe1bcc13e8d9d1332062c0be81b110f10206040856f006a44dc0188d271bf2317c6f7827d1b8a081c6d580570c8e2f3202bc53f0a76057471a865c8057020401a91371a4e14f402b80c718be378c015815d0735031e0408d270c6e207c40993ad0d26315202bc081095615bc06380571785031e2b78d27275a204c43980571a4e196c0408035226e2f341c68b8c8103031c2348080818f459c01a4081806a349c31b881f0ece204c9d683db0ade00d425f91370062349c29f8bc31bce378c9248da3040e49f493b8dbb1bba11a413e40359a4e00d404080c70a4104161eb83ae818f031c040c081030e00d40188d27038200bc1418133020a09dc1a38dc907a20bba1a3c04314b9041601a81c1010200bc14181870266010c0188df3020a29746e042ef9a4e160c1bd87e9106600c429e853b04ee147c37b8d74826700d40e08081005e349c09980311a4e316413b8c628383009c5fe8d270062365401a8d8b0de6061c29e853b0382130429141c19a4e00c46ca8081106e1ebc1f74081830e00d401380311a4e02045fe8d951b162ebc0e0827d086e35f213ec3d70f9d0706040803506f9020669384850382061c00d8035006202046f98bc905de316464d803b020a370404f915d0326066409f827c85df00c401a8df30ade349c01c81051b82027c4fa8da70cb237bc1b78cc3076e1d9c1dc408180620bbc652803b01010bbe693858307d20d1c41987e906e507066938035004e3054245828300762f820c3c0351a4e0d9c0e083e505de122c0c342ef85de15ba0c3c0270062307c5c383e90046061c60d43e58ade009c60a80ff17910d9e1b383e50062365469380351b161bcc0c5887b0f5e00c46ca8d2707df15cc64043e5806a0d9c1bec5211a4d09de2c1827686cf349c2428d270a7e14ec04b8da8868f0fa467142ef81fe2e72141cd270b06009c0188c1f182a09de1f482ef19c507062b7802717fa03fc5d74035806a33da08ccb8d18c6313432e83d3000500d608c80351a4e070413b8043033e3ddc88e8bbb1b7600bc3b54277810209d6017803917190706693848500622e740178133020a1dac39441af8a8214fc29d84d1103e20943b387e907c904662b78057006b009c0188d27183e2ff401a8bdb007212440828c0702320d9c5f48be104ee4c12099c4910a7e14ec4298da88233009c6938bfd17b600e43b58c0e820b194c3fd911a806b009c5f080271a4e121401a8c0f0062307c2be81050fc61fa43f7884d0ca61a042168c06820b349c2428ac8806b00ec0138031183e349c23c93ad09fe21aa013c0271a4e00c4185803506ba0c7c2408118806b009c693803106160c7c08284dd090a00d42be83ed1ffa0dea082c10505ee0f1418381c1063d041623793ad103a1ebc82d831e804f349c13a8105006a0fb44358d0f004e041469382750afa0fb433a8133035e0a0c6268497162d06be01a857d07da0dec3f48833035e1fb43d7905b193504ce6938275004e04cc08242838a7a14ec1414133806a15f41f6837b0fda1ebc69d87e9106606bc29e853b0266326c141c4df16b104ce01a857d07da0dec3f687af1a7619d46464105868e) (ReplayFast.packedGroup 6 0x42c06e8a60804f08b410b841c801b143c5a289ef0a362cba002c1d10009002e2ff8220800b0014005885e800b002c002858f0ebe006c362868b06a1002e05c8139001a021c00287a3079a1924321858f017226ec30585d90015003605c89bb000a4aac324864304aa09641e385d907c1002e3af825909721e8a002c0b9000a192409c86ce800b074402c40038016003465080270d8a003400180050266121c097853d0a7e11345c993911346267c4d08453192900360018b9d000a04cc243815d0069002e0018005001605745ce400b800a04cc24380390a7e14ec7118040800715bc006800301fe002a001c00319f900160068027000a014490c8c4280a30014006805103320184006819900ae009a028c005001a009c02e809f01360274030819f00a213b48148c8119b23584139867680c3003404e809f0086009c2178061094a0b2c6c38d7d19b234bc64084f71ac10176013805d00af40a4013800d008601846c382cb059a34bc02b8d4280c31274952405789ba015c0068043022e198c040881d0f8a0acc16e811d14b232d202ec057001a006c01040578006061c0134051804e19a424e8463000600341a584b7030d00160028c33001a009c24e866908c6012402b8051037e0d6202bc00d004e006c0908cc90086000c04c80e1004a0c5c030847f1eee369a028c00d004e127433484630092010c028809b03260312028c00d004e12743348463000614ec0758155096e3ddc1558c871b4e336c23f8d6304e62a8a024c12100864a9400d81930332084c457815501d5002e02e92aa800b30cc29f853b0016001404b8ac8807b019400c804303260664052402b804600aa01ac53f0a76388c564400b863e14fc29d8c9508da00d45c9802f007a13440b0800a807b14f429f881f104a204c3f48ca3089100d6001800d01fe00ac643400b804e0b3463c4005801a11a4236847f05ee37740cf8284800714fc00280030266002c01a8bc31bc623641228c94806b000c0058133004e00f41e18421006a15e401782470c1e0b341a14035801604cc001848700ae00d45e6403d807a002c0998003009215e462f80511799012601e804900ea0234005813304ea000c06387670fc60de42438b8d18be04641238139187501d6005813304ea000c06387670fc601d42bc810506f101d6005800300e9012601e808d19520122046c00b026609d400180c70ece1f8c0138469092a0de42bc807598be2f341418dee8093009c334800d01f2040428b83890372000c00580c700ea130c0aa81c7024a119405c8133007a09d43b387e3043611540ab80490e5e0b7c278824f0aea0b241bc82e5011a1a0c2f44049824a02e41c3804882af02e4347847d1a4101d6092846501721d0416084e900934edc21a403d804e0b34001824f0017000c002800d0a8214fc01e800b00ea378c1e18c5f0242006c0ab83910092414c01241578006003403a800b1942317c0028de302661d9c3f18ac91eee11fc6f74075826649e43b388570b32002c002802702b6315464a807502ad056e09992790fea2094005815b1866003429f853b1eee326c23f84ce82b712ec0999279007609f203ac24321c9002e0998003090e00d46508133090e00d40018587159206bc3f1815f0ece355c1db8249198d000e0138003001619a403a830b03a200c6018815b003622c2018c80d170a00c20adc705038901d6013807503a2056a018c8b10b1600c42b8415b8b160c9c29781c480eb000c6904051890e015a005c0051a1d000e00581b900a213740018307001a008c21b40518016008c7398e590019002e0dc8005004e0144005846900ea361c5d7849d00ae310a03ac57f00ea0fa42f7407588d20014013807504ea0de43f187670cba2f0c24a8bc880eb009c251849d1bb901460dc8005004e137417b84210afe000c334865d060e1d9c3f1886518c20fa4307826106b9002e2f58005004e17bc09983d307d215fc005865d00a21fe43b3877b0fc601d465f8c6107be31540abc2cd1aa101d6002800b005e19743b387e306f21fe43bd8051004e318408c8c5919860b341ef8156801700345e18bc900162eea028c0270b1600bc32e80510ff21dec0ad80e9017201d411989f882b719743b387e3000a00340ad8dbb1bba31849e48c5482b719743b387e3001a318408c8dc1068e316208cc00d00163ddc08c4133837233da001c5410a7e15fc1e9865300061fbc1c887e30fed0016002802702b611a42388179026602040d1415b800a00340d888150fe20edc09981b909ba310c65a8057175e00f407f815a8373009c2c9903f001904ce40a87f1000a009c8149279026636420d8c5410a7a14fc22584490012154c1cb87f5104a18da0d1c2cb205234ba0bcc00d004e165c62140058a8214f429f846d0346112c224800502f1068e2a0853f102a20643f887e9071e0e442a6895082f300242a793a907210416243847f18b1003629d8b1d17de003405b853b151500360d881050352009c006856f0eca19fc05c81d102721f2a006c53b1692149c58e8105001a0dc45f7853b07aa0fb46e48c6309be0c6459741058ade030c0d181050bde05e40138bef001a0f541f68dc90e1e2f9c29b8b490eca006c2c781b909e60e6421341b98b1e006c356866909c2223c0e282cd17b20a820dbd1d304b1068e5a48105004e)) (q (ReplayFast.packedGroup 6 0x105c047c9710a89023603a8041061e040404683fb06ca0bb4168408d80ea010418786408103008c0208075061e168404080c303de037471580c1017e190449440818c4e036c42540759ff202e42d089f703fa175c48d862880e302e403840418082187c0614041804602e439d8733008223d4189405d804602e455080750d8a23d455080c30c3e017203ac0b915421ccc3a0830f0d9901c6399874107264c9a02ec5a10e661d0413490ce807b00f400285cb13260c3c01ec0b9007a26ec41680ba807b021c182803d0ebe02e400d80c9193201742df85c5226e19140eb86bf0d8a2a5c373835500e2051c16b4071819205f464c89bb06ee0db40ac8359158a01c40a2405d800a0bca02dc6af052900f605c80c900ea191405c805d00ae1d7c04685cb00b61b1404085bf003617140e98005033e06640c9803d011e101407582ab00f6480c49884a70a3205cc726408180361aac040408d803644dc81f90290ab21b24040c06f007a3fba02dc75f0f46016c03387390971017605c8c9908b21d7c0378b97003601d42e586a3105a016c02e83550d8a0b5a03ac75f08b22e5c002864e80df1ce4356844480cb02e4350406181be09ba02ec6af060a016e2e285cb0ebe1e8c366839511d50166824876080af0f2c645402f805e2622028c1851da101062c5833f0b9900d614580cf0c4100be75c8ed505023b32001c0030375009e34b80268053105c0e54027808201440cf8059182e015c02880410336067c2948035004e006c02d83e301e605a41ba86ad014600bc21f866d0051016e01a88ff004d0166020852b044d015e028927d0081014601a82d8808300d416c871912d2010402b8035004e00bc028805b00b216242d289d880b3016c02c8017036d016e209840d068e403202cc01b04a6096494a8d8500ce03d48244051805e014421f4057828e0144627802f008210ec8039297004e08cc3ac878f1f563e947c8848b025a3e7c0684051808200d4013801b0eb6014402b89690eb6193c12982590d2a016c33981da80af07442e040518dca1c52020c035004e01044b4878f23860b64168813f222a2712020c02f00a20104013405180a214ac2948035005e1bc42088057200e016467282d91242396c0c44059804e00d400d875905b20b4445c81430bbe0aec151903500c6087413140578eb608fa028c52912a6435c43e4041887e030c0ba88ab120500d61878027823e010401381d107cd009e01a8041005e04e41638147004e015c028875b2276021449c861b229d015e3d388f080a300d4020802f0272009c16391ad085225ec49c4041806a051c0138c1711e200d438c8027182e021c017928102f6010421488590cbe3922020c02f087d00d617c8027227206a416b84f50a5613ec01a8041182e0c8c28390cf082e2b144a64041806a009c01781390bfe07443ad82d7035213ec017801b0de205f432a89912276186c774826b00a209e43d9403585ae009c0d484fb005e1bc40be803502720f9c0289007265e10a410b827905ce254c02f403585ae009c0d484fb005e1bc40be8c17085210fc0284027805e00d4020800f0026010c16b82d9222a009c492813910ba0f9c11788fb0b35009e01a80410026010c16b911505b2003c01786f102fa1d6c4818715027217fc27d81810caa44ec02886190c36009a020c035023e010416b8057033a0164002875b005e339417a85d506460aec0fb80a1124d016602082d700ae14ac08f82f9006a00bc89c805909ea0b5c7589203124e10a482885051299015e02082d7006a00bc38c805700b30ac41f1892680af1d6c64c822880a33c4c76883a91f550106017819f027e051c17f808714ba46e454f87591246146401cc071016900d6182811e805f00bc01a869705b100d601c802f03de06943ac8697060a08a2017c035003607bc01c81a504261a3c01780f9017e03fc05c80e90326051c01083fb0766076402082cd0e320f9c3ac91b920c6085c2f385190521010601a801b005e064c0f78039034a084c1d980ff0f4500e601a80bf0182006c01780f90b76053c295819f032e02e434b83bf05ae00e400c911501120bec1624039805e00d40cf80bf0182006c07c85bb029e065c1df82d7003244544924035834e00d401c801b0a56065401780b90046021c03e8433018610c40208953077a01bc80b8226809f0c3c4bf40418586185a01cc039201a38aa01cc1ef010e01f4101403583de288c043807f00fa1baa017c02f196238f40f7802f0216035c06d8103021201fc6588215241200d440491ad007214ac1b486d3044d00e60f7802f201a042a017c04101b6030400d88af005e493c15e91ac805f010406080350072006c457811101ee036406d9139233e013c8138d7700a22a7c05c80e91eb23e6c7c88e4903f200bc7ce8127012a18bc1b182330d85014605f80b90782178c84b92910a520714388404f8082036401c80b900a20e842d885590ac6217410b804f207e453402b862f1431015e07b825480a3010407b803500a248648b38e5f0a561c62028cfa71f363e447248051048a3c4a028c02f0af203a42e3404183de03ec086807d017e030400d832d02da10244dc852b0e4900e60f78038806b07bc01a8a610073037407d810d00fa037405f80c103de006c204816d065a26e431185291fbe0b8c2b19272806b) (ReplayFast.packedGroup 6 0x4a2c01580471f563ea401a802d1e263e0c8d486f512ea0822023d029007700b47c88f1300562e2c01ac233010e1aca016cf13005a3e44869847f08da3e947d180a3005a434c7c8846d1f4607ec334847f1f4a3c4c01d802b1f4e163c38782cb059a1ab400d92fb0b660ab47a384b7061216c404b92ba805b11a4023802d1f4a12048b88faa805b00d47d1802b005a16cc2348f131cb60f141d8855d20ba237426b803f033e0124064403f9f3a3ea474483cf18ba024c0c8403588de40a47d5402d805a276c724402d80563e9c78980351f5612047d28e5b1f5218447c18553005a1bd40ef403588d22952015c06f1f4600ac236846b016a3e42015c06f1f463c4c02b8f7100563eac32d8585019e1a04724887924ba1fac5648f9080573c4c02b8f7100de3e8c1658f65007e3e4401a8f9b276a00ac724403f807e3e94251858b0fe502d69408fa480af3e0c789803f1f4a0b347d5858500de3e8c32d85b91c921a04016cf130b0a00b443c887b0fd61ebc6d4820f1f22396c8d4403f807e1b14789928d1f223dc402b93b51c91015e011928d1f2201bc7d18f1300ae02d48d48f82816b074484b80b480af13d402b8472816b074401f858b251a3e4427a8f131f3e02d44e0403f9e264a347c884f500de3e8c7d5865b01a23dc406784fd1c9213bc7cf803f00462972068c5b900de4a347d58f911f463c4c7248da90fd221344118f82819f161491c839c80df3c4c0378fa5019e3ea40688fab09021bcc0c588790fd6036406b8f9081b300ec62040d180de3e9424e858b01b211fc06840d98b16127478980cf1f5201bc7d28f83235203bc068c7f31f21033e0378fa51e2616240e880cf059a3eac24085b9041618940688f90819f033c06bc49b0d09033e0378fa51f2211fc0e885891e262e2c05ac23313f22182037c0b5019e396c06b806f0f4e28ba06bc0231eee0422068c0cd1715033e05a8fab1e263ea406792811f2200ec2dc8e491b521fb43d790791f05033e24b80cf0d0a3e42067c0b51f563c4c24b812106e21214067827f10b2118402493c8819f270411980870a1502d678980b52052028c7c840b583a202d2051cd591f3a3ea42e8827f1992135c63f87e30fde0ed40498f771d11015e02b84ee80f70be409782ce80df032400280c6806b19848658ac8803b0074013803500664ab40648b0d0b12172c67d8279114100d6019870f006a162403780c4806b1c343c8803480df0bac1118082806b00cc00d870d0e0e26b483b88b10ae2089412b40338e0e02e4386870f003a0d6c47c8bb906c2009c1c18107129e4acc19a9087273a210200ec01d0e1e1b3a00ec70d09ea074401a8417087e00cc1ad83750d5a425c00e8725020e4ee4295833d00de07b453491e91d2500d601a870d0e1e23e439240358e1a1c1c19f85b50e1e13d42f585250a5600d424b8bb911f2074411e81d5081a04a47e78fcb09662cdc4f68b390c6a2c8a01ac525006a1c3438788f900c712b46f882d6806b1624387850880670104019401d81721c3c1f1801b01e605441ba4019912a03dc091401380324db42d3823100c6028c00993cf0b96169c0fe844d0d821aec14c80cf133e435c1b58035133a13e406d843d1549004e06880a300c600649b685cb0466169c11893cf003a004c0fe86bb0532033c902807b03923b9203dcecb00f63b8431f89a11f7e3ef4259812b1f850346051858b00260682051c019279e4db411980631d9604447848f7b0b0a0d3c923407b9d9611340ae8ee11cad018e2348013269227ea02ec05d0cae019202ec06300ba195c16c40638cae017476581fd06de02ec11981c900c60d3c7848e411ef23db401b81e325b1017632b805d065602ea02ec24d0466195c0e781bf1c823c24016807b0b1a40a4342820b1ef612847b985851eea41cc91b805c80f73c247b58b8b08fe01ec31684851eea3dec7bb8565119101ee7848f7303863daa031c0630b4e490403d9049019d00d62c582990d1200d481a405180a23a22018c0871c9100568a0898300a6271a008c0110b1a314c2844011806216341bf87c1002a48d40d591370d8a1afc36380110172159c2e580610c8a2a5c272901700b307ac24989310a190046187858d0c4a016401887c1002248d489b8aa10bae10e41369017014610fa02cc58d0f82003c5cb81d72482169436386bf0d8a00c400a837f035644dc02c84230ae101662b486ed03d6124c02c82d6806315b401887590d7e0e4c5d040318b1a0dfc32480310a1101de01b8bcf00ed033e94a8299073d031e0138608818b162412c4085a4ba02ea001c16500061f4418d4061810a187400d80c503ae16fc2e580c7053e179435f86a300c1031e18280c5810a01962e58064810b1d7c895861d010a177486b80c30279021605c801b0ebe021411040b58e1e1b0435d854a806300c434688d4814b493c2f640a39e621eda04ec6090d2102662b481c7039e18341a982670649025e45c88c4812b172c328408f97624372046c5f5147102067cb8c371f1d01d6044914680e315dc122855680bb11d41c5404180ba040405c8023008201d407891c900e21a3c20b8bb905f20aa423e8f4d1ca208dc78c405d804602e420b805d0d1e030c1ff8e671e62180430f93c3068a07cc04740759ff2023434780b90186187c9e183ff0e6601d4795808100ba))) (q (q (ReplayFast.packedGroup 6 0x4420b8e2b00d21cb4531820480d3017c0238f31018603747158037060a00448ac830f061a00e417c8217261a407c03c92b3020e253c0348911135101a620b80b90be608ec5a14047806e0c1402f830f0072030c008810122ce011481f85590ab615840348477042e4c342d7804700e226a4379833280d3030c06e805f01721cb42d791cf00d2086c20d4037802200da03bc47d261901d602f80ba80e70bc446080ea80e34424813935080d702e45468a0f066a2c4a02fc05f010e008c24640618b7a2c5a02fc05f0d2e282a02fc69d01fe305c113405985fa275a00ec30f0d2e1b94492801d0e29008601084db09b23662027c0c300e500e6187804f0072013c47d81d1009e23ec3af804f11f604a430d935280ab2c0c48a8339083d013e1868087011202e42f5804f020646d400080ad0062015402c873b064a26546228a411456285c5138293143e435c9734059861a021c02781031cbe0154526803101d20164727930b1c863c2c9708f3e80b301d4043804f0172040c90591b510ba0d04116404f811202e4027805f04f2016202fc04f08560c34044841705f217ac7618217148209e402f404f8062013a02fc95b142a140c5084059810e3cc4044898d205e1eda027c3e710ba47a43048089009e4ebc116404f81123b0c10b841a808f017c8378400807b4efc1a48080804300843c3402d817200f406481d1005a011c00886c500e2013c4b8806111da0b5432280590a6636b419740598036111a027c1d1005a2a02023c0b9007a03240e8802d0b96013c8678046809f074405c803d019200b42e5804f24ba16343e0928d0d8a0162027c1d1017200f4064802d0b96011e0238a80807b009c2e580b903a200b42dc86c5126239447218efd1ca500b660b9203005a018454a402d805a480a01cc139000100ce4a089348057453c53589148053184c8a540258f1e00cc17a40218f4241c2002c30f000a006c0cf81930332010c043802900420fec01380310236183401283b30056085c18a85fd226e1b143f38595028e16a2015c1470179008601080048053001405f8021807a10fa002c147000a006c0cf81930332010c16680210d7e1c9403580770c1a027c89b802b0b2a009c304821880430b3400280430036067c0c9819922b2271401c85590ac62e8c014807b069600840cc81930036013c0b1407b839e046c1828149148e0ecc0b140298d56067c0c98199008601ac03b81cf0f922e14014800080ef006c0cc807a80730c3c002801b033200e403b807b80f601e203bc2e9042e01da035c01b00d60d7a01cc19903260c3c01c83c9042e02f201cc2cd1e5206640c9830f003622e407582e90545001600280950e4a0b3405c819f032606641388773226e165401c407b8696008203bd32f000101ce094800080e31c641d288fd1539003e20b800e80df1aac302406b837e01aa036c0b912d901ae0e781d880af14544f3405185a6452a027c3b30861013619d81e10a2a17d418187232655012e319810880931ab4045403f887e000201dc0370b1a00ec36085088077314c47c92b2806f314c367403591f60002018c0b9018d00b62f085e503ad003e4078a608013044c09d400782ee183407540038d2e0c740274001800e00d47d3800f00123eac0168ed11e2615ec000800308d212647d18115059216cc9234007807e00b4768815d0061000e0048fab001e164c1c280351f4e39240168ed102ba1acc789857b00123eac00785931ffe3e0c3d38e8900ee38240c1806c80033c4c01f80351f4e00247d5800f0b2600b47688d071eca044c01b8f4703fa01440248e490d6600ec0ae85fb169611c422e87a50f5a3e8c7cd90310f7e1de47ff86690b6240bc80f88d700023a242b8828b05b6001c026804b03ba02c40c185cf04be0abc15986db000501267b2804900a300fc234808700773c4c01a8fa7005a3b4472486b31bd500de01a8fa7047200ec0168ed1006a3e9c01b8239041a1eb43bc80491226392201fc03f046600d47d380091f56003c2c9802d1da23c4c01b857b00a239240ae8f83041a1eb43bc88d7000201b47ff85f080a300fc024c0091f5648cc007403f807e00d40168ed11c9205740048fab001e12647d1811508d208cc7d3924d1e2500fe0048fab24da003a01dc0351f4e15ec0168ed100123eac00784991f46127c7d284690b262cd481f8050806b003c01a925d1c9100d60248fa3005a3b4401d80351ee201ac03d80091f56003c24c92b109ae19ac2c9922d04a2169c2b88f1304661aec360839309f23ffc01f404980d600ec01a8f71005a3c4c9168ed10b96057c0048fab08e20454120858103923ea201dc035010a003a01ac0090d8a3eaa007c00f005a28c47c88f1309762e2a007c02d1da239240ae8a311f2200247d58f130a723d9416493b51ee100260168ed10cf212247898585006a3e4401d804900ae39243ea80cd02ba007c46783ab220e05f47b280090f7a01cc007801717661e9a02bc4bb009300d47c8802d1da214c4789404790b213bc0e8828c807700d47c88f13005a3b442448b8b005a3b447b88f13091200d47c893b50976392201acf130b0a00b4768803504661dd45618fa30f562134244867903163e0c37a896326e63ea201acf83006200b47688f130912057401a8fa7226e0844744403582ba1224038402d8076) (ReplayFast.packedGroup 6 0x217a005c00d003600e4005400d8026004430d800d082a039438d80010c96192405c803917b2437403786af0462095c35040138002176c125401181860002006c0b900721a8437e80b9003600342d880671b0a4de494a839f0c36039c2ee80d5049620bc2ee801b00722e7c30581f501060312006c03903a2094a004c001000b002434b8009000a105c0068039061a249437280110026003401c8015182d004e38c84f512160102008c00d0072004400a801312e1005600490cd001a00e438c810109ea0bd417c868f082e249425486e10dca028490193108027002400680390e32004c04f84e31249004e00682f90072002438c84f5061a105c60b9310801b01d4006808900060022006c0090de2004402f800d0d2e0c3c7bd8e411ed636a424283ba801b002400687590039003600482f90052004c002899500121a3c00f82f900121a3c8a380150b6a003200ac2f900122efc17c800500260ae400484170172041c4a786972402005427a91090bd64acc010935515bd00a60a8920080434afc31c4015882e02e4474801501560bf40298ab0803f1a940a64013a5be0022006cb0d001302e4006800916850036004800523e24bc415c84170172043c0148afc80130034004805f061a02ea006c417001a001400f8013009a145447480b915fd004e4ee8417066e004c8a0400d80120014008841723e20084006802f12b22794180833d09ea13342658a01140e1a74018400d81720034589402fa3e2001420b802e806300dc253402f96020fdc01e4021817229043e389cd14664e74525401f801200144e7801f143a00848f88a7e804325f420b8301067a144c54e401f800a273c20b8ccd108a1f7c3c391f114f2273c05c8a8d07ee4182004d1ff0466001415c8009003e4bc401780b9151a2dfc5068b0f018628943ee87d300421f5c3dc88070f3e105c05c83f516ba02dc28e88ad22de02bc1f883f327661b542af402f800a007c9788009057208cc20b80c307ea00bc4f08a7d162208ac582874d035a1474018863b0ad621bc43486d50f3e201c3dc884f015e063c1f882890e02157c3ba40318e9a1c8c30986ff1566222c86b87bb04b60a1a017c4170053452c3918b1d15162d14207808c803f0014004801f005e0ae420b80310052011c54e851321c60cf43098905053a2992023c417066a00f69ce85448053105c00282b90012007c017803101721824187803d13aa0fdc014403d92b20a7402c8f78806300c44e789e7066e144402840318a2a0ce4028402f8572105c2db90e30e462c041fb90b2803f002411980b9151a001420b800d13c62c4c4cb833b199a145441e8b070f3a1ee440280b707e622b40988b8a801b105c05c8a8d001a0cdc8a08515002714444f3400d817200ba004c005082e02e40098009151a003400f802f941e01ac9aa8b60803f02e454684170bf20cdc02b9140801b02e419440098026001420b800d139e0fdc00493db14ed00362fa800980260024002841707ee2b045809141029600342da830f08bd004e05c810e80130a740028011082e02e412e810f061e004c54689cf00ba0022009c0b9021e097400884170652007c17e80130bf217d456b401f867a3dac1f48544802702e419482fd005d00267b5801f04f629e2002c0b90012004c0028027061e0cc2002c013007200240be801100be069c78c8e511f2e00142c381351da9004e00980270012017c8738a0b006200f403480c1017e011c030806309aa3eca031c01321ce009c505803100d2030405f806100be002401e88a1017e03040138a0b00be053c1fd88e514e9018605c8a8d004e002412e833101a6017602e8904808f02fc06080f901722a34013819f0b7618340a78905008e097402ec5f31199011e4518027141600240be8011008e25e47cb8ed5098e0172023c05f14e901062338a98807b48b445d403180be069c8738013004e002405c80c1017e0104018804721ce004c02f8e5102c200447cb804103fe02fc06080f9004e00240f7817d13360a9c77482b50c1a018476a819f03d20a6c01e406180ba11a423d85171f59017609b90430f564ecc78c404780261b5c020cf89004e017c05c810f04ba13345f2814710ed00c6198825d06520bf419b80d3005f23bc2fb8ae08027004c0178f6900620242017d0e7006202e454680270022105c7bc8f6b021e3da400f86f914f1007e2f983e9067a29fa009c1ff03de017c00980a511da05bc0d3897707f603e406093cb23a22a5409182b70132291c0364013804e007c044800900be02e406d8e2b1ef20cc414e8251018207fc0f7805d03d2087c0098072803f017c12c80890012009c0238f788013017c11980bb02fa004402f8039003e0104030846900e2018c36282c90aea174c1d18009005d018e05f80c101f2004425785bb0a4e006c306806280e3017c0a080618082017c4c2801f0082018400d80f9018202fc2dd860d099101860f78011137206940b8892b00c1010602f8040803f017c00f8041800a069a00fc071003e00e4008805f1c5625c42a3914c803f009c05f8011007201c43628a5b046605f402f80b9060a010414b877104ca18c430a801f08fa3942038c03900be02e4013807680d307bc02f8a22808f02e4198404180823ca2008cc53002100de3f2800c8023011c01b805f061e0c3417c80c301ba)) (q (ReplayFast.packedGroup 5 0x140018064800b000c007800500321e8a001c04f0c3600b43af8002800b003c04340038016193a000c015000202e40064001801204a400280010212037400080051d7a000c186800901724b4c0038b1d015a000c17c8009000202e484787dd0f3e266c2a489e714de0cd40c7815d1c85001e0568003061a00e417c8009000202e42128a6d25a21f6c3aa87dd0fae1e7c3dc8011000e011402180c114ce21445348a450bee106412d801307ba18aa009cdad07f1004606e8003061a002400280b9002e026c04f80bf273e299c3118a450e761a3c8b0400781960014000934a8007002400280010252037475e811f003a000c1ab82b9017200249698a6f025210942fb875514d227bc522901d016e1f5c3dc841904b6435c55e82931b5a2baa001c01f000200141ab800303de009c003899b0022012c46640078006009c08f835700360004002899b000e12c406080bf02a61ce48ea89c30065001e0f78001000a050c09f80a88007004c0018697000d000e08f801b0d2e000c3ac85c90b8600941d3401380260004721801f02c2266a009c357001202e4015811f06ae0c4400d808f023e000400985c904b1004e1ab831100460014009802105c200043c2800503cd008e00080050ad230ac15f81bd213e3802010c01b023e001439d84070c3e189c7eb8e01057e12f2009c11f06ae0c4400d80050042203c05383211fae004a010c357001202e402a401f80763dac08f82330c5a3c2200ec00f001900663af800b17b24374895805a801f006c2e5800b061e315a006c9a7168600342668b30801b007400a8b1f001e2bfc00c89f116861d5c0064019801200040028b43001e2cfc0f7812914a20b8c06080bf151a00640b5816f14b22bb415286dd157d00768f88015887e00d2007c00f16862da4074803e801f251400e8aff001e00545a3401da19a07cc00080050c7a2a32007c945134e00240078171003307bc4d380090002006c5a1812914a2180406080bf08b500564d38b430996012459c400f83ca1d44378834d0b5640743ee879f13e2105c0078727002a2cc45a185151b86132c0c7818d03662ce4097815f02ba2bb434e823508a612b4076885b128a000464f8956802b146c098400f815a105c4f88b1f0166003c4a24013800a23da007c0010211001e01286ca8003276c0028001000e021c01180b914c2003c9718a56800f008c05c92f302fe001c0048c1714dd001e00d802325e6021c8ff807d00fe001405c80fd000229845378fd314ae0b849cf81b50032032c003816b279a231c04e400781ba00148e5800701c500460058608801b2cfc0b38a8c801700e40e8800b082e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28158 : (runProg 6 (evenMask 217) (s28158,get4 s28158 0) p28158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5177,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2007,Z6067,Z2007,Z2007⟩,⟨Z2790,Z6713,Z2790,Z2790⟩⟩,⟨⟨(R Z188 u76 76),Z3866,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1094,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1094,Z1094⟩,⟨(R u44 Z2148 44),(R Z6195 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z2989 u26 26) u60 60),(R (R Z6947 u24 24) u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z394,(R Z4538 u112 112),Z394,Z394⟩,⟨Z1411,(R (R Z5716 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2354,(R (R Z6370 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3202,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z682,(R (R Z4957 u76 76) u102 102),Z682,Z682⟩,⟨(R (R Z1760 u100 100) u102 102),Z5874,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2548 49),Z6543,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R (R Z5237 u36 36) u100 100),Z950,Z950⟩,⟨Z2039,Z6096,Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4034 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5397 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2180,(R Z6223 u82 82),Z2180,Z2180⟩,⟨(R u90 Z3010 90),Z6994,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4680 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2370,(R (R Z6395 u24 24) u88 88),Z2370,Z2370⟩,⟨(R u63 Z3235 63),(R Z7231 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1814 u100 100),Z5978,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2621 113),Z6578,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R (R Z7544 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,(R (R Z5274 u36 36) u100 100),Z984,Z984⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨Z2886,(R (R Z6794 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z284,Z4210,Z284,Z284⟩,⟨Z1273,(R (R Z5472 u36 36) u100 100),Z1273,Z1273⟩,⟨(R Z2238 u108 108),Z6272,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3108 124),(R Z7046 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z492,(R (R Z4862 u36 36) u100 100),Z492,Z492⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6454,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5042 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z6006,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2680,Z6615,Z2680,Z2680⟩,⟨Z3557,Z7644,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z5311,Z1048,Z1048⟩,⟨Z2131,Z6162,Z2131,Z2131⟩,⟨(R u49 Z2929 49),Z6846,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4434 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,Z5651,Z1356,Z1356⟩,⟨Z2327,Z6328,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z7127 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4926 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5815 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6495 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7470,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5144 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1937,(R Z6035 u82 82),Z1937,Z1937⟩,⟨(R u113 Z2739 113),Z6662,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7755,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z886 u26 26),(R Z5183 u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2016,Z6072,Z2016,Z2016⟩,⟨(R (R Z2803 u86 86) u102 102),Z6723,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3875,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1102 u24 24),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u44 Z2152 44),(R Z6200 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2994 124),(R (R Z6952 u24 24) u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4562 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1429 124),(R Z5724 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2358,(R (R Z6374 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3214,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z691,(R Z4991 u76 76),Z691,Z691⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u113 Z2568 113),Z6548,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,Z5255,Z964,Z964⟩,⟨Z2046,(R Z6104 u82 82),Z2046,Z2046⟩,⟨Z2855,(R (R Z6753 u82 82) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R Z4078 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,(R (R Z5408 u86 86) u112 112),Z1248,Z1248⟩,⟨(R Z2184 u108 108),(R Z6230 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7009,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4774 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,(R (R Z5767 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2384,(R (R Z6400 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R Z7262 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1873,(R Z5986 u94 94),Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R (R Z7550 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨Z1004,(R Z5282 u102 102),Z1004,Z1004⟩,⟨Z2104,Z6135,Z2104,Z2104⟩,⟨Z2897,(R (R Z6799 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4266 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1318 90),Z5607,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2246 44),Z6284,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7054 u24 24) u88 88),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4890 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5789 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u44 Z2465 44),Z6463,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3261 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5055 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1925,Z6015,Z1925,Z1925⟩,⟨(R u124 Z2688 124),Z6623,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3579,Z7651,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,⟨(R Z1070 u86 86),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,(R Z6172 u82 82),Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6881,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨Z1375,(R (R Z5665 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2339,(R (R Z6350 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z7143,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4933 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6507 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5149 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,Z6043,Z1941,Z1941⟩,⟨Z2750,Z6668,Z2750,Z2750⟩,⟨Z3637,Z7766,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5193 u86 86),Z917,Z917⟩,⟨Z2027,Z6080,Z2027,Z2027⟩,⟨(R u63 Z2814 63),Z6730,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R (R Z5382 u86 86) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2156,(R Z6207 u82 82),Z2156,Z2156⟩,⟨(R u90 Z3001 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z406,(R (R Z4578 u36 36) u100 100),Z406,Z406⟩,⟨Z1447,(R Z5749 u112 112),Z1447,Z1447⟩,⟨Z2362,(R (R Z6380 u24 24) u88 88),Z2362,Z2362⟩,⟨Z3224,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z697,(R (R Z5003 u76 76) u102 102),Z697,Z697⟩,⟨(R Z1787 u36 36),(R Z5962 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2573 113),Z6559,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3408,(R (R Z7524 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5265,Z969,Z969⟩,⟨(R Z2053 u36 36),(R (R Z6114 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2871,(R Z6762 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z261,(R Z4110 u76 76),Z261,Z261⟩,⟨(R Z1257 u26 26),(R Z5439 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2189,(R (R Z6240 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7020,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z472,(R (R (R Z4789 u36 36) u86 86) u100 100),Z472,Z472⟩,⟨Z1509,(R (R Z5771 u36 36) u100 100),Z1509,Z1509⟩,⟨(R Z2397 u112 112),Z6414,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3249 127),(R Z7277 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1893,Z5992,Z1893,Z1893⟩,⟨(R u113 Z2636 113),Z6596,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R (R Z7561 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3787,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5294 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2109,Z6143,Z2109,Z2109⟩,⟨(R Z2908 u88 88),(R (R Z6804 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4278 u86 86) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z5611 u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z6295 u24 24) u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7088 u24 24) u88 88),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4912 u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,(R Z5799 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2514 49),Z6471,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5079 u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,Z6023,Z1929,Z1929⟩,⟨(R u49 Z2706 49),Z6632,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z7674,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3832,Z158,Z158⟩,⟨Z1075,(R Z5352 u86 86),Z1075,Z1075⟩,⟨(R u44 Z2140 44),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2955 113),Z6894,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4494,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R Z5679 u102 102),Z1389,Z1389⟩,⟨Z2345,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2345,Z2345⟩,⟨Z3177,Z7151,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4941 u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R Z5849 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R Z6522 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R (R Z7505 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5154 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1948,(R (R Z6048 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2761,Z6694,Z2761,Z2761⟩,⟨Z3644,Z7795,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5199 u86 86) u102 102),Z935,Z935⟩,⟨Z2032,Z6090,Z2032,Z2032⟩,⟨(R u127 Z2837 127),(R Z6737 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R (R (R Z5386 u86 86) u102 102) u112 112),Z1168,Z1168⟩,⟨Z2170,(R Z6218 u82 82),Z2170,Z2170⟩,⟨(R u124 Z3005 124),Z6980,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z429,Z4638,Z429,Z429⟩,⟨Z1470,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1470,Z1470⟩,⟨Z2366,(R (R Z6390 u24 24) u88 88),Z2366,Z2366⟩,⟨(R Z3228 u94 94),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z708,(R Z5011 u76 76),Z708,Z708⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6566,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R (R Z7530 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z5270 u36 36) u100 100),Z974,Z974⟩,⟨(R (R Z2079 u100 100) u102 102),Z6120,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2882 u24 24),(R Z6782 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z269,Z4158,Z269,Z269⟩,⟨(R u90 Z1264 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2231,Z6260,Z2231,Z2231⟩,⟨(R u127 Z3063 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4796 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1516,(R (R Z5776 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5032 u76 76) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,Z5998,Z1911,Z1911⟩,⟨(R Z2669 u60 60),Z6604,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3528,(R (R Z7565 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5300,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2122,Z6155,Z2122,Z2122⟩,⟨Z2912,(R Z6830 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R Z4302 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5624 u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2300,Z6311,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7107 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4920 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5807 u102 102) u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2525 113),Z6487,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7404 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5128 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,Z6030,Z1933,Z1933⟩,⟨(R u113 Z2731 113),Z6648,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z7741,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3848,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1084,(R (R Z5364 u86 86) u102 102),Z1084,Z1084⟩,⟨Z2144,(R Z6187 u82 82),Z2144,Z2144⟩,⟨Z2965,(R Z6916 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z383,(R Z4518 u102 102),Z383,Z383⟩,⟨Z1394,(R (R Z5710 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2350,(R (R Z6364 u24 24) u88 88),Z2350,Z2350⟩,⟨Z3197,Z7159,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4946 u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),(R Z5857 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R Z7510 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6059 u94 94),Z2001,Z2001⟩,⟨Z2773,Z6703,Z2773,Z2773⟩,⟨Z3651,Z7852,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z876,Z5178,Z876,Z876⟩,⟨Z2009,Z6068,Z2009,Z2009⟩,⟨(R Z2800 u102 102),(R Z6714 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3868,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1095,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1095,Z1095⟩,⟨(R u44 Z2149 44),(R Z6196 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2990 u26 26),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z397,Z4542,Z397,Z397⟩,⟨(R u90 Z1422 90),(R Z5717 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2355,(R (R Z6371 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3203,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z688,(R (R Z4962 u76 76) u112 112),Z688,Z688⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5887 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2549 49),Z6544,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z5240,Z951,Z951⟩,⟨Z2040,Z6100,Z2040,Z2040⟩,⟨(R u127 Z2849 127),(R Z6749 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4038,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R (R Z5399 u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2181,(R Z6226 u82 82),Z2181,Z2181⟩,⟨(R u90 Z3011 90),Z6997,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4710 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),(R (R Z5762 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2371,(R (R Z6396 u24 24) u88 88),Z2371,Z2371⟩,⟨(R u63 Z3238 63),(R Z7254 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R (R Z5016 u36 36) u76 76) u100 100),Z719,Z719⟩,⟨(R Z1815 u100 100),Z5980,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2622 113),Z6579,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R Z7546 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,(R (R Z5276 u36 36) u100 100),Z985,Z985⟩,⟨Z2086,Z6131,Z2086,Z2086⟩,⟨Z2888,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R Z294 u86 86),(R Z4238 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1280,(R Z5589 u102 102),Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z6279,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3110 124),(R Z7050 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6455,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5043 u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z6007,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u124 Z2682 124),Z6616,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3559,Z7646,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1063,Z1063⟩,⟨Z2133,Z6163,Z2133,Z2133⟩,⟨(R u49 Z2932 49),Z6853,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4438,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,(R (R Z5653 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2329,Z6343,Z2329,Z2329⟩,⟨(R u127 Z3153 127),Z7131,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5819 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6499 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z763 15),Z5145,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1938,(R Z6036 u82 82),Z1938,Z1938⟩,⟨(R u113 Z2743 113),Z6663,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7758,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,Z5186,Z887,Z887⟩,⟨Z2022,Z6075,Z2022,Z2022⟩,⟨(R (R Z2804 u86 86) u102 102),Z6727,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3877,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),Z1129,Z1129⟩,⟨Z2153,(R Z6202 u82 82),Z2153,Z2153⟩,⟨(R u124 (R u90 Z2995 90) 124),(R (R Z6955 u24 24) u88 88),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4568 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1431 90),Z5732,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2359,(R (R Z6375 u24 24) u88 88),Z2359,Z2359⟩,⟨Z3215,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3215,Z3215⟩⟩,⟨⟨Z694,(R Z4996 u76 76),Z694,Z694⟩,⟨Z1783,Z5958,Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z6555,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,(R (R Z5258 u36 36) u100 100),Z965,Z965⟩,⟨Z2050,Z6107,Z2050,Z2050⟩,⟨Z2859,(R Z6755 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z244,(R (R (R Z4082 u36 36) u76 76) u100 100),Z244,Z244⟩,⟨Z1251,(R (R Z5412 u86 86) u112 112),Z1251,Z1251⟩,⟨(R Z2185 u108 108),(R Z6232 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7012,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4775 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5768 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2393,Z6402,Z2393,Z2393⟩,⟨(R u63 Z3244 63),(R Z7264 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5021 u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1874,(R Z5988 u94 94),Z1874,Z1874⟩,⟨(R u113 Z2633 113),Z6591,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R (R Z7551 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R Z5284 u102 102),Z1005,Z1005⟩,⟨Z2105,Z6136,Z2105,Z2105⟩,⟨Z2899,(R (R Z6800 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4270 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1324 90),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2249 44),Z6288,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3119 124),(R (R Z7083 u24 24) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z512,(R Z4894 u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5796 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z6464,Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5063 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1926,Z6016,Z1926,Z1926⟩,⟨(R u124 Z2691 124),Z6624,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3589,Z7653,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R Z1071 u86 86),(R (R Z5343 u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2137 44),(R Z6174 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2947 113),Z6882,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R (R Z4474 u36 36) u100 100),Z366,Z366⟩,⟨Z1376,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1376,Z1376⟩,⟨Z2342,(R (R Z6352 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7144,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4934 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5839 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6511 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z7502 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5150 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,Z6044,Z1942,Z1942⟩,⟨Z2753,Z6670,Z2753,Z2753⟩,⟨Z3639,Z7767,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5195 u86 86),Z922,Z922⟩,⟨Z2028,Z6086,Z2028,Z2028⟩,⟨(R u63 Z2815 63),(R Z6731 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R (R Z5383 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2167,(R Z6210 u82 82),Z2167,Z2167⟩,⟨(R u124 Z3002 124),(R Z6971 u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4593 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z5751,Z1452,Z1452⟩,⟨Z2363,(R (R Z6386 u24 24) u88 88),Z2363,Z2363⟩,⟨(R Z3225 u94 94),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z702,(R Z5006 u76 76),Z702,Z702⟩,⟨(R Z1788 u36 36),(R Z5963 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2575 113),Z6562,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R (R Z7527 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z5267,Z970,Z970⟩,⟨Z2066,(R (R Z6115 u24 24) u88 88),Z2066,Z2066⟩,⟨Z2873,(R Z6763 u82 82),Z2873,Z2873⟩⟩,⟨⟨Z262,(R Z4126 u86 86),Z262,Z262⟩,⟨(R Z1259 u26 26),(R Z5460 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2191 44),Z6244,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),Z7026,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4790 u86 86) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1510,(R (R Z5773 u36 36) u100 100),Z1510,Z1510⟩,⟨(R (R Z2398 u102 102) u112 112),Z6416,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7290 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5026 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨Z2645,Z6598,Z2645,Z2645⟩,⟨Z3517,(R (R Z7562 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3791,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5295,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2110,Z6144,Z2110,Z2110⟩,⟨(R Z2909 u88 88),(R (R Z6805 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4282 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R (R Z5613 u36 36) u100 100) u112 112),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z6296 u24 24) u88 88),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7091 u24 24) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4915 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),(R Z5801 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2515 49),Z6472,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5081 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1930,Z6024,Z1930,Z1930⟩,⟨(R u49 Z2707 49),Z6639,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7696 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3842,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1081,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1081,Z1081⟩,⟨Z2141,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2141,Z2141⟩,⟨(R u113 Z2956 113),Z6898,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4498 u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R Z5694 u112 112),Z1390,Z1390⟩,⟨Z2347,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2347,Z2347⟩,⟨Z3194,Z7154,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1733 u36 36),Z5851,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2541,(R Z6523 u94 94),Z2541,Z2541⟩,⟨Z3327,(R (R Z7506 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5156 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1950,Z6050,Z1950,Z1950⟩,⟨Z2767,Z6695,Z2767,Z2767⟩,⟨Z3645,Z7799,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5205 u86 86),Z940,Z940⟩,⟨Z2033,Z6091,Z2033,Z2033⟩,⟨(R u127 Z2840 127),Z6739,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4002,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R (R Z5387 u86 86) u102 102),Z1171,Z1171⟩,⟨Z2171,(R Z6219 u82 82),Z2171,Z2171⟩,⟨(R u124 (R u90 Z3006 90) 124),(R Z6985 u94 94),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4646,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1471,Z1471⟩,⟨Z2367,(R (R Z6391 u24 24) u88 88),Z2367,Z2367⟩,⟨(R Z3229 u94 94),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z710,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z710,Z710⟩,⟨Z1809,(R (R Z5974 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6568,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7532 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,(R (R Z5271 u36 36) u100 100),Z978,Z978⟩,⟨(R (R Z2080 u102 102) u112 112),Z6123,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2883 u24 24),Z6783,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z270,(R Z4190 u86 86),Z270,Z270⟩,⟨(R u90 Z1265 90),(R (R Z5467 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2235,Z6264,Z2235,Z2235⟩,⟨(R u124 Z3099 124),(R Z7041 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1520,(R (R Z5778 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6438,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5033 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,Z5999,Z1912,Z1912⟩,⟨(R Z2670 u36 36),Z6607,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3531,(R (R Z7566 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5304,Z1023,Z1023⟩,⟨Z2125,Z6156,Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R Z6831 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4330 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨Z2318,Z6315,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z7118 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4921 u76 76) u86 86),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1655 u94 94),(R Z5810 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2526 113),Z6488,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5129 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,Z6031,Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z6652,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,Z7744,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3849,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1085,(R Z5366 u86 86),Z1085,Z1085⟩,⟨Z2145,(R Z6188 u82 82),Z2145,Z2145⟩,⟨(R Z2986 u60 60),(R (R Z6918 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z386,Z4522,Z386,Z386⟩,⟨Z1399,(R (R Z5711 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2351,(R (R Z6366 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3199,Z7170,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,(R Z5859 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R (R Z7511 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5161 u102 102) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,Z6062,Z2002,Z2002⟩,⟨Z2776,Z6706,Z2776,Z2776⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5179 u112 112),Z877,Z877⟩,⟨Z2010,Z6070,Z2010,Z2010⟩,⟨(R Z2801 u86 86),(R (R Z6717 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z190 u100 100),Z3873,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1096,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1096,Z1096⟩,⟨(R u44 Z2150 44),(R Z6198 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R Z6949 u24 24) u88 88),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R Z5721 u102 102) u112 112),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2356,(R (R Z6372 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3208,(R Z7195 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z689,(R (R (R Z4981 u36 36) u76 76) u100 100),Z689,Z689⟩,⟨(R Z1762 u100 100),Z5954,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2550 49),Z6546,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z952,Z5244,Z952,Z952⟩,⟨Z2044,(R Z6102 u82 82),Z2044,Z2044⟩,⟨(R u127 Z2850 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4070 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z5402 u86 86),Z1181,Z1181⟩,⟨Z2182,(R Z6227 u82 82),Z2182,Z2182⟩,⟨Z3018,Z6999,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2380,(R (R Z6398 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3239 63),(R Z7255 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,Z5982,Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z6580,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R (R Z7548 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R Z5277 u102 102),Z986,Z986⟩,⟨Z2095,Z6132,Z2095,Z2095⟩,⟨Z2891,(R (R Z6796 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z295 u102 102),Z4242,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1287,(R (R Z5598 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨(R u124 Z3112 124),(R Z7051 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z503,(R (R Z4865 u36 36) u100 100),Z503,Z503⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6456,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5046 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),Z6008,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 Z2684 124),Z6619,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3561,Z7648,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R Z5326 u86 86),Z1064,Z1064⟩,⟨Z2134,Z6164,Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6854,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4454 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z5654 u102 102),Z1366,Z1366⟩,⟨Z2330,Z6344,Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z7133,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4930 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5824 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6500 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R (R Z7494 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z764 15),Z5147,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1939,Z6040,Z1939,Z1939⟩,⟨(R u113 Z2744 113),Z6666,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,Z7764,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R Z5187 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨(R (R Z2805 u86 86) u102 102),Z6728,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1141,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1141,Z1141⟩,⟨Z2154,(R Z6203 u82 82),Z2154,Z2154⟩,⟨Z2997,(R (R Z6956 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z5739 u112 112),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨Z2360,(R (R Z6378 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3217,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z695,(R Z5001 u76 76),Z695,Z695⟩,⟨Z1785,Z5959,Z1785,Z1785⟩,⟨(R u113 Z2570 113),Z6556,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R (R Z7522 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,Z5261,Z966,Z966⟩,⟨(R Z2051 u36 36),Z6108,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2860,(R Z6756 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z247,(R (R (R Z4084 u36 36) u76 76) u100 100),Z247,Z247⟩,⟨Z1254,(R (R Z5414 u86 86) u112 112),Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z6236,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7014,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z455,Z4776,Z455,Z455⟩,⟨Z1504,(R (R Z5769 u36 36) u100 100),Z1504,Z1504⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6408 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7271 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5022 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z5990,Z1885,Z1885⟩,⟨(R u113 Z2634 113),Z6594,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z7555 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,(R Z5288 u112 112),Z1006,Z1006⟩,⟨Z2107,Z6139,Z2107,Z2107⟩,⟨Z2906,(R (R Z6802 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z4274 u36 36) u86 86) u100 100),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1330 90),(R (R Z5609 u36 36) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2255 44),Z6292,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4910 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,(R Z5797 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2509 49),Z6467,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5072,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1927,Z6019,Z1927,Z1927⟩,⟨(R Z2696 u100 100),Z6628,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3591,Z7665,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3830,Z146,Z146⟩,⟨(R Z1072 u86 86),(R (R Z5348 u86 86) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2138 44),(R Z6176 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2952 113),(R Z6884 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4478 u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,(R (R Z5669 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2343,(R (R Z6354 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7149,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4936 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6512 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7503 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5151 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,(R (R Z6046 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2756,Z6672,Z2756,Z2756⟩,⟨Z3641,Z7768,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z5197 u86 86),Z925,Z925⟩,⟨Z2029,Z6087,Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6733,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3982,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R (R Z5384 u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2168,(R Z6211 u82 82),Z2168,Z2168⟩,⟨(R u124 Z3003 124),Z6972,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4630,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1464,Z1464⟩,⟨Z2364,(R (R Z6387 u24 24) u88 88),Z2364,Z2364⟩,⟨(R Z3226 u94 94),(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z704,(R (R Z5008 u76 76) u112 112),Z704,Z704⟩,⟨(R Z1789 u36 36),(R Z5964 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2593 u82 82),Z6563,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3413,(R (R Z7528 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,(R (R (R Z5268 u36 36) u100 100) u102 102),Z972,Z972⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6116 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2880,(R (R Z6765 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z263,Z4142,Z263,Z263⟩,⟨(R Z1260 u26 26),Z5463,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,Z6255,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z7032,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,(R Z4791 u86 86),Z481,Z481⟩,⟨Z1514,(R (R Z5774 u36 36) u100 100),Z1514,Z1514⟩,⟨(R Z2399 u102 102),Z6420,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3251 127),(R Z7291 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5028 u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1896,Z5995,Z1896,Z1896⟩,⟨Z2647,Z6600,Z2647,Z2647⟩,⟨Z3521,(R (R Z7563 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5297,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2113,Z6147,Z2113,Z2113⟩,⟨(R Z2910 u88 88),(R Z6818 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4294 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5614 u36 36) u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6300,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u63 Z3126 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4916 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),(R Z5802 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2518 49),Z6479,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5101,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨(R u49 Z2719 49),Z6643,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R Z7714 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3843,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1082,(R (R Z5354 u86 86) u102 102),Z1082,Z1082⟩,⟨Z2142,(R Z6184 u82 82),Z2142,Z2142⟩,⟨(R u113 Z2958 113),Z6900,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4502,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,Z5699,Z1392,Z1392⟩,⟨Z2348,(R (R Z6362 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3195,Z7156,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1734 u36 36),(R Z5853 u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6527 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z7508 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨Z2768,Z6700,Z2768,Z2768⟩,⟨Z3647,Z7828,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,(R Z5207 u86 86),Z948,Z948⟩,⟨Z2034,Z6094,Z2034,Z2034⟩,⟨(R u127 Z2841 127),Z6740,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R (R Z5389 u86 86) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,(R Z6220 u82 82),Z2172,Z2172⟩,⟨(R u124 (R u90 Z3007 90) 124),(R Z6989 u94 94),(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4662,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),Z1491,Z1491⟩,⟨Z2368,(R (R Z6392 u24 24) u88 88),Z2368,Z2368⟩,⟨(R u63 Z3232 63),(R Z7229 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,(R (R (R Z5013 u36 36) u76 76) u100 100),Z712,Z712⟩,⟨(R Z1812 u100 100),(R (R Z5975 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),Z6571,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R Z7539 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5272 u36 36) u100 100),Z979,Z979⟩,⟨(R (R Z2081 u100 100) u112 112),Z6124,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2884 u24 24),Z6791,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z272,Z4202,Z272,Z272⟩,⟨(R u90 Z1267 90),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2236 u108 108),Z6268,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3101 124),(R Z7044 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4860 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6444,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5036 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,Z6000,Z1913,Z1913⟩,⟨(R (R Z2671 u36 36) u60 60),Z6608,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3536,Z7568,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z5307 u112 112),Z1025,Z1025⟩,⟨Z2128,Z6158,Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z6837 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4422,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R Z5639 u112 112),Z1343,Z1343⟩,⟨Z2319,Z6319,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z7121 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4924 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5811 u102 102) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2527 113),Z6490,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5138 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1935,Z6032,Z1935,Z1935⟩,⟨(R u113 Z2733 113),Z6659,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,Z7750,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,⟨Z1086,(R (R Z5369 u86 86) u112 112),Z1086,Z1086⟩,⟨Z2146,(R (R Z6191 u82 82) u94 94),Z2146,Z2146⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R Z6932 u24 24) u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z390,Z4530,Z390,Z390⟩,⟨Z1400,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1400,Z1400⟩,⟨Z2352,(R (R Z6367 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3200,Z7171,Z3200,Z3200⟩⟩,⟨⟨Z671,(R (R Z4951 u76 76) u86 86),Z671,Z671⟩,⟨Z1758,(R Z5863 u112 112),Z1758,Z1758⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3365,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3365,Z3365⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,Z6063,Z2004,Z2004⟩,⟨Z2778,Z6710,Z2778,Z2778⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z885 u26 26),Z5182,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2015,Z6071,Z2015,Z2015⟩,⟨(R (R Z2802 u86 86) u102 102),Z6722,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3874,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1100 u24 24),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2151 44),(R Z6199 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2992 124),(R (R Z6951 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z401,(R (R Z4561 u36 36) u100 100),Z401,Z401⟩,⟨Z1425,(R Z5722 u102 102),Z1425,Z1425⟩,⟨Z2357,(R (R Z6373 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3211,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z690,(R Z4984 u76 76),Z690,Z690⟩,⟨(R Z1763 u102 102),Z5955,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2551 49),Z6547,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3730,Z35,Z35⟩,⟨Z960,(R (R Z5248 u36 36) u100 100),Z960,Z960⟩,⟨Z2045,(R Z6103 u82 82),Z2045,Z2045⟩,⟨(R u127 Z2852 127),(R Z6752 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4074 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R (R Z5404 u86 86) u112 112),Z1235,Z1235⟩,⟨(R Z2183 u108 108),(R Z6228 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),Z7006,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4758 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R (R Z5765 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2381,(R (R Z6399 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u63 Z3241 63),(R Z7256 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6587,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R Z7549 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R (R Z5281 u102 102) u112 112),Z990,Z990⟩,⟨Z2096,Z6134,Z2096,Z2096⟩,⟨Z2896,(R (R Z6798 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4262 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1317 90),Z5601,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2243 44),Z6283,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3115 124),(R Z7052 u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4869 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5787 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6460,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5051 u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z6014,Z1923,Z1923⟩,⟨Z2686,Z6622,Z2686,Z2686⟩,⟨Z3575,Z7650,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,(R Z5341 u86 86),Z1069,Z1069⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6860,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4458,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1369,Z1369⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z7135,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4931 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5825,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6503 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z7498 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1940,Z6042,Z1940,Z1940⟩,⟨(R u113 Z2745 113),Z6667,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,Z7765,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z5191,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2025,Z6079,Z2025,Z2025⟩,⟨Z2806,Z6729,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1142,Z1142⟩,⟨Z2155,(R Z6204 u82 82),Z2155,Z2155⟩,⟨(R u90 Z2998 90),(R (R Z6957 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z5747 u112 112),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2361,(R (R Z6379 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3220,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z696,(R (R (R Z5002 u36 36) u76 76) u100 100),Z696,Z696⟩,⟨(R Z1786 u36 36),Z5960,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2572 113),Z6558,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3405,(R (R Z7523 u24 24) u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R Z5264 u112 112),Z967,Z967⟩,⟨(R Z2052 u36 36),Z6111,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2862,(R Z6761 u82 82),Z2862,Z2862⟩⟩,⟨⟨Z256,(R (R Z4106 u76 76) u112 112),Z256,Z256⟩,⟨(R Z1256 u26 26),(R Z5434 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2188 u108 108),(R (R Z6238 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7018,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z459,(R Z4780 u112 112),Z459,Z459⟩,⟨Z1508,(R (R (R Z5770 u36 36) u100 100) u112 112),Z1508,Z1508⟩,⟨(R (R Z2396 u102 102) u112 112),Z6411,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R Z7274 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5023 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,Z5991,Z1892,Z1892⟩,⟨(R u113 Z2635 113),Z6595,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R (R Z7556 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z5292,Z1016,Z1016⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R Z2907 u88 88),(R (R Z6803 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,(R (R (R Z4276 u36 36) u86 86) u100 100),Z300,Z300⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5610 u36 36) u100 100),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R Z6294 u24 24) u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7085 u24 24) u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1628 u24 24),(R (R Z5798 u102 102) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),Z6470,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1928,Z6022,Z1928,Z1928⟩,⟨Z2700,Z6631,Z2700,Z2700⟩,⟨Z3593,Z7667,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z147,Z3831,Z147,Z147⟩,⟨(R Z1074 u86 86),(R Z5351 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2139 44),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2953 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4482,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R (R Z5671 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2344,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7150,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4939 u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5843 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6519 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7504 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R (R Z6047 u24 24) u88 88),Z1944,Z1944⟩,⟨Z2757,Z6691,Z2757,Z2757⟩,⟨Z3642,Z7794,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R (R (R Z5198 u36 36) u86 86) u100 100),Z934,Z934⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨(R u127 Z2834 127),(R (R Z6734 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z218,(R Z3986 u86 86),Z218,Z218⟩,⟨Z1167,(R (R Z5385 u86 86) u102 102),Z1167,Z1167⟩,⟨Z2169,(R Z6212 u82 82),Z2169,Z2169⟩,⟨(R u124 (R u90 Z3004 90) 124),Z6974,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4634 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1465,Z1465⟩,⟨Z2365,(R (R Z6388 u24 24) u88 88),Z2365,Z2365⟩,⟨(R Z3227 u94 94),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z706,(R Z5009 u76 76),Z706,Z706⟩,⟨Z1791,Z5968,Z1791,Z1791⟩,⟨Z2594,Z6564,Z2594,Z2594⟩,⟨Z3417,(R (R Z7529 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z5269 u36 36) u100 100),Z973,Z973⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6119,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2881 u24 24),(R (R Z6779 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z267,Z4146,Z267,Z267⟩,⟨(R u90 Z1262 90),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z6256,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z7035,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4795 u86 86) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1515,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1515,Z1515⟩,⟨(R (R Z2400 u102 102) u112 112),Z6424,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7292 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5030 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z5996,Z1897,Z1897⟩,⟨(R (R Z2668 u36 36) u60 60),Z6603,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3527,(R (R Z7564 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R Z5299 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨(R Z2911 u88 88),Z6819,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4298 u86 86) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5622 u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4917 u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5803 u102 102) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2524 49),Z6483,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5126,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1932,Z6028,Z1932,Z1932⟩,⟨(R u113 Z2727 113),Z6647,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R Z7732 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3847,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1083,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1083,Z1083⟩,⟨Z2143,(R Z6186 u82 82),Z2143,Z2143⟩,⟨Z2961,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z380,(R (R Z4514 u36 36) u100 100),Z380,Z380⟩,⟨Z1393,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1393,Z1393⟩,⟨Z2349,(R (R Z6363 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3196,Z7157,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4945 u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1735 u36 36),Z5856,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2543 49),Z6534,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,(R (R Z7509 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z6055,Z1978,Z1978⟩,⟨Z2769,Z6702,Z2769,Z2769⟩,⟨Z3649,Z7839,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z949,(R (R Z5212 u36 36) u100 100),Z949,Z949⟩,⟨Z2038,Z6095,Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6746,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R (R Z5393 u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2179,(R Z6222 u82 82),Z2179,Z2179⟩,⟨(R u90 Z3009 90),Z6993,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4678 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2369,(R (R Z6394 u24 24) u88 88),Z2369,Z2369⟩,⟨(R u63 Z3234 63),(R Z7230 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,(R (R (R Z5014 u36 36) u76 76) u100 100),Z715,Z715⟩,⟨(R Z1813 u100 100),(R (R Z5976 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2619,Z6572,Z2619,Z2619⟩,⟨Z3456,(R (R Z7542 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R (R Z5273 u36 36) u100 100) u112 112),Z980,Z980⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6127 u94 94),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2885 u24 24),(R (R Z6793 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z275,Z4206,Z275,Z275⟩,⟨(R u90 Z1268 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2237 u108 108),Z6271,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3106 124),(R Z7045 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4861 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5041 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),Z6003,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 Z2678 124),Z6614,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3553,Z7643,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R Z5309 u112 112),Z1046,Z1046⟩,⟨Z2130,Z6159,Z2130,Z2130⟩,⟨(R u49 Z2926 49),(R Z6838 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R Z5647 u112 112),Z1355,Z1355⟩,⟨Z2326,Z6323,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z7125 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4925 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1657 u88 88),(R (R Z5813 u102 102) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2528 113),(R Z6494 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7424,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5139 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1936,(R Z6034 u82 82),Z1936,Z1936⟩,⟨(R u113 Z2738 113),Z6660,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7752,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z1093,(R Z5372 u86 86),Z1093,Z1093⟩,⟨(R u44 Z2147 44),(R Z6194 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z6946 u24 24) u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z392,Z4534,Z392,Z392⟩,⟨Z1402,(R (R Z5714 u36 36) u100 100),Z1402,Z1402⟩,⟨Z2353,(R (R Z6368 u24 24) u88 88),Z2353,Z2353⟩,⟨Z3201,Z7172,Z3201,Z3201⟩⟩,⟨⟨Z676,(R (R (R Z4956 u36 36) u76 76) u100 100),Z676,Z676⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5870 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5173,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2006,Z6064,Z2006,Z2006⟩,⟨Z2781,Z6712,Z2781,Z2781⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28158 ok28158)
