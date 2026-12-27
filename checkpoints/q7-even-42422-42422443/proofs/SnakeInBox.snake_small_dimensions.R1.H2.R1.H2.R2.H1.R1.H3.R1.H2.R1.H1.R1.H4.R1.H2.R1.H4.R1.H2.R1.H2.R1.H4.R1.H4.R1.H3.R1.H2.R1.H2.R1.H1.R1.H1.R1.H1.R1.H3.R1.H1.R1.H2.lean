import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s16512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062930883168428052) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 129756465823826) (lf 25841409253391) (lf 25841409253391)) (lf 7047258149) (lf 85768349646872)) (node (node (lf 909820593553129611) (lf 81372987424776) (lf 909820593553129611) (lf 909820593553129611)) (lf 102816283967642) (lf 2007157) (lf 85770228891676)) (node (node (lf 48929945329673) (lf 972858889278357524) (lf 48929945329673) (lf 48929945329673)) (lf 12175328519691862294538) (lf 3375425) (lf 94564442865708)) (node (node (lf 1466531) (lf 127554489745446) (lf 1466531) (lf 1466531)) (lf 119311441748167) (lf 3416479) (lf 113261912113206))) (node (node (node (lf 1335443) (lf 13959299135) (lf 1335443) (lf 1335443)) (node (lf 33538930286643) (lf 7969840214434912895026) (lf 33538930286643) (lf 33538930286643)) (lf 7986815079) (lf 94566321848344)) (node (node (lf 13892706439) (lf 7748398197666958622728) (lf 13892706439) (lf 13892706439)) (lf 68723839311917) (lf 8389615675) (lf 85769423945756)) (node (node (lf 14698111123) (lf 882786895388934164) (lf 14698111123) (lf 14698111123)) (lf 15839396036) (lf 3162443) (lf 94564443127852)) (node (node (lf 8486285992611741450374) (lf 107764085456946) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51133398278219) (lf 13087637548) (lf 1015872))) (node (node (node (lf 107762072748165) (lf 1062957271447494724) (lf 107762072748165) (lf 107762072748165)) (node (lf 64325524299813) (lf 972880879779774524) (lf 64325524299813) (lf 64325524299813)) (lf 7315742795) (lf 12214255640)) (node (node (lf 10403094675) (lf 846751502910849032) (lf 10403094675) (lf 10403094675)) (lf 1441187619047702560) (lf 3293449) (lf 963862685005807656)) (node (node (lf 103364630364308) (lf 12616957988) (lf 103364630364308) (lf 103364630364308)) (lf 1513262256791076880) (lf 3342685) (lf 100059853537332)) (node (node (lf 15570641062) (lf 107764756545596) (lf 15570641062) (lf 15570641062)) (lf 794719) (lf 117660831187030) (lf 14630748250))) (node (node (node (lf 9740061023700435124228) (lf 666607512983797768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737953542185) (lf 7584211023) (lf 756690502795198492)) (node (node (lf 83418980840616371656237060) (lf 12616957964) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 125357547602052) (lf 3178789) (lf 11275206696)) (node (node (lf 2214830097) (lf 103358120001572) (lf 2214830097) (lf 2214830097)) (lf 51132995624981) (lf 3342701) (lf 8322023476)) (node (node (lf 33538124898341) (lf 114362497499206) (lf 33538124898341) (lf 33538124898341)) (lf 1892581) (lf 79170474868752) (lf 93464864047116)))) (node (node (node (node (lf 155655) (lf 111057050353700) (lf 155655) (lf 155655)) (node (lf 11745443982) (lf 129756868477016) (lf 11745443982) (lf 11745443982)) (lf 7852564549) (lf 927833887449874456)) (node (node (lf 9887652997286160605194) (lf 7453151213295266594824) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 35738222026781) (lf 13724936101522781667380) (lf 837755300919853084)) (node (node (lf 84628054252200188107210772) (lf 103364025614356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 13893197963) (lf 3506497) (lf 837764092986343468)) (node (node (lf 88255274378863047984037892) (lf 107763548586026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 118761685926038) (lf 94568939094040) (lf 100062001266742))) (node (node (node (lf 1409359877) (lf 16375513183) (lf 1409359877) (lf 1409359877)) (node (lf 33538661834789) (lf 107758314094648) (lf 33538661834789) (lf 33538661834789)) (lf 15638257863) (lf 11677319192)) (node (node (lf 10035389081661512728588) (lf 107761266884616) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 68723570745373) (lf 68727329366077) (lf 94569274638376)) (node (node (lf 1286173) (lf 7231970434992514236436) (lf 1286173) (lf 1286173)) (lf 100949364644900102929432590) (lf 3359055) (lf 819750793317351470)) (node (node (lf 31338833174565) (lf 129754318340146) (lf 31338833174565) (lf 31338833174565)) (lf 14698496154) (lf 1597492) (lf 13825114190))) (node (node (node (lf 9597689991) (lf 936859779543466058) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508531) (lf 945863680062013508) (lf 65424767508531) (lf 65424767508531)) (lf 15906726059) (lf 524312)) (node (node (lf 14161207443) (lf 945830694713180168) (lf 14161207443) (lf 14161207443)) (lf 614467) (lf 3457297) (lf 100066832859176)) (node (node (lf 221199) (lf 13959299108) (lf 221199) (lf 221199)) (lf 102158438020456222141603906) (lf 3473761) (lf 981884780365135924)) (node (node (lf 32438747504683) (lf 127555966140476) (lf 32438747504683) (lf 32438747504683)) (lf 53332555800657) (lf 79171279847440) (lf 113256140800078))) (node (node (node (lf 79174032212100) (lf 74770548883464) (lf 79174032212100) (lf 79174032212100)) (lf 11511025036863824265240) (lf 13577312605488510992464) (lf 756690507627036700)) (node (node (lf 10000416900) (lf 14496235532) (lf 10000416900) (lf 10000416900)) (lf 12027736550504384708614) (lf 3309861) (lf 963862685677174824)) (node (node (lf 4362346521) (lf 972880879511109668) (lf 4362346521) (lf 4362346521)) (lf 51133264076869) (lf 3482023) (lf 14630469684)) (node (node (lf 59927477723179) (lf 115462277578826) (lf 59927477723179) (lf 59927477723179)) (lf 1925351) (lf 9664462864) (lf 107758515421196)))) (node (node (node (node (lf 1138821) (lf 6376095780) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 16375513180) (lf 102816619585683) (lf 102816619585683)) (lf 16443580645) (lf 94561490010136)) (node (node (lf 5301985295) (lf 9127100424) (lf 5301985295) (lf 5301985295)) (lf 68723570860085) (lf 16443654372) (lf 85770228989980)) (node (node (lf 3959660571) (lf 115458653700116) (lf 3959660571) (lf 3959660571)) (lf 8634058124478159274122) (lf 3195205) (lf 94563637657644)) (node (node (lf 30239724216359) (lf 127554758180906) (lf 30239724216359) (lf 30239724216359)) (lf 53332287348821) (lf 89620667170844) (lf 102262903406650))) (node (node (node (lf 2483134469) (lf 103360469106748) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 129749620588600) (lf 64324987412517) (lf 64324987412517)) (lf 13282160193960349040680) (lf 426008)) (node (node (lf 87970662170760) (lf 115457848393736) (lf 87970662170760) (lf 87970662170760)) (lf 12685099164) (lf 14020088513050138345532) (lf 774711501327269928)) (node (node (lf 51131384569869) (lf 945837291782946836) (lf 51131384569869) (lf 51131384569869)) (lf 114363102478478) (lf 3227987) (lf 95663954493486)) (node (node (lf 57728185999399) (lf 13288128568) (lf 57728185999399) (lf 57728185999399)) (lf 68725718605909) (lf 1335360) (lf 14362001492))) (node (node (node (lf 11208351879) (lf 1044946171204460618) (lf 11208351879) (lf 11208351879)) (node (lf 12282380438) (lf 1098986069003305028) (lf 12282380438) (lf 12282380438)) (lf 68727060930605) (lf 14362001432)) (node (node (lf 1220629) (lf 294924) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 3293461) (lf 11274813480)) (node (node (lf 1319063) (lf 15570108452) (lf 1319063) (lf 1319063)) (lf 1089988771729391762) (lf 3162467) (lf 12482723892)) (node (node (lf 102815948431499) (lf 111063828348996) (lf 102815948431499) (lf 102815948431499)) (lf 843877) (lf 702640714223419408) (lf 117656066375764))) (node (node (node (lf 1138699) (lf 909801896485683208) (lf 1138699) (lf 1138699)) (lf 94905178124558541550600218) (lf 1657386792527921232) (lf 783712100559470620)) (node (node (lf 3691192343) (lf 16375513100) (lf 3691192343) (lf 3691192343)) (lf 963883583311200390) (lf 3309867) (lf 6715398563727063498796)) (node (node (lf 6510092321) (lf 1098986069003108388) (lf 6510092321) (lf 6510092321)) (lf 48933972254741) (lf 3277173) (lf 113255335444532)) (node (node (lf 59926403915789) (lf 115462680232016) (lf 59926403915789) (lf 59926403915789)) (lf 1925283) (lf 79173159387152) (lf 115455096930316)))) (node (node (node (node (lf 1204359) (lf 93464864456746) (lf 1204359) (lf 1204359)) (node (lf 837769598262853778) (lf 846774590507515954) (lf 837769598262853778) (lf 837769598262853778)) (lf 16443547845) (lf 927836086473162776)) (node (node (lf 13892722831) (lf 1098953083654012936) (lf 13892722831) (lf 13892722831)) (lf 35738221977645) (lf 16443580633) (lf 10469998620)) (node (node (lf 10537361547) (lf 129752305074196) (lf 10537361547) (lf 10537361547)) (lf 15906513093) (lf 3342661) (lf 11543511084)) (node (node (lf 100616656707719) (lf 846770192461004842) (lf 100616656707719) (lf 100616656707719)) (lf 1549291054346977364) (lf 819749701120606252) (lf 688192))) (node (node (node (lf 4630814725) (lf 945863680263340100) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 9002893916859104002108) (lf 31339638464533) (lf 31339638464533)) (lf 15638257833) (lf 119852807651352)) (node (node (lf 3422724115) (lf 129751499767816) (lf 3422724115) (lf 3422724115)) (lf 516143) (lf 3219847) (lf 837761893560385576)) (node (node (lf 103914654638229) (lf 11408850980) (lf 103914654638229) (lf 103914654638229)) (lf 62128917192783) (lf 3178845) (lf 11677630510)) (node (node (lf 57727112224777) (lf 753720) (lf 57727112224777) (lf 57727112224777)) (lf 68725987057693) (lf 14362894422) (lf 1015892))) (node (node (node (lf 13356032135) (lf 1044949469739343952) (lf 13356032135) (lf 13356032135)) (node (lf 31339772813337) (lf 1098993765584699474) (lf 31339772813337) (lf 31339772813337)) (lf 13429788193594314358828) (lf 119852807913496)) (node (node (lf 46732801187861) (lf 11408850956) (lf 46732801187861) (lf 46732801187861)) (lf 1459212463387459588) (lf 3375389) (lf 113260972589096)) (node (node (lf 1237135) (lf 846774590507466788) (lf 1237135) (lf 1237135)) (lf 48933972369477) (lf 3178861) (lf 5637668916)) (node (node (lf 8633859947400709554314) (lf 13154091076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 942183) (lf 79169132593168) (lf 936823495659749384))) (node (node (node (lf 11476787339) (lf 1044909887320064008) (lf 11476787339) (lf 11476787339)) (lf 846779546229620890) (lf 7718199347) (lf 10469408796)) (node (node (lf 12282159239) (lf 1044942872669356044) (lf 12282159239) (lf 12282159239)) (lf 1663051) (lf 3391803) (lf 837764092583641132)) (node (node (lf 352291) (lf 11140530214) (lf 352291) (lf 352291)) (lf 64327672045589) (lf 3449251) (lf 7516979252)) (node (node (lf 15839109290) (lf 129756331606096) (lf 15839109290) (lf 15839109290)) (lf 1876069) (lf 85765396856856) (lf 882786897200971796))))) (node (node (node (node (node (lf 90117) (lf 778276) (lf 90117) (lf 90117)) (node (lf 11142328850567594852366) (lf 134154512400466) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7852630117) (lf 774711497837576216)) (node (node (lf 24740957921293) (lf 666607515399782408) (lf 24740957921293) (lf 24740957921293)) (lf 1548349) (lf 68727329169461) (lf 819740899725983772)) (node (node (lf 48932092846101) (lf 93468420816916) (lf 48932092846101) (lf 48932092846101)) (lf 99740291233317385788735498) (lf 3408193) (lf 94566321913900)) (node (node (lf 29140078370853) (lf 129753513033766) (lf 29140078370853) (lf 29140078370853)) (lf 119311441748119) (lf 3359103) (lf 12214501430))) (node (node (node (lf 7158066364012550996100) (lf 13959422032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579237) (lf 9002857882564526833714) (lf 31339638579237) (lf 31339638579237)) (lf 7047274567) (lf 95661001654296)) (node (node (lf 13892968591) (lf 765686709618032648) (lf 13892968591) (lf 13892968591)) (lf 68723839311901) (lf 68727732084829) (lf 774711498374479912)) (node (node (lf 12550627467) (lf 936830091722686484) (lf 12550627467) (lf 12550627467)) (lf 1695823) (lf 3195211) (lf 94565516869676)) (node (node (lf 8486322021408760414342) (lf 111062620389426) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 104576584825608357357961242) (lf 94568939651116) (lf 6443139136))) (node (node (node (lf 2617319431) (lf 909835982755938374) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 9002983988851651575868) (lf 64324987297813) (lf 64324987297813)) (lf 7315742763) (lf 927841584031383576)) (node (node (lf 12013707411) (lf 7748542312855034740744) (lf 12013707411) (lf 12013707411)) (lf 1441187619047669792) (lf 3244301) (lf 981877083783725096)) (node (node (lf 103364831715476) (lf 13153894436) (lf 103364831715476) (lf 103364831715476)) (lf 14027448465) (lf 3318163) (lf 12214255668)) (node (node (lf 127554691580040) (lf 114361826410556) (lf 127554691580040) (lf 127554691580040)) (lf 778331) (lf 79168327057424) (lf 917600))) (node (node (node (lf 9740061028098481635332) (lf 74769206706184) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35737953542169) (lf 7584210991) (lf 92369446043676)) (node (node (lf 85771907383428) (lf 13153894412) (lf 85771907383428) (lf 85771907383428)) (lf 12027736550504854511682) (lf 3195173) (lf 11275305000)) (node (node (lf 4362346525) (lf 114354578456612) (lf 4362346525) (lf 4362346525)) (lf 64327135158341) (lf 3285391) (lf 13825065012)) (node (node (lf 24741897609229) (lf 13288308806) (lf 24741897609229) (lf 24741897609229)) (lf 1925349) (lf 79171280175120) (lf 778252)))) (node (node (node (node (lf 155659) (lf 114355585286180) (lf 155659) (lf 155659)) (node (lf 11745411214) (lf 134154915053656) (lf 11745411214) (lf 11745411214)) (lf 7852564517) (lf 92364614205464)) (node (node (lf 9887652997285959254020) (lf 7674512142180183867400) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 68723839311931) (lf 13724904574675183108148) (lf 10469507100)) (node (node (lf 84628054252196339615170568) (lf 107762072190996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 15772377291) (lf 3522881) (lf 102266124582956)) (node (node (lf 88255274414891845003001860) (lf 114360618450986) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 118761685827734) (lf 107213926793240) (lf 100063880314934))) (node (node (node (lf 2483101701) (lf 936846585403932722) (lf 2483101701) (lf 2483101701)) (node (lf 33538661834773) (lf 1098986069003108408) (lf 33538661834773) (lf 33538661834773)) (lf 15638257831) (lf 927837185984806936)) (node (node (lf 10035389081661512728584) (lf 108860778528776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 103916399599773) (lf 68727329235005) (lf 774711500521963560)) (node (node (lf 33537050976269) (lf 7969840197942238478356) (lf 33537050976269) (lf 33537050976269)) (lf 114912858300615) (lf 3490127) (lf 95661807009838)) (node (node (lf 22542605918217) (lf 134152364916786) (lf 22542605918217) (lf 22542605918217)) (lf 53332555817045) (lf 100066497888310) (lf 117661569302606))) (node (node (node (lf 10134560903) (lf 945866978798223434) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 9002956971651933814852) (lf 65424633258023) (lf 65424633258023)) (lf 15772246187) (lf 6442975256)) (node (node (lf 12013756563) (lf 81366276538380) (lf 12013756563) (lf 12013756563)) (lf 680003) (lf 3490065) (lf 7600878305864728363048)) (node (node (lf 778255) (lf 14093533220) (lf 778255) (lf 778255)) (lf 102158438020455122562727954) (lf 3490145) (lf 100062001020980)) (node (node (lf 90068884532266470469812234) (lf 129754989428796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 12986944728738600517664) (lf 7600761199080276983824) (lf 113258019946574))) (node (node (node (lf 92368171745412) (lf 846751500762972168) (lf 92368171745412) (lf 92368171745412)) (lf 1531963) (lf 1657386792662171752) (lf 774704901304713244)) (node (node (lf 85771907383428) (lf 753676) (lf 85771907383428) (lf 85771907383428)) (lf 98531217821735768159698950) (lf 3326245) (lf 981877084186689576)) (node (node (lf 6509830169) (lf 103360267517988) (lf 6509830169) (lf 6509830169)) (lf 64327672078421) (lf 3506545) (lf 786484)) (node (node (lf 59926403964941) (lf 118760812511306) (lf 59926403964941) (lf 59926403964941)) (lf 1990887) (lf 9664593936) (lf 108858027065356)))) (node (node (node (node (lf 1204357) (lf 882796792805621798) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 129757942218856) (lf 133603213631667) (lf 133603213631667)) (lf 15638241477) (lf 819749693805658136)) (node (node (lf 9731956875) (lf 801715503818375176) (lf 9731956875) (lf 9731956875)) (lf 33539064438813) (lf 7986667575) (lf 10469670940)) (node (node (lf 6107144219) (lf 118757188632596) (lf 6107144219) (lf 6107144219)) (lf 14027415749) (lf 3227973) (lf 94566322012204)) (node (node (lf 88859811120682653817520134) (lf 129753781469226) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 48934106603545) (lf 89620667662364) (lf 12483035194))) (node (node (node (lf 4630618117) (lf 891820484734795844) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 134148203970616) (lf 64324987412501) (lf 64324987412501)) (lf 1621353597059760168) (lf 113254932578328)) (node (node (lf 114358941237384) (lf 118756383326216) (lf 114358941237384) (lf 114358941237384)) (lf 12684984476) (lf 14093861976347205419070) (lf 774711503206318120)) (node (node (lf 85837127663781805736280084) (lf 972858889547218964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 114363102445710) (lf 3277139) (lf 7600878309163263246382)) (node (node (lf 57727112241161) (lf 13556596792) (lf 57727112241161) (lf 57727112241161)) (lf 68725718605853) (lf 1597504) (lf 14630469716))) (node (node (node (lf 13355835527) (lf 945870277333106768) (lf 13355835527) (lf 13355835527)) (node (lf 12282282134) (lf 9003056050843736145988) (lf 12282282134) (lf 12282282134)) (lf 13429734148749317144620) (lf 786456)) (node (node (lf 29139004497941) (lf 3758391308) (lf 29139004497941) (lf 29139004497941)) (lf 1728707) (lf 3326229) (lf 927833887450071080)) (node (node (lf 1319055) (lf 15838576676) (lf 1319055) (lf 1319055)) (lf 1089990970752647314) (lf 3178857) (lf 102261024309300)) (node (node (lf 129205167038635) (lf 114362363281476) (lf 129205167038635) (lf 129205167038635)) (lf 876645) (lf 92368640737296) (lf 8322416736))) (node (node (node (lf 2885787659) (lf 936823494652559368) (lf 2885787659) (lf 2885787659)) (lf 103916399648939) (lf 1990771) (lf 819740897712701468)) (node (node (lf 5838675991) (lf 129749620293644) (lf 5838675991) (lf 5838675991)) (lf 1035941177349128326) (lf 3359023) (lf 95669054717996)) (node (node (lf 10805813393) (lf 1098992666072973348) (lf 10805813393) (lf 10805813393)) (lf 64327403610133) (lf 3309941) (lf 6443139124)) (node (node (lf 59927477723149) (lf 118761215164496) (lf 59927477723149) (lf 59927477723149)) (lf 1990851) (lf 79173159485456) (lf 6376095756)))) (node (node (node (node (lf 1335431) (lf 778296) (lf 1335431) (lf 1335431)) (node (lf 1089971177395601554) (lf 936846584397103154) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1099008067021611204) (lf 94563637493784)) (node (node (lf 11745222795) (lf 91268592222216) (lf 11745222795) (lf 11745222795)) (lf 35738221977629) (lf 1908953) (lf 927827291588378652)) (node (node (lf 12550643867) (lf 134150351650836) (lf 12550643867) (lf 12550643867)) (lf 13960298692) (lf 3162439) (lf 11543642156)) (node (node (lf 127005875314855) (lf 846770194608521258) (lf 127005875314855) (lf 127005875314855)) (lf 1549287205854937112) (lf 837764099630121004) (lf 14362001472))) (node (node (node (lf 10000343173) (lf 972885278027612228) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864357) (lf 891816086486958140) (lf 64325255864357) (lf 64325255864357)) (lf 15638241449) (lf 6442876952)) (node (node (lf 5570207763) (lf 134149546344456) (lf 5570207763) (lf 5570207763)) (lf 11806208975238779568160) (lf 3285391) (lf 92363272126504)) (node (node (lf 846764701413228692) (lf 93464662720548) (lf 846764701413228692) (lf 846764701413228692)) (lf 53331750412305) (lf 3244381) (lf 11677728814)) (node (node (lf 57728185999369) (lf 15570108472) (lf 57728185999369) (lf 57728185999369)) (lf 68725718556701) (lf 1335392) (lf 14362083414))) (node (node (node (lf 7305658333200028598407) (lf 1062963868517261392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558569) (lf 1098997064119582808) (lf 35737953558569) (lf 35737953558569)) (lf 15906726061) (lf 6443139096)) (node (node (lf 83418980840616371656237074) (lf 93464662720524) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1459221259480481796) (lf 3391773) (lf 11274977320)) (node (node (lf 87971266216078) (lf 936846584397053988) (lf 87971266216078) (lf 87971266216078)) (lf 64327403610195) (lf 3195245) (lf 117653516058676)) (node (node (lf 8633913990596238000266) (lf 127556503011396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 942187) (lf 9664102416) (lf 74773166784520))) (node (node (node (lf 11476885643) (lf 1098953083653816328) (lf 11476885643) (lf 11476885643)) (lf 103366643826858) (lf 16443662547) (lf 85767544537116)) (node (node (lf 14429642887) (lf 118753430536204) (lf 14429642887) (lf 14429642887)) (lf 12175328519692063694914) (lf 3506491) (lf 94562295382060)) (node (node (lf 417827) (lf 103365233573926) (lf 417827) (lf 417827)) (lf 64327135043605) (lf 3187075) (lf 8322285620)) (node (node (lf 129754989961386) (lf 134154378182736) (lf 129754989961386) (lf 129754989961386)) (lf 7315726437) (lf 85766202163224) (lf 909808494965243924))))) (node (node (node (node (node (lf 155653) (lf 107758515421220) (lf 155653) (lf 155653)) (node (lf 96218677297294) (lf 14496268376) (lf 96218677297294) (lf 96218677297294)) (lf 7315693637) (lf 92362466721816)) (node (node (lf 9887580933094851559428) (lf 6936642379230459625480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 35738222026805) (lf 13724936101522781798484) (lf 837755296893321244)) (node (node (lf 48932092846089) (lf 97866467393556) (lf 48932092846089) (lf 48932092846089)) (lf 14698537163) (lf 3440961) (lf 819749694476828716)) (node (node (lf 88253503491431971867082756) (lf 11408965674) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119311441649815) (lf 3383707) (lf 12214599734))) (node (node (node (lf 1089541) (lf 778332) (lf 1089541) (lf 1089541)) (node (lf 31339638579221) (lf 1098981670956531768) (lf 31339638579221) (lf 31339638579221)) (lf 7047274535) (lf 819750793317302296)) (node (node (lf 1187857) (lf 97865662087176) (lf 1187857) (lf 1187857)) (lf 33538661785629) (lf 68727732019261) (lf 6715389554328785485864)) (node (node (lf 14698111115) (lf 81370034929684) (lf 14698111115) (lf 14698111115)) (lf 44535523139655) (lf 3260747) (lf 94566322176044)) (node (node (lf 8486322024707295297670) (lf 114361155321906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14698561738) (lf 94568939749420) (lf 8322187328))) (node (node (node (lf 4764803079) (lf 936857580520210502) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 1044938474623041596) (lf 1499191) (lf 1499191)) (lf 7181262891) (lf 100061195714584)) (node (node (lf 14161191059) (lf 909801897694150664) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 3293453) (lf 92365419610152)) (node (node (lf 270359) (lf 13288128548) (lf 270359) (lf 270359)) (lf 14027440272) (lf 3408225) (lf 100061195714612)) (node (node (lf 15570641032) (lf 118759872987196) (lf 15570641032) (lf 15570641032)) (lf 778327) (lf 79169132363792) (lf 1015904))) (node (node (node (lf 92918464454791) (lf 9126903816) (lf 92918464454791) (lf 92918464454791)) (lf 31339638497305) (lf 7449731119) (lf 8043537106642709839900)) (node (node (lf 85771907383428) (lf 13556596748) (lf 85771907383428) (lf 85771907383428)) (lf 12027664488512300269574) (lf 3227941) (lf 963862685006069800)) (node (node (lf 6509830173) (lf 129749620293668) (lf 6509830173) (lf 6509830173)) (lf 46734814781461) (lf 3375473) (lf 688180)) (node (node (lf 59926403964965) (lf 129755660517446) (lf 59926403964965) (lf 59926403964965)) (lf 1990885) (lf 113259361976336) (lf 97862910623756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 115455096930340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031301390908245950482) (lf 15570108508) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6778560549) (lf 963862685005709336)) (node (node (lf 9887652997286160605188) (lf 7748299118475156291592) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 33539064504365) (lf 112434676543674628493180980) (lf 85767544635420)) (node (node (lf 84628054252200188107210760) (lf 111060607123476) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14698504331) (lf 3547567) (lf 837764097012875308)) (node (node (lf 88255274414894044026257412) (lf 118758665027626) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 118211594469526) (lf 1597464) (lf 12482773050))) (node (node (node (lf 4630585349) (lf 97862910967858) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299827) (lf 1062960569982206008) (lf 64325524299827) (lf 64325524299827)) (lf 15503777959) (lf 95663954444312)) (node (node (lf 114908697059465) (lf 111059801817096) (lf 114908697059465) (lf 114908697059465)) (lf 103916332482716) (lf 68726792364093) (lf 7895981175048344272936)) (node (node (lf 51129237020685) (lf 9002857866071852417044) (lf 51129237020685) (lf 51129237020685)) (lf 114912858267791) (lf 3244369) (lf 11677368366)) (node (node (lf 57727112241189) (lf 12616958008) (lf 57727112241189) (lf 57727112241189)) (lf 68725987057755) (lf 102265520652346) (lf 13825212494))) (node (node (node (lf 11208302727) (lf 972888576562495562) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 972885277826285636) (lf 100617327796375) (lf 100617327796375)) (lf 129758144315562) (lf 13825064984)) (node (node (lf 14161240211) (lf 9932275724) (lf 14161240211) (lf 14161240211)) (lf 1614019) (lf 3178773) (lf 819747496795750440)) (node (node (lf 86441664369572614215221262) (lf 14496235556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 133605092909203) (lf 3514795) (lf 100063880069172)) (node (node (lf 102816082665643) (lf 134153036005436) (lf 102816082665643) (lf 102816082665643)) (lf 12986944728738600452128) (lf 702640712344371216) (lf 113258020077646))) (node (node (node (lf 92368641532038) (lf 882780298318807048) (lf 92368641532038) (lf 92368641532038)) (lf 32439015923739) (lf 1657386792662171728) (lf 94568469331996)) (node (node (lf 10470203524) (lf 15570108428) (lf 10470203524) (lf 10470203524)) (lf 127008023109831) (lf 3162407) (lf 981877086065737768)) (node (node (lf 4362346513) (lf 1098981670956531748) (lf 4362346513) (lf 4362346513)) (lf 51133264076821) (lf 3539313) (lf 917556)) (node (node (lf 33538124849165) (lf 13556744266) (lf 33538124849165) (lf 33538124849165)) (lf 1892515) (lf 9664692240) (lf 111057050353676)))) (node (node (node (node (lf 1335429) (lf 909818390569893926) (lf 1335429) (lf 1335429)) (node (lf 133602945163411) (lf 134155988795496) (lf 133602945163411) (lf 133602945163411)) (lf 16443613413) (lf 94562295316504)) (node (node (lf 9731956871) (lf 74770549080072) (lf 9731956871) (lf 9731956871)) (lf 68723570860077) (lf 2007273) (lf 119857237147676)) (node (node (lf 6107127827) (lf 9932865556) (lf 6107127827) (lf 6107127827)) (lf 15906513099) (lf 3260741) (lf 11543412780)) (node (node (lf 100617059377319) (lf 134151828045866) (lf 100617059377319) (lf 100617059377319)) (lf 53332287348761) (lf 774711505823563816) (lf 102262903668794))) (node (node (node (lf 2483200005) (lf 909834883244310596) (lf 2483200005) (lf 2483200005)) (node (lf 33538930286629) (lf 7969876248729490063420) (lf 33538930286629) (lf 33538930286629)) (lf 1621357445551800360) (lf 5637570584)) (node (node (lf 114359947894926) (lf 9127559176) (lf 114359947894926) (lf 114359947894926)) (lf 532543) (lf 3162371) (lf 95668786282536)) (node (node (lf 85837127663781805736280076) (lf 1098959680724238356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 113813011087502) (lf 3211609) (lf 11677466670)) (node (node (lf 31338833158153) (lf 13959299128) (lf 31338833158153) (lf 31338833158153)) (lf 68725987057749) (lf 10939760704) (lf 786516))) (node (node (node (lf 11208417415) (lf 972891875097378896) (lf 11208417415) (lf 11208417415)) (node (lf 100617260679318) (lf 972892974407680082) (lf 100617260679318) (lf 100617260679318)) (lf 13429788193594314407980) (lf 917528)) (node (node (lf 46731190542357) (lf 107756703219724) (lf 46731190542357) (lf 46731190542357)) (lf 1613893) (lf 3424537) (lf 92364614402088)) (node (node (lf 1269911) (lf 16375513124) (lf 1269911) (lf 1269911)) (lf 8929206034056095482002) (lf 3211625) (lf 102262903357492)) (node (node (lf 102816082649227) (lf 115461874925636) (lf 102816082649227) (lf 102816082649227)) (lf 942181) (lf 94567664025616) (lf 882780300131205128))) (node (node (node (lf 5033271307) (lf 945830694041518088) (lf 5033271307) (lf 5033271307)) (lf 103916399583387) (lf 7852679251) (lf 837755296490618908)) (node (node (lf 12282159251) (lf 972880879511109644) (lf 12282159251) (lf 12282159251)) (lf 1035945575395639430) (lf 3162419) (lf 783720899605282860)) (node (node (lf 303139) (lf 1099005860212703268) (lf 303139) (lf 303139)) (lf 64327672045637) (lf 3342709) (lf 8322187316)) (node (node (lf 130304812884139) (lf 13959397456) (lf 130304812884139) (lf 130304812884139)) (lf 1990819) (lf 79173159616528) (lf 127550328922124)))) (node (node (node (node (lf 1204363) (lf 12617244732) (lf 1204363) (lf 1204363)) (node (lf 1089973376418857106) (lf 972875381952938034) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1892455) (lf 963864884028997656)) (node (node (lf 13892706443) (lf 6567806576947399835656) (lf 13892706443) (lf 13892706443)) (lf 68723839311925) (lf 16376463576) (lf 927827292662120476)) (node (node (lf 14698127515) (lf 7674647256766074994708) (lf 14698127515) (lf 14698127515)) (lf 15839396042) (lf 3211591) (lf 11543740460)) (node (node (lf 127005875364007) (lf 11945836594) (lf 127005875364007) (lf 127005875364007)) (lf 1777878) (lf 94568939257900) (lf 786496))) (node (node (node (lf 13221568645) (lf 107758515617860) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864341) (lf 7969903270327254335548) (lf 64325255864341) (lf 64325255864341)) (lf 128108541542568) (lf 7516618776)) (node (node (lf 5570453523) (lf 7674647250169005228040) (lf 5570453523) (lf 5570453523)) (lf 1441187619047702584) (lf 3178761) (lf 11274715176)) (node (node (lf 87971467575444) (lf 11945787428) (lf 87971467575444) (lf 87971467575444)) (lf 62127843434513) (lf 3277149) (lf 927837187193028654)) (node (node (lf 128104447402121) (lf 15838576696) (lf 128104447402121) (lf 128104447402121)) (lf 12839492374438441861204) (lf 1597536) (lf 14362214486))) (node (node (node (lf 1122313) (lf 115455097012306) (lf 1122313) (lf 1122313)) (lf 35737953558553) (lf 15906676909) (lf 8322187288)) (node (node (lf 83418980840614172431630340) (lf 11945787404) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 11953940565910645915652) (lf 3490077) (lf 119858042454056)) (node (node (lf 1318945) (lf 972875381952888868) (lf 1318945) (lf 1318945)) (lf 51132995625029) (lf 3244397) (lf 119852807749684)) (node (node (lf 8633913991695749628042) (lf 129755526299716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 942115) (lf 100065222246416) (lf 81370235961356))) (node (node (node (lf 13624369291) (lf 666607514057605128) (lf 13624369291) (lf 13624369291)) (lf 103366643826842) (lf 16443662515) (lf 85768349843484)) (node (node (lf 14429905047) (lf 9932406804) (lf 14429905047) (lf 14429905047)) (lf 12175256455500754599946) (lf 3522875) (lf 11543150636)) (node (node (lf 1368227) (lf 107763280150566) (lf 1368227) (lf 1368227)) (lf 1761367) (lf 3219847) (lf 12214337590)) (node (node (lf 15839232173) (lf 14093615186) (lf 15839232173) (lf 15839232173)) (lf 7852597349) (lf 10469212184) (lf 936830092729516052))))) (node (node (node (node (node (lf 90119) (lf 108858027065380) (lf 90119) (lf 90119)) (node (lf 11745444006) (lf 127557845188696) (lf 11745444006) (lf 11745444006)) (lf 7315693605) (lf 11274616856)) (node (node (lf 9887652990688889487364) (lf 7305577260705321746440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 35738222026797) (lf 13724936101522781798452) (lf 102265050841116)) (node (node (lf 84626873552489231146975240) (lf 9932570644) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 15772278987) (lf 3473729) (lf 819749698503360556)) (node (node (lf 88255274414894044227608610) (lf 103365502009386) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 118761685926086) (lf 3506559) (lf 12214730806))) (node (node (node (lf 872488965) (lf 15838576735) (lf 872488965) (lf 872488965)) (node (lf 64325255864371) (lf 936856480001851448) (lf 64325255864371) (lf 64325255864371)) (lf 6912794663) (lf 95661806960664)) (node (node (lf 44531361882121) (lf 9127264264) (lf 44531361882121) (lf 44531361882121)) (lf 68723570810925) (lf 68727329366109) (lf 774711499179786280)) (node (node (lf 14698373275) (lf 1098959680723943444) (lf 14698373275) (lf 14698373275)) (lf 100949364644900102929465358) (lf 3342667) (lf 963864884700430380)) (node (node (lf 1384489) (lf 127555295051826) (lf 1384489) (lf 1384489)) (lf 14698561690) (lf 11678277678) (lf 8322285632))) (node (node (node (lf 4765048839) (lf 108858027245638) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796967) (lf 7969939303522319876164) (lf 31339772796967) (lf 31339772796967)) (lf 15906726091) (lf 100063880069144)) (node (node (lf 12013723795) (lf 936823495458422792) (lf 12013723795) (lf 12013723795)) (lf 581699) (lf 3326221) (lf 92367298658344)) (node (node (lf 270351) (lf 13556596772) (lf 270351) (lf 270351)) (lf 63227757748243) (lf 3440993) (lf 963870381587218484)) (node (node (lf 1400875) (lf 12617220156) (lf 1400875) (lf 1400875)) (lf 778319) (lf 9663873040) (lf 1015920))) (node (node (node (lf 92918464454789) (lf 801715503818178568) (lf 92918464454789) (lf 92918464454789)) (lf 35737953443865) (lf 62129722695761) (lf 756690505747988508)) (node (node (lf 10470203538) (lf 13959299084) (lf 10470203538) (lf 10470203538)) (lf 12027736546106338197510) (lf 3260709) (lf 92365419872296)) (node (node (lf 2214797329) (lf 134148203675684) (lf 2214797329) (lf 2214797329)) (lf 64327135158293) (lf 3457393) (lf 14362001460)) (node (node (lf 33538124898317) (lf 114362765934666) (lf 33538124898317) (lf 33538124898317)) (lf 1876131) (lf 9664364560) (lf 103360468844556)))) (node (node (node (node (lf 1106053) (lf 118753631862820) (lf 1106053) (lf 1106053)) (node (lf 92487031319405306755432466) (lf 15838576732) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 15906709733) (lf 92365419511832)) (node (node (lf 5301739535) (lf 666607517815701512) (lf 5301739535) (lf 5301739535)) (lf 33539064504349) (lf 13724936101521842143284) (lf 85768349941788)) (node (node (lf 84628054252200188107194376) (lf 114359142055956) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 129207314800843) (lf 3178821) (lf 11543248940)) (node (node (lf 1368103) (lf 11409260586) (lf 1368103) (lf 1368103)) (lf 1777753) (lf 10939531288) (lf 102261024358458))) (node (node (node (lf 1409392645) (lf 936852082962071612) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 1098992666072973368) (lf 29140480991253) (lf 29140480991253)) (lf 1908841) (lf 4295393304)) (node (node (lf 114909770817673) (lf 114358336749576) (lf 114909770817673) (lf 114909770817673)) (lf 12685099180) (lf 14020088513050675347548) (lf 8043555127638289121320)) (node (node (lf 51131384569877) (lf 9002947938064399990804) (lf 51131384569877) (lf 51131384569877)) (lf 114363102478534) (lf 3162451) (lf 981880382318608430)) (node (node (lf 31338833174537) (lf 13153894456) (lf 31338833174537) (lf 31338833174537)) (lf 53332555816989) (lf 102265521143866) (lf 13825343566))) (node (node (node (lf 13355786375) (lf 111057050501194) (lf 13355786375) (lf 13355786375)) (node (lf 12282380454) (lf 9002983993249698086980) (lf 12282380454) (lf 12282380454)) (lf 1941613) (lf 688152)) (node (node (lf 14161436819) (lf 972858889278226444) (lf 14161436819) (lf 14161436819)) (lf 1630403) (lf 3277077) (lf 819747497601056808)) (node (node (lf 1319067) (lf 753700) (lf 1319067) (lf 1319067)) (lf 133605361344659) (lf 3539297) (lf 102258876825652)) (node (node (lf 96218878664843) (lf 108864805060676) (lf 96218878664843) (lf 96218878664843)) (lf 12986944728738332016672) (lf 702640713149677584) (lf 981902372551442516))) (node (node (node (lf 92368641532036) (lf 891787497707765768) (lf 92368641532036) (lf 92368641532036)) (lf 94905178124558541550665754) (lf 1657386792662138960) (lf 774704903452196892)) (node (node (lf 1237015) (lf 15838576652) (lf 1237015) (lf 1237015)) (lf 1035945575865442498) (lf 3162411) (lf 92367299018792)) (node (node (lf 6509830161) (lf 1044942872669356068) (lf 6509830161) (lf 6509830161)) (lf 64327403610181) (lf 3178869) (lf 1015860)) (node (node (lf 59927477723173) (lf 134153975529546) (lf 59927477723173) (lf 59927477723173)) (lf 1990891) (lf 927820696397660176) (lf 114355585286156)))) (node (node (node (node (lf 1138823) (lf 936842187357421610) (lf 1138823) (lf 1138823)) (node (lf 133603213598867) (lf 134156257230956) (lf 133603213598867) (lf 133603213598867)) (lf 15906676933) (lf 11543085080)) (node (node (lf 11745239183) (lf 882780298319003656) (lf 11745239183) (lf 11745239183)) (lf 68723570860061) (lf 2007257) (lf 10469769244)) (node (node (lf 10537361555) (lf 127553281785876) (lf 10537361555) (lf 10537361555)) (lf 15906463941) (lf 3293509) (lf 119858310889516)) (node (node (lf 96218610196615) (lf 6936777505910978658346) (lf 96218610196615) (lf 96218610196615)) (lf 53332287332377) (lf 11275624488) (lf 13825065024))) (node (node (node (lf 4630683653) (lf 936856481008582724) (lf 4630683653) (lf 4630683653)) (node (lf 64325524332597) (lf 882808887232200764) (lf 64325524332597) (lf 64325524332597)) (lf 1621357445551783976) (lf 117653515960344)) (node (node (lf 114359947894920) (lf 127552476479496) (lf 114359947894920) (lf 114359947894920)) (lf 516155) (lf 3187075) (lf 819747494782468136)) (node (node (lf 103914386186389) (lf 11140382756) (lf 103914386186389) (lf 103914386186389)) (lf 1712209) (lf 3359067) (lf 927837185984954414)) (node (node (lf 57728185999397) (lf 14496235576) (lf 57728185999397) (lf 57728185999397)) (lf 53332555767837) (lf 1597524) (lf 917588))) (node (node (node (lf 13355901063) (lf 114355585384528) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558581) (lf 9002984000946279481426) (lf 35737953558581) (lf 35737953558581)) (lf 13429788191944845590572) (lf 1015832)) (node (node (lf 46732801155093) (lf 6174310412) (lf 46732801155093) (lf 46732801155093)) (lf 1459221260487139394) (lf 3490073) (lf 92365419708456)) (node (node (lf 1269903) (lf 97860293378084) (lf 1269903) (lf 1269903)) (lf 51133264076883) (lf 3309929) (lf 524340)) (node (node (lf 8633913991695816810658) (lf 118760409858116) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 876647) (lf 819734300642934800) (lf 909801897895477256))) (node (node (node (lf 5033517067) (lf 74772964802568) (lf 5033517067) (lf 5033517067)) (lf 102816351084699) (lf 7852679219) (lf 85766202359836)) (node (node (lf 14429642899) (lf 103360267517964) (lf 14429642899) (lf 14429642899)) (lf 8486466157489704943750) (lf 3277113) (lf 819749693805723692)) (node (node (lf 319523) (lf 6936741474914936373286) (lf 319523) (lf 319523)) (lf 51132995510293) (lf 3252619) (lf 119854284357684)) (node (node (lf 12617883818) (lf 127557308317776) (lf 12617883818) (lf 12617883818)) (lf 8929278100447367282850) (lf 774704900767711256) (lf 81370236092436)))) (node (node (node (node (lf 1335435) (lf 13154115652) (lf 1335435) (lf 1335435)) (node (lf 8929061901273685835922) (lf 1098976173398360114) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7449944167) (lf 94564442800152)) (node (node (lf 11745222791) (lf 7453250292487068925960) (lf 11745222791) (lf 11745222791)) (lf 35738221912093) (lf 8389615707) (lf 85770229153820)) (node (node (lf 12550627475) (lf 7969795161945964691476) (lf 12550627475) (lf 12550627475)) (lf 15839346884) (lf 3293511) (lf 963864884029325356)) (node (node (lf 8486322024707362447522) (lf 103366038880306) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1794139) (lf 11544059948) (lf 917568))) (node (node (node (lf 13221666949) (lf 1044942872669577284) (lf 13221666949) (lf 13221666949)) (node (lf 33538661720085) (lf 7969939299124273365052) (lf 33538661720085) (lf 33538661720085)) (lf 1925227) (lf 8321925144)) (node (node (lf 10134659219) (lf 1098953083654176776) (lf 10134659219) (lf 10134659219)) (lf 11806208975238779568160) (lf 3211529) (lf 92364614303784)) (node (node (lf 103364831715482) (lf 458788) (lf 103364831715482) (lf 103364831715482)) (lf 62128917192721) (lf 3293533) (lf 837769590141796404)) (node (node (lf 11342758024) (lf 16375513144) (lf 11342758024) (lf 11342758024)) (lf 12839366271999406669852) (lf 1335408) (lf 14630518874))) (node (node (node (lf 22541666230281) (lf 118753631895640) (lf 22541666230281) (lf 22541666230281)) (lf 31339772715033) (lf 130307833233580) (lf 7516979224)) (node (node (lf 83418980840616371454885892) (lf 458764) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11953940565910645915652) (lf 3490079) (lf 11275075624)) (node (node (lf 2214830105) (lf 1098976173398310948) (lf 2214830105) (lf 2214830105)) (lf 64327672045651) (lf 3260781) (lf 6442975284)) (node (node (lf 1417261) (lf 134153572876356) (lf 1417261) (lf 1417261)) (lf 106994141370981130044981282) (lf 9664200720) (lf 6375637004))) (node (node (node (lf 13624500363) (lf 6272559592575707807752) (lf 13624500363) (lf 13624500363)) (lf 103366643761306) (lf 16309182643) (lf 85769423585308)) (node (node (lf 31337759285257) (lf 936830091722522644) (lf 31337759285257) (lf 31337759285257)) (lf 12175328513094792527882) (lf 3350935) (lf 94563637559340)) (node (node (lf 1400995) (lf 114360350015526) (lf 1400995) (lf 1400995)) (lf 48934106587207) (lf 3391869) (lf 100061195796534)) (node (node (lf 1433647) (lf 127557442535506) (lf 1433647) (lf 1433647)) (lf 7047258181) (lf 85767544340504) (lf 81370236551188))))))
set_option maxRecDepth 524288 in
private def p16512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e61e7857902192b962068ae380720b5c0c58ae189d6146256fc4c9079d2b7603380b289af0aec26b810c95b7288c1294ad9867e2a3256bc1cd041129fe53f82e6896312c41744ad5823a0ea2569c3050751115e20381f114fa0c9e543845685f30be41934abb8612020254cc30515312a9e1828a9f824e0ea2265c4cb0a112a5604b820885f30be418f4a8f825a245a546c2c115072a4c1744a7b8aa211ba2b6c50b0ad9298e2c283ce89af135c284458785d216162a5856a8b0722cc454836f1175160629985148747127c1d1457f879612c6258853d0a8906ce0d989508afb0124025815a8af710245644577928610244aa457186c6242a27ec4fd0a9d15a6067847f0439159e0078563803203aa162c2c514f515361fe8a628a87100c54142b5856a2a52295c02d154d14360f78aba85bf0b1416f44cf858a2a7a1e6c037151d0c0e01a84ce85ff05d4546418582ea0612161c2b50585080e15c820285930b2418142e987820f32171c2c705c5064e16382e882ef05dc0c9420f85920bfa0c5c1750315061e0ba8186831b05d40c6417b82f6083a15fc2b5057d0af615a82bc85770ad415d42db858a0b6a16bc2c505ad0b9616382e485cf0b1c17342eb858e0baa1a4c2cb06910c9e1e383268a17143428544fd8a1a13f20a6c54d029913762a684dc89ff153429544cb8a9a132a26bc54d09ad13ae27f84ea898f13fc263453f8a8614fa262c543098915462b485668a7b16042bf44f98b0213e21efc58507bd14de2c285368a531614294453b8ac615c229ac5630a7913de2b184f68a5f15dc29d452d8aee14b2261c5770985137e2be8534856f15ec15b400d8af6003225ac57b0a5d12ce2c384b287bf160c25942b78aa20f7a0a6c4df0299003625a800c84df0adc1374271856e09c21d1c3c307450ca61e3832885fb0b2417e430185920c0217dc2c905f50d2e165834a92630dc44984ad182e20f2a170c2cd05c12afe0bf8abe957b0b4c55e435588fe0d52539c2c514e529f62038a7c95170b1c5454acf882629820ecc17f03b1075e0bf81d686230b4418841a582fa06920edc17f03b508660c082188437060410d42f5859e0bd210fc181043d08760c0821c83bb05fc0ee42f3859e0bca177c2cf05dd0bc616782f086a70b4c1a9409f859e027a555c17f1555050e0c08142821304242bcc54709ab15e426a4acd92aa129c4a74a6581be299416e4acb823604ea564c48b158f0b74562c5170ae50bde2688572813f016421682f68137027c04d802285bb0b1416e43cb87820f2a560c915138e04ac475422d824608b255acac1156a181c12e86c8956b099c55a4ac18c921df412f86d086a30b4c1a8488582e22b021e7c3c1079d0b8601e82e090d721ac442812f02622182442c88f025621da435c88510d604b4460435188fe0d42561c9df12360d945014351819e0d42560c3c107962a4c1604abf85a2112c1fb4abd818a0d4a106c17b04192aee0f988d095730b4c0628350956f0b4c1a84ab58c82096c3244ab38846011421980630983155c2a184c0956300ec0354aaf859e10a4179419f82fa10ac0cf4aad823604fa555c44b00fe076a554c17301690b661ff843283970b1416c417982f201cc0e54aa787fe0b72552c907114e04044db4aa388fa0a0216fc40505bd145e2a1851689a3150c2684aa18ade122a547c2c5025a29cc5478a658a32134e27f84d2834710b40d144f58806299205bc57b09e902ce05b815301650d56067835495230ad45484a9f805a0b6a10ac023144608541284a9d8a0213ce2c284f289b7160426d41a182fa06820d1c17d03452a6e231846e9533028c1984a97812e02ca54ac3c102e22a441e68a938a12152e2a6854a952305c4161414388fe033c10d41418282053c0a14a8f84660dec05c80de951b10040c54a8b884e011c1744a898312018603084bf89c615f425f4a878aba1392542c1b903112a0e25384569503009c053808694ff12dc2874a7d82ea00c40f8818c94f70b6c22b85130abb15dc2ae44bb897615c42464a7981fa0942290c5210af6143a53bc017002201a253ac5210af61382539c409006e0dec16f4a7186ce02ec06f44cf8816090c0c6445981fa0e2222ac0df01db139c073c563099d01be076801301cd01b6037800f00d90f4e22c83d308a929be53480e294db110422b4a6b87ae10c2534c0c1017e056a4afc18112bd147e2a1851e8a3715ec29044b7896e146a533c51b0af6154a277c57b09dd299625484568a6712ec2994555886612e625c855494c710cc1ec84848a3b12e428e455988ae14842bd855889db15ec2764a61859a0b8252fc4250865297606280ea899315242b484c8944b03dc07d8022944703e407a8022834701640d142c1856a0b0250fc06500ce008a50cc8d903e2264a4b6c8d112a607ac49c496783e223c24afc0c308fa086a4acc15102aa04fa4abc3fd090906260ba8188846f05f41f5821303490886110895712b225b41118a22845b074413f4221845a08dc110823512bd258650c8237046a25524acc227047625624abc961045b259c116824112ad259e4b38229143d286649f8241137d25864b08a1904622892028c05100aa056a498c35906d224c2465ca5d14be009c01588ca94bf297443e803110c12976014802f006a218a0f4c1e903de24e215fc171057d) (ReplayFast.packedGroup 6 0x81c588421587e60852162c405058930361fe848a975300c45d4443187f610c25e0c03305b52e5e0138bc097030fec5c0413b875a04ea16bc40d05ad03b601a80ec95eb0ffc5cb44bf847212fa02ac05515e924d61dd893495fb103457e4beb88022faa5d7c031175d2fc601a8bf0979305d45e44c0b80660b7256cc16f15b12fa62068be8833303e40cc4a8580562a12436c03910d909be14b826e95d30594574430382ea0c0a604c14f02ae02d2603c2af0566046c1404c0587fe133a601c40905b9300601d80e897ff040c1b8863497fb04741d34899847208f444c4b3b80ae0bc24aec15502a204f20ccc19904a5247e0dd8b3a92031f14115c7b9072e195a114c22b123e08a4480422b847e08ac4ae4bfb81d204f25fcc173012a056a22ac0b908a914c604c815a865314bc298408f811e0cf4230832897ef110c191834495fb00e457e4a918a9e142c5484bf5809a01a25f9c7b1072a1ed222ac03508aa062a5d4c1f117512fc611c818a978f0e845e38baa97df0b9c28fc51f09d12fb61b3848a97d706e40c54b4d969a062a564c03915912da601c8b6897d300e416d4be786be1232075c01d01d52f9628c84c700e52f8e06180e295e32bc40c44a8588022a125f0c401031114ae16583630a552f7e0b882c315262b42584cb0905b52b7e19d808f02de2b7c0554bdd807e2f6e20b8a6097b3112422f4bbb87422eea5ebc47d018608725dec40d17792efe23e8bbe96df07ac5b78b0905bd1ef63dd83390f79042608483ca975b07ac5d64bd580fe112c1884bd388fa0872579c273055d29ee01f80e88b0b0bdc246409181222bca26fc58505d1119626f85108407024423282028b0b1614237450794f6141a5b2c04d00d5155e5b2855686ab0b4c1aa4bd18486062a5e7c12704fd2f360be81c0979706c42194bc983e20c0a5e3c3db06952f0e2248bc2978b09040f6818c978709cc0ed4ba987f62ea457781889783029c046408780ea021a5dfc2730439110e03a844285cf108c02282e6888711041074179888607ac0bc407d80fa01fc13f4bbd807206322acc07508821564107486d806200ac4364b3980722ce25ddc0bd08f20d2a5dcc41509212bf657e818c976f0a2c37d4bb588522dfa5d9c3d904192ec623a8367169d2ebe0f88188975b110c2a14bab80ea0e841804453950e114a5d4c4230863119c2184ba7884610ca5d2c04d163913c627884c516dd2e8e23d8ab6974311d42454b9f8476062a5cec1fd03ee11240ee4b6796ce06225cdc51109720b625ccc51508ee1ebe29d848a8d6f1ebc35b4b9780722e5c0c544bf806a03fc0da84be972f138c25c8b5c80e701cc0434b95889601fc0ee4b8f880206dc11c8b8e972711141074b9188022e3e57882fe971b102c118818a81db02e411780ec971710b402c81a49713101c0c68a8714d92e1e0828062970b01d45bc4b8388460b8a5c0c46708a52dfe1c08b7d809e0bd25bdc07501152de627484c50115121e273853b090d087e067847f043d2dde01f8ace96eb130c0434aa188ee02e45ba820d016e2a825bac25f16e7037417b848a96e30a243aa45618ac2022a5b7c07301152db600e80e88987130c2724b6b807e2b9a5b4c18b16cf13a45b2c51705b519d633b867505161a02076c0dd01da0bfa5b1ca6b08a52d86211804503252d7e01a80dd01da062a5aec42305b12d6e1c08ab896b30e0421482f496af00ec5aac0c501d12d4e3a1863104ba1d5a5a8c18d169f122c5a6c53b09cd2d2e01f8a60969310641704b4788ee122a5a2c41305c11ebe3d7825b04be18ba3d7c60504ba1aea2f5c5eb0eae0a2c3a845eb85220a743c645e58bd617943d6833d0bd1179619f83390bc917ae2f587af06761f0a16bc03905ae2b840c4420782fe05f41034b43924628bc12189629623008c04d8b10968305cc09f44bf80c612fc0c54b3f824e0e9a59ec093012a008a265c4cb058509be08884a104dd2cee0da89509673103416e4b37914e26ec0dc893e966b237c0f8893e919f04bc09888ce9667253450481f111d1281e0db8a0692cf03f41c6457982d615e209dc49f0961045e4aa8967142d033608b813a81930334064815a966300f40354b2f827e2ab408c81da965b004400b806a965705a414e826305752ca608d815a8617047418583a895eb08dc57a4ac581460cca242c40905b62b142424abb8232027455d4b27928223840f18986964b0c2418d4503827229a227cc4f90a052c1e58382da953b11240ec4203953a080a591c171058115962798501058513261ef856481532ba426480a89643010c0bb44dd89ba04ca58fc23111752c7601d80689637030c10c4b1981fa0e2a0c1c183127d2c5e18681250751158e01d856300d12c561828b12926b120c06c893496270ea40ab833089bb137427d4b11839e0822587c195040d2c36216805905e92c2e05182089613131c28c4b0788662c1625c8510960700ec2be80229487290c495837b14692c0626a850505852a360b88a8c95ff030c0744afd95c20b7257dc1170232287a138c11104e12be608b8119004509c614b827095ef03c40864af5849a086a2b2c56508d91586263856095e711941014af188662bbe25c84e295db14242a583ce95d7013c0344ae987720ba2138c4a104e1075e22481d695cf10645304ad3823a2b4a531ca6308d9)) (q (ReplayFast.packedGroup 6 0x2c641c28c2481eb03d461382509887101c2298a188b9305a40b685c8951f2a3c466812f11c12d362058b4d18850d2e05d836708ea0d2a642c385014614b2092c42905dd04860928120990731cc1d44b1598a231ec19b8b14861f0fdc18783a897fb11ec5fe4c8188522df2639c2d1082a31ca090c121004531fe182833098fb02641994c7b87860f043df4c79802a008407240eb802203aa575c03d15d531de096852518eb14d41df4c73888e0fda164c03318d2148416d4077878e0f0c03b844505912e7e0db8b9e98e315642418a7c98df147c5c14c6d878e0f143d5439988ca0e62634c3c7078631a242fc36f06ea217a1dec3c3078231b21a4c3c3078a11d41a4432987860f1423a835f077a0ca41a443bd87860f04253835f077916061e183c506c611d42c082de98db129c1de45818b020d225c1c3c7078a2e0a635c1b717e131a603a82fc98ab04b41df4c51878e0f043d64c4f808a0b9223cc47904193046220830097d70ee41518ad8857f05c415f452d80b214b25a8c051034914b621682f28a27102c5a844cb8a5a144a09ac1610552020c09a40ab82da017c26580aa941705cc09e4981941628441b489de86cb0d944c081b7036224da188c44706212f964dc89bd094e26fa5b4cb6918aa313a386c70d176f2edc3ab82a10edd2ede14c8c1092db31a44ec8a1106f6245237cc3e107d2117a1b2c9bb12da24fa029c2f500a60cc2070c7090df22edc38140db93b227f41b28914800b038400280da978310a421e4a8f825a04c448446ef951e23b2333c6ef0766199a4c8c8ed03c626425d7c40517810156063805495c300ac5f54a19880e2eba1c2c42d070926064c081a912a1281e503894c92db06b44bc48d3937a26bc46f893f080a234c5708a7c91a70b6c5f4803311a51c860198be505b501ae009801900d51c7e4b681e51432078c477461b8c361c841ca871e96d3313c1b78371123518761c883970c392b0e555831a8a5f0ef42978512810b10345b4400b825a037c00580848ae331442b88ac298d331a448d8375121531a61bc837713bd161e04b80b088d711ac161446d8b0e11b2630cc6105851ba61c986e888d311a417440618802011403041e592da079450c4c67942622e40dc895288d715b42354c6598c20b02631c37505b91c1e383865498c315b42364b9380ee2e4a62fc8d111fa04b44a74975881225d244dc1b511352ef65de8ae117d131762058a1698b710940d68b908aef15dc205840d13bd316623388b898af11dc2464c5594160dec4894c4f93be275c1b9890a836706cc45b8c4f112106ce62a81b3126d31560dc81ab1301314e45b81b711213146561836706f62752627c1b9035a226a621c4750919264e3db87a906721ed23c6c649072e1e62385c7bb0726194a030c02b00c2062a193c1f1064d1a3e23f8c428d0f25240f888e685271a3c343428985121a2c38782930f191a3e0f4899303c2254a0b1c1630d1d1a1e4c389cb03ca2502144c687053e0a2438546878cda0a1c343468f8bf61a3a626c17102d2194a3cbc79d0f2e1e7a3c3c9d705f225323c0c78706721e022b8c57112211e5e19c8796952705c41e78a931645312e2358c1f8ada0b02300c1e3183d058e2fd816902c6180227ecae909fa09c2624c17f03ed311e2b489668d23011c0bb428f851e0a443484c4582e20f3a29ec33f0ca912be29e84ae9887033c1a94c41986e0e3217cc40d05f130fe57781868e0f1c1c3294c3d83a2020260dc123183530ee23e821a80b7025402d4a8980562a222fdc17102ca05ac2fd47698ede1dac1d6876895db0544576421583320852344c28505360a743444c3983f207f415581dc8d1f192c0af868e926b05fc0fc47a38f461e9c3af89350d1d30de02982f2986b01ec0ad42a5854a0aa43b0461182a21842619c0ef04a91c1e19c864c8b430e5c30b459f8b42167c1fb46f782fa06fa06ac3b501a903e6128824f01f20682308c159016904260b5839701ae0ed408444dd82e602641a180b4852f05f40c0824e822309bc14b811109b917de12e870685a71bdc38742cf85a60b3c1c3458b83020b4c23f83f681b316242c583f6811b0234308861b01b217da568c07903b1035614e8ad081a703f412a408d81a6023433540d381a6035437f4c31832a0702298c1730a6130be19c8bfb82d630a2541c01d02322fea15fca83057d30b62118b9098571e7c12e8786985311a41e74c278196056a37bc26304ba1bda093c127023e0d4a612c0fd04a5308e01c818a984300f45fa4b67980213fe00c806885f300e45b341478a9613fc1e7814705f10aee0b182a30575307e01884c300e529d601880030987130c0c4414594ea0c02087c0350311042e0878145021530763cf878704ba195260dc11f143d135e0b484d6827705ac09d438580b2068202bc057070a0bd260cc6fd182f1c3c1318616982b00b41624aaf82e22aba609c4b7032509d613a81da95db05640584ad195a22a4c15f4aaf95da0afa2a8c425160d023606b866e8113021c26385191781000e0468003011115260278aae840b025c10244698a9215442344c11854e1e82386c6fd0e1e0a7438e47098e120a74142870c8e131c241488712829f053c0ab80b0981f013c179417b88ee02e40bd408b81be002c0454b1182e602c2583c3ff160d2a8611e8aa087e7) (ReplayFast.packedGroup 6 0x11046214145888205124bcc94d143a244a266c0bb025a00bc4bc84cd01bd2a860a08a91859e19b24ccc0751331248e2b48a9f06a90c36090830d01012476491823904462472491c923045e286a547c2350446267a50ec22f04722872533c76d0ec60ce43b5469587720eb434a4a6589720f4252fc09d01260d1252dc173165112c637085d30dbe31f42584a4b881e2f02521c2730ad12896017812d14e1247e1fe8a5e8dd308e404246898d120e1207bc38901ee03a2373c955142a06e445d46e5881608bc01a8b47154215d42758bf08c1b247c62943918722183437383950dc918361cb86e88723182c30683910c1d288e1ec8b90943f0a8c15f499994fa00c45ba499787d60f9421e498b80562e42385c70b0ca30e441cb86508f371e6c1ca8648930f07c417c485b882a216a4bdc35905ad25e628d84b5178d1ebe23b840914e61ebc28a440d881a08e4571497792ee0994130864892ef181c13186d092eb00ec071495b885610f246cc12d14c919961d6866490b711240fa845e90b3102c1188c5690af102456443b187621f1242ac17118c917065b081bb0b8102a611e80ff16e5020e04180a890a726944fd8231129121264df893f04622672422c891163e229226dc91b120a08c447e413589b604d2393c11d1415187620884908c37103c22f43938c36187430f83930e4d20de0b9882f904604f221bc07f08960762050c0a100450026000800901b910d601f8b5487a310dc1e88434859b0b34521482b859a3222187c2cd061d0486166812090470b3457c481d859a2b6a40bc2cd1835202e1668afa87e70b341f947fd859a2cf23f7c2cd16051f661668a228d230b3451245c9859a287a011c2cd00450fde16683f68b6b03cc52d43d3894e0f4a2d7c3db0a8516b6646893c8a0f00d423b85068b570aac0714311874e0c421adc36b06b5016e032805a8b4b10045cf421587ea08522d1c0390d2116760188bc48b37102464b4599881a25d22cac40118d5164e0b885c88b232c543fe4589962a208a284cb15106d13ee58a87d8894b2c5442c446b962a215a1f6cb1510550f7e58a881687972c5440542bd962a1fba13ccb1510b509be58a884884db2c54429424b962a2112100cb1510a9026e16681ff040e026a005c02f001506be2308c2e80c306e403041ab835624dc49f81af11210726137898a82bf0264198414d91b2078446840d9829a057c06c414d829a03640ef818102fe0a8415483cb04f216420a6c0d9030205fc2da814d050e0a7c2d782790b25053606c8207029a07242d685ae829b06040be817f12ee265c4cc8247052e16aa06cc14d1892169406c8207057206040be8bcd085e16240b4824f0b32168c12e8463058626b423589791036267428084a504960f7a0c8cb15105d036606c814d9892167206ccc490b2a16b41fa83e707e205f41f685a50b3606444bd881d128206a415e8509029a05a406c419189f616720a6c207057206040be817f12f6261c4cf8191040209b42cc8c330299165662485948b5b06040bf827a8b4f256c4b1822511fd165e0b8833908d913ee145859a879716742da82950b5902ae13380aa840f081c2d3401b803605f400a806907960f9c0be83ed037e10f21e5c1b30386165a137c8e703c62522076c10101d9057e0bf8b268223057c13783b909f604442a58103079529261c08b0c916718f4228863e8b7b1f1434b83b30f7d16ce20683ff12a116a60a981570279141e118851286b70dbc1ad8a4886af0dac1b4835714950b3e5478ac085370b3c14e829b0d3d0b3e3ba82a30cf5065e07f81031165016e0cb805a859b0b342de85b3066e141c16785b88b1b0cd41a245078b521632160c5070581226e4a48af513a506ae0d5889a8b5316cc13185a88b83299c5d345b9952231122dbc1730b0d0e8e4c2893f03c6237a168c09718c10b3616682d10635045608a83a2895f12bc2a242cf871e0b3c2dc85b70b8132ae49f8ca985f226ba232c465039516de2c683930b6d16e62dc83950b19308e0da8ae4931b25344c681e311d113e62068c2284f3046c13c428f851e13e2348c40d0311109e213869083cb113c0f24c85871a0e7252dc3950af10596250816494ab11845314a4d94aa29341b18a5a96e3028c19a4689990a0822147c2a3051d13e6147868916e10aee27c82ba987b07d41594acb85562b2a091c123187912c619c86d882cb0ee40b284b0994f013c5984ca5882a328e23d84909487117422d83f681ab098c1c880d4947308e41b88ae4925b03dc1c4444d860e1132494ca43147224a41b7892c94730dc41b98a3894cb00dc1bb8a64994315a453c4c9f93f627cc1b789d2993b025c105450d8a1a254c0f688ee99371aa42ea805f0c2d2f2e4d5822f123513c62788178970f10945e5434780862e1a165c045059612dc006834716c12e1e0d78b8699330cac2964c61832a082a623c25d18c12bde6238a788d0b0f8c1f784908ceb097457b428f8cea1a241478684992f0dd46054c9583da2bf2649c06f12d92dce23a80bb16e5324653480e8978b102c5e24c8f8a5a2c62646c23312a930d61f083eb092101e603c8c34835706a40d588a69137226c4bc4b018d1e259a085c10b08f305a458040bd817a11e2645c401030d322621c843b07ed0c4618d8311064125d61ff8974961300cc5848002990f))) (q (q (ReplayFast.packedGroup 6 0x329c5a2831d062e0fa45b28364800704c4039806d181218444b484990c1217ac59689af127e26fc483837b0486000c52d840f15922f04562460992ea08f453345b388fa12420e5c239044a24f2039c5eb00da184460480a5063a26bc2d9870505b614642638073014a25a40e5407380e6237a0e5c907135e26ec46f89b911b204b455581df161104c60368131064602942f589b7135e26e438281ca82630c8403680a5063a1e5c533870704c604c21e4c36504a61822098c9b7135e237c019893f17d2146428a84c70a6a04c4039c985074601ca098cbd5073e26e41e48369077e04a40988c3d13592e663ad8b6e96eb26dc4d78371120d2dbe5b78b03927e241c117899c95972f540fc4ab197e6193a369c1df0da5295e5e880370066233211ec23d11fa271611d891a936305cc565496980d625a403646c18d821b142da860492ef2c0c4874975936a24fc4df89070486299a4b4cab117f225d22f5c96912ee17ac3ab490d938a2f1a307c1cd05610c7618e8c2f0635182660e86090672183a044c90b119a24342d980889277288410e4933921e090c4fd48fb88ce254a3d7ca2117a50996132864e89b715dc52b81a18342136a352c93b0e1d10160a9833484bf097c58c8392825723ec095893281cb0dec3d74003935e237c01989bd080a01b4052875b127e063427484c5000604a40728907025a26e212fc25f0d491c1601c8bca87d326f446f89b5137626c45d4893e87c70fa41f1843c8c2b013c1058c8705e1184e5c8837116f10a4e03f829284bf184c382825f0c291a661db83b50d3112c619b84b08237046c3014a578a0e2bf416e8955173224f23bfc90f06f227ea369c4370e3d112e225831e8d972ccc5ba460b86ba295a304c6090d96097436945ff877217fa12dc60b04b61dfc12f864e985f105c1704981930230bc4eb83751409087e0bf80cf043e07440114c2f86de0dac4ec4c1b80622332350c3e508bd1a76639831a8ba31a742e8833b0d412f46471802f12152726476895103da27225e5c03311a12f1e4ed8bbd12a12dbe4d78bbd127d271648b8951045e269a46cc9b9127e237c4d789bb120e10041bb89c504e6267405c822f11b1262e0dc898a8f5f08cc3d740a986ce02a22cbc1690b2d0f760198b6e85970f74165459788c6311a278c4610b2d07ae0f584f096130ffc5844bc583e2310a5cfc8fd1206078c46649c5935a24fc46f89af120e08fc64a41ef83de27125c8c94313ba07c44714b7991fa24640f888cc96eb25345de89d6842f008c08fc11f042d2dce4858943045e26825a1c9df1286090c485450793be26844a1850712150d061a08b428bd7099c318428f851e17aa5b0c251166f0a5c3ec45eb8bd61e8258fc1f91442077252dc9af15fa24fa510c1f904e607f24b4c9770d79049e23f81270ad1207614b881c8f270974131874a8c832d4c12b82630c811e2612e878884ff1e14329825d0f39085e06c821704fd1b3646d86df057e1b42305c6cd0c15096e133825b0c890aee33186e305461b42138c7c50d2e1e7415d8270845308a44958969045e2882356c8170c0509c634b82710f25085e0e9821704f91aae34883888d47019c2e4869101920e32301c07b03b912be25782e88b5b02bc056815a81ab1a9c30186b30d461aac35680d50d61068606885ac80a301440d04a3f92d22bf451a4a3d92822bf44e0499b92c226b411e89088e2b0acc52d82ae8c27099c12d86128b431c542d0871892771c74151866c81cb00ec03580e48d4b1a9c301825d0d4923de3878a930e311a5658f82ae8b7b16f434a8699075e1f0246dc6e30dbe0ee433148d781b204fc0a0803b1045079e46b81e7127507860f681e111b51b5e4958a41144228fc47a8a3d12d208bc266c36109991b560aa80810fb11b3e4cd88f703c625aa065c7d90046056c06582548d270ee434941098c0e1b8c36486bd0dbe1b6c07881088cb3196432d83ad0cb9183e30786d704ba1b3a366c6d504ba1b32306c60d166d2656478895503c626520d4c94912fe06a44da4b5191c6250c0f18988815300a40544b2784762b92519c6d115261b7a515c6d104ae1b22069cc8f01a507be50481ef12990536593814d03da079c49c48e18a1a250447081f1139528a61ff83fb13b925ce01b88fc925f101c62e4341868225cc11d892e84eb01ec13a4925924a06fa498c07b03b524962158b5089bb137460745d994f22c322ebcca108b10e1e0a183868b8717642e1825d0bad17160b585c491ff032455b479b8f360ddc1bc8a2a8f3728a41bd8a328efb0dd4492469f82420ea2345c44907ed16163cd879c84b31df412c8648899724c452083771255037e2c280de854b036440b827e853f0a7c152868a853f0a8414f869885530aa4150829f0d3d0aa63d282a90d190d064b988fe841714b410541cb87920da41a084cb0395085e10b83f695b7030c01144ad894e12b44e645ad95b616b259ec41919452c7e0b9811b02792c0e11c894895f7251c4a7894b099a2342343c68713f12be604584e8847b08e411e895495eb04841d3408b805e1344262808a92e708e411e897295c72de40c24adb84862f2a564c1df153a0e8a560c40b006a2f42543c20f07b6122a3adcb3513791d1e54383d2898700c426180868c6f1d6c31b825d0e8d021e0188086933307c44cc4a1d83e2) (ReplayFast.packedGroup 6 0x1aee5808a788d6724940e24683863225b2325c3b90d05018651d8a4500c225aa153c29f0e020a9c44286fa8b4f24742d345e3925e254c1fd89508b8b0c640fc45938b2617120b3c5930c96059c2f146b18d762a34362464b8b26171432546af8d5e1ac41d686b28ebb0f245dc470993a61c244f94753932225421c3cb19070d1d464fb889b13c1198633088e28b8b05bc2e2474793b22b944a7474386ea0d74501473d826e038a385c98d0f0d1c261b8890e8d9f239c4f3890f0e1627d2366c9f7129206dc4da468b95460ac208fc01d023e077219dc6cd13e902fe0748b55017d08b64fe83631421035606a833a842308441164433880230fc21945d18c2a094a0d8c1b1123d0a3614687088b97060456d433d82fe1a2a084cab50211085610a819b059907b60f6894283cf118439e41e183c2079c36740d5867a0eec06a433d8ba20cf419f85d10b960cf2030c061118119ae0188ae283db27040f688e2854f1c0c33583b90e010a3614c828d054e1e42397c4470c3502fe05f838c8e271854128463992aa27340f688f083c30784367409b813608220e1c0c70431046608c8080836706cc0e185f08bb7176c3b645978eee1d743a486390b2e1cba388c77f13e91c2e26689f08dab0284198422d845a008a366c8b5014e23aa1b3c9fd122a0d9c508459993f627d41af89f08afb04e409b857c89ff004c27f43e987d216644b883fd12dd1b2e51b8ae512d51a9e05083328cff1a9c4a7467381d6297435545f98bf219fa338c487030d17e633886770bf2165c33946c986ea2b92363c8fd15fa242a33cc2f91685173e2448786842f03645ca807f042d09064e189fb048225220b2c76f0ed619e40b2875086af173c1ab46c188ee237235ccb2903b904fe224813e8c0701bc494413f827e2ab430146b793aa277c1af89d883270114211837d03251a3634687b88d6b2c3422c8b8a8d4f0b5c4ec457192aa0be44ef429b85360a3c13d85708d4b2abc3cc46a1829e282a34dc94913ee06e44574685929e0be44ec45cd929e28340dc88b484ab173407487d9018609522f8c5d30dc20cfc36f44b388c612ca050c09d0141172e19c85ca8bb7176c19f876a8b9b00445b642a38bc217c415185cc8cf7102c243818c8c1718c4396876d0eae165c3a146078ebe1d2c398863b0b2e1de21f4c59908161004529435b8d92181c37086d10b2e1ad2148c29106b50d5e3b9867b07721dd2148c35705220dd4342429186ae182c527428587d20a4414e82850f291a361d687b28cfb193c36d805f0bcd0fa61f4875e84f72f3c347827a86b729341ad8a5106b229622e7c5cf076e0ed434045cf8cfa0eec3bd458d862a163219ec5d10b9e0cf434d4689867e1ed2342c35f148d19be35c86bb0d8e1b14145c28b1525190615d86cc810705bc0414621937a26bc49f898711bd0a7e14f86a484b32d4c32082588bef18842fb871285a70b4c30b4665939a272c25389c68cc3021446846598f3624843be89268c2b056436a46138d4e2a4c358460f944e02144b1460987721992069c0d3135d114e2038453031917be45f82431105074e0e983f689fb1b14363866109fa1ae219dc5e70f6a0cec3d444898e162ac2092c4070e8e0622029c0530249065e5528489032d123e296848e8aaf17bc50d44db92c2136c2ab89cc832f26dc0cb8912828f051c2b545f5929222bc0da89b4891f309459d825288cb029c2e9439b88ca0e6a244c105020622020cfc41312b503e607c819e87ab123c1ea84888be705a416145ef945e08c44b145b588c6298a0c1c5eb136e060c3b58631072e1d920c1c5a10bd6060c2b2c6070dbe0e5c36d4227844e24f22abc23b1281141e063821c89b725844d643e98ea60a2c3bd43958f4a0ee434642678cb20e5413343c987de1a82148c78f05221e9a1d5c3ab076a1f0214dc29b0f31022e096808a8723159404840d581aa0e442f9833d0f950e4619c833f0bdd06be1ca81ae85530ce452a427785521c9438882a30cdd099e3e883ad0f9d096e28384db03422bf44b9412788ce283a06ac5f50fa60cec3e640d385ae24fa063c0c7184d02262008af080d707e430781fc8007000c01d806b01d1000e001833701122d1401e8b3116ca012c1b2825301a60e3c5a4825f0d6e1aec2dc86c481a7000c044803d16ca2cc40258253194e2d141b2806b066e01741c5849d1876034c35b86c081a728ac5814089800601b4044826700d603541ce80d3024d0356036800300d60d0c1338089015a0354093cc3b0bd62e6206ac06b0c2a125406a40d381fa309453c85ad17a6049c13b868912cd0226133849704ce01ac0448c3b01a617ac5ba40d384b62c0c3b24089800601b41338343062a029419b805d01a6125434280890bd60e42044c41514ae32945dc845f01b611f40ef83a501121da41b6897887231ec432785b50f69099e4b6825f0ec90996133863481a703f422c80d3024e16b212fc23d127e241c12189be81ab127458c80d503be1ebc5b7890d07920e442c281b704c2250c5ff88fc81ab2c641f4826504be281c06a426597222ccc5bc8613072209945ff43e9936e1d6c1c943dd87ba26121e4c9790d950c7638f827311c104c61ff8b5d0066155a001c5eb000501ce11d8afc800726d40018ca700da31f4039806d0c22000c01e8b4516ca0f22039c003007a)) (q (ReplayFast.packedGroup 6 0x5cc0bf87ef03aa0aba066c09502e61124597809702e605fc58881cf0006172453480cc812b112408d8b4103ea02545688b10812b03ec224839d012a04fa07dc449002200ec54e89b103b902560b98017012a03ec35c413f82fe208c0b98449027e07d45688c91141504fe0b9813e81e70544079847882a311e45a48bb910b611e4001841517b2077c033817f08fa11ec0a881cd039e125c35584890b1e01bc1478229146a132c51f458f80ca05cc46b415188f611f41f5885b08f2000c20a844917b20194033817f023e1ab40d282170ffa09f41288a7902a22d0424b8a6f051e122436b4479892a0cf40e2885b01660cdc0a78b41021b17ac32040f380420d5206bc0210a5a0d5205ac0f3066e184400180b500420e3429681c0816b04340018067016a1c1c4c98a6716aa035c483410d891e0cdc30880f3000609440c08967019e172458b86ba81e703cc2c78a6681e71c1c3cb84790e0e1e5c0b4877d01e60174244810c8b1f1c1c13187968aff03ac2e5453d8506050413b44c18ca614f42e343278656303a0a2c0751432051422081f1069a0ecc1934347970e13041a341bb83760414559456d8802119c5358bc48ac3069c00144dd86fe1ec2256c223135505360a0814c8957127c1d6857e895311ec25643778cca12ac25443718f1609743d24295929e23ac0f88a0e817f0a3417083e1073a00ec26e80be851b13fc53d4287850e0ddc1b88a04850f244c1b4891481c30a3407087610e060a1c3aa40e181c20a54150874e8aaf01d42b045498d1e0a02060c0c10e79118606185ab16350ce6230833910a9141623a8bec84d30cf421581aa848b09141344487807e2bfa23bc40b005608ec0da818a88df033c23f8381156d0fd601d8a5c87e3131454043dd804201b21e6cc25070a2bda1c9c33d195508b635b874304590e2e4de88df07ba26ba1aac1c100050d3e2478966869b00c45c287a6868300c40158864867b069c169c0030c190b06205823b090e062a0a6c14d1521099e15a868d0f69095620a840f093908f601d8b6683cf00ec0018bf5038106be0e2818282570504095866c828f26e448388df135e26741e689be81bf11dc05c80de820f1f0c5ef879e8197000c0594021968a08f400181af052e0084065810703f1032e06581af028e1c7c38741478006008414b81af020f10ec21c800306860b4a065c221035e041c01080af015a0cdc00181bd085e051c0f3858f0cbe0954133861f03f207f40658283040a18b20f3c147020e098c3bc810704c6051c11081af0042000c0de842f05820cf464e81e6867b0cdc23182670e01079e19b86f504ce0d0c0f342c1820e098c0a38221035e008405780ad066e000c0de842f03f224d40fe8283040a1cc4065c06500ce073c065827e840b307c54d4147820e10bc00181bd004206bc1108147047a0a5c056806500ce02bc065820504c61db4083842f000606f401081af0442051c11e8297015a019403380af0196081413182c1193a1cb2102c3370caa0b0412a862904ce08140e7861685a70194033831f00fe2afc5ea85c9069e2bd2160c3371536118c19e856b04ce0a0c2a581fd072631120a3c0210686000c0de8c25044206bc0838021066e10bc2a4827f05a6051c0fc893503fa0b041418c1d067a189412b8622828f307419b825504ce186423785a1028d0b4e13f833704ba0d0461582d3193a1ccc378846104cd0b4e19e850d05a50d0612e8263066e000c0fc893503fa0a0c1608729183a0cf654d856d16450b0605780ad039e1a8a133c50d0581088662682670f3906be0d7822104cf05c40b58648835f06bc11ec259020d06be110844f020e008400181bd00ca019c2178c25047a099c131876d184a113c1a18767035e1d8a133c655184a0a5c227833704aa30a42348651062a1a7c133425588c6118464e83430c5508f619b85850f3e30a411e8463193a189a11ec33717f6118c64e87348443000c0de8221184a0e7400181bd184a093c14b8107004210ec21c806500ce0c5434f85d106aa0cf423e829104aa08f43b9422184fe041a0aec40b0ce1041e001843b020e24fc0d38ca88217266c1108b4117c5041e0ef83a317b21d6a05ac7070f2e09743c087930e0d008600181bd0c22094c0108549016a12641c58259091226da05ac05d000606f4010861104a6019c05a825902ba1c1c3cb899301ae042c0b4878501e2041c26a850516561f12085c70701ae1e5c1cb810a82bb0d0457f8556816b000c0de861104a600840d38a6704b2183a010c003016a008463e8c8102ba0d3424d892c82bb057c183882a81b307e42d040b5800610ec21c806500ce2c94011817f07e20fd405a81f90e3e167a05ac00300ce01945928023013202d40ae842f089e16c42df80d90506081c2318c4a8da71b4c18f47bd935e24fc4dc89bf06ea0b5a3d5c9df05ae25523d3c031031105ee119817a8f371c6c2ea833f0e311e56176838a8f23269c45281b912791e3e4688865037223b23bfc94f141e27b44cc88ea8ef71dec31d81690ebd1df63de87aa82571df4467812a8efb24ac47a812d14811a5634a82b28ef705ac0b8862e895b0e0c47f44ab895612b450b44a9941e12a45084777884a05da37dc38b09111b2611d86c881b7036c3a34327880e0c9c50c42b58f320ad43da46c580ea3042352c6a50f69) (ReplayFast.packedGroup 6 0x15644288047102a01343eb82bd97de04ba026c3f5009a2e9441185ac84df01c441341db87020cac636417b8626213a097c1f1150901ce18b8c6904dd01c615e817b105201cc09781db0fd201c43fc883d18d2149429185330a3a0b8c41c835f06910b8e03b883305c6103c5c1883e85c701dc41983c7078a2e0c17282e3151620fc022841d102610f40de87d482f704bc4148409059205ea12acc010fb505ee0ed812f00e201cc41487dd02f60dd43f9417b878e0f0c1e2817b0a1e12dc28d84b505fa0bec1a4800707ae1fc417580770fd5076e09782bd00e620a412a881f0812217c214850302f72ce43ef412f80e20af423c807310521fb441a87fb109e0f0c1e0859b06ea143c28a84b7096a14d41a483bf109604a40978843035a0fd43eb412f86ea166c28784b50692212c0198077025e213203bc3c916b501c615e847900e620a41e183c100e201dc41a837b096504be1e283c106e101de414807308f20af403884d307fa123427a84d307fa01c424684ca80e30f1c1e183c10fd21fb41bd8a730fe6143c28a80b70a3614d403b82fd05f60efc3f08071087e04bc0ed87e704d609cc0bd87e489a7134c3f487ed0fea103c53985038a1e146c03b8bd90fc1134e28183c30782134c41a84b394e6213c25985148a070dec27ac3791079134e26584090851132e1e183c118d231dc41e44b3825a31d2246c37b08510af623c88290632105c15e826f08d60f0c1e08c690a4a14d45a5859106f2315223cc3150b1110de1e183c10b360dd4297442998d2148460543998812300c2bd851107b215521b8c399180501ce039882886cf13ac2a0407383be16244018319104a207c40d837500e50d4e1ba837b0ffd06b61e383c5189d011e21183c7078a06b402381890a3e0baa132c2511569081e253836b10b1017e39c805f000609943cc8a9715da0cdc1a1820703561ed429685b9071e1bea132c05f0db509862288338840f098413240b1832a06fa02fc4290e721e6410380b100be0b441a9405f80be02cc4da89bb016a2c2c02d875b137a119c391435386e2191412b8634816310dc058833706a61a942d08a9500b61d6a1a9c33705a20d4c1b38a8c8163025c588880b02e6025c058815a82330c5408c40b182e6025c058895c886f10dc14c82a10ee910de392829d0dfd10a639c8097040e10a439c809701962b5c158442982e602540588a0a86e309743c1436786ce0974325837086cf17fc32e43538f12196a058cc91007602c2188c94d141223a4502813f13d50c3601e806900da2d1402681c085730d9c15c891106be246a180cc2103810ae61b3836106f2280a14dc94913ee22bc0eb898a84eb22bc4fd890f129227c420580a8839307245e18686846f000c0d5422982b231020b4c1690ce9073e0ca8b0f039e207210fc3b9143d086e4708aa083e707cc27a409f9716116404f4217958a10dc19742118ada2bbc50c405f804202ca002c8e7121e27d420580050a32302c4e9821100be27e2108c4a70421017e4a4890f0486120420b8bdb05c2239c18b801313ea1c4445789e70d9e01d4002852700be0f6c2398301073e0d4a02fc5750486102c2454005825a090c26984c709d6002c002805f1581084648782430816120453e845709ce0f6c29d87110919082e15c84b283af27dc21189e083ab101c2008a1283a31654273853b04720de425383d482cf2d2c1f28b5a82cb02fc037415188f62d6a07cc42b01f105161c08ba281130254505401f935a136c4a08a8f04722f5c484400188462e9c04485530002304a00bc01f002d04fe20381448217164c0b340fd85060a6a079c2970e2503ae63c8672802f005c18640538852014a065c0cb03f9033e2478b188197016c0fb40959016053a03dc2570bb9018601f8a5c80b7016c030825517b1016e03080f303ea0254059814f15da0d0c18c83151682016c2478b1904a2248c148806f13361d9202dc1f5012a02cc0a78b41062a0c641a1833700c203cc227805b00de010202dc14f1682042c02d807b156a073454f85f90c0e165c1d789b880b7053c5a08aed034e07140df842b0a5a0ea4065805b0c15032e0d281cd051e1da430186ca812b01840798021093901ee1478ab513590186030809501e601ec0fa81cd019e2a5c61781df09b6032a067c09500f607d418c80f309b601840e681df0197324c1478a3c80f703cc224861b17b2105c03d8a0d13b2253c5088be90072146427585a5137101ee5ec841700f62b0c03d8bd9082e112430d8061012a03cc0bf81d5012e16f454c8b3f0166032c2e480b504160fd40d380cf03421d4203ec9fb1292274c59389b480f70c54224807b153e24c41d4407b812a16f2030c44900fa076400b86f9086e2f6420b831b06860bcc03d861b012a03cc03085ad06aa069407e839c80c310dc0eb8a9f0892076403d8011014a30f414f810b0ed20182063c76b110a1d5a03ec49b00fa032c19b8095067a043203ec1f5012a03cc224844f00fa031c0ee80eb13360cdc1478164818f01f40fa844902fe074408d86ad015a02bc2e480c704f9046e24d81c480fb02cc0328add016600841aa8c0903ea05fc22e811b062e2e5403e821704fa0844216821f18fa0c4208dc0b305c20c6a07dc4390389033611b83f70336086a04ac449012a03340fa8275012e2c4404b8a0b0a06)))) (q (q (q (ReplayFast.packedGroup 6 0x63c0bb869b115e252401589fb090e269442989f50b322eec5a689e7094e0c5c4fc418f805227c44fd8b7702ee274c1b18949136a17d459340e78392004457f402981ce00a44f8836113e900a601480e7921e2dac06ec499041900a601480bb81a20ca2014c9f1017605dc4578029136a03fc06e80e709ce12644fb8ae1129105de0bb8b4502ee2d244fd8949044a243c4da89f705c2105c4fc81d113e905de112890f13a605dc0c74225807608f4010822513f605944e982e306c62d544f842e3929208f401d80030042089457f816513a6214c0d38ae4844b2b9c106c9d3031f1b344da894905f20214111823b134a27ec23e8bb90d0d018624089d3193e2e6c0304177893215844a489d313f60dec20689b4817b27dc28b89d3180a22ba05cc49913f50026004897f038a252445780d1017212644fd82750816292418789e0817307144a488af01fe269411280b9034e27cc05e8b5f06e602da05ec1c51292102c05bc49513f5018e1b689f48013269411280b9034e091c00488af005203fc02182e3097a018a004c9a5031e069c0e08949168a091c11280b901a2274c27c84e109d213b405b84d1084e02f410689e113e20f645da817713e61c24081800886e325b455e822c86cf16341994365970e2c14030409f80e6179c3da879915b21eda04dc6d50136027a1a9c953046226a21a5c80b16810d261ed867a8557104421e4137826e04e40ad427b88b2175c155827a865325dc4da421b83fa086a187c045097d049e0938a0c8033006455b400783e2001a181c23b0959034e1d180d285d7103c0e242e5961a06fa171c4ed016e2ecc59042d9880e07c41a6411d823a2d244df411d89020c643ad8313063226fc483811d11e628b40178a31025a2dec26284e90606259208ec9bf0806241c46f89b9136600bc09684a7023906e60dc821083df16f44a7402d806600b401c8862814f029c0f785ee814f225444c887c800f029c20387a7151213a400383f085ab07045d281c48593016c54a42bd86be2e8214ec383073909e637e876f08a21db2137c6bd0dc60a74368410986ca0422136c28712160db44eb404980920cd212ac2b114420aca125c4e707b612ea105c035158213a426884e1096a090c5a6834b076629c2103c03b163a15f40714201871a0cb411441ef847227120edc2390c6106b62048c62830306042d680ad015e205c283412b83de04aa0cbc8a905ae22420c8c1970c9d05ee0088a8282f3253c11a89b8829726a44a9822f1231011e023820a827b011c264412f8b962d82002c005115d012e0258b1c823b155c53640ab871e1272039c0730f8a1a5c1dd87b480e71a6434987b880e306dc16c404d800609a2023c04700e20b8c02682d5194a0c7a038c2e3074a31ea026c3c507821eec038804d0ff21f8c0398179107901ce0268073008e0f1c1e183c101561efc3d685bb17fa047419582ed19060c7a055c04d106601c44ae87e3008e2c541e383c302960f043df87ad0b762ff408e85310ca617a43ce80ab025e10542088841107e20146378a18825f0c3c24b8794809b01cc0388047078e0f0c1e283c10832013418987bf0f5a1eec2dd8bfd023a0c3c09e82ed080901363f1804d025e04b4412404d86260c641e387ff10021fec097817b07761fdc203804c80e701c43f185090b2201cc2358179825a04be1e0869680e704a43f18591032208042358047169213ec0bc85390a82146c275807304f20f2c0978499094905e602383c307820efc1b08178832311ac0c884fb1692011a0c8c59106da0f04080865a82f32cf41364071903e2dac023406187fe0b72023c7e300e220a4023827908d60f2c0f880610b220de40968bc904862be2030c1910402129c21b850900c209b40bc816704950646030826d06d60ef42a085350a7e13ac2af85730b3a2eb4103819107be290c1f6417980c209b425384370a120f1c5bb8b57094a0af427d4061865211aa023c82904de100c02380610066160416e85150a6a0ef442e804700c220a40bc826e82f70f043da41798066100c16e85150a6a0ef428c84eb0a1e13bc4088a7d0b3a08c4418882d0ad2290c135817910310186023826f105201840bd831303b603440d641db905209bc023806102f60c4c42783bd0a7e15cc29a855f094e1fec5bb8851101207c42d78956835b202442787fb077a0d9c5e4417b80c220d40238c7b060a0f1c1e087c880c3011c414826f078e110c2928535077a20f41e384430a4a14d41de85330692217440883c70886149c27584c7006207c45e48b7b0ffe04a4030404784de20a41e3804702f6217c41e83131022213c221852709d6100c0f88c7082f705ec023882904de100c41e83530066160442e80c504aa00cc16482db109e143c0ed84b7035a211a171c3c30782314418287be82f7011c137882905c6120c1e3881114fa138428d844302f50b8e13788290806011c1e38313102201344274047905209bc20183c7094e0dd41af837905c6011c41c8313101a013442542e386d60dd42538403078e20ec189880f009a2132023c26f1052129c20183c7008e0b9417587f706260b8a175c3c706262d2c1f28b5b100e013442142e580e220cc0ed831e808f129c201881f06260f1c02387f705c71fec026c1f10ab1011e01f8b7716960f941f38ab90706200c1e3803103e2) (ReplayFast.packedGroup 6 0x21ac1a688ac8073112420b845e801722ec5ee800b11020de445a400b97ba232c05388910816062c270851b001e0c5c18c800b02fa01d401c888f111a222c44383a1041900e6205822700722322113c4cd116105f6462888902fa230a005cbdd1122003c18b8319071e22b445580751196029c205818b09ce14ec270851b0016231c1928a868017220403a88cb014e102c0c584e90a7e131426884e10a3604b4005866b08aa089c347839f05fa2b7c1df422783be029c45e8227064a085c3b8400f882e2d2c5ed887b10c6102c434823b1196062c273853b09c2146c43b822f10c20de418b8871063221cc007823710f22d6443783250476102c372848b10ce0f6c347839f05f508de205823b0316139c29d8a23181908d64ad81aa845f218443a887b02fa218a113c867113a078c449409b813619b210fca9f15aa0ab200cc381003108660b68004831f2da402f4093812630e2063c769018d05b60b6823702da060c22e895b05a505b618a816d0dc2113c0858003029e0ea436886df0dc61b6436e83ad09e105b60c1845d0dc20c5419b844f068605b4525895b0b1a2dc40ac825306b505b624e84810da2174c36f86e302da2fac3318ad50dba0eb40c7413b8e321c7430b813b0e2d084e143826d13b1083619282fc8417320417240838772020a103cc59116d075e223832e83930fbc10981dc80d313fc103402980d200a41a2401985de0bc41f5801883530e7c36240bd866e02f20bec35f0415005e0088016819b05f4066414d83ee05320a4c159095104d61e486f90d39020e0418ae9029204d42a241958ace04042bf418f893e12ba0a2c7830f32095c3b2407b80f6177a085c3450bca0012080c10b007604040df8015002600445108219127606540a2410b807604040df810b032a07140d381df007e125412c87bc821700ec08081c5037e10ac217801503fa0a0c00781a504a2125457681550216176c3ab876d040a1cb2080c03b0202183400a8013031e265c49d418f802a00fc01d81010c1a06ac21582ab02aa17ac46941778bb2093a080c03f002a17ac3104015802a00ec0bb8a4b081e256c0d586e10dbe04040bcc56504de28ca080c33f0961005600a8177081e00ec0df818f034e077c01f80130022003c3c38cab04b204040bc418f893605da0bcc06f04f612220bbc03f0076077c1c981c50bd505564248303044e25520a2c3ef163d04f6195831e820306540fa8449173a033413e815504a103b61db82be81770d0c5ea4025804a0d040128891004e234205cc02d10da225c01388d4804b02e401280bb013201bc0b98c90817702e40128b66817302e405d40e783fa037614f82b3009102f663e80b4817723f401788d0817300d460d40b795da094a04dc71d0e32087c387407d82f2271a036c30100d901c618c800480c729942ad40498092242401e8bdb028223840fe808c809301bc001858f051900e65d88ac08053013c0244009868a0c2419a4005800a00244fd8039083216ca002c029121e00144f989a500fa018c4a4807113ee00a4487800513e622bc34d80ec80fb00244fd8b49007101c600480b680c306f44ad40398052001438489d3136a25dc01c89490ac22b9201cc005005222bc38489d3129226d44bb8c2280130024014890f000a27cc1b9848100fa00a448789b5129200144f983730012274c1218c230ac222ba004c009000a12045a2849c801325242058029121e090c240800513e622bc08089b50bea2fc430284e704ea002427b8245028500a60148061134900a601c80290d9a02e44a489f7017a10041188b470aea13ac5c6803111cd0186243803980521b3405c894913a60b5c34389f513a602e44a48029000a2ce428884b90a2a14ec01c86cd13ee2084227807113f6018420f84210a9a0f44251813c80e302e44a489d30052001436682d703be2b9459c8511097200e44fb8401136a06bc1b28071044608d405d803b12fe10740eb89a5138605f4061847d10b631cc04d40b9800a27cc05c89d306d227d205cc00513e62dac4fd836b13e900a600289f3017227c406e83590051037624a894901ba274c05c89f113f611d44da823b10ad037605c89f112922dac4fd8b4508ea22bc4da840b04762d3c23b40bd96d627ea05cc949000a27cc4fa80b913f226d406e80bd13f60dac25383d50ae6145c014803905bd037611d89fb017b11ec30e40b996ee02e205dcb27194a27ea05cc40f000a02e44f989f513a60da44da8949092a039a05cc1a712b606a2014cb7713a500160148177000a27ec24c81c4800b27d405c890f06f225240bb8004817302e40148177038902e605c8b7713a627d41ba80dc805302ec0148499017a2ddc38840bd817600a424c820d13f500a605d81c9031e1c440bb88af13ee2524487802907020d444d2822f15c213a40a2801315ce02f20c7c1c90652063a112c23b185908364e9837513e9063e0bb829a817702ec487818f0393083401f8b550051063e05d890f16ee03764da89d302ee25242fa80dd01cf2c9c4fd40bb82ee02ec2fa86be805327c401489fb1292102c073890f12662ec44a4802913f605dc45784771369039e0bb88af129200ac01489fb031e27dc34d81c9171a2b845f089a50482077c07341c9831e27dc01489fb13e205dc45784e109d2145c0e4852b13a5072625a89f10052)) (q (ReplayFast.packedGroup 6 0x7e2032c05f0026004422581f880270224045808d00261e741a187a102e61e7c228864902d601941c78585019e0962032c017066e161c0324013811a004c044826304f2021a009c08d0686004c31f88b30c7618f431982a10671004e1a1808d0112095c14c8013183a09fc32382610c85004e1a18091071e004a048c3371526194a046cc190111022e044808b1831022638683370112026c045c2b300be2382044c05f0022005c19b8b11012e1b4c2d088f6810f0d0c5db876b0eae1db419c876280bf017c24d805f073a016c00b80870df20c54576814f0752022438a82af0a920802044c017029e2d04045806f1521021e043805f05920e7419b833d01120f34612838512ce003c4d8810c8113113c19b835a80bf005c0b681c502da005c175805b0872017c22f844706862bb40a783a9011216840458715180e30dc1c3848881172d042de81e0811305b40d3805b00221c2a02fc01702da0c5402d814f00be2bb424a842f0592113c0088337075202242de806f02c603f40c78b690f6e081423184690f45022600b86f702e602245fc803904a21aca040cc1f08e1019e3e18397020d017e52f80808023017c01f8b55002e2bb4008805f073a2d2c1f08343190a08a41798b110acd017e046805f03be1a5202fc06700be005c576808b083216cc1328b028117097c02fc08b011a0a0c02f80110122025624d8086812300441c783370c25022e00b808a811b0c6410d405f8b8a005c02f808b834e0cf40cf81aa80bf005c35081c706260cdc02f806709fa2a7c361405f86260c64052805f0efd019e0338087802e0712033c49b0021017e00b86a10022046c024c39f0cce18241d786688027033c2444011802226dc18c801301b2004c00889b700921e340098049038e00441a1817100ce017c32683910c51017e00889b70632005c19b81ff012e2c442d0805f03fa0a0c07685fc80cf00444db801300920e5c0b881c706860b0c28084f30f52024402f4049838e00441a18049002e025c58881c700221c640e682708093194c3ce873b0f5a080c2f9401386321d6c008c259002e019c008819f016d00460338343019e1224567801300222ddc1688319052e104c21c8017010e2bb40fc804904a1021e34a812a80cf005c0e28017030612745b5831915da1a840fe825504a101962da82a90e6d00362208423058e0fec15b8045058e146c00682cb022a304202ac3db02b901260e481d30439011e2538858807304042e54023933600e200cc1030735005e00b838f010d005e0018067015a02bc6488017003200840018bcd00ca019c057882f00460acc4cd40238196000c033806500422f34057882f004602b410480550561005e00b863d000618bc0568023004208243118bcd066e1dec31d8a930b6a0a0c22781e9069607ec1534017803200840018bcd00ce02b405780170116070c02382af069629bc1448909139a01244cf80e51381011e001877b002e022c0568023004208245e6806500ce02bc19b805d011a04842d680ef012a15e41e78c1d0a8e152c26a80a701561d3c39587410942011c24982490c6e0444348817b0ced02ae12e828b0e7d02563af8285017d0236001877b002e022c0568023004208245e6833700ba02ac2d6809505620a3c04681fb01e2113c3a5874d09561d22055c017011602b401180210412000c5e6833700ba03bc046834b050602ac3af80bf84fe135a055c0ef002e0cdc02e82590af1029e3a681690ec102363bd82b1051e07ec22785970c0e12ac2bc874d04ba1d82045c0ad004600841048003179a015640b82810b5a01541aa4017815a008c0108003179a02bc07a85c90116005c04682a50506031a046c0e1018d022e045800300422f340118817050216b412683548117032c0018021179a02bc05680f50b92008c0fc80ad00460464158402380460c4c02d817f0032000c0d380ad015e008404580c90b9201e414e80ab0621022e010835500460d0c00c800300ca019c05680af010e29841ce83e1069e06940ff805f057202fc53740878042006424e403986ee0b3c34040238006019403380ad015e016c0bf8343063e01fc5ea802301922bd200cc08700320c7c01c800300ce02b40578c910042022c5e68065106e30d40438327011a0ac440b85ad02922cfc1a18aca811b000c05680af03f601fc351839c8073000c03380ad015e3244010808b179a019441b808700320acc14f8039063e24241ce808d05261a8a045c08b0006019c05680af19220064109408b8006019c05680af19220cdc3b2864f0f32098c13382b50e4e01ca043cbb9010e000c0108bcd00ca019c05680af08f62bd4648882f0b7a09644dc4087862a000c0108bcd00b6019c30a80f308fa060201cc34301ad006601c800300ce01940108bcd003100e6001806700ca02bc5b58021179a20bc01c831901cd00e6001806700ca02bc4178313015a0ac440b81230b5a1f6412c811c803302bc5b5882f01b9003e0808b548017105c17083170632003c5ee80a71196224400588bb0816062c27480390032227c0f1808a8033232c205818b09d21314270851b0032021c0f188a3025a0de42668455114211bc44e4019911e21fc5c9844506462eac00c888c810f0d34043833b025a2202045c8c511120de4045403997ba224400788bb08160c5c01c81df03ea) (ReplayFast.packedGroup 6 0x5406a8009003a085c0eb845f07f210544ca8b510ea60e8c38282db0a3213ac19785a5060a07ba00ec0d501460c8c004831500e6283447589ed13c6276403a83ff00660b6c28784b70a360b9c5c9820f116a263c21f809903b10056004866d0012031c38d844f0e3a023438c80d502de0ee4051846d08c61bca007c01300e1002e065825e8013002c004800308ba007405a845b01aa0e3c00782831465003e1c7800f0cde09bc00f400f83ee2a9c0078049057601f4358400f839a05044ac8015001e32141ce82ed023d007611a860c8017002424b80d5034e00240ef80250382071400580cb003a097c055842d01ae16a44b683570cfd009606a80250052010412f80bd0d060012020c10116ee2d54116402988b6029423980d5034e077c014810116ee15dc3d5804102aa136c06181f501c6028423080c102722aec59b815a8083144c2458ac7128500a600e847303be097c05e800506321ef42bb87ab032e1b1c12d80a90a2611fc4a5401d88e600240ef800b0196295c12f80bd000a0c544b687ab0d8e096c289847f15f5005608080e880130074217807b092a002419b80970632260401480150082088422787b50f6e11c42b5854b079e0ba4244890101d60eb456987b2808326040c84015802a0102014c439015611cc22d8319062a025c24a81a7081e077c01480250f5600ec12f86c704b6144c2c58afa80130014043801d081e018403d8013034e077c0188cab00120cfc13f8c250b9d021e00280dd0026007403d8495034e077c3c38cab020a160c0cb407b881e256c001816d000a06ac05a401d803a086419e80b4803b071403d8c3100da069c24e81df003a2c642e7407b80da069c0ef8259195500760e0819b0d6a11ec0554009801201ec05740098012103c525895b01aa094c0ac80d68013103c21c8199001205dc07282f4801312540cc808b1632002406a801d065e0ccc18b85a916d202cc04f401d866e0c6406b8b690b5212240598a93010d0026080812f003a035404e8009016d039622c845b0b15028e05180d681c304041f9801d025d00f60ea810e8027004c01e406d802601b206ec0130981036600981b281af004c1b3401b803604d2034c01300d100a6009802880f7004c03d40d58026042a004c0130011027e009809e819f004c16a404b8026012a065c01304790326009867c818f004c3cd40bf8026119205ec0130bb502ee00984fe816f006c35340a18036028205ac0130be102ce00982a2815f004c2e140ad8026158a055c01b0599029e0098c9a814b006c415409b803631ca04cc01314ed025e0098344812b006c1fb40938026179a048c0130bd9023600985d48117004c2f440878026178200dc0130035012602486ed0c121baa041c9af128606d445440118022079a03fc011061901ae0088aea80cf004458e406388ce00c202dc3d70861005e00b85d30cc61b7c04186a880a701943df83b10f6900c601887b70f86195403383b50f8d00c632a879f04c61db2010ca13142a129c50640138026004600181a700fe01ac00b81df0042014c008805b137a26ec46f893f137e119c01881251371016e029805b002300440018add17b5016e0108003034e01fc035801703be016c4a8895512a6119c031846707a6253a02dc07f0006069c00b805b010e23c41088a16810f016c03f80210bc6014c00181a700d6005c0ef80a50476061c27384e509c614ec2ae84b9010e23bc53a8a0f025a0af448c8089886a2802043c46716c5016e03f80210bc6014c00181a700d6077c0528a13142a23b411d8a7514fa139c272853b0aba283437784a70a8610d41ed8be713fd014e03581df0006069c655802100fe0fa400181a700d6005c0ef80a50ae2021c4ed894311c608ec0298601086613944c483d70aba016c5c089dc810f000c0d3806b002e077c01080a50e0a0be416d895111a2144439084b912720f4402d88fa80ff005c05a8b4900d6077c00181a7195601ac008800315ba00843088bcd002e02f40af8309060e09640e7825302ee085458f406b80220014035801116921d74190406b816a004404c8c7f1552000c0d38021014a16f44758a0d1422253c1fe8601131e016c09382950e3501961d5868c80bf0df42e040538b460614645803111f1002e00181a700ba002a01ec317007a0cdc2f2833117ba16a201ec33700be00f42f28317065e0cc4589805302b21a3c24d8388807b0c5c19b803d0b7a2c4c06a403d97b600f42e681c50be1017e18c8065000a176c02f80658022105c17080b280bf017c032841705c20c642d381c50c1a17c2032c05f092a068202fcb6b02a9002e5a4800a804700445fb401780220012009c0b30023017c008831f00ca017c009801700462c442db80928047008c03f8087002e2bb400981df00be0044065806b0836095413280f903561ef2043c05f002210ec20d407f8046005c20881c50046104402f80130196095400b8aed067a099446d89b8804702241f584910112005c07d808700fe022400b801303be00440118ab504d21ef2011c065002e2bb4009805f04a2094c0ca819d03ba09cc0114087810e004a044c06500be004c49a8017029e0fdc044847b074e02ec34581fa8113004c02f806f0196095400b8aed0022068412880890cb22da404a8ab4811300443ac86350e8a09740a3408780be))) (q (q (ReplayFast.packedGroup 6 0x129c3424025801200a4190402384be004e3b280190dfa004c3b580bd0eae05c4174854f0a16008c00481fc80271dac1da801280470a0c59140198012000400b84510061005e3e280138062024419f87a1002608ac2dc40138f42195c131876e801f01b400b849d0026006400780008033285422788ed000e283401989168027003c00080170c1a07143708013000a127400c844f000e008c46f88eb03a22332011c0170802183424e81c50dc2004c0028341089e001c12f818b09ca1574270851b00320094189802313d900960f884a700aa150a00cc0170c1a23c4508800f062600640004013802600862338000802f0084002801712a1008624e895112aa0ff4468894f0042252c18c8001094e0c4c4a3802704be23f462f802f06f200941ea893d0ade1a3c28d81a8804f24fc5a5816700220f944a2889100be2ae2010c951129e23444aa83fd06be0084067801101922242010c95504be23f428282f71449007e45d84a71169006609f89ee802f004c0318000801b0f5c53f4007802e001c006823b11be001c00b800d0462120400084070032007c2438791134e211403781b9025200141a683131345007e00c8007002e003411d83928033001c00b800d047612040aa80c3114e00640d389971276029a00ccb771955001e0008019000e22ec00f81b5137d007e00f898713bd007e45d8b77142a1b9c0dc8005062627bc09f8a10800f2dac24c860d038a1b84000801f000a001c103401f80021264306801f130e22a200fc001093218344c380011432138c25c84e1080e007c4e8813f13b1007e24c89db135e13b45d389cf19320cac247897d12be010c3bb82471341006600b83410002101c43288f109321e3c0c484e90a2e2dac26788e2802f00040f880170f1e006408b803d16d6237c46e82230cc1006600b800103e21e3c1a088df019e08ec370801908a200fc1608aff0d81005e000849916ee045c00c823b1669003600680050002100c1a0818d09c612e4272855d00322ddc00b846707a6114c2e6805a802f006400680050002100c1a0818d09d213145bb803f090222dc50688ed00422e5c00b812906be29744ff400d80020d0400c8b77007e0344189800d094e2e24472801706be2d544f4400d88060d040c684e50aba138428d8175116a173450689ed11d60b642618a1d08821b14221807503e6058422b8113026613642948537001a023a00cc0010032276425388a90056238c5c8834908ad006601680010806007c16e8afd063e14540ef81f103ca238429d8aab04e6006200fc375052a2ef2000c027142e007c45c803500021264008402792a6007c45c80350002000c0d3803b15fe0d4c0b2808513b9000600f88b9141200dc4ee800100d62792000ca09006e277401a808914120dfc00f88b9006e27745a28a1312a6075401a8561004e000201bc953003e22e401a800316ae069c500897b004f01a4470401f806e284c01a8953005626f400f898318b6009c11184871351007e02e8037137a254c0158c67142600d402089e50846007c5838a1716d62772020c04100ba00dc0e288ef18ce00d402c81a3070a0384354850d017e28ca020c05d006e07144de895303aa00ac5098035071e0d1c0dd81af1306279402c81a301c20e12013c8ef006e01746338027142500f618e8bd6806f26f401b89dd12a606d4042823b092a285a01bcb77006b26f448c8035117203fc0ed8952806b24640018035141200dc509804100d6279421189bd0092254a01bc1a7168a26f44a98a3913b900d601a8b45008100d600181a71232284c4a98035006e1464275803d05fe2b040a58047142d00de48c8953006a284c00181a7006e01ac5a489e5142e090c6164049806a2e3a023c47d01760c7410e40418006254c0d389dd12321ba44de403793ba246401b8a73142e12645098a2905b5009e2128027160e2772019c4a704860de400b4029827a0352012c23301bd007e0db8224803b0d6426e401b80da071200cc8dd008e23aa00bc40714fa092c22b401582022bfa005c8d112a2250c098894480130024005872f002a0cdc007831a802b0024005861b08920354585800f09361254217898104421edc3da8739002a118c185806509bd005622787b70f6a1ce413b85fb08c602041ca84de8017005400b804f00ce0024005800f00320cdc00d40198012002c20a8497001e084c00b8a57002a1be45be837d17b20f2404d844f000a05b40a681a70506034c10f813b131a2e7c00c8b50802f00240058497035d002e00f825f003e002c00a80d5003a001419680090df2127402b81c50c1a136c09b8016803f002c00a80d5003a00141968009062a1be424e8057001e007c03b822d074a18343a381c50c1a02e400b86af026e27240f683990c71007e004801d093a0e3c007896d0a7a1ed454987988017002400e8005062a127400780150df2000c065800b16fe069c06d83a500a5007600e800b0179007624e800f002a0364524822d00621a240494017802e1b8a00ac009003a005404b80a30df2035c0ab815302b201441298108802b007404b801501ae033c2d4401d802a00241e486f901aa003c00280a3042e075c063845f07f2105400e8305132a2d443a983a306e21c1416e85190a2213ac25c80d70b4a06c40ab81530b5224dc0678050803b0cbc06a4015801e) (ReplayFast.packedGroup 4 0x5c0098015003e071426d847d0c39005e01584da802b005c00a8b1b04e6050c4af8007001200a40948291028a0e2a00ac033002e001c00a81828067007c0588017005204e400f8009037e0664126802f003e06fc0e2801701860abc57980090876035422680cc805f00e403c81f8805301bc00bc017005200ae00f80110c1a09a41554029802e11f400f861d0389005e00b8019004e097c5de40278106007e065801f004e30bc10d4027804e007c009890b047e270200fc07f003d009e00c856105f1007e00f80690032004c2b082f916e5009658182230472241200fc0bb003e2efc5e9826b00d2002452b87af056600040948025130a07ac46f4025802608e448181eb1199007e0348561002f006433c8012802302d40bc400d96ee12540114007801a004400b8009000d005e00f8009002d007e006860d038a253c448801f16d6250c60286db0a1e0d7425b894b018a05445d181931289005e0008acd002d007e0068011001a283400c89510c1a007c5b582f913b5007e4dd800f142a1b244ed400d80122ddc0008499003203541918027003e009400380b9128a22444a7894312aa01140d6800d1829007e5bb80010932007a013cb77093200641ee81bd0096019c0d382530f7a02b42be837703fa17da00fcbe5003e2b340da80190ae2)) (q (ReplayFast.packedGroup 3 0xc401c8009004200140008037034e009c3828baf0aa2143c012851b0a5a32641918443002d00ce019802a80770cf40084033839600ca007c00f1599002e007800a8073003c4a84037801e250a01ac00f129900ce00788fc8057003c49f4029801e2552013c00f11a100960078936803f003c4a24017801e251a00ac94b001f00a400a801f001e18340d5800d004e005c0aa802a802f10ac155400f8032003c17c80170025003e012800d16d6003a012c013002a0092015c019177900a600f81c50026069c006801700320be200bc0151342088c4d74015802e00ac00a800d001d005e00a800d003e071200ac0150026) (q (ReplayFast.packedGroup 2 0x40ef800b001a00dc0148023000e00d41b78003001d002e01180070939001600b80050016001c080800d006e00d430e847b01ee0054105801d003d003e016800f058a0f6c24240178026136c0aa800b020200240348461032a06fc0cc8139049a00ba005c005002610ec12f85b30065001600d81a70016) (ReplayFast.packedGroup 1 0x2600ac0008019182d00060018005132e000420883e3012a01340084003800a00ea000c0050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16512 : (runProg 6 (evenMask 217) (s16512,get4 s16512 0) p16512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h110 h124 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s16512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6163,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R (R Z7555 u24 24) u88 88),Z1141,Z1141⟩,(R u49 Z2545 49),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R Z244 u70 70),(R (R Z6734 u24 24) u88 88),(R Z244 u70 70),(R Z244 u70 70)⟩,(R (R Z1499 u95 95) u125 125),Z2965,(R (R Z5114 u90 90) u126 126)⟩,⟨⟨Z580,(R Z7048 u82 82),Z580,Z580⟩,(R Z1896 u38 38),Z3614,(R (R Z5336 u90 90) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7317 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2217,Z3875,(R (R Z5609 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6373 u24 24) u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1289,Z7583,Z1289,Z1289⟩,(R u49 Z2596 49),(R (R Z4951 u76 76) u126 126)⟩,⟨⟨(R u79 Z344 79),Z6787,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1515,(R u63 Z3128 63),(R (R Z5187 u112 112) u120 120)⟩,⟨⟨(R u79 Z657 79),(R Z7108 u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R u102 (R Z1976 u70 70) 102) u110 110),Z3661,(R (R Z5399 u106 106) u112 112)⟩,⟨⟨Z966,(R (R Z7491 u24 24) u88 88),Z966,Z966⟩,Z2300,(R (R Z4276 u36 36) u100 100),(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z6563,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1306,(R Z7723 u110 110),Z1306,Z1306⟩,(R u49 Z2706 49),(R (R (R Z4981 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z437 65),(R Z6835 u110 110),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1630 u24 24) u64 64),Z3357,(R Z5229 u90 90)⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z7204 u24 24) u82 82) u88 88),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,(R (R Z2052 u36 36) u38 38),Z3749,(R (R Z5510 u90 90) u96 96)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z7512 u24 24) u88 88),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R u63 (R u15 Z2411 15) 63),(R Z4680 u112 112),(R (R (R Z5782 u36 36) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6713 u70 70),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1405,(R u63 Z2814 63),(R Z5059 u90 90)⟩,⟨⟨Z485,(R (R (R Z6948 u24 24) u70 70) u88 88),Z485,Z485⟩,(R (R Z1762 u100 100) u106 106),Z3488,(R (R (R Z5274 u36 36) u100 100) u120 120)⟩,⟨⟨(R u15 Z760 15),(R (R Z7227 u82 82) u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2143,Z3817,(R (R (R Z5541 u90 90) u96 96) u126 126)⟩,⟨⟨Z1081,(R (R Z7532 u24 24) u88 88),Z1081,Z1081⟩,(R u113 Z2525 113),(R (R Z4852 u96 96) u106 106),(R Z6043 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6203 u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z7559 u24 24) u88 88),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u49 Z2549 49),(R Z4929 u76 76)⟩,⟨⟨(R Z271 u38 38),Z6740,(R Z271 u38 38),(R Z271 u38 38)⟩,Z1503,(R Z2988 u60 60),(R Z5137 u126 126)⟩,⟨⟨Z588,(R (R Z7084 u24 24) u88 88),Z588,Z588⟩,(R u102 Z1901 102),Z3618,(R Z5352 u96 96)⟩,⟨⟨Z887,(R (R Z7401 u24 24) u88 88),Z887,Z887⟩,(R (R Z2238 u111 111) u123 123),(R Z4058 u76 76),(R (R Z5634 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6399 u24 24) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1293,(R (R Z7648 u92 92) u110 110),Z1293,Z1293⟩,(R u113 Z2623 113),(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z377 u24 24),(R (R Z6796 u24 24) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1520,Z3195,(R (R Z5198 u36 36) u100 100)⟩,⟨⟨Z671,Z7118,Z671,Z671⟩,Z2002,Z3680,(R Z5418 u90 90)⟩,⟨⟨Z972,(R (R Z7499 u24 24) u88 88),Z972,Z972⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R (R Z5761 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6603,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,(R Z7755 u110 110),Z1345,Z1345⟩,(R u113 Z2733 113),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100)⟩,⟨⟨(R u65 Z447 65),(R Z6870 u110 110),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1678 1) 49),Z3395,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2104,Z3761,(R Z5516 u90 90)⟩,⟨⟨Z1025,(R (R Z7519 u24 24) u88 88),Z1025,Z1025⟩,Z2465,(R (R Z4747 u76 76) u112 112),(R (R Z5819 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z6719 u70 70) u92 92),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1418 u60 60),(R Z2880 u64 64),(R Z5072 u126 126)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z6954 u24 24) u70 70) u88 88),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,(R Z1789 u36 36),Z3495,(R Z5299 u112 112)⟩,⟨⟨(R u15 Z764 15),(R Z7243 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2147,Z3830,(R (R (R Z5546 u36 36) u90 90) u100 100)⟩,⟨⟨Z1085,(R (R Z7540 u24 24) u88 88),Z1085,Z1085⟩,(R u113 Z2530 113),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z6063 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6219 u82 82) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1273,(R (R (R Z7563 u24 24) u88 88) u110 110),Z1273,Z1273⟩,(R u113 Z2569 113),(R (R Z4938 u76 76) u90 90)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1507,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R Z5147 u96 96) u126 126)⟩,⟨⟨(R u15 Z621 15),(R (R Z7089 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1923,Z3633,(R (R Z5366 u96 96) u106 106)⟩,⟨⟨Z922,(R (R Z7408 u24 24) u88 88),Z922,Z922⟩,Z2243,(R Z4146 u96 96),(R (R Z5662 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6519 u110 110),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1297,(R (R Z7683 u92 92) u110 110),Z1297,Z1297⟩,(R Z2670 u36 36),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z6800 u24 24) u88 88),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z3201 u64 64),(R Z5204 u112 112)⟩,⟨⟨Z691,(R Z7159 u110 110),Z691,Z691⟩,(R (R Z2027 u111 111) u119 119),Z3701,(R (R Z5427 u90 90) u112 112)⟩,⟨⟨Z979,(R (R (R Z7503 u24 24) u88 88) u92 92),Z979,Z979⟩,Z2354,(R (R (R Z4514 u36 36) u96 96) u100 100),(R (R (R Z5768 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z7765 u110 110),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,Z2768,(R (R (R Z5015 u36 36) u76 76) u100 100)⟩,⟨⟨Z459,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z459,Z459⟩,(R u113 (R u65 Z1704 65) 113),Z3418,(R (R (R Z5258 u36 36) u96 96) u100 100)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2133 u106 106),Z3765,(R (R (R Z5522 u36 36) u90 90) u100 100)⟩,⟨⟨Z1057,(R (R Z7523 u24 24) u88 88),Z1057,Z1057⟩,(R u49 Z2509 49),(R Z4765 u120 120),(R (R Z5842 u106 106) u126 126)⟩⟩,⟨⟨⟨Z194,(R Z6723 u70 70),Z194,Z194⟩,Z1471,(R (R Z2885 u24 24) u64 64),(R Z5088 u90 90)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1813 u100 100),Z3524,Z5314⟩,⟨⟨(R u15 Z768 15),(R Z7256 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2151,Z3847,(R (R Z5559 u90 90) u106 106)⟩,⟨⟨Z1095,(R (R Z7546 u24 24) u88 88),Z1095,Z1095⟩,(R u113 Z2536 113),(R (R Z4888 u106 106) u126 126),(R Z6079 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6335 u110 110),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1282 u90 90),(R Z7567 u92 92),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2575 113),(R Z4944 u76 76)⟩,⟨⟨(R u79 Z335 79),(R Z6763 u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1511,(R u124 Z3111 124),(R (R (R Z5156 u36 36) u100 100) u126 126)⟩,⟨⟨(R u79 Z646 79),(R (R Z7093 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u102 Z1962 102),Z3641,(R (R (R Z5378 u36 36) u100 100) u112 112)⟩,⟨⟨Z951,(R Z7423 u92 92),Z951,Z951⟩,(R (R Z2263 u36 36) u60 60),Z4262,(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1302,Z7696,Z1302,Z1302⟩,(R u124 Z2682 124),(R (R Z4974 u76 76) u90 90)⟩,⟨⟨(R u1 Z414 1),(R (R Z6804 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u63 (R u15 Z1573 15) 63),Z3320,(R Z5223 u90 90)⟩,⟨⟨Z709,(R (R (R Z7188 u24 24) u82 82) u88 88),Z709,Z709⟩,Z2038,Z3742,(R (R (R Z5466 u36 36) u100 100) u106 106)⟩,⟨⟨Z986,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),Z986,Z986⟩,Z2364,(R (R Z4568 u36 36) u100 100),(R (R (R (R Z5773 u36 36) u100 100) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6643,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1397,(R Z7839 u110 110),Z1397,Z1397⟩,(R Z2779 u38 38),(R (R Z5037 u76 76) u106 106)⟩,⟨⟨Z478,(R (R (R Z6932 u24 24) u70 70) u88 88),Z478,Z478⟩,(R (R Z1734 u36 36) u38 38),Z3451,(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z7216 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2138,Z3810,(R (R (R Z5535 u90 90) u96 96) u106 106)⟩,⟨⟨Z1072,(R (R (R Z7527 u24 24) u88 88) u110 110),Z1072,Z1072⟩,(R u49 Z2515 49),(R (R Z4815 u90 90) u96 96),Z6003⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6728 u70 70),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1494 u95 95),(R u49 Z2932 49),(R (R (R Z5105 u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z6998 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1871,Z3591,(R Z5328 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2155,Z3861,(R (R (R Z5581 u90 90) u112 112) u120 120)⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z7550 u24 24) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,Z2541,(R (R Z4907 u76 76) u90 90),Z6131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1153 u24 24),(R (R Z7556 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2546 49),(R Z4921 u76 76)⟩,⟨⟨Z261,(R Z6736 u92 92),Z261,Z261⟩,Z1500,Z2984,(R Z5120 u106 106)⟩,⟨⟨Z581,(R (R Z7068 u24 24) u88 88),Z581,Z581⟩,Z1897,Z3615,(R (R Z5339 u90 90) u126 126)⟩,⟨⟨Z875,(R (R Z7318 u24 24) u88 88),Z875,Z875⟩,Z2219,Z3880,(R (R (R Z5610 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6375 u24 24) u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1290,Z7587,Z1290,Z1290⟩,(R u49 Z2597 49),(R (R Z4952 u76 76) u90 90)⟩,⟨⟨(R u79 Z346 79),(R Z6789 u110 110),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1516,Z3183,(R Z5194 u90 90)⟩,⟨⟨(R u79 Z658 79),(R Z7111 u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1977,Z3663,(R (R Z5400 u106 106) u120 120)⟩,⟨⟨Z967,(R (R Z7493 u24 24) u88 88),Z967,Z967⟩,Z2318,(R Z4302 u120 120),(R (R (R Z5734 u96 96) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6571,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1308,Z7726,Z1308,Z1308⟩,(R u49 Z2707 49),(R Z4983 u76 76)⟩,⟨⟨(R u65 Z440 65),Z6857,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1631 u24 24) u64 64),Z3375,(R Z5230 u90 90)⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,(R u102 Z2060 102),Z3756,(R (R (R Z5511 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z7515 u24 24) u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u63 (R u15 Z2417 15) 63),(R (R Z4737 u76 76) u90 90),(R (R (R (R Z5783 u36 36) u100 100) u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6714 u70 70) u82 82),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1406,(R u63 Z2815 63),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z6949 u24 24) u70 70) u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R Z1786 u36 36),Z3489,(R (R (R Z5276 u36 36) u100 100) u126 126)⟩,⟨⟨(R u15 Z761 15),(R (R Z7231 u82 82) u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2144,Z3823,(R (R (R Z5543 u36 36) u90 90) u100 100)⟩,⟨⟨Z1082,(R (R (R Z7535 u24 24) u88 88) u110 110),Z1082,Z1082⟩,(R u113 Z2526 113),(R (R Z4855 u96 96) u112 112),(R (R (R Z6047 u24 24) u70 70) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6207 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z7560 u24 24) u88 88),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u49 Z2550 49),(R (R Z4930 u76 76) u106 106)⟩,⟨⟨(R Z272 u38 38),Z6741,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1504,(R Z2989 u60 60),(R (R (R Z5138 u36 36) u96 96) u100 100)⟩,⟨⟨Z589,(R (R Z7085 u24 24) u88 88),Z589,Z589⟩,(R u102 Z1905 102),Z3619,(R (R Z5353 u36 36) u100 100)⟩,⟨⟨Z888,(R (R Z7404 u24 24) u88 88),Z888,Z888⟩,(R (R Z2240 u111 111) u123 123),(R Z4060 u76 76),(R (R Z5637 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6423,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1294,(R Z7651 u92 92),Z1294,Z1294⟩,(R u113 Z2624 113),(R Z4958 u76 76)⟩,⟨⟨(R Z378 u24 24),(R (R Z6797 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1534,Z3196,(R Z5201 u106 106)⟩,⟨⟨Z688,Z7123,Z688,Z688⟩,Z2004,Z3686,(R (R Z5420 u90 90) u96 96)⟩,⟨⟨Z973,(R (R Z7500 u24 24) u88 88),Z973,Z973⟩,Z2349,(R Z4466 u126 126),(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6607,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,Z7758,Z1356,Z1356⟩,(R u113 Z2745 113),(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨⟨(R u65 Z449 65),(R (R Z6884 u70 70) u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u49 (R u1 Z1679 1) 49),Z3397,Z5239⟩,⟨⟨(R u15 Z739 15),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u15 Z739 15),(R u15 Z739 15)⟩,Z2108,Z3762,(R (R Z5517 u90 90) u112 112)⟩,⟨⟨Z1048,(R (R Z7520 u24 24) u88 88),Z1048,Z1048⟩,(R Z2477 u64 64),Z4760,(R (R Z5834 u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6720 u70 70),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1447,(R (R Z2881 u24 24) u64 64),(R Z5074 u90 90)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1791,Z3496,(R Z5303 u112 112)⟩,⟨⟨(R u15 Z765 15),(R (R Z7244 u82 82) u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2148,Z3831,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112)⟩,⟨⟨Z1086,(R (R Z7541 u24 24) u88 88),Z1086,Z1086⟩,(R u113 Z2531 113),(R (R (R Z4865 u36 36) u100 100) u120 120),(R Z6067 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6255,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1274,(R (R Z7564 u24 24) u88 88),Z1274,Z1274⟩,(R u113 Z2570 113),(R Z4939 u76 76)⟩,⟨⟨(R u79 Z328 79),(R Z6751 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1508,(R u63 Z3037 63),(R (R (R Z5150 u36 36) u100 100) u106 106)⟩,⟨⟨(R u15 Z622 15),(R (R Z7090 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u102 Z1951 102),Z3635,(R (R Z5372 u96 96) u126 126)⟩,⟨⟨Z941,(R (R Z7409 u24 24) u88 88),Z941,Z941⟩,Z2246,(R Z4186 u126 126),(R (R (R Z5668 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6535,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1298,(R (R Z7684 u92 92) u110 110),Z1298,Z1298⟩,(R (R Z2671 u36 36) u60 60),(R (R Z4971 u76 76) u90 90)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z6801 u24 24) u88 88),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R u63 Z3247 63) u64 64),(R Z5207 u126 126)⟩,⟨⟨Z694,(R Z7163 u110 110),Z694,Z694⟩,(R (R Z2028 u111 111) u119 119),Z3703,Z5435⟩,⟨⟨Z980,(R (R (R Z7504 u24 24) u88 88) u92 92),Z980,Z980⟩,Z2358,(R (R (R Z4516 u36 36) u96 96) u100 100),(R (R (R Z5769 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6631,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z7767,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,(R Z2776 u38 38),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112)⟩,⟨⟨Z471,(R (R (R Z6905 u70 70) u82 82) u92 92),Z471,Z471⟩,(R u113 (R u65 Z1705 65) 113),Z3420,(R Z5260 u96 96)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2134 u106 106),Z3793,(R (R Z5528 u90 90) u112 112)⟩,⟨⟨Z1058,(R (R Z7524 u24 24) u88 88),Z1058,Z1058⟩,(R u49 Z2510 49),(R (R Z4774 u36 36) u100 100),(R (R (R Z5870 u112 112) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6724 u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1478,Z2912,(R Z5102 u90 90)⟩,⟨⟨(R u15 Z519 15),(R (R Z6980 u70 70) u92 92),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1814 u100 100),Z3536,(R (R Z5317 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),(R Z7277 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2152,Z3848,(R (R (R Z5568 u90 90) u106 106) u112 112)⟩,⟨⟨Z1096,(R (R Z7547 u24 24) u88 88),Z1096,Z1096⟩,(R u113 Z2537 113),(R (R Z4900 u112 112) u126 126),(R (R Z6087 u70 70) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1285 u90 90),(R Z7571 u92 92),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R Z2593 u82 82),(R (R Z4945 u76 76) u106 106)⟩,⟨⟨(R u79 Z340 79),(R (R Z6765 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1512,(R u128 (R u124 Z3114 124) 128),(R Z5168 u112 112)⟩,⟨⟨(R u79 Z647 79),(R (R Z7094 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R u102 (R Z1972 u70 70) 102) u110 110),Z3642,(R (R (R Z5379 u36 36) u100 100) u120 120)⟩,⟨⟨Z952,(R Z7440 u110 110),Z952,Z952⟩,(R (R Z2266 u36 36) u60 60),Z4266,(R (R (R Z5711 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6551,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1303,(R Z7701 u110 110),Z1303,Z1303⟩,(R u124 Z2688 124),(R (R (R Z4975 u76 76) u90 90) u112 112)⟩,⟨⟨(R u1 Z415 1),(R (R Z6805 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1627 u24 24),Z3324,(R (R Z5224 u90 90) u96 96)⟩,⟨⟨(R Z718 u70 70),(R (R Z7198 u82 82) u110 110),(R Z718 u70 70),(R Z718 u70 70)⟩,Z2039,Z3745,(R (R (R Z5469 u36 36) u100 100) u112 112)⟩,⟨⟨Z990,(R (R (R Z7509 u24 24) u88 88) u92 92),Z990,Z990⟩,Z2367,(R (R (R Z4574 u36 36) u100 100) u112 112),(R (R (R Z5775 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨Z139,Z6647,Z139,Z139⟩,⟨Z1399,(R Z7845 u110 110),Z1399,Z1399⟩,(R u102 Z2789 102),(R (R (R Z5038 u76 76) u106 106) u112 112)⟩,⟨⟨Z482,(R (R Z6942 u70 70) u110 110),Z482,Z482⟩,(R (R Z1735 u36 36) u38 38),Z3452,(R (R (R Z5270 u36 36) u100 100) u106 106)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z7220 u82 82),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2139,Z3811,(R (R Z5536 u90 90) u96 96)⟩,⟨⟨Z1074,(R (R Z7528 u24 24) u88 88),Z1074,Z1074⟩,(R u49 Z2518 49),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z6015 u110 110)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6730 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1495 u95 95) u125 125),(R u113 Z2946 113),(R (R Z5108 u90 90) u106 106)⟩,⟨⟨(R u79 Z556 79),(R (R Z7027 u70 70) u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1892 u38 38),Z3595,(R (R Z5329 u90 90) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7309 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2156,Z3866,(R (R (R Z5583 u90 90) u112 112) u126 126)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R (R Z7551 u24 24) u88 88),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,(R u49 Z2542 49),(R (R Z4910 u76 76) u96 96),Z6139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6195 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z7557 u24 24) u88 88) u110 110),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u49 Z2547 49),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R Z269 u38 38),Z6737,(R Z269 u38 38),(R Z269 u38 38)⟩,Z1501,(R Z2986 u60 60),(R Z5127 u96 96)⟩,⟨⟨Z585,(R (R Z7082 u24 24) u88 88),Z585,Z585⟩,(R u102 Z1899 102),Z3616,(R Z5341 u96 96)⟩,⟨⟨Z885,(R (R (R Z7399 u24 24) u88 88) u92 92),Z885,Z885⟩,Z2224,Z3881,(R (R (R Z5613 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z6387 u24 24) u88 88) u110 110),Z35,Z35⟩,⟨Z1291,(R Z7642 u92 92),Z1291,Z1291⟩,(R u49 Z2598 49),(R Z4953 u76 76)⟩,⟨⟨Z353,(R (R Z6793 u24 24) u88 88),Z353,Z353⟩,Z1517,Z3186,Z5195⟩,⟨⟨(R u79 Z659 79),(R (R Z7114 u92 92) u110 110),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1978,Z3666,(R (R Z5402 u106 106) u126 126)⟩,⟨⟨Z969,(R (R Z7494 u24 24) u88 88),Z969,Z969⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z4310 u126 126),(R (R (R Z5737 u96 96) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R Z7727 u110 110),Z1341,Z1341⟩,(R u49 Z2719 49),(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u65 Z441 65),(R Z6859 u110 110),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1669 1) 49),Z3378,(R (R Z5231 u90 90) u112 112)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3759,(R (R Z5514 u90 90) u106 106)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z7517 u24 24) u88 88),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R u63 (R u15 Z2420 15) 63),(R (R Z4740 u76 76) u96 96),(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126)⟩⟩,⟨⟨⟨Z173,(R (R (R Z6717 u24 24) u70 70) u88 88),Z173,Z173⟩,Z1408,(R u63 Z2826 63),Z5068⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z6951 u24 24) u70 70) u88 88),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R Z1787 u36 36),Z3491,(R Z5292 u106 106)⟩,⟨⟨(R u15 Z762 15),(R (R Z7236 u82 82) u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2145,Z3826,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106)⟩,⟨⟨Z1083,(R (R Z7537 u24 24) u88 88),Z1083,Z1083⟩,(R u113 Z2527 113),(R (R Z4860 u36 36) u100 100),(R Z6051 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6211 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1259,(R (R (R Z7561 u24 24) u88 88) u110 110),Z1259,Z1259⟩,(R u49 Z2551 49),(R Z4931 u76 76)⟩,⟨⟨(R Z273 u38 38),Z6742,(R Z273 u38 38),(R Z273 u38 38)⟩,Z1505,Z2990,(R (R Z5141 u96 96) u106 106)⟩,⟨⟨Z590,(R (R Z7087 u24 24) u88 88),Z590,Z590⟩,(R u102 Z1906 102),Z3620,(R Z5362 u126 126)⟩,⟨⟨Z889,(R (R Z7406 u24 24) u88 88),Z889,Z889⟩,(R (R Z2241 u111 111) u123 123),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R (R Z5653 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6435 u110 110),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1295,(R Z7665 u92 92),Z1295,Z1295⟩,(R u113 Z2636 113),(R (R Z4962 u76 76) u112 112)⟩,⟨⟨Z386,(R (R Z6798 u24 24) u88 88),Z386,Z386⟩,(R (R Z1547 u90 90) u96 96),Z3197,Z5202⟩,⟨⟨Z689,Z7127,Z689,Z689⟩,Z2010,Z3691,(R (R (R Z5421 u36 36) u90 90) u100 100)⟩,⟨⟨Z974,(R (R (R Z7501 u24 24) u88 88) u92 92),Z974,Z974⟩,Z2351,(R Z4470 u96 96),(R (R (R Z5764 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6611,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1381,(R Z7759 u110 110),Z1381,Z1381⟩,(R (R Z2750 u119 119) u125 125),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3412,(R Z5240 u106 106)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2125,Z3763,(R (R Z5520 u90 90) u126 126)⟩,⟨⟨Z1051,(R (R Z7521 u24 24) u88 88),Z1051,Z1051⟩,(R Z2478 u64 64),(R Z4761 u106 106),(R (R Z5836 u120 120) u126 126)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6721 u70 70),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1464,(R (R Z2883 u24 24) u64 64),(R (R Z5078 u36 36) u100 100)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z6956 u24 24) u70 70) u88 88),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,Z1808,Z3498,(R Z5306 u126 126)⟩,⟨⟨(R u15 Z766 15),(R Z7247 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2149,Z3832,(R (R (R (R Z5548 u36 36) u90 90) u100 100) u120 120)⟩,⟨⟨Z1093,(R (R (R Z7542 u24 24) u88 88) u110 110),Z1093,Z1093⟩,(R u113 Z2533 113),(R (R (R Z4867 u36 36) u100 100) u126 126),(R Z6071 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6263,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1277,(R (R Z7565 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2572 113),(R (R Z4941 u76 76) u96 96)⟩,⟨⟨(R u79 Z331 79),(R (R Z6752 u82 82) u92 92),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1509,(R u128 (R u124 Z3108 124) 128),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u15 Z631 15),(R u15 Z631 15)⟩,(R u102 Z1953 102),Z3637,(R (R (R Z5375 u36 36) u100 100) u106 106)⟩,⟨⟨Z948,(R (R Z7410 u24 24) u88 88),Z948,Z948⟩,Z2249,Z4190,(R (R Z5704 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1299,Z7692,Z1299,Z1299⟩,(R (R Z2672 u36 36) u60 60),(R (R (R Z4972 u76 76) u90 90) u106 106)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z6802 u24 24) u88 88) u110 110),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R u63 (R u15 Z1563 15) 63),Z3317,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨Z695,(R Z7169 u110 110),Z695,Z695⟩,(R (R Z2029 u111 111) u119 119),Z3726,(R (R (R Z5454 u36 36) u96 96) u100 100)⟩,⟨⟨Z984,(R (R (R Z7505 u24 24) u88 88) u92 92),Z984,Z984⟩,Z2360,(R (R Z4550 u96 96) u126 126),(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z7833 u110 110),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R Z2777 u38 38),(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120)⟩,⟨⟨Z472,(R (R Z6907 u70 70) u82 82),Z472,Z472⟩,Z1712,Z3434,(R (R Z5261 u96 96) u106 106)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2135,Z3794,(R (R Z5531 u90 90) u126 126)⟩,⟨⟨Z1063,(R (R Z7525 u24 24) u88 88),Z1063,Z1063⟩,(R u49 Z2511 49),(R (R Z4789 u36 36) u100 100),Z5991⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6725 u70 70),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1481,(R u49 Z2920 49),(R Z5103 u90 90)⟩,⟨⟨(R u79 Z550 79),(R Z6987 u70 70),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1815 u100 100),Z3553,(R Z5323 u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7291 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2153,Z3849,(R (R (R Z5571 u90 90) u106 106) u126 126)⟩,⟨⟨Z1111,(R (R (R Z7548 u24 24) u88 88) u110 110),Z1111,Z1111⟩,(R u113 Z2538 113),(R (R Z4902 u120 120) u126 126),(R Z6091 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6359 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1286 u90 90),(R Z7573 u92 92),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2594,(R Z4946 u76 76)⟩,⟨⟨(R u79 Z341 79),Z6780,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1513,(R u124 (R (R Z3121 u92 92) u123 123) 124),(R Z5169 u120 120)⟩,⟨⟨(R u79 Z648 79),Z7100,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u102 (R Z1974 u70 70) 102) u110 110),Z3644,(R (R (R Z5381 u36 36) u100 100) u126 126)⟩,⟨⟨Z961,(R (R (R Z7489 u24 24) u88 88) u92 92),Z961,Z961⟩,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R Z4270 u96 96),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6555 u110 110),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z7707,Z1304,Z1304⟩,(R (R Z2696 u100 100) u120 120),(R (R (R Z4976 u76 76) u90 90) u120 120)⟩,⟨⟨(R u1 Z426 1),Z6811,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1628 u24 24) u64 64),Z3351,(R (R (R Z5225 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,Z2040,Z3746,(R Z5484 u112 112)⟩,⟨⟨Z1006,(R (R (R Z7510 u24 24) u88 88) u92 92),Z1006,Z1006⟩,(R Z2369 u38 38),(R (R (R Z4576 u36 36) u100 100) u112 112),(R (R (R Z5776 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z6659 u110 110),Z141,Z141⟩,Z1400,(R u102 Z2798 102),(R (R (R Z5041 u76 76) u106 106) u126 126)⟩,⟨⟨Z483,(R (R (R Z6946 u24 24) u70 70) u88 88),Z483,Z483⟩,(R Z1736 u36 36),Z3456,(R (R Z5272 u36 36) u100 100)⟩,⟨⟨Z758,(R Z7222 u82 82),Z758,Z758⟩,Z2141,Z3813,(R (R Z5537 u90 90) u96 96)⟩,⟨⟨Z1075,(R (R Z7529 u24 24) u88 88),Z1075,Z1075⟩,(R u49 Z2522 49),(R (R Z4828 u36 36) u100 100),(R Z6031 u70 70)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6731 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1496 u95 95) u125 125),(R u113 Z2947 113),(R (R Z5111 u90 90) u112 112)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1893 u38 38),Z3596,(R (R (R Z5330 u36 36) u90 90) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7310 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2189,Z3868,(R (R (R Z5598 u36 36) u96 96) u100 100)⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z7553 u24 24) u88 88) u110 110),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R u49 Z2543 49),(R (R (R Z4911 u36 36) u76 76) u100 100),Z6143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6199 u82 82),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z7558 u24 24) u88 88),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u49 Z2548 49),(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z270 u38 38),Z6739,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1502,(R Z2987 u60 60),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨Z586,(R (R (R Z7083 u24 24) u88 88) u92 92),Z586,Z586⟩,(R u102 Z1900 102),Z3617,(R Z5351 u126 126)⟩,⟨⟨Z886,(R (R Z7400 u24 24) u88 88),Z886,Z886⟩,(R (R Z2236 u111 111) u123 123),Z3885,(R (R (R Z5614 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6395 u24 24) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1292,(R Z7645 u92 92),Z1292,Z1292⟩,(R u49 Z2610 49),(R (R Z4955 u76 76) u96 96)⟩,⟨⟨Z366,(R (R (R Z6794 u24 24) u88 88) u92 92),Z366,Z366⟩,Z1518,Z3194,(R Z5197 u96 96)⟩,⟨⟨(R u79 Z660 79),(R Z7117 u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2001,Z3670,(R Z5404 u112 112)⟩,⟨⟨Z970,(R (R Z7498 u24 24) u88 88),Z970,Z970⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z4330 u36 36) u100 100),(R (R (R Z5749 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6587 u110 110),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1343,Z7754,Z1343,Z1343⟩,(R u113 Z2732 113),(R (R Z4990 u76 76) u126 126)⟩,⟨⟨(R u65 Z446 65),(R Z6865 u110 110),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1675 1) 49),Z3380,(R (R Z5234 u90 90) u126 126)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2099,Z3760,(R Z5515 u90 90)⟩,⟨⟨Z1023,(R (R (R Z7518 u24 24) u88 88) u110 110),Z1023,Z1023⟩,(R u63 (R u15 Z2421 15) 63),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R (R (R Z5787 u36 36) u100 100) u120 120) u126 126)⟩⟩,⟨⟨⟨Z179,(R Z6718 u70 70),Z179,Z179⟩,Z1411,Z2871,(R Z5069 u112 112)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z6952 u24 24) u70 70) u88 88),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,(R Z1788 u36 36),Z3493,(R (R Z5294 u106 106) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R Z7237 u82 82) u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2146,Z3829,(R (R (R Z5545 u36 36) u90 90) u100 100)⟩,⟨⟨Z1084,(R (R Z7539 u24 24) u88 88),Z1084,Z1084⟩,(R u113 Z2529 113),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z6059 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6215 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1260,(R (R (R Z7562 u24 24) u88 88) u110 110),Z1260,Z1260⟩,(R u113 Z2568 113),(R (R Z4933 u76 76) u112 112)⟩,⟨⟨(R u15 Z309 15),(R Z6744 u110 110),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1506,(R Z2991 u60 60),(R (R Z5144 u96 96) u112 112)⟩,⟨⟨Z591,(R (R Z7088 u24 24) u88 88),Z591,Z591⟩,Z1911,Z3632,(R (R (R Z5363 u36 36) u96 96) u100 100)⟩,⟨⟨Z917,(R (R (R Z7407 u24 24) u88 88) u110 110),Z917,Z917⟩,Z2242,(R (R Z4106 u76 76) u112 112),(R (R Z5659 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6507,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1296,(R Z7672 u92 92),Z1296,Z1296⟩,Z2647,(R (R (R Z4968 u76 76) u90 90) u96 96)⟩,⟨⟨Z397,(R (R Z6799 u24 24) u88 88),Z397,Z397⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z3198 u64 64),Z5203⟩,⟨⟨Z690,Z7157,Z690,Z690⟩,(R (R Z2024 u111 111) u119 119),Z3697,(R Z5426 u90 90)⟩,⟨⟨Z978,(R (R (R Z7502 u24 24) u88 88) u92 92),Z978,Z978⟩,Z2352,(R Z4510 u126 126),(R (R (R Z5765 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6615 u110 110),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z7762,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,Z2753,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106)⟩,⟨⟨(R u65 Z452 65),(R Z6896 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3417,(R Z5243 u112 112)⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2128,Z3764,(R (R Z5521 u90 90) u96 96)⟩,⟨⟨Z1052,(R (R Z7522 u24 24) u88 88),Z1052,Z1052⟩,(R Z2479 u64 64),(R Z4764 u112 112),(R Z5838 u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6722 u70 70),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1470,(R (R Z2884 u24 24) u64 64),(R Z5081 u106 106)⟩,⟨⟨Z512,(R (R (R Z6957 u24 24) u70 70) u88 88),Z512,Z512⟩,(R Z1812 u100 100),Z3517,(R (R Z5309 u112 112) u126 126)⟩,⟨⟨(R u15 Z767 15),(R Z7254 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2150,Z3842,(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126)⟩,⟨⟨Z1094,(R (R Z7545 u24 24) u88 88),Z1094,Z1094⟩,(R u113 Z2534 113),(R Z4882 u126 126),(R Z6075 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6323,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1280,(R (R Z7566 u24 24) u88 88),Z1280,Z1280⟩,(R u113 Z2573 113),(R (R (R Z4942 u36 36) u76 76) u100 100)⟩,⟨⟨(R u79 Z334 79),(R Z6754 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1510,(R u128 (R u124 Z3109 124) 128),(R (R (R Z5153 u36 36) u100 100) u112 112)⟩,⟨⟨(R u79 Z645 79),(R (R Z7092 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u102 Z1956 102),Z3639,(R (R Z5377 u36 36) u100 100)⟩,⟨⟨Z949,Z7412,Z949,Z949⟩,Z2255,(R (R Z4214 u36 36) u100 100),(R (R (R Z5709 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6543,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1301,(R Z7693 u110 110),Z1301,Z1301⟩,(R (R Z2673 u36 36) u60 60),(R (R Z4973 u76 76) u90 90)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z6803 u24 24) u88 88),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,(R u63 (R u15 Z1569 15) 63),Z3318,(R Z5222 u90 90)⟩,⟨⟨Z703,(R (R (R Z7174 u24 24) u82 82) u88 88),Z703,Z703⟩,Z2030,Z3733,(R Z5456 u96 96)⟩,⟨⟨Z985,(R (R (R Z7507 u24 24) u88 88) u92 92),Z985,Z985⟩,Z2361,(R (R (R Z4564 u36 36) u100 100) u106 106),(R (R (R (R Z5771 u36 36) u100 100) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6639 u110 110),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,Z7836,Z1395,Z1395⟩,(R Z2778 u38 38),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126)⟩,⟨⟨Z475,(R (R (R Z6913 u70 70) u82 82) u110 110),Z475,Z475⟩,(R (R Z1733 u36 36) u38 38),Z3437,(R (R Z5264 u96 96) u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R Z7215 u82 82) u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2137,Z3799,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100)⟩,⟨⟨Z1071,(R (R Z7526 u24 24) u88 88),Z1071,Z1071⟩,(R u49 Z2514 49),(R Z4813 u90 90),Z5999⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6727 u70 70) u110 110),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1490,(R u49 Z2921 49),(R (R Z5104 u90 90) u96 96)⟩,⟨⟨(R u79 Z551 79),(R (R Z6988 u70 70) u110 110),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1817,Z3585,(R Z5327 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7296,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2154,Z3854,(R (R Z5578 u90 90) u120 120)⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z7549 u24 24) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u113 Z2540 113),(R Z4905 u76 76),(R Z6103 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6363 u24 24) u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1287,(R Z7577 u92 92),Z1287,Z1287⟩,(R u49 Z2595 49),(R (R Z4948 u76 76) u112 112)⟩,⟨⟨(R u79 Z343 79),Z6785,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1514,(R u63 Z3127 63),(R (R Z5177 u106 106) u126 126)⟩,⟨⟨(R u79 Z656 79),Z7102,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R u102 (R Z1975 u70 70) 102) u110 110),Z3649,(R Z5397 u106 106)⟩,⟨⟨Z965,(R (R Z7490 u24 24) u88 88),Z965,Z965⟩,Z2295,(R (R Z4274 u36 36) u100 100),(R (R (R (R Z5714 u36 36) u96 96) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1305,Z7718,Z1305,Z1305⟩,Z2700,(R (R (R Z4978 u76 76) u90 90) u126 126)⟩,⟨⟨(R u65 Z434 65),(R Z6828 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1629 u64 64),Z3352,(R (R Z5228 u90 90) u106 106)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,Z2050,Z3747,(R Z5509 u90 90)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z7511 u24 24) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,(R Z2370 u38 38),(R (R (R Z4578 u36 36) u100 100) u120 120),(R (R (R Z5779 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z6675 u110 110),Z158,Z158⟩,Z1402,(R (R Z2801 u120 120) u126 126),(R (R (R Z5051 u76 76) u112 112) u120 120)⟩,⟨⟨Z484,(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),Z484,Z484⟩,(R Z1737 u38 38),Z3465,(R (R (R Z5273 u36 36) u100 100) u112 112)⟩,⟨⟨(R u15 Z759 15),(R Z7226 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2142,Z3814,(R (R (R Z5538 u90 90) u96 96) u112 112)⟩,⟨⟨Z1076,(R (R Z7530 u24 24) u88 88),Z1076,Z1076⟩,(R u49 Z2524 49),(R (R (R Z4849 u36 36) u96 96) u100 100),(R (R Z6035 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6733,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1497 u95 95) u125 125),(R u113 Z2958 113),(R (R Z5112 u90 90) u120 120)⟩,⟨⟨Z579,(R Z7046 u82 82),Z579,Z579⟩,(R Z1894 u38 38),Z3613,(R (R Z5333 u90 90) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7313 u24 24) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2191,Z3874,(R (R Z5601 u96 96) u106 106)⟩,⟨⟨Z1129,(R (R Z7554 u24 24) u88 88),Z1129,Z1129⟩,(R u49 Z2544 49),(R (R Z4914 u76 76) u106 106),(R Z6155 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16512 ok16512)
