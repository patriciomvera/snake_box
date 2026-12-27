import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s27624 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 89619862323216) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 1080958476085461020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 14496292952) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 7748434245155675324458) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 927836092177694764) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 9298239969427482083368) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 1062972121699680338) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 134154915053656) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 1135009371618508858) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1080959576134516782) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 990866690986868744) (lf 8121098345) (lf 8121098345)) (node (lf 3359023) (lf 945863679390908484) (lf 3359023) (lf 3359023))) (node (node (lf 31338833158153) (lf 6420223621556246741008) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906414733) (lf 122604673957896) (lf 15906414733) (lf 15906414733)) (node (lf 16040714415) (lf 882806686598234148) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 105564055535644) (lf 2617434119) (lf 2617434119)) (node (lf 7852204069) (lf 1008923970718318620) (lf 7852204069) (lf 7852204069)) (node (lf 1777879) (lf 1062972119552196658) (lf 1777879) (lf 1777879)) (node (lf 16846250203) (lf 11946033202) (lf 16846250203) (lf 16846250203))) (node (node (lf 79724190736521) (lf 837765199141748782) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124077) (lf 9297996777246626889772) (lf 4094124077) (lf 4094124077)) (node (lf 1990887) (lf 882780298319003656) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 9002857882564526833714) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 107215269593152) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 8265105220901695832128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 765688907835981836) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 9002983994349209714758) (lf 3522875) (lf 3522875))) (node (node (lf 58827831894059) (lf 9297933711458680799248) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 1004418175020449804) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 1062957271447273508) (lf 140753663541480) (lf 140753663541480)) (lf 3449251))) (node (node (node (lf 11342520455) (lf 774711505823563816) (lf 11342520455) (lf 11342520455)) (node (lf 101717107859607) (lf 8043555127638289121320) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 990899676335603775) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 107764756545596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187757) (lf 8855446056262632734764) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 120955406614536) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8560199078488010473528) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 1080981569252753494) (lf 15100813457) (lf 15100813457)) (node (lf 7047159877) (lf 8855446074954330406990) (lf 7047159877) (lf 7047159877)) (node (lf 13429788193594314407980) (lf 11140382756) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244363)) (node (node (lf 24741897609229) (lf 864770301345923088) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 129757338239012) (lf 14698602707) (lf 14698602707)) (node (lf 16846315699) (lf 97867675353126) (lf 16846315699) (lf 16846315699)) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 1008913530189774888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543145) (lf 8265006128515753967656) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1098987173548294214) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 118760544075846) (lf 1056887) (lf 1056887))) (node (node (lf 972878685320429704) (lf 1135007172595253302) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564847) (lf 8043645202929371578414) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 8560136001704948105224) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 9002902924058358759484) (lf 3522847) (lf 3522847))) (node (node (lf 96218610196615) (lf 1135030262339436640) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 1135026961187274842) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 13288128548) (lf 16980484269) (lf 16980484269)) (lf 3244381)) (node (node (lf 129753983303820) (lf 1134986279257047056) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810649) (lf 14966734898) (lf 1810649) (lf 1810649)) (node (lf 7986798647) (lf 8560136018197622521894) (lf 7986798647) (lf 7986798647)) (lf 819744752043212816)))) (node (node (node (node (lf 1597575) (lf 92369915805724) (lf 1597575) (lf 1597575)) (node (lf 102266796662946) (lf 1008901980485435420) (lf 102266796662946) (lf 102266796662946)) (node (lf 118211661586583) (lf 15570821224) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 8707709972986590625834) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 981879287706239020) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393243) (lf 783720901215895596) (lf 138001394393243) (lf 138001394393243)) (node (lf 1013431976714764448) (lf 1062968266563772504) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445859000902036996286) (lf 129757942218856) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 963875884313002048) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 864791192066850870) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 8707836055084459556872) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522863) (lf 8117513256112264724548) (lf 3522863) (lf 3522863))) (node (node (lf 10920940896786378440712) (lf 7895963147455695224848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129755929673868) (lf 1004421473286946824) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991999184976) (lf 990893079265738788) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393))) (node (node (node (lf 11208302727) (lf 117658683621404) (lf 11208302727) (lf 11208302727)) (node (lf 1387172460931514404) (lf 1080987063388209180) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 51133398278219) (lf 1004413779926663224) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 129754318340146) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170764) (lf 927837191689322542) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723570860077) (lf 864785694508711980) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1044909887320260616) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 8117477217419641045042) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 981897979403911246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973270597) (lf 8855446067257749012544) (lf 5973270597) (lf 5973270597)) (node (lf 15906726059) (lf 103363488743436) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 990902974870585418) (lf 3440961) (lf 3440961))) (node (node (lf 96218878664843) (lf 7895990169053459496976) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 122606955348004) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 1044943972181000228) (lf 7852679251) (lf 7852679251)) (lf 3187075))) (node (node (node (lf 5033271307) (lf 837761900606865448) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 9297933724652820332584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1099000917779185732) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 120958896275516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416376969) (lf 927841589735833654) (lf 12416376969) (lf 12416376969)) (node (lf 105565801365676) (lf 9298239971626505338924) (lf 105565801365676) (lf 105565801365676)) (node (lf 15906709733) (lf 7231925392399170682888) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 1098979471933440056) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 5973352457) (lf 9298239990318203011150) (lf 5973352457) (lf 5973352457)) (node (lf 16175177963) (lf 1098969576328445988) (lf 16175177963) (lf 16175177963)) (lf 3408207)) (node (node (lf 59926403964941) (lf 8855364976076177129488) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970954113218) (lf 1004410480183771174) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131123) (lf 11140726822) (lf 8121131123) (lf 8121131123)) (lf 102265520676922))) (node (node (node (lf 24740957921293) (lf 92369916461096) (lf 24740957921293) (lf 24740957921293)) (node (lf 106115288719529) (lf 8265069178910537269288) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 972888576562495562) (lf 778319) (lf 778319)) (node (lf 974959) (lf 118760812511306) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 927843788759089210) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 9298023799943902789678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 8117540273311982485564) (lf 3260709) (lf 3260709))) (node (node (lf 6715398561535624495238) (lf 1135039058432458864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 1135039055815180400) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 14764703780) (lf 7584211047) (lf 7584211047)) (lf 3440993)) (node (node (lf 25841409253391) (lf 981877083783626780) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482309) (lf 12617244732) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 101166478721066) (lf 16577880247) (lf 16577880247)) (lf 864780748316999696)))) (node (node (node (node (lf 872488965) (lf 94562496643100) (lf 872488965) (lf 872488965)) (node (lf 4094107699) (lf 1008908577555300380) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061472918) (lf 15839518828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 990885382684540970) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 7600878308063751618604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1062977062656868447) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 7231952437086679138354) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 1008911876090232867) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 1008906380142968886) (lf 1876165) (lf 1876165)) (node (lf 1080992019110461608) (lf 9395535884) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 9003074065242245660740) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160329) (lf 9297915697060171284496) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139655) (lf 1099000913752653832) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 972880879511109668) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178869))) (node (node (node (lf 11208417415) (lf 123156241842204) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258023) (lf 1135039055815114780) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1099000916973879352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 108863999754296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 1008901980485435427) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 927836089292013612) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 6936741458422261956616) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 8560136028093227171896) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 1080977171206242382) (lf 6509830173) (lf 6509830173)) (node (lf 7047094343) (lf 1135012667536113728) (lf 7047094343) (lf 7047094343)) (node (lf 15772246187) (lf 120955675049996) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 1044953867785797712) (lf 3547567) (lf 3547567))) (node (node (lf 129205167022219) (lf 9297942718657935556624) (lf 129205167022219) (lf 129205167022219)) (node (lf 7584096337) (lf 122608700391460) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 127550328799268) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 878307491728326696) (lf 10403029131) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 1004418178912763974) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 108864805060676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1777825) (lf 981884785264377910) (lf 1777825) (lf 1777825)) (node (lf 138551351550124) (lf 8855256906177794457646) (lf 138551351550124) (lf 138551351550124)) (node (lf 15906676933) (lf 7231952413996934955016) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 8707908139066776682552) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 1080983770423492698) (lf 1400995) (lf 1400995)) (node (lf 12101532530699875680264) (lf 9298140915524447191126) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 139104396091621) (lf 93463857414180) (lf 139104396091621) (lf 139104396091621)) (lf 3539279)) (node (node (lf 59927477723149) (lf 8265105194513416765456) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832787653) (lf 14966669354) (lf 14832787653) (lf 14832787653)) (node (lf 16980549875) (lf 134151559610406) (lf 16980549875) (lf 16980549875)) (lf 13087211555))) (node (node (node (lf 9731940491) (lf 1135014319756378152) (lf 9731940491) (lf 9731940491)) (node (lf 105565532897448) (lf 963862687287787560) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 122609640030288) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 14764703824) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 981886984287633466) (lf 14698111115) (lf 14698111115)) (node (lf 869299194305118368) (lf 8855401021365870575662) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 8560280145480326545468) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 756683904920027152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 12818907144) (lf 14832722117) (lf 14832722117)) (node (lf 16175194347) (lf 828760191729549348) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 96218744414351) (lf 1134999473395925020) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691524) (lf 13289119814) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1112522164304265398) (lf 11409162282) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 963859940119330832)))) (node (node (node (node (lf 4630618117) (lf 100066497314844) (lf 4630618117) (lf 4630618117)) (node (lf 7852236851) (lf 105561169854492) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769431) (lf 1004410480989077554) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 9003001993354556440618) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361882121) (lf 1135001675037114412) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575931) (lf 9297978762848117375020) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9002839868166017318962) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 1080969474624847936) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 8265105217603160948794) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 76971182948364) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 1044943972181082182) (lf 3391803) (lf 3391803))) (node (node (lf 1044936279962468488) (lf 7895981161854204739600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 14966423564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 891820483057057828) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309943))) (node (node (node (lf 1122313) (lf 10939727900) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 6862963506918730334248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 945863680263340100) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 120958627840056) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1499287) (lf 1080959579020197934) (lf 1499287) (lf 1499287)) (node (lf 4094009373) (lf 963864886311043116) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 8560172056890246201400) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 1135020368882270286) (lf 1319057) (lf 1319057)) (node (lf 7047012361) (lf 9298122896727891165262) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930661) (lf 7969822179145682452492) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 1098999263142838352) (lf 3293509) (lf 3293509))) (node (node (lf 8633913990596238000266) (lf 819734305072136208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 122609640030244) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098997064119549988) (lf 16443662515) (lf 16443662515)) (lf 3359103))) (node (node (node (lf 13624270987) (lf 963877533915988008) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 837761897721184296) (lf 8120639543) (lf 8120639543)) (node (lf 1843421) (lf 990900776048754758) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 127556503011396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416458889) (lf 1080963977066709046) (lf 12416458889) (lf 12416458889)) (node (lf 516143) (lf 8855274920576303972398) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 7231970428395444469768) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 8560172059089269456956) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 1080987066810892384) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 8855446081551400173658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091565) (lf 11945787428) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)) (node (node (lf 130303739125901) (lf 1008885489422041104) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728709) (lf 1044928579018416170) (lf 1728709) (lf 1728709)) (node (lf 8121147495) (lf 7453313359374526644262) (lf 8121147495) (lf 8121147495)) (lf 878294295977984016))) (node (node (node (lf 1171471) (lf 837764099630121004) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 8855446054063609479208) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332287299617) (lf 972892974609006674) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056431) (lf 127557442535506) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799962124) (lf 1080966176089964602) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1153027620231119008) (lf 9298140893534214635566) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 9002902895471056437256) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331))) (node (node (lf 57727112241189) (lf 981863889643995152) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832722061) (lf 882780300131205128) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 972875381952888868) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 855780147877691534) (lf 864785690750451740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 778320) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 129753781469226) (lf 66528306077753) (lf 66528306077753)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212048367632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 94566053412892) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 14967046232) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 8117369126630537445418) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 927848737165393964) (lf 9731956875) (lf 9731956875)) (node (lf 138001394393267) (lf 1134999473396580392) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471083827036192) (lf 1099000918718709842) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958111) (lf 127558113624156) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 680003) (lf 9298239972726016966702) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1044909887320621064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 972885277557784644) (lf 3408175) (lf 3408175))) (node (node (lf 57728185999397) (lf 6862945479326081286160) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906611341) (lf 945830694914506760) (lf 15906611341) (lf 15906611341)) (node (lf 8855513644349823500462) (lf 891813885987192868) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473))) (node (node (node (lf 4765048839) (lf 107215269134364) (lf 4765048839) (lf 4765048839)) (node (lf 7852236837) (lf 1135024762163740700) (lf 7852236837) (lf 7852236837)) (node (lf 15101272279) (lf 1099000916571226162) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 118759201898546) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 878304193596047406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094124061) (lf 7600923344060025405484) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 891787497707962376) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 7305793456577180106802) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 1135012670153392192) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 8855401031261475225664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 7969759128750899150860) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8560280150977884684358) (lf 3350935) (lf 3350935))) (node (node (lf 90068884478223274941366282) (lf 6862972500923845558288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 972854491702034444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663525096) (lf 1098986069003108388) (lf 140753663525096) (lf 140753663525096)) (lf 3473785))) (node (node (node (lf 11342585993) (lf 878296496611885096) (lf 11342585993) (lf 11342585993)) (node (lf 135802102669479) (lf 8264916056523206393896) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 990899676537126980) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 111063291478076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237129) (lf 878304194132918326) (lf 1237129) (lf 1237129)) (node (lf 139101174472891) (lf 1008900882584829996) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 972878680488017976) (lf 3293453) (lf 3293453))) (node (node (lf 15101075617) (lf 1080981571400237142) (lf 15101075617) (lf 15101075617)) (node (lf 5973254153) (lf 1008919574282502222) (lf 5973254153) (lf 5973254153)) (node (lf 13429788191944845590572) (lf 846767993437601828) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 59926403964965) (lf 9298023783451228373008) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309215443) (lf 12819152934) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 101166210285606) (lf 16309182643) (lf 16309182643)) (lf 3539327))) (node (node (node (lf 1155085) (lf 1080956280485314600) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 8855301938875533361192) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 1099000917913403462) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 127556637229126) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 9002857859474782650376) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 8707773033276978577468) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 1135030264486920288) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 1080987063925211232) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007368016167084) (lf 13556596772) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163)) (node (node (lf 1062952877763674252) (lf 774711497837576220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449541) (lf 12819300408) (lf 16443449541) (lf 16443449541)) (node (lf 7986667575) (lf 9002857875967457067046) (lf 7986667575) (lf 7986667575)) (lf 878301992559493136)))) (node (node (node (node (lf 1335435) (lf 107213658325020) (lf 1335435) (lf 1335435)) (node (lf 1089973376620322978) (lf 1080959575597105180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571270) (lf 15571083368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 9002857878166480322602) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 981891932693938220) (lf 11745222795) (lf 11745222795)) (node (lf 102816351084699) (lf 9297942734051098345516) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 1062972122102333528) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105473) (lf 134155988795496) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 963877535526600768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 8265069186607118663734) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 9002983960264349253640) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375413) (lf 9002983993249698086980) (lf 3375413) (lf 3375413))) (node (node (lf 101716168335497) (lf 8264898028930557345808) (lf 101716168335497) (lf 101716168335497)) (node (lf 129757137682572) (lf 1044909887320743944) (lf 129757137682572) (lf 129757137682572)) (node (lf 13577380161132323242088) (lf 1044936275599491108) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 117660831105052) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 123153356161052) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 1004418177973239864) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 134152364916786) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970662170760) (lf 963877534318641198) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723570860061) (lf 9298023798844391161900) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 972875381953134642) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 981897981551394894) (lf 1318945) (lf 1318945)) (node (lf 7047012421) (lf 1008911877701107776) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 1044946171204337738) (lf 3473729) (lf 3473729))) (node (node (lf 102815948431499) (lf 8264925050528321617936) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192783) (lf 1564708) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896979) (lf 1098987168514752548) (lf 7986896979) (lf 7986896979)) (lf 3219847))) (node (node (node (lf 2885902347) (lf 864783491727163427) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067610) (lf 1004413780866187334) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224522429) (lf 127555966140476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14563860617) (lf 927848737836482614) (lf 14563860617) (lf 14563860617)) (node (lf 138551351550138) (lf 1135001672419835948) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443580645) (lf 7305712368694143107080) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 8560262128882793775160) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 1008926174237950042) (lf 352291) (lf 352291)) (node (lf 7047094281) (lf 8265123247394833252438) (lf 7047094281) (lf 7047094281)) (node (lf 132507057873069) (lf 11408850980) (lf 132507057873069) (lf 132507057873069)) (lf 3440975)) (node (node (lf 33538124849165) (lf 927820696129224720) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564352197) (lf 1004421475300212774) (lf 14564352197) (lf 14564352197)) (node (lf 8389599349) (lf 118758396592166) (lf 8389599349) (lf 8389599349)) (lf 105564055560256))) (node (node (node (lf 9887652990688889487364) (lf 92367030345768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953526455) (lf 8855364989270316662824) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 1004421477716131914) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 134153975529546) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 927848738104918074) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 8265069182209072152622) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8560262131081817030716) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707362447522) (lf 1135039060579942512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 105012487553032) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 15570108452) (lf 7584211023) (lf 7584211023)) (lf 3473761)) (node (node (lf 61026049810471) (lf 1008898681950502940) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810629) (lf 13154902084) (lf 1810629) (lf 1810629)) (node (lf 16577781975) (lf 103365502009386) (lf 16577781975) (lf 16577781975)) (lf 878307490117713936)))) (node (node (node (node (lf 2483101701) (lf 107213926793244) (lf 2483101701) (lf 2483101701)) (node (lf 3825623077) (lf 102262634922012) (lf 3825623077) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 16376127604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1062942977796210730) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 1080971124496269356) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 8264961094718503436332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1099008066416705644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 7969822200036403380274) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 1008911880586788928) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 801717702841630732) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424567) (lf 7969903275824812474438) (lf 3424567) (lf 3424567))) (node (node (lf 101166412513416) (lf 6420241635954756255760) (lf 101166412513416) (lf 101166412513416)) (node (lf 61028197556295) (lf 122604942032908) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132188991568) (lf 990895278289027108) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3228021))) (node (node (node (lf 13355901063) (lf 123158389325852) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 138546787581980) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 891820484734795844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 111063023042616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175955) (lf 1008901984982138926) (lf 3691175955) (lf 3691175955)) (node (lf 35738221912093) (lf 9298086849239174463532) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 97865662087176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 9002857885863061717048) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 5436399625) (lf 8043744299713359953998) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 1062968266563715152) (lf 3178821) (lf 3178821))) (node (node (lf 6862972516324592599178) (lf 7084369458605781860368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223377) (lf 122608834625572) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 129749620490276) (lf 16577896691) (lf 16577896691)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 927833893154439208) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 819747499211669544) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 972886383981690950) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131228) (lf 13153992772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1515657) (lf 981891933365026870) (lf 1515657) (lf 1515657)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 7305739390291907379208) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 7305793462074738245692) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 119859854639194) (lf 1466531) (lf 1466531)) (node (lf 12101532535098593296392) (lf 8855446079352376918102) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175177957) (lf 945849385739436068) (lf 16175177957) (lf 16175177957)) (lf 3162451)) (node (node (lf 11068532865973856059404) (lf 8265123208911926280208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443482323) (lf 1004400584847409194) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 6936777503711955402790) (lf 16980549861) (lf 16980549861)) (lf 89619861569552))) (node (node (node (lf 11610988683) (lf 783720904101576748) (lf 11610988683) (lf 11610988683)) (node (lf 1531963) (lf 8265123222106065813544) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 122610042732624) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 15570108496) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 981891933633462330) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 963865985822670894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 8117459179931387346952) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 9003002003250161090620) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 774698303697944592) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 14966390792) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 846774590507466788) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 131403384971431) (lf 783720896249823260) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 14966898758) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 118758665027626) (lf 66528440393817) (lf 66528440393817)) (lf 963877532305375248)))) (node (node (node (node (lf 4630814725) (lf 107214597963804) (lf 4630814725) (lf 4630814725)) (node (lf 7852154917) (lf 1135012667535654940) (lf 7852154917) (lf 7852154917)) (node (lf 8120901719) (lf 1004411580500721714) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 101167015591986) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512728588) (lf 1135014320024813612) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35738222026797) (lf 7084387488397454164012) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 6936606350433440595976) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 7231970451485188653106) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 9298167921729048674362) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449976939) (lf 972854491231846412) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 1098987168514834502) (lf 3440955) (lf 3440955))) (node (node (lf 127555698237576) (lf 8264916043329066860560) (lf 127555698237576) (lf 127555698237576)) (node (lf 1071978770998051014) (lf 1004403881369075724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 107757508788260) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3375481))) (node (node (node (lf 2751602697) (lf 13087211548) (lf 2751602697) (lf 2751602697)) (node (lf 101717107957927) (lf 7084324435803647606824) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004418178778546244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 127555697705016) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1761431) (lf 95668451344430) (lf 1761431) (lf 1761431)) (node (lf 8389107757) (lf 8265123224305089069100) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 981902379597906006) (lf 1581217) (lf 1581217)) (node (lf 5973352517) (lf 8265123242996786741326) (lf 5973352517) (lf 5973352517)) (node (lf 68727060930605) (lf 990868890010124300) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 1099005860212703312) (lf 3424585) (lf 3424585))) (node (node (lf 8633913991695749628042) (lf 7600923328666862616592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 118753631862820) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 1098999263142838308) (lf 16577880275) (lf 16577880275)) (lf 3383707))) (node (node (node (lf 11476885643) (lf 981877088682983464) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558569) (lf 7600923341861002149928) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 1044943972181205062) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 129755526299716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563942537) (lf 1080971125167358006) (lf 14563942537) (lf 14563942537)) (node (lf 1581247) (lf 837765196256067630) (lf 1581247) (lf 1581247)) (node (lf 7986798663) (lf 7305757404690416893960) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 891816085681651772) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 1080987068958376032) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 1008926171352268890) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 12348489764) (lf 16175177901) (lf 16175177901)) (lf 3490135)) (node (node (lf 130304812884109) (lf 9298167898639304491024) (lf 130304812884109) (lf 130304812884109)) (node (lf 2007251) (lf 1062972119015325738) (lf 2007251) (lf 2007251)) (node (lf 8121147479) (lf 7969822193439333613606) (lf 8121147479) (lf 8121147479)) (lf 774708755769425936))) (node (node (node (lf 1140973575) (lf 878304193461829676) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550665754) (lf 1008898683561574440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537232) (lf 1004421478253002834) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056415) (lf 120960775323736) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875817996) (lf 1080971125435793466) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1597507) (lf 8855446057362144362542) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 7969903241739952013320) (lf 8121032807) (lf 8121032807)) (node (lf 3309867) (lf 8117459212916736180292) (lf 3309867) (lf 3309867))) (node (node (lf 31338833174537) (lf 1008885487810871312) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463885) (lf 1004410478170505224) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 990889780730806308) (lf 16040943791) (lf 16040943791)) (lf 3178861)) (node (node (lf 1071961176664260774) (lf 927836086473162780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003799) (lf 1826896) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305946681) (lf 6789203553321033809962) (lf 66528305946681) (lf 66528305946681)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 1138823) (lf 1134996725959720976) (lf 1138823) (lf 1138823)) (node (lf 3959873587) (lf 1135001672419213340) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 14967079004) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 6936804527508742930474) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956871) (lf 963864889196724268) (lf 9731956871) (lf 9731956871)) (node (lf 103916399583387) (lf 7084333445201925619756) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345474265) (lf 1044953867785855064) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958079) (lf 129757136912476) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 927847087293972544) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 1135002771931463726) (lf 1614019) (lf 1614019)) (node (lf 7584161833) (lf 1098953083654373384) (lf 7584161833) (lf 7584161833)) (node (lf 3457327) (lf 1044942872669454404) (lf 3457327) (lf 3457327))) (node (node (lf 57727112224777) (lf 7084306408210998558736) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137682628) (lf 1004418174752014344) (lf 129757137682628) (lf 129757137682628)) (node (lf 1974385) (lf 909828284765110308) (lf 1974385) (lf 1974385)) (lf 3408241))) (node (node (node (lf 9597689991) (lf 113260637044764) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950966112292) (lf 1080983764853276700) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1843417) (lf 1004410481391730744) (lf 1843417) (lf 1843417)) (node (lf 16846119099) (lf 120958225186866) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 864786796906020910) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8389107771) (lf 8265006130714777223212) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 74772159692808) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 882803388868755506) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 1135014321366990912) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 963875881427320896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 97865930522636) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 9003056051943247773766) (lf 3375425) (lf 3375425))) (node (node (lf 90068884532266470469812234) (lf 7084333429808762830864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223439) (lf 1044912086343999500) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 108857020432420) (lf 1990771) (lf 1990771)) (lf 3506553))) (node (node (node (lf 92368641532038) (lf 783718705078321192) (lf 92368641532038) (lf 92368641532038)) (node (lf 100617327796375) (lf 8855211866882985787432) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1044942872669577284) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 12617121852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1515671) (lf 864791194952532022) (lf 1515671) (lf 1515671)) (node (lf 139100906021037) (lf 9298167914032467279916) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 990893079265935416) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 117658683899990) (lf 1335331) (lf 1335331)) (node (lf 7046995977) (lf 9298167932724164952142) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314358828) (lf 972868784883023908) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293515)) (node (node (lf 33538124898317) (lf 7896134284241535614992) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 14966636582) (lf 16309248211) (lf 16309248211)) (node (lf 9224480056519836713138) (lf 103365233573926) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 92369916026920))) (node (node (node (lf 15944059559947) (lf 1080971124227833896) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120639529) (lf 864783495485456424) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 122609103142986) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 129755660517446) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 864793393975787578) (lf 1946378259) (lf 1946378259)) (node (lf 11806208975238779568160) (lf 8855301942174068244526) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 972880879511273532) (lf 3195173) (lf 3195173))) (node (node (lf 127005875314855) (lf 131952335061104) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 9298240000213807661152) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 655396) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 129754989961356) (lf 837761893560287260) (lf 129754989961356) (lf 129754989961356)) (node (lf 1777861) (lf 14966784056) (lf 1777861) (lf 1777861)) (node (lf 113038991888536552793096246) (lf 8560262118987189125158) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 837759150552727568)))) (node (node (node (node (lf 1597579) (lf 94560953065500) (lf 1597579) (lf 1597579)) (node (lf 133053122240674) (lf 95665565057052) (lf 133053122240674) (lf 133053122240674)) (node (lf 8191327264458147414166) (lf 15839256684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 7453367404769078444074) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 1008900885470511148) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 6863008545114027376684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1099000919121363032) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 134156257230956) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 981890282822516800) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 8560280116893024223240) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391797) (lf 8560280149878373056580) (lf 3391797) (lf 3391797))) (node (node (lf 128105521160359) (lf 8855193839290336739344) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970471896088716) (lf 1062924286098661384) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577312605488510992464) (lf 1062950674377408548) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 119857706909724) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 1135030259721961500) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 972882535221231672) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 103366441533496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970662154376) (lf 981880387217866798) (lf 87970662154376) (lf 87970662154376)) (node (lf 4362575917) (lf 8265069181109560524844) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 6936723444023752441864) (lf 1990851) (lf 1990851)) (node (lf 1157563658807279808) (lf 9002983983354093436978) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 2214830097) (lf 1008919577168183374) (lf 2214830097) (lf 2214830097)) (node (lf 4765294601) (lf 9298167925027583557696) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 9395896332) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 1044950569250865232) (lf 3506497) (lf 3506497))) (node (node (lf 129205167038635) (lf 8855220860888101011472) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 1826852) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 118753162035236) (lf 7986896947) (lf 7986896947)) (lf 3375485))) (node (node (node (lf 5033517067) (lf 864783498371137576) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925142) (lf 783718702192640040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 122608834707526) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527037) (lf 129754989428796) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319049) (lf 963870386754863158) (lf 1319049) (lf 1319049)) (node (lf 1135012671898730668) (lf 7084369475098456277038) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15638241477) (lf 801715505831755784) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 9002983986652628320312) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 1008926176385433690) (lf 417827) (lf 417827)) (node (lf 7047159817) (lf 8855419057754612645974) (lf 7047159817) (lf 7047159817)) (node (lf 16980484331) (lf 846770192460890148) (lf 16980484331) (lf 16980484331)) (lf 3457359)) (node (node (lf 59927477723173) (lf 9298086833846011674640) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443449555) (lf 1099000915765919782) (lf 16443449555) (lf 16443449555)) (node (lf 8121131109) (lf 120957419880486) (lf 8121131109) (lf 8121131109)) (lf 113260637044803))) (node (node (node (lf 9887652997285959254020) (lf 107213658980392) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416639145) (lf 927833890268758056) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 1062972121162809418) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 14093533264) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 963872585778118714) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 927837188803641390) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 9002893888271801679880) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 8707836083671761879100) (lf 3326245) (lf 3326245))) (node (node (lf 8486285992611741450374) (lf 138549404860536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 74773166325768) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 15838576676) (lf 7584210991) (lf 7584210991)) (lf 3490145)) (node (node (lf 11142328850567594852366) (lf 1080956277062172700) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2007261) (lf 13154115652) (lf 2007261) (lf 2007261)) (node (lf 16577781943) (lf 107763548586026) (lf 16577781943) (lf 16577781943)) (lf 927831143100301328)))) (node (node (node (node (lf 4630585349) (lf 95668450738204) (lf 4630585349) (lf 4630585349)) (node (lf 7852204083) (lf 1135009369000722460) (lf 7852204083) (lf 7852204083)) (node (lf 1777753) (lf 16375513183) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 9002956957358282653738) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 94568939716652) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227823600260169882) (lf 8855256905078282829868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 630578717038575624) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 8117396152626348228658) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 1008911876090257472) (lf 1826977) (lf 1826977)) (node (lf 5839118407) (lf 864793391090106426) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582760) (lf 828739301008506892) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506487) (lf 972886377069412422) (lf 3506487) (lf 3506487))) (node (node (lf 127555698237606) (lf 7084324422609508073488) (lf 127555698237606) (lf 127555698237606)) (node (lf 43435743043599) (lf 1004396184787566604) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 1044938474622779428) (lf 132507192107241) (lf 132507192107241)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 131952334995484) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 6420241649148895789096) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 1004411581708681284) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 12348686392) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1008901980485607470) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311917) (lf 8265105209906579554348) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7305793459875714990136) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 113262784872526) (lf 6509830161) (lf 6509830161)) (node (lf 7047159879) (lf 8265105228598277226574) (lf 7047159879) (lf 7047159879)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 1098997064119550032) (lf 3227973) (lf 3227973))) (node (node (lf 8633913991695816810658) (lf 7600878292670588829712) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965201) (lf 122609103093796) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 1044953867785797668) (lf 16846332147) (lf 16846332147)) (lf 3506557))) (node (node (node (lf 13624254603) (lf 927848736896958504) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 7084387486198430908456) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 972886377539240006) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 118760409858116) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1777801) (lf 1008906383028650038) (lf 1777801) (lf 1777801)) (node (lf 516155) (lf 7084387489496965791790) (lf 516155) (lf 516155)) (node (lf 1099008067021611204) (lf 7969822176946659196936) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473693) (lf 882808886426894396) (lf 3473693) (lf 3473693))) (node (node (lf 3020234789) (lf 1135026963804553306) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 972870983906312228) (lf 132507057823917) (lf 132507057823917)) (lf 3227987)) (node (node (lf 103915460059277) (lf 9298140877041540218896) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810643) (lf 1004411579963850794) (lf 1810643) (lf 1810643)) (node (lf 138554908754148) (lf 9002812839971183280166) (lf 138554908754148) (lf 138554908754148)) (lf 107212047613968))) (node (node (node (lf 11611021453) (lf 819749701120606252) (lf 11611021453) (lf 11611021453)) (node (lf 33539064487979) (lf 981877085797302312) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800657) (lf 129757338239056) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105535) (lf 15838576720) (lf 2105535) (lf 2105535))) (node (node (lf 119859250946186) (lf 1008908582051905594) (lf 119859250946186) (lf 119859250946186)) (node (lf 9445602264933595545760) (lf 8855419035764380090414) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 9003056046445689634876) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174565) (lf 783705503086903312) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624713357) (lf 860288693024784392) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 882803388063301668) (lf 16175194319) (lf 16175194319)) (lf 3228003)) (node (node (lf 131403384971407) (lf 819749693805658140) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 14966931530) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122649) (lf 120957688315946) (lf 70926621122649) (lf 70926621122649)) (lf 981874338628845584)))) (node (node (node (node (lf 2617319431) (lf 102265520603164) (lf 2617319431) (lf 2617319431)) (node (lf 4094107685) (lf 1080977167783411740) (lf 4094107685) (lf 4094107685)) (node (lf 8120967257) (lf 1004413779524010034) (lf 8120967257) (lf 8120967257)) (node (lf 16846315739) (lf 103366038880306) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512728584) (lf 819750800632234030) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222026781) (lf 8855274919476792344620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 9127100424) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 8117414167024857743410) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 105561169854499) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 8265069192104676802624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255283307) (lf 93467883945996) (lf 8255283307) (lf 8255283307)) (node (lf 3473723) (lf 8560262136579375169606) (lf 3473723) (lf 3473723))) (node (node (lf 1400875) (lf 8855211853688846254096) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1004411577950584844) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507124990184) (lf 972885277557686308) (lf 132507124990184) (lf 132507124990184)) (lf 3408249))) (node (node (node (lf 9740061023700435124228) (lf 138549404860444) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107957911) (lf 7600833269868454576168) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 972885278027612228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 129754720993336) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 107214061633582) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 8855419034664868462636) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 9127460872) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 7969885253729721565240) (lf 3211529) (lf 3211529))) (node (node (lf 1843361) (lf 1008923975214694486) (lf 1843361) (lf 1843361)) (node (lf 7047094341) (lf 981897976518230094) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314408036) (lf 1062926485121794060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457353)) (node (node (lf 1417261) (lf 8265006115321614434320) (lf 1417261) (lf 1417261)) (node (lf 12470512453668972421186) (lf 122610042732580) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880243) (lf 1062977062656868388) (lf 16577880243) (lf 16577880243)) (lf 3408255))) (node (node (node (lf 13624369291) (lf 981891932425502760) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 7896071247040891846696) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 1062958370959122502) (lf 16980386013) (lf 16980386013)) (node (lf 9445872510601273245884) (lf 134153572876356) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14564139169) (lf 100066497855542) (lf 14564139169) (lf 14564139169)) (node (lf 1564859) (lf 9297996778346138517550) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 846751502105542664) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 7969885255928744820796) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120682653817520134) (lf 123156242038880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 9298167939321234718810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 12616957988) (lf 16980484325) (lf 16980484325)) (lf 3391835)) (node (node (lf 103365704237196) (lf 1080943083460100112) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832836805) (lf 1099000916034355242) (lf 14832836805) (lf 14832836805)) (node (lf 8121147447) (lf 8707691956389057855526) (lf 8121147447) (lf 8121147447)) (lf 878296495001272336))) (node (node (node (lf 3154255887) (lf 864785697394393132) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550600218) (lf 9298167911833444024360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106389051217826615441096736) (lf 1044950569250971730) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023663) (lf 127557845188696) (lf 2023663) (lf 2023663))) (node (node (lf 10478164998020239958042) (lf 102265521111098) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 565315) (lf 1008901982096457774) (lf 565315) (lf 565315)) (node (lf 7584161893) (lf 945830694042075144) (lf 7584161893) (lf 7584161893)) (node (lf 3326251) (lf 8560181070686570725444) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999399) (lf 1134986279256293392) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611397) (lf 1004411577682149384) (lf 15906611397) (lf 15906611397)) (node (lf 16040911055) (lf 1098976173398310948) (lf 16040911055) (lf 16040911055)) (lf 3244397)) (node (node (lf 1071961176664260750) (lf 981879282806915100) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 14966997074) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 6936777505910978658346) (lf 66527500640313) (lf 66527500640313)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 1335431) (lf 1135014318145765392) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 864786790262095900) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 15570108479) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 8117414162626811232298) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745239183) (lf 963877534184423468) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393259) (lf 8264925065921484406828) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942040) (lf 1044957723592818776) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1827007) (lf 134155183489116) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 927848738507571264) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 8560262102494514708488) (lf 8121032745) (lf 8121032745)) (node (lf 3506479) (lf 1098986069003206724) (lf 3506479) (lf 3506479))) (node (node (lf 57728185999369) (lf 7600815242275805528080) (lf 57728185999369) (lf 57728185999369)) (node (lf 120959836651660) (lf 972852292678778888) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129722695761) (lf 972878680487821348) (lf 62129722695761) (lf 62129722695761)) (lf 3441009))) (node (node (node (lf 10134560903) (lf 113262784528412) (lf 10134560903) (lf 10134560903)) (node (lf 1387172460931514418) (lf 119854821228572) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1794139) (lf 1004411580903374904) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 127555295051826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 79724123619464) (lf 878307492130979886) (lf 79724123619464) (lf 79724123619464)) (node (lf 33539064438813) (lf 8855301941074556616748) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 972852292208590856) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 8117459203021131530290) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 963883583041880142) (lf 1826959) (lf 1826959)) (node (lf 5436399685) (lf 981890279936835648) (lf 5436399685) (lf 5436399685)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 972888576092667978) (lf 3408193) (lf 3408193))) (node (node (lf 102816082665643) (lf 7600842263873569800208) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 1062972117002059788) (lf 7583965263) (lf 7583965263)) (node (lf 7986913395) (lf 972886377069330468) (lf 7986913395) (lf 7986913395)) (lf 3539321))) (node (node (node (lf 2885787659) (lf 819747502097350696) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 774711502937882664) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1062972120760156228) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 118759872987196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1777815) (lf 878307492667850806) (lf 1777815) (lf 1777815)) (node (lf 139101174472877) (lf 1080958476622889004) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1044936275599687736) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 117660831383638) (lf 303139) (lf 303139)) (node (lf 7047159889) (lf 1080977168320561230) (lf 7047159889) (lf 7047159889)) (node (lf 139104396091627) (lf 1062940778772611108) (lf 139104396091627) (lf 139104396091627)) (lf 3359055)) (node (node (lf 59927477723179) (lf 8265069165716397735952) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 1004400584578973734) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 107763280150566) (lf 2007157) (lf 2007157)) (lf 107213926793251))) (node (node (node (lf 15944059559941) (lf 92367030124579) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023593) (lf 9298023796645367906344) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 1004418179181199434) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 13556645962) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 878307492936286266) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 864786794020339758) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 882780299124572168) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 1062952873400860732) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 131954482544752) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772377291) (lf 1135030259722158176) (lf 15772377291) (lf 15772377291)) (node (lf 7584211051) (lf 14496235556) (lf 7584211051) (lf 7584211051)) (lf 3408225)) (node (node (lf 1433647) (lf 864783491727163420) (lf 1433647) (lf 1433647)) (node (lf 2007257) (lf 12819333180) (lf 2007257) (lf 2007257)) (node (lf 16577880279) (lf 8707908129171172032550) (lf 16577880279) (lf 16577880279)) (lf 878304191582781456)))) (node (node (node (node (lf 106663500660870) (lf 94568939094044) (lf 106663500660870) (lf 106663500660870)) (node (lf 133053390676130) (lf 864793387331960860) (lf 133053390676130) (lf 133053390676130)) (node (lf 9076798002144061571222) (lf 15838576735) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 9002920928561263624234) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 1008913530458210348) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029098) (lf 7084369473998944649260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 1044956066809110620) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067569) (lf 6936804531906789441586) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 981891934036115520) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 963870383869182006) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080992019110461608) (lf 9003056017858387312648) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424565) (lf 9003056050843736145988) (lf 3424565) (lf 3424565))) (node (node (lf 128104447402121) (lf 756683910288834576) (lf 128104447402121) (lf 128104447402121)) (node (lf 129757137633420) (lf 1062972116733624328) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577380161132323242064) (lf 1098979471933243428) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313))) (node (node (node (lf 13355835527) (lf 119859854393372) (lf 13355835527) (lf 13355835527)) (node (lf 30239992635415) (lf 131949449314332) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 1004421476508172344) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 107764488110136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 981891932828155950) (lf 5570453523) (lf 5570453523)) (node (lf 4362575901) (lf 8855364991469339918380) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 93467615510536) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 7969840217733447778360) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 1008919579315667022) (lf 4362346525) (lf 4362346525)) (node (lf 5973352519) (lf 1080969471739166784) (lf 5973352519) (lf 5973352519)) (node (lf 16846250155) (lf 118756651761676) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 990910671452045392) (lf 3522881) (lf 3522881))) (node (node (lf 102816082649227) (lf 783705508053106704) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 105015708942372) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 120952453726244) (lf 8255332403) (lf 8255332403)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 864783491928686632) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 7084369471799921393704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 945864779774967878) (lf 15101305051) (lf 15101305051)) (node (lf 139104664395965) (lf 134153036005436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1515681) (lf 963877534855512118) (lf 1515681) (lf 1515681)) (node (lf 138551150198956) (lf 8264961095818015064110) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443613413) (lf 7969795155348894924808) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 9003002001051137835064) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 1080983768276009050) (lf 1368227) (lf 1368227)) (node (lf 12101532535098593296452) (lf 981902374564741206) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906726061) (lf 909820588183601188) (lf 15906726061) (lf 15906726061)) (lf 3490127)) (node (node (lf 59926403915789) (lf 8043744265628499492880) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777875) (lf 12819185706) (lf 1777875) (lf 1777875)) (node (lf 13724936103172250681444) (lf 127554489745446) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 131952334995523))) (node (node (node (lf 95117487743115) (lf 1134999476013858856) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953526441) (lf 8265105207707556298792) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 1099000918181838922) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 14496235600) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 12550627467) (lf 12550627467)) (node (lf 141300197728441) (lf 8265105211006091182126) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 891787498379329544) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9002983988851651575868) (lf 3227943) (lf 3227943))) (node (node (lf 8486322021408760414342) (lf 138551552344184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 122604673597448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 16375513124) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 11142328850567594819598) (lf 92367030124572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007237) (lf 14966882372) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 108863060230186) (lf 16577650871) (lf 16577650871)) (lf 927848735286345744)))) (node (node (node (node (lf 2483134469) (lf 107214061027356) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 1008911876090232860) (lf 4094058533) (lf 4094058533)) (node (lf 6510288983) (lf 16376389748) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 8707836073776157229098) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 107213927415852) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 819749698234925100) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 6272523563778688778248) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8707691962986127622194) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 1008913531800387648) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033566376) (lf 846753699786424332) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359035) (lf 990900775847329862) (lf 3359035) (lf 3359035))) (node (node (lf 127554691580040) (lf 7600833256674315042832) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465358) (lf 12818939916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 1098981670956531748) (lf 141303419347177) (lf 141303419347177)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 131954482479132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 6715389554328785485864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 909834883244310596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 118759604551736) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237127) (lf 1008913530592428078) (lf 1237127) (lf 1237127)) (node (lf 68723839311901) (lf 8855401020266358947884) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 103363220307976) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7969876246530466807864) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 1135020366734786638) (lf 6510092321) (lf 6510092321)) (node (lf 5973270537) (lf 8855401038958056620110) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930667) (lf 134149814779916) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 1044956066809086032) (lf 3260741) (lf 3260741))) (node (node (lf 8633859947400709554314) (lf 8264961079325340647440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 14965932068) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 1062968266563715108) (lf 16443662547) (lf 16443662547)) (lf 3539325))) (node (node (node (lf 11476787339) (lf 963862690173468712) (lf 11476787339) (lf 11476787339)) (node (lf 3825655849) (lf 8855274917277769089064) (lf 3825655849) (lf 3825655849)) (node (lf 16980353243) (lf 1004421477447696454) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 120959433146436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1777849) (lf 1008913531129298998) (lf 1777849) (lf 1777849)) (node (lf 516151) (lf 8264979110216524578862) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 8560117987306438590472) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 7969876248729490063420) (lf 3490077) (lf 3490077))) (node (node (lf 88255274378863047984037892) (lf 1135026965952036954) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081278475) (lf 1135024762164019286) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 990885382684229668) (lf 16980517101) (lf 16980517101)) (lf 3277139)) (node (node (lf 130304812884139) (lf 8855446040869469945872) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443400389) (lf 1004421475568648234) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 6936804525309719674918) (lf 2023543) (lf 2023543)) (lf 756694357259911184))) (node (node (node (lf 94567664820362) (lf 878301994438541356) (lf 94567664820362) (lf 94567664820362)) (node (lf 32439015923739) (lf 9298140890235679752232) (lf 32439015923739) (lf 32439015923739)) (node (lf 70925010313305) (lf 134155384815696) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056439) (lf 16375513168) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 1008913531397734458) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231151776) (lf 981880384332185646) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584161895) (lf 8707754990291166740488) (lf 7584161895) (lf 7584161895)) (node (lf 3162411) (lf 891820483728162884) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 864770297587531792) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611403) (lf 1004403881100640264) (lf 15906611403) (lf 15906611403)) (node (lf 16175194287) (lf 891810587452260388) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 131403384938639) (lf 837764092583575580) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 1564752) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 127554758180906) (lf 66528306077785) (lf 66528306077785)) (lf 981891930814890000)))) (node (node (node (node (lf 4764803079) (lf 107214866432028) (lf 4764803079) (lf 4764803079)) (node (lf 7852236857) (lf 981902372551442460) (lf 7852236857) (lf 7852236857)) (node (lf 15101272279) (lf 1004421476105519154) (lf 15101272279) (lf 15101272279)) (node (lf 16846315707) (lf 107764085456946) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512712200) (lf 878301994572759086) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 68723839311931) (lf 837764096744439852) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 846751500763168776) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 8560136024794692288562) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 105564055994432) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 927847084408291392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 6936741460621285212172) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 8707836089169320017990) (lf 3506491) (lf 3506491))) (node (node (lf 32438747504683) (lf 774698308798349328) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 1004413776973873164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541484) (lf 1044942872669356068) (lf 140753663541484) (lf 140753663541484)) (lf 3424633))) (node (node (node (lf 9731907719) (lf 138551552344092) (lf 9731907719) (lf 9731907719)) (node (lf 135802102669491) (lf 7895981175048344272936) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1004421477313478724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 134152767569976) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 1135002774548742190) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 9298140892434703007788) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 118756383326216) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 8560181064089500958776) (lf 3178765) (lf 3178765))) (node (node (lf 12953329809) (lf 1008923977362178134) (lf 12953329809) (lf 12953329809)) (node (lf 5436383241) (lf 9298140911126400680014) (lf 5436383241) (lf 5436383241)) (node (lf 13429734148749317144620) (lf 8707836057283482812428) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162443)) (node (node (lf 33538124898341) (lf 8855301925681393827856) (lf 33538124898341) (lf 33538124898341)) (node (lf 12470512453668770955282) (lf 129749620613156) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 6936741474914936373286) (lf 16846315731) (lf 16846315731)) (lf 3473791))) (node (node (node (lf 13624500363) (lf 1008898686447255592) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 8043645199630836695080) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072797) (lf 1062972120894373958) (lf 2072797) (lf 2072797)) (node (lf 1056891) (lf 13288210502) (lf 1056891) (lf 1056891))) (node (node (lf 14564139145) (lf 107214598504502) (lf 14564139145) (lf 14564139145)) (node (lf 1564855) (lf 7896071250339426730030) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 7969840191345168711688) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8707755018878469062716) (lf 3490079) (lf 3490079))) (node (node (lf 100617059377319) (lf 123158389522528) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 9298239996915272777818) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906676909) (lf 13153894436) (lf 15906676909) (lf 15906676909)) (lf 3490139)) (node (node (lf 129754989961386) (lf 9298239956233342550032) (lf 129754989961386) (lf 129754989961386)) (node (lf 16443482329) (lf 12819251250) (lf 16443482329) (lf 16443482329)) (node (lf 7986896951) (lf 8117414160427787976742) (lf 7986896951) (lf 7986896951)) (lf 783715955024183312))) (node (node (node (lf 5301739535) (lf 878307491996762156) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648939) (lf 1080956277599633448) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537184) (lf 1062964968028889170) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 129756868477016) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 107214866939962) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 9298167915131978907694) (lf 581699) (lf 581699)) (node (lf 62129454227497) (lf 972852292208951304) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391789) (lf 9002902928456405270596) (lf 3391789) (lf 3391789))) (node (node (lf 57727112241161) (lf 6346436645261274316816) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832672909) (lf 1004413776705437704) (lf 14832672909) (lf 14832672909)) (node (lf 16040911023) (lf 846777889042399268) (lf 16040911023) (lf 16040911023)) (lf 3342701)) (node (node (lf 1071961176664227982) (lf 1008900880973791260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 14497079384) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 7453286339975785627690) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1080971122617221136))))))
set_option maxRecDepth 524288 in
private def p27624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fe231847e88f7118c23d447d88c611f2806c46d2019401609b90049ff70b747fd4f6988da3da27edc2db1fb50be60a182f89fcb053c7f24fc988de3f227eec2dd1fb93ec609a8fb09f271a7c7c94fc58a463f127dcc13f1f710f262e183c89ee7054c7b94f8f85aa3e3a7b5c2e11ed507ee17081fa84030b8410043a388e20e8a0d9c151036506de0a881b6836b05440da443788da10da1b7c30906dd0e76238839c873711c41cd43a188e20e82125c2df0495093e16f824e84a30b7c128429585ba0a52147c2dd051d0a3616e828c82df053c0b7416b829e05aa0b8c14f02e106e60a881b88413054c104420d82a60832805c30b079105a60a7816886470c1c191441388de104a208c46f0821103e237840e84930b7c124424d85be0932105c1530415083e0a9820e837705440dd4325860e0c92190c30706410c76183831c863f0c1c18f440b88de102a206c46f08190bce16d82f285eb0b6c17a42f185b60bc2245c46b09153d1e2ba8f46887f11b421f443b88da10ea21cc46d087110f6236843c891311ac244448788d6121a246c46b09193fa6183900a9fa305447e844b189623fa27b8c46f1ee11eae0a987aa9ef30b7c7bc4541829e1502810c4cb0ba9407e2bb85a0a03b02ac016816c83fb05a40b784eb03f9406e6b7862b1ad1406625085d48de71e84379475b8ede1d6a389c7a10e25405e0168128a02b15dc2cd5013827202aa808c13b05ed403e016900902d940360788f6883ef1a240fb8128a01700d42788324a013023c045800ea00f128c004816ca00b118c34f847ea0070b840438f6aa00313242894fff82623ff63b880fd0db31cc436c4feb826e3faa7fdc61b051d120e23184829ff3139c2894ff78ae615c42594ff585be02e41244ff38bfe3fc63b4879f8f421e7a7f7c4e70a1d3f8633786770ca5284e7f08a1914260a6c5014fed8d42156432a4feb88c61a7c23f8f9505d53f867f08aa9053a2a7a7f4c4a3001205ba148c2dd0521068e29080470926068c3bc86fd8e461bf27f3cfe31fcb00a40b74fe389de13ac3444fe1854e0acc58a4fdf83a234427eec61b05213f6e35282f49fb304e40704fd78172093a7eac30709ca0c827aec14f09ce05aa380cf5d0e011aee03e81ee8b5b13742d682310926057435d877885270b741494fd385ba186c1494fd18a62017c0dc4fcf8d1a172c31a41ff85c207fa7e6c1fb0aff15fc2bd84b29f97052c02381a485f31aac17c4fc98176103a7e3c0191f853f160a5804d03493f0e25f830e8e731d8c39c4fc1821a045c0704fbf899e19342ea4f49893e1284313477589e23d2237cc2db0d56050c17a46cb8d4a1962059c3b7026a1a6c231856d05b201f413987650ed61eec3c586db0e021ee436587891f7607bc04d809d0b1e16440ce84d9003a011c0088521096e069437d86f90ec61e5c35b87750dde000c249815d0166177c085866b01c6182c1494fbd8d56050c17b4fbb8ada0b6403e81ec8f0b1ebc3d887849f73021c0544fb78d4a0bda7dac56d0a76163a7d9c69305d13ec6231869b076e1202247c13f05ed02b6355848e814f02b408880a6891f11ac0a1848e9e2302240524da19b4213142608f109b43368425e8da29b8f357c0bb8dc6846f0b5c11b4f9385a63e4a7d7c307005e024c1924fad8f761c0207dc463090203ec7d5c7671f531ec43694fa782763e9605d80e08c2b185c30a84b29f4704fc7d0c08701553e7e6b28dc902ee32f20b6c14f02d93d260a78f489f3b0b6c17c4f9b81d210ca7ccc56d0b213e5e2b6815b03dd0e7e2388093073d3e56396876d8ede1db27c9c13705d93e4605c813b04d603827c7c61301da09ea7c6c2dd0c4615c434447ab8b8608323bdc087027e028a372c4930ef6150a35ec6e50f561af27c5c5770b3d3e2630d86889f0f1a843294f858efa1b9a7c1c18502ad3e0631585429eff124c3bdc77b0f521dca7bec5431ef71cd43bec7970ef93de62f780c104993dde028804f1eeb033406181289ee71704312820e9ee317bc060840e8e7f01b439f87a90d7d3dbe2ba859e9edb044408781ff0cfa093a7b5c57703fd3da630c843a9ecf014c03b454588d6123a2a0c4e7031a0904018816e8923151424885409ecb033c2d1c0c5025116762ce86710b453d8e28f8542873f16041cf4f6185c207f232ec4710b020e8a32dc65b0cda19726b9c1531ae51bc6238839e8d771aec3784f5f8cd616443dc8f5d8f761e0a7adc7a90e7d1bde3d486f69eb314847ac4e0d817604a23abc5210a3e383235ac6b50ead3d663bd85428e8b1cfc3d4877a83f30b840fc46b98d721d1204fc09f1eaf1dac7aac78b0d953d4e05f800e9ea302f40074f4f816e003a17bc2db05ed3d3603e809c9e97167c26485a09e9300d40b74f4788da0d841cf4a538e2e1eec3d642eb85a60baa527ca4f04c609541308a52949f293c584825714c9293e12c8265149d3a8668e81cf1bf135fe6888d6d0392352a6bec1cf1a6d35ce2dc820c82af051c0ab4219829e12841038170842308446bf8d731b2e084c75042118432087c108821d1af93d167a2821f043a35ba6b9c215044235ca6c7cd5d043638726bfcd7f0433363c10c82231ae1363e6c782171d313d166ad82231c7d35fe6bf8e8f04363aca7a1c02d006204a27a0c1d1038e347279fc1c7039a352a79ec13705d1) (q (ReplayFast.packedGroup 6 0x44fe1108daea27b046421e513982be07ec0fc867d22711ae61cc839709ae1ae41af513b82be07fc89cc11f049d44de1e08f70a26b13c401a8322a1cb0b04872503f812640fa87dc2dd21f53f9e7f3800ea267409423f5131823202aa897c5310de141ee30c907aa25b15642cf5061826e4182895c083015144a60d5800ea24f1d743b3512585d6448e07f91218dae1cb288fc07f013544762b5807f1f69446e7228e75039a359288cce451a5a072c6b251178d4215647c551158d524042889c57521b5444608882f6a21f1aa424750e181ce0aac870510d807e003a885c399066a16427dbc13f1f6d0916122820ca2131d743a451078f06163a882c50500763eca879c56d00fa1d943b58fad1eaa1e247dd90f30135440e33786770cb11b16362877ea203067c6f550ff8bce1a2287ec56f072d43ee30f829121f316f434450f78d520bda87ac56f03d943ce0e4858e8dbf1cb43b684828d731ae436f50f18c460a4a877c2b70d260baa876c07d013543ae22490e98d221202873c6a52021439680881a70cda19c4149811921413e663b587891eaa1d947d6807d0ada3e6435d817f013942f615b90bca1c7039c870c61104f9437e29481b4a1a715dc04385a121a602aa706c46f1c19437634990d8a1b71aa42d050d985d618dc86bc7950e4d435639e876aa1a7063c7b550658d424192868c19f04f9433e3ac83fca19b108c7d2504da09a163a813c69b204e3ec2865c355072d432603490c88af707e40ff857b0371420630c9080a19301f40cf809b1f76431e7d686c6a0a71a8c0a09052a18b3d4412750c381020e62860c6a3210d42fe22490b6a17b04bc22490aca1771aa484e50b98c4a10fa84ec13b213941c6224853b0d2204c4838848081cb039407e50b782620edc0348fb11f561dac0848f55013501be037800ea16b010c05350b38ab61672858c043215f04e405150ad876e4182855c0b9049941762b5905ca15301fc1cc83390b21429e35581432139429603e90a385d641ac04d50738ada41ca850c1a71ec141ce839878f0b1d427e3538459209d42761378f9ca1371b643db4d21839e348284cc0ed0c2609f2691cd23039e385a84bc0ff2062026a84ac5d10ca5424e09c80a8a12300a40b6508f8aea02247b780a906f61bc2846d0270901422e353903aa113139c0b6508788ba40f2842c48d0ca2167a841c4e5073540ce2ba80890b423d2c81983a0a1030f0421b507f8ad60e5a052c119014941f607484470c1e10ca83dc361087941e67c285429f5704c47d550778f1a164283ac3610cc703cc312843c8b2701d4054458d8b26198c2c65073825e41ba838c7670ed61e543c486370cce163a837c69d05d541b604480a8a0d71b343965069810e3d82833c69f05d515762ae85d30ca53eae7d88fab01fd41962ab8f6ea0c7021c82050618d3e0bac82fcf950901417603f8396a0b701fc8074f4781123d1a82cc4cb0a25415e3c48590a0ab01d41c7505388ba1232828c56b062a0e623c7c72f0f1d413e0a0848ca09b410c241504b8c563312824cfe70089411e2128544a08b1204821c76d0f1941062bb8f60a07f16047b0503d827a123281dc425207304f42a250378ade07ba81ac4cd206713942894fb3813a3ecc2c850319eaa1b52817c6b50e6d40b6160820ea057183c21847858f0a18da814c11f01c1409e31b90258f2a1d9a811cfb1201f3d5c04e46fd82fe35aa17cc2db05f11b8637e86e09fcf009401381289fbf000c36f4fd78992143a7e6c13b1f39027e1db809f1f613f0e08587769f6b026c2c78fb38d9e1e3a7cdc57507413e0603f809c9edb156c7c54f3d8aee07ea390c27d0e421dc23e1c5c3041d1f0631a84bd0c6d02ce16e80b283ef0b840fb41a38296068a0fec14f03f91efe16f8fd68b5b05242d647bd85c23f323ddc14f1fcd03ee09880fa8f73053c80747b18d1e3ed23d7c4bd1f011ea60e68fde8d770b6435d47a185a63eca3cbc2fd1f851e2e354859e8edf11947cd476382263db2176c2d305d907b616c81ec834b052c0d2475f82663d32240c463090108e616b823882bb05240ae41ef85b207ba1aec30106b91cc61698f3c85d30b4c17442e785a60b9a172c2d305c90c3e17e830e877b0c0c1de443388ca10ca1cbc469072d1b6e39886da8e5f1cc439747218e621c82384c7310e111b3e39886ce82171dbc08546d78ede1b5a3a7c76f0e9d1c8e3b7875e8d9b1dbc36646ed8e461bb2362c7230d89000e3b180028d871d8c36147898f161e223a6c78b0e991cf63c5873c8e0b1e2c38246f58f161bd2387c7a10e1d1d663d087588e771e8439d47958f621eba3aec7b10eb91c663d887188e1b1ec438646ff8f621bfa3b9c7bb0ee51ade3dd86b68e8f1eec3a347178f761c5a388c7bb0e211e063c087948ec31e5c3b047418f2e1d02360c7970d81124e3d484928d5f1ea435747538f521d4a335c7bf0cd51e663e1866a8ef31ef433547778f8219aa3b9c7b90cd517963cc85e489271dcc24946e18ef2124a36fc7770925042e36f810a8dbb1b7408546db8dc2042a35bc6db0215000e35b80028d671acc00146b18d62000a357c6af00051b4e098846309021d9c3d886d301ce03f213dc2d504f509f616a827c8863119421843fd88ce0ff21ccc46907310d6e180835a86bf0c041af435986020d621dfc303077d) (ReplayFast.packedGroup 6 0xd3419a8b8524863142618c46b08de11b45ad8417169d2cf6235846d08e231ec2148b5b167a1d061d28c72845330143a086b116fe0f6460583e5186217dc60585070452490c62b833118e530c6235846f08da32346418429083a106c5a54bc9979217e42fb8c2e979332342fe8c3096ff302c5bf83e518d52dfe1a6833516fe490c62546b180c60e1a2d8c46f08e2136426b8bc91fd230d2057c3010b6202bc358524b885a10ac7e1524988de11b480552478a52158a2d8c4290b611d0660583ef07ce1ace5f7834118051ac635a86b286bb1ac43a0835ca48b3fc4303473f8e7e0d7a921c46f08e248c23d7c1c90f5d490613982caa47f11b4238923d80be14c41b7523b8b72083a91cc00500ed48de237846d079148d6237846d08e20c7418f849f000a0dba919c27f05913d7600d8f5ca1eb020487a51b58262415c2404a1f88de11b42218449143d2c3658682eca1af1a6c1db8fb120af410c2c84c878c2646d48b84c478206120a586d0570e551c3e86b86348453048c235846f022a11b42388c87083610745378b3516960384129826d04de28845868b2101d2177409782af0d320ba4394872d0e4a1cac387879f0dae1c5c3c480f901fa45c4220844716322d5411485350aae2d4c280856b074e1622114c46f08d6107420d867b0ce6196432982c50b8e0fbc55a82290c02073c1a08c46990f321c5c4834b18e50f2618583c8a46300ac18f522f8d2218ea86cc6930c1e4362916c51f1ec712fc7b1522b829e0652914cff10c053e263508f88a44f09b412740a5821a0292912c4e7243d47f611d82089eff3dfc8fe52238c3210da1aec0490a3e0d72910c52103923f2a90fc23b02dd487630d865482bb13640ae521b847608328d1c5ef234548660d580ef0519485e0b98270a24b04bc89245b1815e16c41df5215a40a1dda909c5210a85484617692038e5e1e9a8fbc69905d93d8e1878f7b0a7d3d760ab91f70dd5314e0e781568f5f14843d74bc39f0a14fa362cbc324062fc4362833117ed1b166298c0880db01b43628f628d871bec36191ee98a7314c5d582df17860b847ae818d04422f8a630c18f01c1314e16f8bc305c23d740c681210226063c8f88beb17860b7c1708f5d031e2dc45e19203065a0d0c62983e718c1483e1f380e0a41b129c0dd45238a461b847e24701a3c61c0435d520ba412086c5ef520985ba0b7c104406b80a606ea023c04700d5481e298805f03751af635e8156a40b11a4040810aa4070b7c170920189e200d40b851ffa24203f28fec5870a7d47ee0158322a3f30134291835ea3ef1ce418751f585ba0b7c8f9c5c304151b7638286dca3d70b7417091eaa1bf0b7417090dea3e30f9407051ef808e01b28f6c6c10dcd47ae02981b2a3d313941914f579eae46ea8f3c2df05c247960148168a3c715b42c751e185621e828efc2d50c221dca8eec69d214704cc85150f982a2053c0fd45c18b8243e28edc6110c6d4506007900922814766353904ea3af04f405d848b0cde10428eac5db083617fa8e9c56d076a16428e8c141239f1a9c2a251cd82221bc287ec08121f9459e221860f0d2204c487582bd22cd472e09d82f0a39303cc312843aa2d31a448b451c781060214007506ba0d60bb28e2c0e70c2209ea8a9c14322a5470e2f68250a3831a442218480a37f1a7c8dd51bd826a0eb488f51bb826a0ecc24151b98bc602d411c50e3857e067c87151b7889203fa8dac7190ef146ce0c08d6aa36332d471d81851ab546be3b4876b0f3e1e2430386690b1146b61e68412a357014c0a8800ea3370ec48cd4a1d87620e9450e51078262441a55fd1a5157e469c2fe91a99a66073c6b551a79a4e073c6ad4abf9d1217f471e49fd93fa2afc2228a0493fb110c22489fc96af107420b8b4f08862d5a8d2cd671cfe073c69751a38182104a8d0c60f211935f66b78d7d1d192d1e2ed86029397272c1d483b5168d272e4ee83a71395467e336861f0c463d2c259424584320912897c1b70af244ba8cec3a71685466e1d28b46a333160404983a0a32f07045d551959aba34a40e08deaa2bf02d48af50998536067c84c5193841208428c8c27d05d6463e38c8726a31b014c8c5c529036d419e09b9066a31346244ec83a9168546261d983a5139526e612a89b8a28f04cc7dd869d1f5a1c9417651458c264512883c0e70c26111413e914701fd145e3b991068a2b145424a8516a30f01fc09683ad230b43ac8c1cf570135447634d81352239460605a85e302161c5411b4167811e059c0ff517f8782103a0aec01d02b945862c09160a2fb07e408f8250a2f714bc0dc51798c1e18da8bbc21b198d3dce33b8f73049945d63a6876aa2e717a41075171840a3e3a8b7c20504f545b60608410a2d702ec208516988fe459e8128634a11b1a448465165a01207fa1b4c369078219dc21d516386160c2421c5161812607fa8a2c19f1f76451413e515f8bc608da1b4c3c10872103c1b48f52a2bb0e7c7e8903ea2b70da4078843ca2af455c8accf4f01c1455e020800ea21715ac36386cd0e8e1e34885515586c2453a7dac68f025a14ec0348fb4a19f433c3a551538d5612328a8c4210821453e3368671229b10f48a5c1190de144ee1348f9d0cde19c489d5149a13603fa8a3c6d70e3d451638c8702a2871aac82346d388921b4a8a0c1a91ec1))) (q (q (ReplayFast.packedGroup 6 0x11ea4cbc3a5132d180e3b487670f3e1e5430186651f9d4b1e02b81b6a58b0204867c0b5219d44ce89991daa57b1e7c3ca85cb2579433e18a85e3219d4aa615892a8a5870adc4ff4ea39d463c3c1988efea03b424480e52c18d2e120a060c0c104a1321e16b8c869fff3ffc24052bf8d2e29fa95ec6330cca180a917c795245d4aee015839ca573113c24352b7821a10ea867d0cf07314ad622482b724c54ace7518f06a563045c128505f8d3e417c39852af8f2a1e72956c69b09054aae15792609b330d1419c8d989b6332946cd83451b6149ce9398128a5530e9493052a780360c3a2c4c69b0b12120a952c3a707622ab2951c2af24c500f600e803ca5430304127529f8762266a11cc711047147b60978047856e1e8200bc017008e47b40ab517981d245248bc529da50610f21ddc463077646da94dc41f18751b4e34886d29f5f3fa47d781f8a5330c8404781f8a4a74a2c01a9252936709644d95297806205ba94ac05100ed4a4e07782cea5231a5c922528f88ae194a946c0f305294a2e01a816ca4ef00c493b52898ce24272943c2e92406181a914c5cb2452120a939c11924e607e2942ccf91a1e0cac676528381e60b3a940c281041d49fe22983c107e149f61028236a4f71a342e58602a4db49b454b8255155149e613785149ef73dec3cb5277848205ba6cecd9d24ee32841948ca2a4ef0cdc1a18d98a4eb037c0648410a4c304dc9304d9d994e36741968da6a4df49bc51e50d5a1aa120a39ec6070e7a1e8a939c28500b615ea938c285037149be18a8a3ea4db09641318a8ea4d704dc9225269826249121fec31507f9499e161820ea4cb04dc20e92608147047c0515263a00a3e5439852618d3e1b7c398525f827e3e7292ec45f0ca5496e20a8482a48b1074377d24509051b0636086eea4b31774303525780563f527f8cff109052a8604381f88b131dac3c4858895372a6c158829915412a6e54d82a515553e0e7c18a44815f0124057525580560c82929c58119e94946136820ca49f299c15f89e69f071404523403d802600f20a6c3b51f0502be0a680ae8a470c042915141a1f245028c0c4672301467e33c919ea2170e9c88541a38392068a181c4bd0605468622191a08e0315b4380424580620912926d1a91d1144761d7911ca36f04c48db50738d3a41ca852c13321491b4e15286d28f77479c3dd4b9982622e62636c13518d92f6e2228bda98a7005c6294f8985ba3e2291ac019061d481616c92048abb117c2ae50bf857e42fa828c3a720a142b609a90ac9f2f0b647cb52278d523e72675c0bd19d505760bf815ca3af02e491351c58846475a8a1c2ab238943be09790eea1d7050c8a150cd826243aa83dc45720f53f1e09e90cc85fb0bf47e347318d3e1cc28c6c1d9231946ce0448f9aa2db043408c80a8a04f409c8b68901053a20f28b6c29f056e2072813c8e512460aac4104f1b8bde45b2782c4e109c61a2277ec449204d08de2ee82369df3014c0278f609def12048ba83988b8b19f433c85c51fed33a6251849b0a192d06283850110c5275e019831e9393272419f83331df12726678832719d1271e4e489c707520ed45a049c79392271c1d389d693930ecc1d883a5139133d6274832099df00bc0944ceb82c6093a673d1b1030f061c8d94b1d87522c72585c3a9161533967378cbf013234ba35ecce50d7a33d419c8cee8d7b339435e8ce7066233aa672cce519ea3bdc6774ce58d7a339277bccf506963bda677ccef1e0933d619f8cf49d473a8c19583271e753a8e792833d1e35340e77f821b1d4533d61a2832d1e3133be1a583331df91af635e8d03065633ba35ec33d064e33d201ec1770d7a00f25b8c6c502ee2dc28c1c5c1041d42a6238808902512e66222847e8ec310645cc47558ec21d52113c205044d3e0e2b5807f0e5a1cac366874f0f1242a404e4f7f858e3eda641c579096531be227836122aa12340868111087a19e43784c6d80fa0edc8c18fb0989b01fc1d7856b073130ee0a186ab091530c602981b897fb19c433c865297eb05040544593811204fc2c94bdd8ad6435a5edc0e9173d2f4609880fc978b04d41d691c0973f04c407f4b998d2e2d1a5cac7710e5e3e4a5c7cc6f247e2f725bfc3ef16fd2e0632682d096ff2e045188b7e970b16e42ea4b8197020f8c5f74b8186562dfa510c44714412dfe237847117e63fa45e24b7388de11c47f48bf296bf014c0db4b4f87ea2d3a518c335065630fa3ccc22917311b665ca923f173d027e09a809e8d6731b42148c808b632d7c51844d796ca0e945a4422984522eb21ddc6d90f310c0e31585ce845308a460585b1060648d462f8339066a2e3c06a8c8a86072dcc114923f0b621ac460580630d0619cc2cd81e106062ff41ec83cf0d650c0e0a384bb060648d45f943038a42135c5fd830308de11b42c38f7f156e0eec55e4b5f96be11145b24b73845248fc5e846b1839e07045ed45b198161ac42d846e38aae0b422d8c22906e62fba114c229175a2e0400b8c0b0976051c5fa8c11039e1b8c28f83d507d60fb42d846e398a62dfc0c186e316e52e061be8c0b07c21aca371c0d317c916c618086e30dd61ce41878c3b189216c42d4849296ff12ec7c14b3d8a5206e2358c34506560cf46269243170108a660286b116fe08a41f283d918162cf41ec8c310852) (ReplayFast.packedGroup 6 0x348c6aa81c91a3534fe70b8d3f038236da76bced91dad4e0e3c7906ea6c738ec717834519693c961a2832d1e491e3e3c79362992f06fc64b4fdf80463f7a9c0c15103bd4dfe133825f151d32ae0c08caaa6fb13ac0b6536f9be6070c73f4cad8dfa330c6568c9c8dfb4dbc37e8d40a6df06140bb8dce9b2b330c0c18c9c995b06140bc8caa993f36546708c9f02f232b26cad36f1b2a05fc6a1536f82ee06146f04caf998a32740e18cae997732ec729937d197132ee9b7937d064e32ea9b7d36f19794df6199833f1ca14dee9bb89c8a6f332fc6e581771acd4dde9bb8349067632e29bbccbd0686394a9b9d3731cdd4dd673a81c31be14dae9b58cbd1ce60d14729536ba6d60cf41a58cb8a6d7330c19f8e58a1534bec89880ab21524c7a538c29d26d529be538841b083a29ba691c1c31a454dce65f833f1ca94dc60e790789b4312fc6d0536f865a397a731d36f26e2398c1948e58a6e30cd41a08e50a6df398472a832b1cf937e66fc936ea6c3330c1a18e589bef35ac6fb81c31d1137b66f681c31abd37be6b081c31bdd3cfe79f93611cb20c9c7314f3f9ca6397c1958e729bf33cfc6fc81bf1ad94dbe6f58e4d038635729b6c69b20ad4dae0739124a6d31a649a982eca6cf4ab4280905697a314042c844bb81d211145e840178976005a9b2c69d05d94d8e34e858ea6c30cc419e8e50a087410c2c6535f9c6e39f42fc8e80a09b1a6c826535d826e4d6e34f84831f2a419a9acc6d701f1162e34e858b25fb1e3c83740178382005a58dcffb25fa3f72508cb1b053e0adc5084b1b96360a74516535780ea0e229aac1a7058a077a8cec07517e9466e8cd919d16c54b8e09e867108461512914c60908424b8a7f8c69724513c0e34b84191fe21d82030c117023e01847a742378d0a1a0c29581bb1e06015c0944107846e041c13d5025a04a3f3a9a9d2030c094d46901927aa69f156c993534d82a207729a5c2bd1385294e52990e0a6930a8c1528a1a9d7b1a6475e53478b961a34099826323c23b269018b469d8f3b1c2fb8ec89d873b0c79a85f91e614d1609b8482a02f066c0ca804102e1341e34286831a0e405c0b849b9858e158422f86ca8ddf1a5c2ed84190ddd26ce4dc89b3138126e613189b8a687177412e8f149def1a4477b5341826a4d02935c69924d54d0634b83b3248949a634b83a524d14cfe15882af12f93c861968f20a67304bc99c531b8b2a4c6a99ec3a513994cee28f86e4936f2c2c4db4b1d963a26f299cc2af1e29329e65383331b4d425633c867121294cde0978f149d7b1a345964eb79d7a3b2c1958eb6a267112489953358356018286ac14120d93c0e02d8f0286a743541a94583894a12ac2c14b13942e2c4c1558b2ca66702241ce52878d2e1a645944f1d888a2c9a78ac699250d341e0188c4699e33c54683834b066233c2683cd0706663c7278accff1e2a0ce47984ed99db20d041a68cd89db33b641a18ce09daf3bac76b834519bd3c0e29581ba9393272467f8f03065a3c52998c4cb25d14cbe26692e8a5b713a418e40a3821e028a05ec085017a00da330d2db0cc1181e34c82e90e521e7c92c86070bb62332996c9210b962492995c299055e0ac450a52fb821e4bea993c15103c14c96992932712bd4c9620e9324a65301d40535327882e251a992c41b127d4c6e26492e89a1b34348e351238ba62ff2890c12f055e4acc89080f89e470abc1588a329e1b04bc157912325653436256820c988f1a1433c86830ce24c6a3acc5011a1a3c8c1968f0c8e970c541cc874b0e8e1d643b28c4707f949ce342868303eb0144027812883e71a1434181f303ea49ca991c98b074a261a990c28104114c7e0178320a2bf08148af4a7194f6105c5385275a4aa49d298ec05b02514c6e7f18170a63310743015131821a44c298bc11905294a360a88153121a4a34472531588a610da97cc10f25f1294e52991daa62702c4128509b8c1e111c074909aa623114c8e4530f8a5606d2986d2030e6145f60a8814f02a645f28dcc15b23714c2e1d28315090645d486153098766265a983c5730aea19f430480bb08424b6c2088ff7260b001c19050cf81020e9486752b3825e0abc1744ea39d464aca981c14f03254c0609a83ad09054a8e13192a2a5ff12842538582a13703f484d8fce93ef0abc14c89f6a5fb03bc0db525d8cf219c492e52fb823e02aa97cc11f015149762ab925c93434ad44d052f78786103a97ac10d05ed4bce05884128c071a340988602a5e30f141b08436a5df14942b1424b829e054c12552ed8a562d7a301c2bd0892172c301847ea5d7138428752e989c21432641c57d190518262108608a5cf280415b8ac8a5cb0ea486752e3a5b612ca970c2bd13f14b7e20f80aca557095495552dd881e102c05f8320a5b70c2c183840aa277054c18585c309651d8e134913b02be1d8a96cc895112e12ca447c88d111e12ca55cd2d91586105c55c52d9883a106c55a4da99b520cb46cf52d78a02141c52252d582a2053c55046619ea61042304c3c31f91181630486610c094b4e22f8bfca593172c34b92c8a59f04c44bb470d88ae10f2112c2050bba0894386870b020e4b3a386c2250e161c3438b879d04f6197c30052d18bba496410292450f36040c967c711046d454605d9150a59b02ec210917ea5971a5c93452c98c06)) (q (ReplayFast.packedGroup 6 0x2c661b184b2956b0e6c1ce867d023e104a4e8c119087d273e09c90a88eab0e6c999857513a20ed45a9474387360e7433c913c8e6f10dc21c867922951ad607990b888ab1154911444b8842112a357c46508ce118c2108b4a8c3b172c5ad444b88ce118c212844b08d22cd41cf8aef08ca2d2c0d2835b078a1bc41cd8089011a02444e88323076a127c2728b5308a6198c8a78b19037616645ec855b033e2ad21e2c46708c624f42348b3508ca2d2c49f867919060f1498a453d8c3a188425944858aea1bc2225c46908ce112c29e836108c6109459a444b883e112c29e836108d2118c5a1444b8a7a12140d286af191e06941e0844b18f91abe1ad83090a7a0d9c231846906c2108c49683cb090a305423085cb168a18641e08f69022e046c20984e50a1a497435086888a7b108429e44c398b60c9c622444b834a305422586af19221ad41b9837b0e6e31145d284c324691bde04483a08a7b119c23284630ded1216234846508ce118c210837906ee14f45998b4b090a1d0c5a683b521aa273a3a1c46508ce11a47b78b328a7b11a42338463089e0d8459a43ff8112424a1eec33f17150f2e27185e709650d66350859e834b1d0c0d283dd0a79069629e83e5079614f460a81a5067a161c25c8c43089618ac61c8359186e0d2c1ff8b7887971d5429e8c15034a0cf41988c3318b2112c1e547558a7a0cf419883dd18651d0e19e8bec834b0cf40d28bec87ff1194233846307fe48c41b086f7884a2d2a29ec3471801069660a8347181e0e041b983e5174631a40d287430d6a1abc1ec8c7886b3147c1ac87450a790f2e1e58c4e86b70c441ad41a588d211940d2435b86b63052357c46508ce16a41de435b86b61abc19f833d06762e2c06a8c848d5f0d6c24a8c4506620d2c1a38c3316f21bdc61e444b88ca119c2d4844b0eaa0ef2225c46508c6112a25ac055001d0d6e5f684b5067e0cec19386af06b62e1c62a8bbb24ae006c187802b093a126c3998f5b06b231a41b2800e86b703545b6801b06b60f3c5c1435b88ca119c2d4835b0f2d112e315844a8def10848fd46af899212d424a846508ce31745df8b8d191247ec00d83ff18fe16a4187835ba05e0ef21acc46908ca147c1ac41a580920d6a075c6a7090d012e37b804b034a03ac35753e38d4a0bca9f0c03f1fb10d7e28f835ea7bf1a6c240505f826e417a987d30f240e1bc29edc03527b54f6609e84889e871a9c2ba848d02220e826d4cf4302e116d635485770b6a16826ccd3d91b3236a29eec44d22a54f6e2788320a7b332a4650832b19454f5e2f58410a2f70a1c8bd53d58aee3dac9ea81fa999f127c24b8512967f333c6658329199116d6354909d1f7a454c2bb86a90b3e19447a582f908d60b6c2da85130ab63c1414382ce8b7f0c5459f45bb8b7e16ec34453d5811606e29e9c4e702dd16d69e881fa8b6716d42d98688a7a306347fc4ec982661a6476482eca79f04b415f806901fd4bc630e92f0a06f186c14a4c2f810240da616cc2f185a04a29e6c56f02b61aea9e5c4c90a194f262b583af0b1d41ae099906aa78f116c243506ba0d602729e1c6a70b41484634d93c28ec31a5c13192110ec14f1634a83b727861da43b5879f0f1217fc3348590a78704d41db8482a7833a4c766821b1b0d4d862b6807d220937966f28cbf1cfa0d1472a4de5a6c20d341a08cb89b9f37946e7818302fa35029dfc0df1cc54ef6293836ea7770c7496d84ed0d114ee6782850ca76f143491553b5a74a1452790c4e703253c2e04c8d369a173c2c7908d0aa76744d40ff858125b54ec687c800f201200a40ff4201829e08029d7c00700894eb60999382a7570c24182838ca75304cc175414d82661a740a682ea97a31a545e853a7a72e0e6a9d2c19309ce14329d1ccbb09ca1432982c4a526090ff62ed841b07f94e86250931ea73f125424f8562a73b0114012802b07414e6e1d791dc9bcb38ec6f28d5aa7330c749cbc323005e1bc29cac02b00894e4e09682bf00d245e29c8c2c721cd4d9e33c866d0b354a6e22f865aa3231a541d89366a0df116c94d46df8d3204dc7c9841d0dbd07b633c866d0b3d041605c825082030a6c0cf869d0ada04040f6810502124642080c7031f5a1c64392827d020241ba9c7d0f521fa1d3c38346158a12142c30a538d96fe302a8dac4e50a212c4e34d91b494fb35ac6b283311ac128465088b1294532d645b28447145127ae53e844713d5368629a8da09d7b1a5c75e52f78bce4bda943c695250d430e2b790c298a7130462946098bce1822950c5ef25414a2e278928aa49711949254369a2c60da2882c3b522094db671d8e2f065638c2929d36d2559373e6e781751ad53b2e27592529bb73b2c6c381791bb537960bc8dc29a8b37940c1817d1a8937966da81751bc94e2e9af85fb0bfa3a2a6bfcd7f1a463a840e08d349c27138426685109a7b34647098d3d038236ca7a0c1891a3f1bcc3944d179e82074468b81c31a3d07460e781d0a713016c14580f499eb00ac67a53879ace39f40bc8dcaa70b14142c4504580524df2788c117087534fe69f8e4a9db3359473981791b9134fe6ae81791b89346e68d8d3e9c2734647094e1782823c426dbc4eb02d5348634d90450b1d1e3e3c793649a3334640e18d209a3334640e48d509a4735fc0e18ea083a307240e88d4c9a37) (ReplayFast.packedGroup 6 0x168281dc55903bd40be59e81b500ae07fa7f4c36d0de13f7e9458775207e3de47f44fd78f863de27cac0890909370e03f841720a245d49084cab8aae167a618c131088a12020ecc52903b230c2648c1352581323e2ab86a12029322621293d8990b0b5c2ee877698ff02e494b47a98f5235b40e58d34818317bc06046c38d8648825ecc50117b131f622d86a309151cde39b8fe898f310d407a4c69894212642864c5d84de472a62dc2bd0b9618ea62cc0e7055603fa62ac44722f1313e2ba8319074110c6098844527be449c21841b3836602349874c45a6564d245074c43858e0bda61ec72d0e9e0ebc2b5807f219601fc1d7872d0e561b343c4809b2792018c29a838a987311bc87f4c37894212642894c33858e43da60ac3c126212fd60438bf5181f1a9c8ec83830b3d179600185e48bc30ebc9c145df810e46720d1c7170892184407390e10556477c8ed87c1236e177c2f081a298030a041054bed859e0bda5ecc41d0d360ec49684bbf8d2603a42239124977701fc9cd4ba58902449c2194ba38aea1682179c6a905e52e361d690cc8d97186c3654b8b858e4f8a5c3d39f1fad2e0e354925e96f30edc8218fb096bb0a940834b598366015c98e4b4d82ea05dc65a4b439956370a59dc56d0d3648441db9056966f1a6c90883b721e52cd609690c89633140c0c44ab58cfa411412749c5870e4ef41c74755894a1274286450f8946126c2874743894a1274287420182a2080239bcf710ee91c4678d928b25411c2e7fb859a8d5f13045e18c528c3b075c86f452d8ade4b1211cc41d0d2e141c12f815b24b249143cd810304710fa67ce86a90a2905260a48fde87bb11bc238836a878f1a0c33985a0877f1a4c13187a10e524af439342278b520efa083c259040a18442e581070e16089a083c7110e2e041a1e2c449026245a21add2111f2a4d920d2c1a5084a0d6a1b5c4e5063906960d283c507d24f641ad436988ae456a078c0f1001d0d6e233846308d20dac59a835b08420f121adc46306d611a41ee892f125a119c59a8465167606941f183e907820d6c1b485eb022e45fa1e2c36b169a0f1c92b83c48897452431a43dd834a132c269849506d6112c92a83dc86d70dac296845322a914b629685b7884a2d0a296c46308ca0dac3578467169619bc0d283db1f91130e09f82f088c3132c286440b88b20f4e0a0848886d70f4c304836a87a70f4c22984c287a7130c1b5903b034a11942308463129a252c1e983e907be102c18b83c70c3a320c259852d0cee1a043aa93b88a5b103c08f81210de214b434444c386d640ec23284630e6e25344a584c30b6e0c5c3048743163218760d284d30c391d0e210836a8b6f0dac304903b06d61cdc23284630b6e130c4a5894d034a320c1d0811f06c612cc2f591ad27ad16de0d284d30996112a261d03b08c6119439b894b129a0dac0d2874309862ad41cd85b71905130e1b5860920761cdc3a1846308ca252c4a68c8309851d0e0d284d30e85130e2318737207611941b58317129625340d286f10112274c1da8b59098612cc3aac5491edd1cde1b5836107821cda3a1c4cf0709187626583c6879b0d848a6436b8c3a40ec2318467127a24fc2328b4b034a0f3497883610e6e0f5c1c284cf1906452c1b543cd88ca118c2338b4b06c2119423184671696069439b8743079a0f5c27283c686d714f4259836b0879187681d846708c611942298b4a8bcf0d841c2459989ca47ea261c4cf099616621eec4c307ba3112261c33d06962de2225c4c3067a0cc461943c7878e30f41a38c44878f0cf419d8c84834b112c30e81a52572112c30e81a5078e19bc226917f021e12221e3c44b034a18742348467078e113424384890d4e050459b83b513890f1e0d28c6f0c390d6e29e835b09660d9c21b435b878e179a0d2c46308d206944968467166a112c5ae875506b6179e2f392dc96bb187422585eb08a645fc08b836886b7118c23481a5125e24b42338b350c3a0d6c29e84b30eaa2cce1b393148eab0f0430e41a58c3a2ccc1e081a4878b0f1461e832718a90f16197833b18650c6e2ba92e8834b18742258361078a0c6c0d284e523f62d321e2c46708c61d5218dc61d06c22ccc18d83d10e850c6e30e836108ce118c49e8b3306b60c6c191802f07890c6e185857d06361bc4046800e966718741b08b32969b2d3461e833f170d2d361a4833b16f10f161e286f09667187422987368c3b112c1ad846908ca119c2318b33169a25345a58b3b12961874205831717062d745c5840f011219bc2f389d309660ed45ac854d0b3d2e0e5a6844b16662e0a5c5c463169a11942258b3308ce2d2c2348b3b08160c5c4a5894d06b61bc45ae840f0bce2c625aec46508c6119c05d8b4a88171034205811f0cfa0e8230ecc15169a1194231861d16b92e0e232846308ce2d2c33e8fc896db04f48e74b538d464f1a599cb33169b112c5a1c45927b1069622581a5190a0cec6224b3388d21194233846316962cec599831916860234231846512960c2c0074b4388d211942318b3b16861bc42338b4b16660c5c4a5830b06b60d8c1e184b29687119423184671696252c2348b3b06160d6c1e18c829667118c23284691676119c5a5830b08962ccc1d0867d22d52cce2318465129611a459d84671696112c1ad811f27ae104433e85e70736)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec43e38883111621ec421876500fe15ac5ee80e90c260b543b98d2109fe13e43b784310b564cea36ac12d095a126c25484a3111e24bc47b895b00d201fc1d780e7212d12c63528fcc85e7003425484b1244e0bcc08882c303724102258c6a5095a003425484b10ec608347ee81b90daa4104328911089631a9400684a906120c2c25882f70586190c0dc93e513a24102258c57705c2044408a93e71ed61a2412184b08fcf4e4422747e391ae468c49f47d98d56050c5f641a3834611643fd41a383461ffc3ec86a91ed91f660d187ff0d52003425487dd00ee1f640dc904102220bdc6bf8651059d1f660d187ff0d521f643b390110faa4e6c3f782c3100e0e9486647d98faa1f7415c830b06121ad43fb80e90262110498841a38346200a1c9c53b23b5068e1c987e705aa1a6c22087d502624e6c3f783ab09021d9c3ca8fa90eda1d942b5846903ce0bec4ab87d90ec61f8c0d185dd100e1ddc22b86130fed0e4e34d84410faa04c49cd87ef075612043b6856b08d20e4c4ab87d90ec632143f149578a062c4a1c9c30b06121ad43fb860f08be201a0fbc44f03ee255c94187e31b76200c2ee89570b6a1fec34b939b0fde11a4256830706124f1c3ea87f7088a445414b926705861f9c1028c871d4e0e4c7544dbb92ae1aa480888071006255c2da87fb06120c2c14b8dbb0d6a1fdc3ea8131213536ee14b87e3020e1f9a4abd39b100633a48a987ff0a021fbc1d383070ff6107478c8f31062a10843f9485d90ba257c34d896690bb1a5434b895a8eb305546cc46d5a02a06349ea41f7889e4bd400680770eb207dc42e8063060a0c2436a895718b2326e2b0838498b3326c4b14957889e4bd4006807703ee4e6c9f68e708dab4e6c9f690e522121b523accdbb03aa458a36ac12d0daa316447b918711d51b5609686d51f523d543b390cd223e24ba0fbd2f5001a01dc42e895721ca12b4004849b09520c1425183071f7a16d40ea82c7008a14448b180f50c4e07dc432875910e1255e85390e500c64e6c9f6907f12ae45c49c88902a2e343343b38fa927ea46dc5ed939292af4e6c9f68763025a1b4c1518957088a2f6c3688fa90e2e1d9c8b884810d2e237a4abc30906164e444ab909d0cda10da9fac29718b941fe3b1812d21ca018c47b88d72722258c83f8c590da21c5c9f9c20522854fb61828309070a156c9f5895b075e24ba9f5c3ad076e24ca42ed39b104e003497a8077060a0c241c280630a6a156c8a98837223a20ca3acc85d088e1d6443641f78012126c251846b05f2050c35580450a2232b40b7927703ed458e184830b22c610dc08c86791ec136ee184830b22c610dc086866d05ed326e2228956992f1b3404e4c959936325c64a4d7b9b7635ec10a8d889c4b3894743821b1ad14f9e00684a90cf2186c0dc8f60a7cb002400684a909464f540dc80f502de41040888127023e3e740fbc24303ed4f1e184830b24454e4e47980e322c54cb603481551a214bd61828309070d445e352909c9fbb1a9416192f51fb941fe872907ea21344242238449129944264198443105d41fe3b1907f103e206c5ae883aa0ff112447b88d716ba257a3b7d07f22121dba846c0bb08191a2e183830b0bba176c46391a31215113e9e387eb2736241c18283090616113c48b8135075a1a2c846838d00c6208c9c98925222e11243b38fa918b24cb29c9d3f106120c2c9c9844527cd4e4e1d6813527d611f2846c5350ab6155c43f8925104611248465117a19a208a345d39b120e1fac9e3844f122e0eb4220868b0a6a156c2ab887f124a208c846c1350d2212043b38fa906120c2c15f93cf27264234071890f0c1610fa345c4412736241c3f593c7089e245c1d6813510464fb47c591170d16249424087671f524f929f8c41d12414fbe22f8924a65b239c35a890f22cf4cb48b353ed90464e6c48387eb278e113c48b83ad026a21fc03489210d2e12049f5c76b1eaa46f29f4c03b1931113e3f586a727d23e2c22e8925089e243c41184410a6a156c43f93930d1a24829f4c00d060a0c241c283870ab601da9f2c449060a0c2418593e507114f9e911890ea7cb018c62c88e70d6a243c15e8bdaa32310748c853c7a78e00e4182830719d21af29e3c7eb12364e6c483856b075e01fc9e3809d0d9a1e345e88920a7bf115448753c7825a208a22ac309061611529cdc58127354ef6473860f0d6a243a9cdc3070612024c1d15365860e0c242ba83a2a66b067c98a531d8aea0e6a98ad1bd218e43d232ec0930cb93ff629a83849733039c098869708323ff45cc53119f5203f2987c77522c14b4651d92c584c6291a941c13b0d523d261358f9c85134a0c1448f48a583167c2d092bd89ca400295cc3b3256b10741319260a52f093c27685ef23f5496606f9386a48b09ac7fa42398bba08e291acd7f108148be077933486a71a6c280841d06a5487609884451ffd46b620e850706a545ee2108fc8a11b1124098908ca2f315d467a40478892011c15b922f0e4d45a695a8970a2ab088410e8eeea29f157c2a784b2a29b19bc7ce457f8afe12cc2948f608e6f0e7c39b514ba2f60bbc344514988ae3da289ec64f071d449e0468fe89b6b36d42fc8db8a1ff0edc36950d5857a2c5a865c67120d14326352921ca05f14a481750b98d42168282bc1e500a6077a821c66f0cfa) (ReplayFast.packedGroup 6 0x208c222813108fa1d943a386b707320e5c05883151216468c20988c70bae248434b82390ee62144217804319fa0cb4780448f872a249422a890f01d2208a23fc44f072a414c492444f872a249400683050612113c23f8c9b00ed11fe227806308fe246c3f580fd114e11042478c6d122d113e1ca8925089e245c22e92f4891f0e5422e8924889f123c3f5844f026a03f4453847f123615b49d5853527e24132247c39527dd11fe1ca892503f7155c0fd444f876e0eb448d81f3120d0e5641183950b6e245a1cac39512421a3434580fd114e0b64184830b08c604c422493f108fe1d943b6877723be4ef21cac0fd114e0c1c18485650ade0e6c48341f3860e0c2498e41a380ea077207ec1a301fa07cc9cd8907089e245c1d280fd034607cc411830b06120e5435a890f124a113c8b38916889f03f4043848f233a113a247c57717e9113e07e81a303e60b4443f83091046249415e939b120e126c2548307091d0e5607e81a303e6208c49282bd2736241c24d800d09520c1c18482cb072a113c43f81b920c6123e48d85630a763b7c77183911dcd113e2ef80fc872b03f40d181f311ce2494411939b120e003425483050612245c36983ab1236418c0dc855b26ad0bce40f883f16ba206a0f9c4ad03e6439410780870012128c08382f302de2a840ff8671091e497c0ea80d30ef50bce043909d18ba42c433881d520d107ce0f990bb04de010c674819a83e707cc834808703fe0bcc09f8009094605bc135810704fe0bc217bd10918b220fa0f9c087027e19c417b839503e619c492f813f019202aa1cac67124be021c1708009094607e494481fd243e041a179c13f001a12a416781b921960bda0d1c0fd034611547db82c3001a12a47bf81b920d21a0c043857b0d4a497c09f82e1094603d4094909d24ed068e9ef882305e6245c09881fb0a6a4e6c48380fd010e068c1d293f10aae246c2b5938510a20e0c85841a390460bcc48b81fb2736241c07e80e9088a04c429a8469060a0c1c18583a527e211f43b2876b0ee21e242278557123615ac34d85890346143c7848c411df610bc1ca83150ee61b6c48585d725e5143e2228307068a0cac0218cf2889f11141848f2885e7414c07e41fb860a0c240fbc45f0709068e48d88510a0a164207ec44f03ee03f40d181fa8293147c0a441a383460bcc41b939b104e0ebc1158009094616d40b7880b04ae38d4405850f0dab034c65645b584de068c17988372736209c1d784ad04560834220800d095216d441f8fdd27c62e2c32881b910261b4603b8d7e8b6b0be4419830b02763e74178866f10760a5c12c92c9082a10647e4882a85e708ac17990bb10150bce00484a302e605bc7b585b503464e6c4138833075a16d4419811121ee0a5c9138253023e110441d86d1259220fc9c882f28da30c1c18584150832103441544318d2a10c20fdc0fd089e07ec0fb443180fe0ebc2b585031f6507ee0d181fb086113fe121816e88634e6c2568827103604ec3b1826b244e202c41b83af086243941078106886320dc41f849b0952204c2b181550a7636ca0fdc6a5103604ec7a440fd889e07dc21884ff21ca068c9cd80fd00fe24e447581fb16ba24d207ed39b09fe43940d1844101fa07ee22084ad041e041c46588df11c6230c34685cb0c220aac31a87b50eda114c22c88d3178a235a083c13b04d602e48a6824c81fb4e6c08390e50012128c184830b04560b5c07e80e301d2039c479890311d610fc305866d0cf223fc84e9011057a1a342ee8fcf04b2172c0b787b30f5a07ec3cf877303ae18042b584f5202a23ea083c3070616118c2338469125e249c211908c81fb08ac872812d2736002425186d50ee21e9c07e80b1016a1b4408387c702de1f9a083c7d90556041c4af8b8d12691b46183830b120623fc47782590bba49ec20a840c81fb0b5c35b810b0da21c5438f884312060af407e4843a7e625bc12c927c8dab0b5c11590e5025a4e6c00484a30db602c405a86d502de1f9c42188ef16ba251a421c30706161fbe210840c8fcf002424d84a310e201142898cac8fb302d40588fbd052e1f644778107128d1f66183830b0846103236ac7c70daa0c1c18590a7213a1f6449f47c7860e0c2c4a487d921391b56183830b217642749f5866f08261b4c47744ff834604b49cd84ad093612a42518307061613fc441889b08d201fc36a876310ee0b5c853888f075a43343b287c70d6e02c405a909d110e1f6633784128f8f0c2418580e901ce222c35a887a8dab068c9cd84ff110601fc44d812d095a126c25484a310861b54421939b110601fc09683ad219a1dac7aa803b01391b5644785b5112615ac347910489ff003403b81a3273613fc2da86d50f8e4cb443047c780d2003403b8009008a1f1c64c80690076461c43847c7a7d2215236ad0bb09ff068c034800d00ee04b4220939b093612a42b184ff0daa34d429d893900fe0ebc04d8f550ed63ec485389628dab01a4184830b126625ac15f86d512a21ad43ec918712b51b5609680e901fe3ea43b38bc5214e256a27fc1a3001a01dc24d84a90ac601a427f8d111a6a14ec0aa887089ff4cb44324431889e07dc3f381a308ba0bcc352939b213a1a94808862908820a5c16186d508ae4fac218889312a224cc03491bd09f340c45ed443188c604b417d869b216e)) (q (ReplayFast.packedGroup 6 0x14042c6447f8206117c179800d00ee15840068077026a206c34b91bb0ee21cbc23f82531716098c1ca447f8d2e3c0c2e3865b052e0b1c174839485e7040c860830706120bcc99981fb08fe0e941d8893288ff24bc1d3895a85e711fc08190c105e6098c2ed881b060a0c1c419933909ea141c469886085e711fc09c810308aa206c256849b001a12a418284a3060e03f41ca86a51efe242c843888f036e130c4a688b7041e23dc0cf84f705e6177c0698eb685e70f9c1f082f289ef094c92f447f88fe206c34b93450ee21cbc09b826305d9123e22292a288ff04e4081845501fa0e547bf84c308fe1a5c2ed846709ee20bc409881f102e03b430982a1033e09f438c87790aca15bc247882689ef1a5c40d813109ee13f445788e7119624aa27ec2a3088a2e6227bc1311036228c47388cb11d5130e25684a905862c6c41b8fda891f0c1c184887e88ff0b5416c88a288f71a9492f42fb88be040a179c30906160bcc23d847f08520bea23fce150436380223dce0f043637fa17dce0304363862179c81b06120c2c6aa8d531a9e0f842148d5683e737a46ad81c31c79040e081896f095a126c2ea800d095207cc17180fd05e6094c12c826511c621c485d875b113606dc2b182fb12c6109444542fb820612b424d85d512de07cc179826510e242ec4b5825305c603f4460881b05ee201c021890b03350bde09a8b3685e70b8c17987ef129210944b182f711b620fa17bc5070a0221c485d896a85e7206c182830b0f6a0fc40de88fa83e7206c1ca826303e6177c3da80d3037a0ab41688eae83e7098c40d842512c607cc93082af107d07ce47783b112d5040e256849b0baa206c17b81bd0f6a040c3f78425091e07cc17989470bc621dc46f84fd12a6110c23d839505623faa179c7ef0bb6177446782fb05e61dc439783fd072a11ee135875a87fb0ac4131873085f70c1c18483b3074a1fcc99988c683e70bdc08187ef103606f43da8425091e1a44256849b0baa07cc2e585ff0f4a1e743b6879505e60bec1d9881b060a0c1c23f900507f90bee3488305060e0c24999807526ae0e1c29a855b0882316c50e42f38d22206c9a2847b219a32441ca844108fe241c261875b05820bca0f9c2f702061fbc40d81bd0f6a10942478691128e21dc0f9856f01021d2a0f9c2f702061fbc40d81bd0f6a109424788770fc61dac3c48f550fa21e6c348846305f624d446588030b1204d427b81f312cd13f6184830b0d6a23fc369883a89ef3eb416c856d1f76474c8f1877323be026c910852109fa13dc30686e090ef0c1c18483b310ed1f8e348881b060e0c243f14877874a21dc401479b85ee040c3f7881b037a1ed4212848f0d220c1c18487650f3617fc3f1d1bb10061f8c1d28877a66624d23f1d0cd107517fe40d85cb24f617fc129826304b20e5409d922711861d6e2568916891f0b6440d895f127e1f8c34685cb08ce1d6c247879b24f617fc13182650a020e5443090bb12b51d6e4af81e710360c1c428856f12b624bc8d9936508e21fec08c8111024a4d1c1ca890b2176401c43090491959123e184830b0ee6477c30788768207206c17b81bd0f6a12b424d85d5060a0c1c3f78425091e227c2e5810307fb0e544858ea28207172c346881b0562040c9cd88ab116e4c345a341039036246c3f1893f125e49ec3d287a70eb61cbc1fe810323c1246e158881b060a0c2409b9263077e11047fe489f903622f44af939b01fa4aa449a448f895a094c44f88bd01fa098412a886d091e237a44fc253095a098c12c80fd072a227c48bc107205a472a17bc2f7057a0aec40942f785ee0e544858305060e3cfa487c135201d242e24d84a30a2642ec28648fb872a04ec00684a901fa06dc40d849b07c2177c44580d3244e158a17bc2e3095a126c2ea88fb06120c2c17b86b5041e0b2c1088453120f0c14185890381ae0fc217bc2f710363fac4af894d0fc6098c2e5880b255e49ea47dc3050616109422c83f091e7021c80948ef874a07cc49c48e78ade4c2a46dc5db060e0c24934934112724ccc40348d7826e49ac37785dd119d234e02186bc8fdf10843f747e3860e0c2c2ed85dd0fc51626401893500fa1622465c30706124cca421c07f00fa210a463c3070616232c8d189269187140446d48a78ade4852445c81b0fd61ed240dc4150fde206a441c395027603f445e84ad10da401c44188df017209ac12492671fb5220e12b91b890374c94185841510360c141f884ad093604f463e85d48bc315ac2f0481b88b2206c992487f81120e8a43dc2d305b203f445b4877929a1ad447b486583ca078416081ba90ab1a742c848518ad615b4421c92f273622da41bc26b0419208e8ff93a8903710543f7480b8c1e1a4c31a47ef860e0c2c84647d98fb2359a3f5d36f1acd1f666f981c11a5d1f1e6b381751b951ed63e380090bbe1ed402281730fb21f9e2638f5c8fb30c1c6d383271b591ed62ef849b0946010c28987b48f8f0c1472a47b5860a0c1c73147b39d26086c766477b802613045e181568d170fb41c645df860a0c1c4e445b5898e055a2c4d39b117915ee33b86548a1f02ec3f7448f82be44e47fa81a7041d11fe22487d4889f14d4691441380d243b21cac47f122e0c1c22783092666241c1d280fd114e02042b793f108c60e5449282d9060a0c2c22a848f121e) (ReplayFast.packedGroup 6 0x1c3c43982251166414c3ef80690f4a22e41da8d2c8f4b1d6c11288b320a61f7c22e874b0e1e21cc00384a502a2155c69e8d1b0752107c45483231e85089640a87dd0f4a08944528feb26b611141d883b3074a22b445c87df1e8e22a20e0cd2d038235923adc70f044a229440a87a5117e1d6c1668467115a111c3ee87d10a6a43623e8c70f10e61d2c0a88d7e8e971d6c38782250e961f5423382cc8e971c3c00580770fba1e9411288a520a622cc34f87d11f521c9c3a582e88fa31c3c005807720a622cc40a80630eb61e9411287d08fc70ecc36f47dd844a229409788148fab22fc4568225114a018c3d28bbf10291f465ed88ad08ce0b223adc7a50e1e21cc0a887b50eb637e23dac15123291d6e3d2870f044a22940a9849d09560544031875b1172158c34e8b1b1bd638744508277102a1d2c89047a58e1e21cc11282ad11491d6e40a870f001601dc1c1855723b222fc45984491c911c3e0a8870f0eb60c1a3d0c15103be077429a806318a91d6e3ad88bf0e96205438786a10ab60a5c11288a5025e4c9c7b7806300ea22a43ef82e50e5a1b348de90c111651d6e314875a8f3714d4993475b917e205411282cb0eb6119c456470f8e1e20523bcc1531de6364c10d8e9c8e1f1c3c86088b30e96089445282af117222ec3bc87df076e49923bcc70f0ac201d4993475982a605441628ffa8e1f089445288bf102a04bc387872d0dae1d6c456846711420b2c3ac475b844a2294097870f0e4e1e5415b84470c1e3f3c45d4759844a229415b812f01ce03e4031934c8e970894452826311751c86257849d0ba91c56223880a8e1f089445282b102a6053c3d0825304aa3fd444e46b580c64c9a31dc2c702a240ea312c1510c1b15840ef422582a6053c11292451139089631d86250c1a2284257815302a222ec112820516ba096474c8e8f1bf635c445f8fbf058e1ad474b46e18e86373a35ac1c310e5089645d813b0c1a22840a9825304de21141028b5d117e089445c8c3310e605546ac42258c1a228445d8b5d117e0814422863b0c4a054c2c285030e86089474f8155058e21ca312c6250c77183445082a31029068e0a881a28c4b189445f86a502763e7431288bf02761834450814f04d609bc44e8845040a18ec0aa8873058e30cc3a180d3193d18ee0a98d588c7308846bd43938d1e0e4a306c15302a218347fd828d051e043433682f5117e189440a82bd095e12740a780d304de17544228de31b2e05dc671460d8c1a43ac459460d858622fc30686258b9622ea306c2c3117e205423388ad0c1e0a5c1e285ff883a22ea233c0f308cd177e00481390bbe00fc886806f2255177e00480a72026021403745898c76197c31c44f7931e262420c898a8987139c0c78fe4895b022405544a98aee2ad2251c6930e1e0b9a24dcd8f1c9d123e437803b100911fe23f833706923c5a23fcd01065e33ca23ec131025e04b44de446782a60544312829488ab04bc09687e8885f00240468091001d104e34e8b0c872b0ce475a432b8ade433a0fdc69f03f50c2e669832b19ad0c2619683451d7d0c1e2ad81de860b01fc1d6900f2601097e034819f1a3908e65a68b42820719e432b40fd827609ac35282c305e903ee30d82c51fd9003623488a680130024081845512a6206c860895f10ee003407e8395117a04ec07d88031efe225c261883b11fe04c407484450572184c0cf872108f903ee081800d072a1a9409d800901fa22f4860895f103603ec85d8c4312ce0bdc44b40fb8012003407e88bd00fa040c860895f026a21dc3f7894710da220c01d8c970e290036004881b020643044af88770d3e4d143b8872f20ce0abc41d40098fde002407d800d060e206c12f87f31922040c11c81350ed63d5418284551276123c415430581fa0e54455826b1716221c209882a84bf08e400480fb001a1fbc183810308aa24ec34b881b0272097c136882b026203a42228fff25460a5c7ed839484bf216412f830705f7099c36f425f827212b407e83951efe041c261820e8473002407d800d0fde0c1c08188cf0bba0c14184830b05f6010c42c85070472097c455926b01f90bee00480fb001a1fbc467830705f50c2e493830710361fcc09a905b19210c26185830786120ecc1d283b10fe6249c7ca8942860b00e400487ef119e03ec00682fb860a0c1c17d86bc86174e6c455823910b20c2c88b83948617097436f42fb89ea242c1ca825d11ad0bce283825f268107ee5ca934481f74304081400d80121fbc49f4009820607ec350800d05e643043fd80fb095a126c25484a30012223c2ac82fb085e0e549d5806306160a5c14c86590c3623da217c13b18650c2e3fd8843072a1a6485140098206117c08190c1001a07ec17987fb01f6210c0048305060e0c2c1ca890b217601143ac88608617176c40d8305060e1a640998263055a3b248358f150b8e0ce41a289071d6907ee08190c1001a256c428885d05e61fec07d887b08aa25342ed846706120c2c67485011e563cb42178f5e81f7040c86081fb076a256a006c2f3020600341d983b103f61ffa006c2f302060034182830901f606f422f8077070d03ee34b82f302061154182830908fe1fdc3ee845f0ac20e3403187d501d2111407d447f90361a5c8dd876b0f12040c182830908be13dc23f838c89ef14d42b085571126))) (q (q (ReplayFast.packedGroup 6 0x203a0d1c4af093a09da023c1e30346011c915815103be1274252855b0a19011e257849d008e20f4157827784ee1754727427782a6363a023c25305620a7c09786930f4205440ef934d02a6363c8f687270f2a04bc3498535008e09dc319429f856212bc24e85d5091e20e213bc06302a605443058611051e23d447880750ab631bc3f288f9177623a20f1c1e3042e248c257849d123e1754247423382a638720f1c21712460af441041a3842e078c0d1892310fa2394152934d042e213403a827683470a7c0d180790466078c10b84af02a61274255814f094a054444c8879060e1a4c6e28be91aba37ac0ad81eb02ea21d417380c10e4a22148ef85db25b10a7e11981e3042e409c13bc007029e37146ae8177008a32da119c1e300f20b640a9814f02a221bc4208849053e1a4c0d187d71b8a2fa46f58e1d00fa04cc3ad81eb04ee1cb4392810b23be02c411985d704a2211a183c7d510f90b4e2eb9312853f21bc14f884883c7078c437879b11c220f403c815b042e248c0a782af1b89078e10b81e305a60ac441042d3857a078e10b807903c60b4c0ad83071081078e0a98151051e182c3cd8467118a21d44688819025e111c0f142d3829e350c0a98dd302a20a3c305879b08ce085c169830704ae09c46eb430788ce213442d88090d2604bc3d041e3977e078c86e42d390fa2104444880f04b6111c10d84a2842f054c0a88307034631743f9884105a60a3c336821685a70c1c0d187f300f21a0c62e884102b6054c0a7887905a608146e94683893a12ac183910f0346158c17a86828fe712742558307221e068c2b186d08f37054c0a78151051e0a3433b92b08da305446fc468382a237e443a430798ba0c1a247c5cb1c9d0c1e24786d10d060c1c0a7874319591d2e17a88188d07123c18381bd1f7a1a0c3eb886310de1d2c42488090c220544155844901ce3bf47d581e38a6a018c0f1474b876e1f1403c81450166433440446d1893a12bc2ea815301a60842247cfbd0d0601e424e84ab02a2123c2b18df9108222643ed88910d2204d41db8f99219a203a17ac153029e491210bc079095e054c24e814f113204ec17a88950baa09ac2e5887502b637546f182171a91123e3a5879b091e00ec420448f891e1d2c3cd803b0da218323cdc007008a127425287d70a2608923a5cfbd0d06123c3488007008a054c00581510f361d2c03b8c950f4a0a3408690f68f4b207403487e48f3701e4257849d095612943ed807d026a0ecc04e8f550ed646ec20e92d88e9701e40a882a9033e32c2247c007008a123c44c88050016054403b883d00d232520d0c1a10b591b4642082bf10111a0e4b08683057a20c2341c85f029e1834446830712b21a0c4ae87430a063782341c85f00f2054c0a7815b248a2352183c151060d18360de800b0bff01dc3da45e380c61e6a2b2cd451bb50eae7fa88468733140c2c84397872e21e415c881c872f0a84151880e85a70b4c15282bb10f10b4e44c82a1120108960a78cac838f06f400581510da101e611285ff00f24b541d58807075a1ffc3fe40798bfe1fdc11281c702a6053c0a892d521f207e43eb867d0ce219e403c8119023e45f414a909d0fd21f943f087f3026e0b5c3e98255040a039c955905f2302105422287f122fe1fd20e3c7f7044a054c0a7815121f207e433e8679023245f414a81c71092211c1028e208403158c6bf41c7844a071c87c867d22fa19c4100909d1189080611290f9029e054479e81c70bfe080448c81530cf207e408c829511ca0b4c1298bd9123d0b4e0a8814f21f219e434186711e7a0b8424e93b92455080694490f8838f17fc09a809708c608943a5814f02a21a7c0e382d3072e1fbc833820121f207e433e856500f245f440188c8872f071c0a981511c4209d46f842d384e60b8c0a888070ffe0b4c14b829f0f4a18344b442d380fe04d40a7815121f207e433e85650cf2046408f917d11b20b4c12e896485a71a7c169873120be49843968441082a1d3c1cc839706260d54208843d1282253c2f180b52495071e11285ff038e054c0a7815121f23cf40fc8679262e23e2403c74b029e054479e8930838f1a7c09a874b038e4184833820111d2119c4948445104908062208c3c838f1d2c0a88297040223a40e38879269a077c03185352239071e0a88807223a071c0e68d50900f05440e281cb1aa117fe2ff82250e9624b43fb885f0ffe25642b5846902a6053c0a892d521f207e43fc83ab0cfa19c433c8079023245f414a88d511ea200c84e891290070b5c0a9814f02a21a740998e211be2372413b8279045e08c47e147ff829e054479e47f7844a053c0a88f3d0fed1fee81b82c88fef08943a592d50fee1fec1d587fd075a24c23fdc49d094a05cc0a785111db11fde11292d502e617fc0a7895907561d0c76c43ab8bfe08943a587f707561fe23fbc5ff044a1d2c1db83af12591fce3f487e5053a1f4a3f7d0ad20c20eae1d587ec8fbf112483047dd9bba3b440bc8d8c8fab0a7c43c47d18fa2203c14e88788fa30a6c159881c8f4b224448c829b11f108060a98151051a0a3c08c86790401178609985e08eb70a7c9d4474b81261604100470f8fb61c3c44245ff844a43e40a8814f03f204442ff470f91024b9443a45ff8ce2411a112c75b044a10545a985ff1165089640a875b0e96) (ReplayFast.packedGroup 6 0xa5c0a18969029224649ae90670e5a1b343a7875f0b4f0cdc8614149808e01e416382c3112223e403493348287011c14b9187089201a4830889112320b0436988f8801b002c03c81e7000e02548458583126243044b487fd106a04b403c846b05b212bc00584ab02920b6c0a186ab0b4e23e430880e727ba03d431381290d1202c42eb800d0d1a259231bc0e7025a01e403e8047052e18d604d86c91f5203e22d3c12d008e01e423382c1129e2244074844700d24f3c81890ec829325a43fe8835025a01e42b784690f9e011c14b82d90596246423386930346253c852872d0e4a1c9c307844700ca019c36b87230e9e3eb43ca87730c6a18dc07287c120fa430c61784dd0b4e0522428c063269d21260cb8840908b3eb40e490f490870ea44984033806633ba41fc2630266104a41dc069214520de02f8531036d20ce0ac8fe309ce4e32417d28b073e4f6a415c0e902622e92413c3b7026a408a40fc4a5093a144a40dc44d083e122c087917e8aff098c9a891e0801300242bf48178012453a40ac00922c912d600484b48a7b002429e43cb80120f2a385c0090e1503c600480f0902700249d8461580121852405c0092189201e004915880c300240304803801244a23ffc0091905171600485c48fef002488647f3801245023eac009238d1f4600491aa8f7b00248cf47b980123f9a037c00900dd1ede00491568f6b00243dc47ad80123fda3d2c0090f791e860048f508f3700247a7477980123d4a007c009001d12ce00484b28eb714048ea471d8c56124238ac14f0e0b1b546e746ff8eb22072368c153029e3fd446246839ed20b2a319c633083a105c4a2463392ba106c49e462582a21f62306c6790b410b4e09882d28bff04cc17645b5856e1c522c5c56d10a90bce2ee82f28b130adc5df45798c324a3a1adc13706b5148e01c8ce68657105c19544eb85a2011a251c01b0b69123e34f934488cb2dc45d544338122313a1ddc6a91f150e5e05b93e08727114c97843078af2449a0d2c1a517f10b5e00481e700f24022169c69122650a96129938a853f098c99c428f82a634320a5c14b0a450a3616b918084f30a649a4427789d6341a119d03f1f5d08c611c8d411ab605ec64e4217a6ea35920e0c1c11be107ae0a885571afd03b6076914483d3022437841019a3a06fc68840478202430402341e38d3225720e9c8e501ce2082080c101008e15849c081018202054c0a880471ff601e40a781d310f2203c44680e70262085c1198dc504f207ac0f4820510ea078c873887c842f054c0a880471ff60e5a0f1c46300f20b640a9814f0d3e419c396872502160b4c3b941d38202054c0a880471ff601e40cf88f502a605440238ffb00f2067c1cb81511bf2054c0238ffb0aae23e41d88e448203011c87381d302a605440238ffb03c6040443e41e38c4a011a0e9c1bd02a605440238ffb072e0a32080c7d11bd5011e0058047037a09dc2ff8101088208c413b81e3008e085c03c81d323b20a3c0cf88e5103a23e447e812f0ada14ec280858a851f12742558047037a158c118827703c6085c0a88e090a7623e441a891921c2463c87741d3820208c40f1804700f2074c40e844911e90a360a88dea83a7067c0a882771bd504061188277008e01e40a8810122022072080c101046209dc0f18047042e01e40e988e5033e039c871871f0e3a1c5c36b87050f5a4f3c1c987e912323d1c87a890483a7040413b81e3008e01e487787250e4e3eb438b86ff21c6074c14681c308a6364a146c1e321de1c9c3ca828f04ee078c2c485c70ef1074e080823104ee011c0de8079093a12ac0a88e0721ea23a41468e0903a6158c7a387a4851b08c40f18047037a002c0a8853b1a2e23e403b81d186f23e52080c23104ee078c023821700f20544080828d042e011c0f182770462040403c815103a223940cf8e07051f0a7c1c182a4820301e4410882d103a183c0cf909901da040438f871d0e2e20d439187050e4a10cc87a81a306aa3e54412428d921a23c4349819f14a629c40e78d4c83a303a413b81e3008e0544349812f03a24492118c27703c6011c0a884670f3608c414688d1103204bc2238bbf03a3074486c428d88ca054c0a8828f0cda119c0f1828d0882413c173c3bb08920c1a146c15302a20a34023829f00c608c40f1869301c60a3c3058277224a0b9c29a8df885cf1a4c31b87b70e5e0b9c12e883888cb011c13b860c877720b42218830860f111c4a54231853e08c4152c6d1008d08c60a98151051a018c10b882103c6119c48684470f36231408680e3051e19b4305827700f20b640a78383091a3a747038ddf122608c40f5869107750a7e13b87b5008d09de0f18047042e0ad415f882083c7011c10b892303c60acc41e41e3808e01e42578153093a05440f18901033e37f46a6821b0baa382a0f1c1511bd6078c1298217124601e40a98151107a04bc172872508ce2554232879b11c20a3c30582d9029e25b434c85dd0ee607ac6e241e3808e01e410b892302a6054413b819f1202119c146879b12aa038c470883d08ca04bc12a81e30e5a0b9213bc153029e05446df8dfd1c0a08b47fa88e0845f182c30786112519078e03c82d902a6053c0a882551d1e375c702822f03d2042a0d1c693275243bc3e941a184f6068413e404783c6011c44c81a3056e)) (q (ReplayFast.packedGroup 6 0x27404d801120ba012439f40038216000c41280ed001a0204001807900fa15b4023883d03c60b0440e81eb0e8e1e0c5e8883883d7054c0a790511052030440c8b5d1071078e2c2849d001612ac0a880770402203a076c079010201f4006800303ce16142c18047052e042c16d82c705861a944188825101e207423580ed033e20b49c78fbb0c3211441aa87070d1230ec21b874f08024144414410b80062094040800d0006011c14b814d104102063e9800380f200342b6800302161fb43fc87e521822014347808102930bd43f08b5d100102060738079010211a4023829702a6053c22a87e905d61cb439292051f5a477c05881ef0bae08d412887e082170524001810b059e011a0a4c00d0006042c0a481e300f201f42b68007094a0c840f5888d08ba30ec20a82f5238a1c3a0f5c12d00f201f40348b3521da23d447486c70e8e414483788ec83c701e443e8b3511c9052603c807d008e0a5c34e883b029a2202085c04702160b1c00680652182244a032c07900fa15b4023829700c9042e006800302160524875892c829304b40a48961214e21bc2c2814f0e8625b437e8430829311a409680790ada0b640a9814f0d1e05240f180e70c22429c31b8063264e14d438093c90a2e1e342eb9205016208d412888d483c7429c47a41498b0a050c875885e82871d0c38a410b800603fe165804680cb4eb42f191dc8007003402382970006008403282c10eb2248c0a6893680cb00340018021008e0a5c032888111320b0c0a6887c80cb00340018021025a01e403e8047052e01a487691dd0d923ea4032896121d6248a032c047052e054c0a8903701c603e2010c047052e01e40058151100a0b1416180770fb61fa4227907280070034314846700f215b4023800305a2008403e8fb521d62232010c68f008e0a5c03c87f50fb6183c223853b0f0a1ec2001c00d0d1e119c13980790ada011c14b82d9037a0b0422a80030fda1fd43f48469010203a4307844721b20bac3b785390e5a1c94391874f1f5a1dcc81590c321ea136c032400388ce011c14b8003088e24340a68928800701e403e868f08ce09cc2b6800312261f2c482890d045e11a43b7835708b200846268313238a0c5448440658b56052a010c0e900f201f4023829705b205143a487510e9a3ea43ae87950e121b6c33580e501fe40ac7e781ef0042137411a80670b560fec2f2400380f201f4347856d008e0a5c0a293ad23ba4ea429b806500ce1cb439286d70d9a1d3c7d680e50ebe3eec0f7801d1f961bec00182ff189a1f32006c047052e00340a1810b03d6078c12f88f51062119c1608759025a252c48989610c1e052417390dd0a6a197a12fc1bd00f201f40238297026a120c27c825f0c760b0447489010ade11248668ef70eca1d9c7d687471f5243f40729187185e019403387c900f2051401180030df63f1487a425f808e0a5c47284670eb2243449180e904bd13e6023829700f21a7c8309067214a110422484450e5a018c3a784f911d2240447890fd0d42156430c857906aa0e341eb843689f3119c3ac89548907011c14b881d0dfe119c160883d10420b9c83041e380f207ac03e810b001a011c14b84f903c604d4241882510424d74833872d0d9a1d3c2d3809c890704d4023829700f2120c309806921da3d543b5872b219a419c49188e50c364a32241c047052e1114241906110f9078e03c807d008e0a5c44688311226078c41d44f983d6042c006804700f213e444688f5106201a423382c3025a43b44a589610d9203a417386279f524f3a27cc00b00ee07ac0858143008e0a5c0a8813509f2203c40e8467058620b441e844f234113e609a86a900f213e4309806921da1b1c3648f550e8e3ea43b590cd0c4e23a448088f121fa18641aa8635088210dc2ab857907ae0e3231ac619008e0a5c5cf80e30e19189e023846705862552309c87908ce222227cc047052e03a424188790586097c44c4483826a011c14b807900d213e487641eb8216003402382970fa61fe43f284670fea03a422281eb0586201412fc691243907ae023829720c21fa20e9c4670fea03a4023829705821fa434f921c8217050c0068047052e01e416c81eb03a61f4c3f687f90262039c241846901021fa49ae906720c21cb42208449088a1d3c08588050fea43f486183f90c320d5412f41d383d6050c023829700f201f4313813503a6156c993806301361b1c3648fad1f52184c07380f88c270b8c03c88250c264f343a541d383a6490402341d38c4e04d403c807d03d609cc0a18047052e156435581d310424c9c03186348d5701e402382970d3e1ad4852465f80f201f4023829704aa0b9439686cd0d6a026a313c00d028607ac41888510c6d184e41090bb1011120e31d86d3100907ae0f5800d008e0a5c03c87d30fda1fe43ed813101ce067c9c790f506aa1c1c381876d0e9e481438c90c321a2197c30586130902120c3fa844107f2097e21b83c10fe107ae006807903d624b44468831033e04b403490f5218e43b20f5c00b00ee050c0f5807902a2209412f888083d7011c13982c9059e002c03b807903d6189c3838c2f217621040ad82f510e9189e09a86cd1f0200ec85d88408293011c14b807902a6053c489892d11aa1a4c06093a9127a1cb43a783152185050e41a80790ffa00344ac8931008e) (ReplayFast.packedGroup 6 0xc2ba8021038e02c40c8859d0b42156c0d041c7a176053c01c81c7032d074e3508caa838f13d42ee8047268207ac48986a703c6071c0e941eb89ea011c14b813326860d240bf41e38aea04f484241d3808e0a5c491896102664d0c09e8415239d071e02382970b961a34300879d0f4e1e5439785ff122608bc09e848d08823f3a0d1c153029e09b47fa40ff8bb6106c78a40d9833e002c01087e1217601e403e88dd029e231434c80ff0346065c01c80d901be41ac8e783b311a9068e023829709ea068c5b692b911a9068e02382970d324ea4396876d026610548df8607084623520cfc00b02a6053c12990bb1fea068c0cf82631189068e1158259033d068635084ea833f237412a891e8217054c0a783aa80cb054c0a78ff510e9002e0058065033e1f5c3a1810a833f01940a787550287034c0cb40658016127425293b7029e1b843eb400b82a6053c005806511ba3fd4136814310d103fe04082630da101960328047052e01e40a9814f01fe3fd4129826d0e861c54426886302660b942b6872b0f120ed45e8410b829e1b5207fc0650042042c0a24065801601e417a88d90ada019446a81352321019617a814f214e1d0c42393af1959002e032802100f2002c0ad80ff010209bc4348743033e35bc6b585f701ae359a0cfc0ff010209bc0a9819f04362d04745419f9c56389c2fb80d71c4503fe005815301fd05fe0a981499c4239dc10d8d6480cb008411580790016056c032414584e2293c04040658042002c0858065076a218a085c4a5093a143403c81e7029e065c069901681ff08b471582211ab1019603c807d008e0a5c085815b118a236409980ff0ada01948a3878f23ba072443a410b80f201f40238297109a218c09980ff0ada01948a3878f23ba0724420400b82a6053c00540ff84c2095442340b182a60072040c153009738fc6ad821b1c35008600180210096011c14b807902a202c4390864d01fe020443187d7109a1a74852806500c648d207fc0b10e42011c32682c7038e050c42040b1893a053c252850d013b065c069819480db09645ec404d826a026a025c4af093a012c86085d48097000c010804b0ffa0ecc4ac404b876a0ec43fc40218aea011c257849d1f7e0d642ea401d993a00368bb8cb2801737046a0821b1ba1000e005800d0006210c00580030766000c005908b075224b2005c01d001a1ff485d801d0042201403c87ed0006011c0a98007001612ac0a784a50fae05243f2846705820dbc3ed81551ac635041c8815b1ac21f840608324803b1fa401088050fda011c14b80790fa6115400e87db059a119c0d187f50e4a111c2c4884521b100763f680030096116400e404b8fa611543f48021100a00343fe800b0956156c07f846706de1fd4307844701d2012c031838a80971a4c023829702a63c3422582530b8e18e2010c0030fda430400ec3a50ff1003600183b5074e1fb2001c047052e01e400680030042008c00e935d20ce1cb439586cd0f121d7c1a6858a804704d403e869b0ada1d443a386cf0eca1e0c04e9211069a164200ec00d003a00840858003026a01e434d84630ada4174626802302fe012c690904d085610b40a2404b80f201f4025882706722f72025c07900da04d4222842b085a01348de804b1eaa1dac956404d860204d403c807d0d36118c2b68047052e0b640268b3b255a0c1425b87651f32004400f8fad0e2e1dcc36181a103dd0136189869b08c601e42b682d902a6053c20a83350b223d7c3c687830bae0fdc9028fad016201340f7406d86ae04d403e869b0ada3eec98a87071f5a1db43668783186202748f18591002212dc036417f8006008409a800d0d36118c03c815105ee43cc240842b085a012c0318d19028b105418980790ada0b640a9814f0e02163c28b878d0bae0fdc90280b1009b08d412884111199012e03c807d0d36442c8de40238042003400e810b0006012c03c807d0ada1c1c0f78c4d00463eec82e804d0d361e348f18591096e0c040a292130e8a47e20a2c0790ada1a6c3c68591096e13d4290870703de118c16c8153001605140de81c9038601dc35c8d130e2a16bc2d687768217011c03c8937120a0b1c1618881104a2cd4474404b826a01e403e80470d9a026c0258937120a0b1c44080691049012e09a807d0d9a02743b6804b2421008600e800d00061a6c02380790fda201401087e9058e0b0c3e987db0fca04c4073819f21ea1c1c3b6874f240a4ab461890c301620fe420a87f506261fc4076c3c10819008600e87ed000601e4006856d008e0a5c3f79067026e4e0c39687250e561d3c7d6878921fa43d42c584b70fa6008422287e523f2067c7ad8f58803b0034001801d00f21f4c866876b0f121ec43ed81d30da61f92040c173028500760018135001a1a6c03c801d00fa15b42c7878d0d9a02743a78d2108924134412804b866e313200ec01d0a7614d403c844918da018c03e8827007215b486b84f5026a1a6c8668f99029e4c9c424401d80f215b403e869b104a020483b807900fa15b409a80810e0e07bc7dd85370a7214ec34d8463029e13d407687510d9e027404d803902fe007402581970f8903b66268339189a04d434d83350609012e38f8047052e01e416c8145002205fc36191ef0c221afc3bb804b0341020629b853b026a1db4366874f2382))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea44ed44d787664cf2262c53d087912be30c80f4892700fc241448f85b61aa417f448d94de055455c4483880212940228139001e01c489544819afe2ae2238c0ef001d11be508841d142511b6266843108d715d49754469a6460ea41d98a6888cf3cfc67a936a88c742a465d445d86f63e5222ac3b1091d114616f80b90251113e34b8135007646b2225c139010e04a20c4c1891a3e3e4a218c6f7273910b621683b1074e262c37b8a68885b29e44c683a50dee29aa215c3cb0cc110a61e08b328803133428943fb899246d21fcc421226d0fde018802d02510fd630d82c30cad0f762ba86f1073e4b1a120c2db048609041de83c980b604a21e2c61105560f1203fc07f0ad644121e3c55b20a900ce33e84ed03d20c82000c00100650ef6000914a877300045ac43ab8002460a1c8c001277107d600081f486bf00042dd4359800216ca1abc00127750d3e0008da886630004824430580023dd217fc0011e090bde0008f8885d700042e042e780021ee212fc00121f508d60008fe2845300043dd422780023e320f5c0011eed078e0008f64839300042d1418780021a22094c0010251051e0c38d94828b00040198320828700a40c79088824f03a490e41238a92167a06cc26f05a1000606c80d7024e000460283eb028a049c0008c0507d6050c0918c0b07ba2df41a18c348287049c5c48001180a0fac61f814318ae0d141ee8c0a8287000460283eb0289049e06980d882470d040e4411d899e051a08ac18d244903665f28001180a0f8408e80d904a604740008c05024e078c08a83eb17610456091811508e2038492b83291765049e08e8001180a302c093822107d60d0462441279816000460283eb06822ec208ec00107da301206ccc8d04422ef2000c25f000219fc091814301b24e340ac824f18162eb41f783e71ae6089c10983411831036612f80d9175a07ac220846f08da08841098b9118460f2406a83f081b30b9c9218bad028600041f283d90452302c5e480d9044208d206cc001024e048c08a811d184e2e6c6158c2d06ea036461442e780022eb40f58b7704422e4211ac1431816318c1988c7683d7050c605800103d60f9411a8345184908d60a181eb07ca302c11a8221068a2ec211ac14303d60f9411a8c0b068a31220f5c03903d508d601c800102460454907414382860f9411a42e5831e3fe211acbef028603541728b6f065a08d2172c25f02860f9c11a822101aa0cb45c8423587ba2ecc0a183dd0002309c11083e718c5050e000867f0246050c127825f05ca2ef411a822119190b961ee8bf3065e2fea12fc00117c908d66b982278426307a0a1c0010246045463081431ff107ae00081ea828b08d45c4832d187d050e26581448003050c5b980008287035c0698143044e302a11ac33706522dea0a2c441093205120a1c001031a050c06b84411ff230dc0a2c4cd028908be26593d0844f0cd419c8b8882870564343867b0ce620cc9c6818d20b100065d6814318160f74113800117de0ca45f9400180020f9c601422787de00020e4ca3108de11c461f8c35069a48c45bd4143800213d41f38b7f02f211ac2378c03028629ba0e3c44313d1051e294864d03ae158a000c4410002035c1f89237182e2eb410d8be08003051c000837307b20f940e38333065e034c5c441c788d611bc2368c77176e31cc6388c65098a16a41fa842903922d2c1de8753083a1e442e7414797e60f741174001845e11bc238814700020dac6314001828e2eb4339867b0882194c11784c5038e08d41ee8c5f07b20f943158c5118ae16a417285cf0f221e4c7ad87530efa097c625842906be0004113425fa47e0dd45ea87af173908d6237847106d630d20e3cbad061a051c11784410436240c2378471246e0dac60d4147975a071c17380d705fe11041f88145077248dc2d2814709be086c5e34147898a051c953821b1831051e26281470e66124c10d82350a3e148412f923f17a50b9e5d681c705fe051c2208bcd1926312426f8da1254e1ccc06b81450b4a124c28f8521171d071e0e383e519160cbc63a41c7828e13041f286730cf6110432981c7191a0cbc63b41c988d611bc2368a1f1695071e17f846d08e218ac1738bcb09be0f6463d85a905d616fc0e3923f06ea2f5c0e482f58a421b92175c46b08de11c45aa874116710b9e235846f08da0b9c5a88b55088a288a173c46b08e2105c18a8b4485cb1074235846f08362d5212fc46f08da30741e48c66846b11bc2368c2107923202117cc17045e1104237846d175a086c5f083c9120508be60584410cf619cc1e387990702194c235847117f630442c3862b09ad08064be8979088625ea0f7c5010a0a27ba0f5c123022a03820f1c221182d07260f581e3247e1ac45e081c91751078e35981cf03c507ae5d38b931742070c21486d883c72ed42148bb8838f31ac2148c7a833f1cf41a7417f800a01120a2d24907e10366237846d08522d3a058c6a1225902069df936c804315242a984b2801701a48c240038006002c2ba80810042207c2d040218102002c0108153029e19bc354810502890206010819f010200840588801038e25741d9817e8163002c85d81a301b2000c2ba8047052e177405887e9038e1fe409b841d268615fc27a90b91009071e00581a1827a035c8e740b18346036400590bb033e) (ReplayFast.packedGroup 6 0x4fc2cb925f05b6028c0de80a1200216fc144848e8e9f371c65c474d88021d2c2cb925f01a6029a3a5c4350d0d1d2619d832f1ca11cf68018748886b155c200c4010b390b3601f8471059903c61b78435071d017602e80f106dd0aa61548da51b5a0cdc65246d599b60cbc66f46b9889640720e8c1d1063914de35480d324bd100605186d50802085c6578333067e14dc81a874088031b5405182170dfa1d0435c8b8308011bf63a680588d730cec06f87ea88031b5439e81ed08021ae417f44018daa028c10b84010d723dbc92a8537064e1d0235cc1bd0d7237e236ac0a3199e06f43a5805316be15dc1dd90031ff2133440986fd22361b5419f8e411abe073472d46d5993a33140e68cb687170e2c78f834919ed0e2e19786d48553329c1a4832f19450a9e1f5838a85370a9c14d8a0f0552286a3a6d03508d91d2e0de86891afe028c3a48fb90df91d2666792c721251d1e7208343196d1d165cb8c0d039e2eaa3a0cded1cb51cfe6ae8e4b030a32da39ecbcf181a070c5d545f189c617c2399c05b036e15dc409429b85360ad450a42a785660afc1538b168c1f1a8432a40a38146167402190b507024daa051c0a3216a010c1c085090c1e1cca051c509216a010c05181bd1bf247ac39f89cf0e791cfe7228cb7067e39041f283491c8d1cf639e8c9d1ac20ccc6b2473d839a331473a83331cc91cce09c8462865b32746b0832d1abd1c9622592c6837f2f3c0df8baa8577356c0df8de8838b0ab415c82bb143504068ca8101039607146a547218e42072c391cd6b068e359a390cd33068e34ba38fce7d067a39520ecc1bd21be0762370ce2d1a4e072c6ad46898f52357469481cf1c99028e85d81bd05a242ec02180a3037a44c480982c9206e054c3ea41d9979e465c5cb40a38dc2028c8c6868903b1028e0de80a30dc11b461a38e588147010c09c90b10146021c36846f7849a1c3c337867d1e951b8637090030dee06342ce46f78dc206f45c186fc8dc306f437086f725da1e2a37bc59d0dee1b860de90b525da1b8238ec1f500ed1c661a183371a051c3e31b824c8e1b04ec91347098c6e42aa380c0d50e011c1e02d9270877b0b841de800527a620521a7c13b05b63e447e0834e8e071a5c7f991ba8a6714cc259470181ae064a37fc05b03711bf635c8f8a8df71f5480946f7970606440534623899618fc1c8461f852a187c311434f89ce0d3a370c6b90b3d1b6e26493cb273e192432083908b6316c42248443144919ee27293d6844f0b740c382270cf51b6629983ca8dab0ccc68446cf8c3e0a52309c6770d9d0ee630983b88da3462c31890df010604a2366c52f0d991b3e29986368b371a842cd432580020c92366c28703691b1e1b286f08d870b3c09f8071226218340558295010a1afe0a9800e8d731a84168460d8cda183235acfd71ee10916122829484d309a40cd46b380020c8a321c3f702d118ee321863a8d6318dc0c346ab800a204a347c08f001d1a2609c80870c691a1e0de82d08cff08d40b7467b8c3e12ca339cc390bd612ca29dc53b165519ae2ee865f84b23fc2325d0690ce2497a311c623096518ee32581868c730a1416646378bda17a4259463583ce01e417081af050a1e6c0944631850a016c59e4613850a04a2308c6410c92061a2e2c5c50c22336c1938cd88c230ccc19f8ed28c1f044c09280aa8bf320dc1c445e58bca17e477a85fb1dd517e62fc85fd1ddd17fe1c0837b03d217fa303c0c701a204a22ffd3db0d7917967598eb10bee3aba27fc4ef09fd178e58e83a51375097e6d8825f19420d2c6cf425f867a0cfc6544009808e021c004857720c644c412f81d88bab493c15982b513e1173e26482e48b8b3b6c66e832d1da9170632283588527011c14945bf819204a22ddc23b240116ce01480530b650a4e3de829281b7036c06581288b67011c00745af8c5618c472745ad804a4aea2d5c4a70415169e0d8800e8a77096458345398a7614e22d1d16b1571163e9cf850c8b171424010458997061452249c493076626ca2b8c53d086d15be337867d0b3d15ae12784e30a1914ee98483a9155914e64cb899a8a6f37bc7324483850203d20ffd1a71c79056e13f820882473e1438e405982b6010c0ad819100b2359471a83ef044239da02cc1ff099a056c0c7800308e6271c2848483217601040c88537024612cc1f583ef07b2003c02c85950aae156c168853901de464a29cc25f2325016606680c30b3e1a142e2927304120e2c07780588a6f19d42cb83eb0186033400781f50716145e02e805980b20c12275ce7b0c563a020ffc15b07ca16dc4e390bb24ae056c0c885b703fe271c2848003031e13342418493963a26cc12a8b0a8907475c33785e9024612ca0ffce37065e38c20adc3e50b6e124c2758483004a00a40ff84cd09ea00e44e380d3019a145c23c85570b2e3e740ad4517938e120c012802903fe133427a803901a611e428984e10b3e1aa4350815b82b611a427cc7c71c6d048e2b8812289d70fbc0698d6509bf39dc1108e3489bb36b479a821b1d5507fe7b58e1303fd136e175820c88f31efc271851282b7056c23e8479163a04cc4bd41898c6212420adc4d708d2062458e84dd136e056c26d44dd95d60ea44d544db8d26096c176cf4105d906261d983a5134e26d44dd825b02b6062226bc4d7168a)) (q (ReplayFast.packedGroup 6 0x1945248a47010e2e0c51d80bd09ea096a05ec087017a16742ab80650012167429a8a47010e2e0c51d8a49027e1a9c064413f80ca002409f8a3d010e38d43b783a523b2290a09fc59d02723e541bd906c817b010c0cd40a58ce6061a043c0a5027202f40c5818d04da404c05391310b3a021c13b85fe817b029409c82ab02b21b1409f84e70a82422405e846f0aee45b40288812827f029409c82ab027e1a846478234827f029409f813902b21b1403280091492090483180872026424c2d986390b7d09060048065014a04fc2ce8535147604e415582350d4e291c064c0c9148504fe05286a9027e0aac120818b031a09a4869913104ee436a155c1590d8a00a489883f6848304fc88786a9014a053c11a84ff20c615dc043901f04820ef211ac1590d8a4074844860d0469029603280092006029415590bb04d628d451b8009217601945238139047228f4169841d06560e947378421147d0aae05290530556010c0cb84f50272029411c9013010a3f54136825300120efc5498ac3154a17740048ac30aae15bc39289ff0b464cda1dfc2ab0086065c27a826d0272029411c825300120efc5478aa91546177493489f8877f0aac021819709ea04e40528239202602147ea826d04a600241df86df083a0e9454885dd053e27ea1dfc139014a08e40048a9715620e942ab856f1406168c95542ab8272029411c825300ca002451d8a3d05560b4e8298a428557291c1d286de84731a8484740a580ca002405290bb1492002485d8065148e278c1299319213e290a052c13904a6002411c80a5032209b425690130106021484f84f505563af41698a93158a2a942ee85cb0c021e9c39792b313fd0b4e20e82d31556180c4fc42d384b62a6455985dd074a49aa155c895001d029611c84f504a601940048a4904e228ec52385cb05be0ac412d8a4323b24744353842301be0f7c819926f014a0b44770425b8b9610749a983fc847308e402181968473167429a80650012292451d8a47019208e452140c9826e10740644239a3b21a9c819876e82f71b649708aaa81970aac16940c985620efa032c1730192032c03284e718fe11ba05ecc7f02721ae2032c0c908ba05ec5c18139095a002411c825b0456019405c824f254219bc33b8357017a003c04181f5215d08e611c8d5a88bb032c064817308ba139c2a0846f82b21b1409c91310d7111760b980cb103e117405c82df02720324053901303ea0214007446388be1a8432c445d819605cc40f8c3708ba0324232813903da485c3c5848f0f5a1334231445d819211940658173001213242ca8597014e207c66792c1181e1174166c0d726f1074e3908aa48197032447980cb02e64a2c06480a70b3a0e0435e40ef8aee36da065ccad019304e40b9803f01960b3406581730012034c5c180ef019219f43df875124da1dda064c1d30191032e06486a102e6032c3ac85a088bb2ae42d1844b8cee19ca065c0c90d4200246e780df23a24e1c2d0867d22f2168a064c03f027205cc06480cb059b050c66793d320c6021c399845082df09941308aa8819705cc0648139007e479c06580b9029e1f54007845103ea45b2065c17301921d649e18139007e112c0698b83001205bc12d82cd09de032c2d18e36889711749ed42cd82e6479c01f816f02d2127c8318733089503260b980c90dfa0b348bc80d308de0c9a166c2cd23a2037c23742cd81a60b34237c0c901de2e0c00484f904b611bc3a844f9819605cc0648479049e13242b7446f82e61dda166c0d309f2032401f80ef1faa05cc667881f00122ae42d1866f1e960f2a077c173007e04e440f8f95096a41b2064c009019219f42b985751b9e037c93a925923a22ae2064cdcf01de436c06440ef8cea1682064d3c30e92037c9c380c9007e04e425287d5001e04a407782cd08de34fa3a4c1390012037c9c38ab908ba410c93a445da0da11742ce43278ea61d2473083271ca91dde37e92570ee738bc1938e308edf16742d0837d08cd1d7e1688e2c8ebb03bc706474b94060adc565473d8cf21962392c2af13fd1c869618ac48db30ac41578a0483a3337c775834b1dc902968ec84e503a2029236ac6770db11b0e36186d506920ccc76e46c399ba3b9419b8eda8b9f497485c45a3882a168a29bc7fb05a105ee362853702f605d45b5425ba6fe2aa412d8a968a6f1b145ba8177175d10d620a84190e2228fa051d123014510060ac816b05271b1411a40a3a12a1eb2004c4010aae028c20085cf070232ec20080a3086a14dc2e78009231a1b0c898910f09ca0a4c14d40098b2e132480184e700111b0e21a85cf196e028c20083811c820cfc72245cf814610d4023807180e21fda29bc0a308020e049b580a3086a011c200838100e23cfc06dc02b001d028e0538401086a040405181bd0b9e14dc2008435020214a40ec81bd22324be48b680db0e4114de20084350202028c0de85370b9f173c39e4537886a392c0de8101080214a48b692f91c8a07641a38e4701b71c9406d4435886a10040de85370aae1d2c86d8fa3014e4bb43614325828e46c20a0c4151f4a29ba052c141014a385c192401b80363452279c5eb09e51d662bb90448a6f14dc3a547539cbe394c1948e6e8ea335946e481751c691d366af8e5d0436387a21ac74d086a1d2c3a890130146207c3ea47518802) (ReplayFast.packedGroup 6 0x38da15dc773008e050405b812b0c8a18f426785d10576293c2a684b30c6e0a4c3df44358a8e1eb434642bb8dc238b47b382ba828302dc0c082d10baa1dcc05b82d105fe0fbc76b40b7827602dc3528f9c816f1c34095939f0276038405b8fa705fe06040a0832319e10fa63c18776852b37e42f8868882570a5409585f90d1504ae14a83e9052e10d417f818105a204ac5218a47148a278c51d897f054a42b4327844505921e64520412b852a10d400183e9052e0bfc37b81811f8218d452784510256197c53d8a6513de29fc4c787610d3e419c2df80690e5a04249ac465f8cbe17c492685fd2349197e3f585fd1bed18d60ff8f6703e50a561f4843505fe1bdc0c08fc102763e447d380e1016e404c09d8f9d0d4a19b414a8a43148e29144f18a37147e197c4bf4295800618d41528d73059e003c14a8053157d197e20c9211076e1da4389865f14920b0c51c825922bd197e2ee81310cbd18d653d89ef14fe263c85f8a82895b18d416743e9886a0bfc0c091cb0cf637e45218a4714761a2c25683e88d1706047ec80b901761de233dd1cb008e10d417f81810bf217c43448a43148e0fa451d84ad854a171c33d84ad147d19ee1f683db22063f222f8c5f11ecd13de09d8806898b0fbc345443585fe16721f4ca43147629144bf89e3217a292217fc515086a0bfc37b8181001241041f48711098a1ec453787d8898b132437b87af08f10fa600483e9086a0604262867b149e13da33dc381091d131621a85950b2e132405d8fa50cf6044c00480030042096e2a4825a886b145417f86f70302161482086cd0f7635fc5218a47086a37cc73f8d67098a34ba3ddc6f70d9a1ebc2b787be8d9b0fa417f81810d9a1de2262c52109891de63bc8a43148e28ec3dcca37147e097420c8e368ef3293c0f946cd817619ec28984cd091d0bfe17f85148bf3054437b90af0be33f64029879a85ff1bdc0c080091ece17c4264900121be165c7fc84e309ca0bfc7b5916b0d9a29bc0e587b08be300247b383e909ea06042f885f914de46945238a3b147e0a7c4f145f980120fa40c08f790ef2290c523897f083a33922f8c6f700123d9c2f880bb0cf6144c266856f08221dd47b585f889ef38dc65a8d271c6a026427b45f187d206042f887b19486291c51f897f0832339212dc35f04b50fa609d83e88f53291c12c8a368def0444814418183020c922f8ca4f03fd060628a823109ce31fc07081110f5e04ec8008181103e333c2b787a90dee1de455c85a30e2220bc01a85f120811ebe00492391ece410484447a984623fe4266877526f51de6344871f05911dce7a287730ef2393a12bc26504ae2a5a0c0c1811c6d1e9e1d08091211113b617f84b2863b4a8418e89d709da093a3d2c2a707111e862258343198a32740e78c988f3b084c1108eac8f330f6c8e44181997e06046b34793888e274a3c8c3b116251e3e1a1832919a502fe3888169251605ac05f93d68f1b01a45ed4785842a35623c1d1551b22087c6dc4779844235723bbcd871d5e088c76647739e8a38b23b7c7ff07351d8653d83b7131d1d6e8e482ca8c63129c318475388be0e3a3a8ceed1dd6161c77247499e0e086c752473782f23bc2399c23d050204a21d2cac1074a2aba357c6af1c751c9639b928a8c2719f43094721892a4062357c5871c7917fe2ff86ae8e1f078438781e48e3f35fc13f86888da31b4438f470f834e0b2a368c70f0da2394a387c33b0dbf0d0473946d9854a21a235cc3df041d1ac65a98b868bff141c2ff8b2e8d5f17fc531468d85be1ac2339d30f2331082e145920d041518e681f8fd10cb917b62f6909087870f0c25946318932158a0f7c1ef145e141c4f642a5854a4d7c71d85f71c7d18863ff83a082cf059c3f945ff8a0a140453245f180be003a119d28b09e208ca0e5cd671a5e072c72345b188e616c21a7c143069d169e0a885a68b7f0acc41d458b888a20aa0e2c2ad13ed05ee0e2817a889f0ecc2274235846a162a011c3b7004516ce34a875a8a8343e440a44ff89fe1e9209fc13f17c510a6310842888db11b402c43f58d4a0fd2010c235004114ce1d7905c8a5f075c3184235846a000a27fd2d500050a4e0ac829289f304b441144ef8d2a46ba1a9c3b106a513160e786ae895b04dc3b0448fa6ee4dca237c153100511763a58aa88897357c72d81cf1a5509060048003048110fe02b805b06090f463b98e3481e303c41c443c787120dbc229838e85630f1c15883d085570aac15782bd083a2cc2125c24d04961e82211c70f029e09221ffc1e103760f7e0f0827f03c90f4615e8a16878f28b41578b2c85a7092c4054087887e0f442624065866e3ad2004c2d300ca01d4004406580ca021a09fc6c502ea2eaa032c0650dfa002409f81e1078e0e241ff845324790a7e2ed829e877f2bfc5678afd16ba2b5a1dec68d0b961802195ccc706863972169c043010d09e613c90d4855710747918a1884ef129c29785f1030d09a63bc840e84b7112c7e442418f5a14ca11cccc11b9a05dc6b44235801201d49a7413f8ab6002205ec23703c1021e994800880cb42cc004c087027e01940048087170628ec9628087017a04fe02180c9a6061bea05ec0bd0012021c0328139047228f416983a51c6902f603280090192290c8e884230d4e02f4043903324de0dac71840c98012))) (q (q (ReplayFast.packedGroup 6 0xcc846468d88ee2d5c20d8b5514422d2a019c68d0bd64954015836300651b7e78e8a18844f089c1d544439482290c2218a4882bf057c8b044db8dbe136a3e3ce811c46086c6b347c58426387a3e0cebb04363a423dec45322b51eee848865123c91ee62ad864481330264738443f887e003a39bcddf0e6e364a3d8c20f04211ebe32f92288417016c105429b85362a6a02ec02d00b91d1616190c883b307643a246d580060024448453d80060024431452b8cfa1b52043c53d010d09de29582768c47191c311408181021af2381c41d0e051ea653a844514f51e665628abb088e27fa23bc477145628cc2218a268f1f083410847838ce24732150c10325dd071615c81c50542283a23bc477089211145b0477993f227fc500835b12e51c9613793e28d9b14a4963465f8cde197a342cec30d0a3b1a345c3251fde08c2342c5fb0bfa3cea2f8c135259d17862f081d0824b049434286f08bc30d1c1a48ce08b4b1bc41ce857d064513662e184b885c31dd432e86cc829706340c5826d073e0b840a541dd873e4a2c0ee44b9885e1ffc378414b87360e740168c468133330404c8d30803f052c00f8514893710bc378414b8c8a16dc2b08381003e0f941ec868b01a6094c138849b195a29bc0a5449b8c8a16dc1c08373003e034c1ec83e506fa000c11d87250935052e67285f080bb07c40b4401f8c8a0df400184d100ba06441f28373070209b49ec83d90a1a4c6c25084e5041a1d244e3801e80bb191400183810ac2052c0eb84b92412034c165819700ba033c140921b07ee086225cc64507020dcc1be800301a6035c9ec819707b21ddc24dc01f138e09ce217839c82971584322838106e60df400181bd07b2126c90483e501a609b49ec86ad041a082426d85a504e61de497f842f073a078c292828b0bc20aac7258deb1c9e390c6e284d90972052a2f0cce50bc2391a3bcc1a700b9126e2b0864506e60df41f280d3032e1ddc9ec8cf10556126a3bbd3db073e1492057c21b1c4d007e65e8d651cbe39c47108e671a5a39b4009801f015d191606986448ec30a041654283847e0a0c0c34749885e0e82398c7491b351c4e6b487e71cad1b7e16e8208835306a40fc46c7801e10bc36346d18da21b7a274c4e923f51b7e73786df1ca51c4621784b507391b5e0ae92008c8b4dac26493a2868b402c1f8431f868a1b5c19e833f1a1d057681f815c811f4ecc0478093063d05760ae93db092a4a621e5cced043633220bbcd6f1ba205dc6634095879645aa017c02f01290e4631e8645072100de01b800e83f30b5c0fc447788ee2d9a370ca8314f611244f746c182c206a40a8800e8a4b44d47b8920085c3065c136920085330a644f241dd873a0e6c048937c82bb40fc9ed84ff274207e2008c15d00221b048f741c99aca39cc0c28cbc80bb033c170903f0dc20b5c0b08f6103920774007852500ba48bc16546f99ad23a0c0c28cc0814b3f2434080a48dc307e4045868e8daf33b41a58f0e84f3311499582788d9b4a2c0b48db7005a0e8a358c3b307622632279c7ff09e50d1679d8f07068a3412081c67102050416082827089e70c5c279468d8cbe103a345cf7104e1029605d840f0cde029233dc5030b19029633b867d0149197e33b867d0d0202920b7c16f25a112be0b582930c3612ba328c495093e12841078708895f0564362816b02d2190c1498005095d0ce69428f251dfe0ce478745e98bd24daa0e9c1d30ca22cb415f8a168ca30ad41598a2c801704d4005464996be37e212acb0f04aa2c92320c3e1071d00060008129028a0234007453b8a7609541318b10806f1e6c01b46378c6e1efa2f4c70d0c821efc2f484e3004215ba320c193149e17521e4cf7b09210ac615883b30bc10ee602b83c884af095c3d44395a58e0ee2185c0c70e390c261ca83090615185630a8f868c6b1eb42cf45f99c9e39343158e488bab38bc2ea8cb48197262c4b889910196260a2f8c985131645a44c845e1a67e4d2c4bb45d5867e38d22dfca430aa30ecc4bf43959d720e5466845418a423d8a23bc44716b5071e22481c688eb17442e984b2886b088468542ab85560ac220cc57702cd0dee6ba82151b450dae8b58a6e863b3a446c0821b1d7501963c7806519a10bfe2bb8540824713040918156852b4e5c1b54141a27e3ce205bc141052a0c9405b82f91476291c7e38fc10dee04f42288a3f146e106c12e8e36857714145634295816e2db428a4141828202dc17c8b5305a106061be80ea828302dc37c8fc10dee04f42288141149e1b820a0c14103020e046f24181808e0a520a0c047016e0a545b686b082574f6c18e40b7816e06040a08a431476291c0958fd9017202ec3dc412b828206044bf82bb052e278c52380b71476290c0958fc105a20b24131861b0ca21cc439686d70976290421e91c906f60f0451f841919aa498404c8d38857705040c08a47016e28ec52189e3055e098c20e8eae828302dc0c081411fb202e405d8a4f0ba9050609581410576192432080b705922e0414b853505fe06047e0800308ea10d41528a7b13de29944c78a7f215a17842228a6d20f629d221ac5470aa210d4103870888eb04ac0a082bb0ca202dc5c082ff0302293c1528e371c7229ec4f78a65131e11d423b8069224204242df42bb816e0aec7ec80b9149e02ec0c085d594de) (ReplayFast.packedGroup 6 0x6fe82081fd096e05c2070c4490f2503262fc80e1019104fe30990aa82272eac089920b1825048623280d3027d046e362815901aa0f9406b85e88227044c090811b17c5048608982df05b6293a08dc2df1ae61b140ac868105b60412089c11306b247ac16f8d730d8a0b7408d8be3179e2f7c5f38275045a06fc546411386b20b7c6b981210cea044c34082db01ae0f6c08d8bff081e0fb424581c51571046e8f5811b05b614da1acc173037a0fbc5f587e717550cbe6b48d31039e3a1214ac1650c6d096e26781fb072108d6264858e835f001c00182e7100d067e04791988333066405b418188e23f4a06cc66f047e136a02dc55b0b2a060406c819f031a40bc004800300b606bc075c68f1ed5016e19780d9033e14a48c592c700b6078a06cc181065e165c2ca80d9070208d41c1835f06b20fc206cc4bd01d6096c0c0819f0322142419785970b2a00242ab823505d60d6406c848f06e6102c14a839a897b096c0c0819f032214242ca837706fa0a549bd40d995720364080448da1822ae212dc181065e165c2ca84c90012000c12d8234833f156c0c085950b2e0cbc11a83590aae067a205c3810fb214e426e419fa1760b443b941818302067c23d8326833f060495e937a830306042ad800908164af41c0848d19ca0c3426484f5016e094c25e8ff926f20dcc4c4898b131e4c742348697033e261a25ec009257a13240018ccf0129123600484c90006152495e80950012102c2ad92bd091a0aa2197cbf7097a165c5ff859525820cbc5f844bd8b2e044c2a28bff02420b6c2ad90df046a12f40df86e317cd12f697b8ab8896f14240cd44ab8a2a3fe42f4449d80061d2223dc007272911b60c7842d80520112185c0d1000e0c2a205d39508d90ff606780c50e390f4e33786a902090f2e337857a872f1a64300435383da183a0e2c2dd038a2f9a19cc19b016d07ee35084cb0c7a151c2ca85c109d905463d591c90411004650180110b6e27fa008c151083a0044500833903f64a0c4fc433993ea0ce44f1800712e60bcc50143398022280485d89f903f707ec1318a028023280c003858508e600444fc82630ef1004619c911700210ce600886291406001c4b98135255a1dac3c48811101a278c33d850324a64f142b38569013712f42e486e48023280c0038973026a4ab43b8872f140a0d4c4fa85cb07fa27e4008876313c6140c9e24011800e25cc09a92ad06a61dac7aa87651f5a27cc19c856d1f7601f459d86bb0022026a1a9ca051406001c4b981350cd50ce67a689f282a305441d9800912e50c8e191869b257d0c8e53c869514f50c860f0905703560b2a18ace2f0fce356a184ce5d0fce35ba15dc6710e7908be0028045800e011208ac11501a6379208ac0d31caa359c3f39379045e3a046b38bff04461f1c723811504764c8401681e28567014c0ea828f800e01da12fc44d0782206c2458677256d067e20d85db062a067a124c08f0cb9091618b87ae84571a5c34d8ac6834719a4948415187622802055c0ab16620afc50c413989a21912085d2e7154d038631785af1d190326742862d1d0d030625e84b71d15028633886790ca9021612485ed2155020e260937118a5020630d86a30ca901c66ce87190109010e3d489ee807f14043024033829e00d400740078012001c02185150566001c01f80b902720b7c0fa803301a6001a019c033029e0acc03880068067010c1158dcf02161fda003c0830012145401f80b900661bec252814f0956127400381530846030412983230101020e01f80b902720acc16f81f504da068c0078163032500fe004803f0086145401986d101aa00fa03ad37b23d23792037c7471c8d00fe01f80470df500fe1598033001201d401f804301aa020c050806e81070acc03a80430186035401f8083006604e406485890da1032600482c905ba1f2c050c4a5093a14443684075856601d404182b302720324050839701c23f0405b87d1213a192c23d81930cda091416740a1810600cc1f380a10012145412f831f04424d8a064c083006600240508515149e4d8a050c083019102266828ca504363332042cb3f1b3a0f2c3e6821b0652342a041c2b300ea0acc019800905760464041808501120284147800f02a214dc1378743260a1af215dc0d320250ace0538043007e00cc00490930106022406a800f094a127498285111cc504c67c192d7057502a61848d9904420ce203cc66f0cee440c1f68654806700241f780790566010c3e4803307ca01c40a78dcf0db100ce00482b300861f2403c83ef027200cc1f2840b07b202a42ef8089029e054c1908dcf07a642345374097a7121142019c0090566010c3e483e50b6e0c4401c80c307b2025c8bd908d0cde0c4c019871510be14f4404886902620d4a04bc0090566010c3e483e50b6e04e405487d50c66189404b43d389ba466c9e0879d1b690c8691892550bd645ea159c13900f24bec8f84225a3921a0a055c74b056a0acc51940978e2a210203cc13901a602ac3ea804700123e84044858300f212940a88083010a1afc89880a701ae0fac1e983d9012e01d41908537211a09ac1379279044a211c42b88530c6610b429647cd9946332c10d8cf88b570f7c2d583fe8417082c09447c9899a1f223aed1f50eba47ca3e5c1f5001d1f268da846c8f3327f43cc4033a2f6)) (q (ReplayFast.packedGroup 6 0x9d40048003006206f48d286890f420fbc1f5861500e3022416840318a164f440c785090012000c37b8031001e01c489a93db260e3fa43d7407180e200240018031001e063c044805104ea15bc5b6937b0b460fbc1f586150641021e09e845080e300240018031001e063c044850b27a21bdc02882750a1213d4038808700be07840df80111e3633944cc899f053e2652043c50904ea142c028818f0012000c018800f00e20a9c9bd40718012000c89a93db060e1eba032c2791c5900c60c780890a164f447e0805104ea0024001800502c2058c018803505b601c471b806507de0f641f58615081a2ae40f285ab044a1a342a340718012000c28593d1000a0b6c01a816302c2063c044805104ea49b429d89b30b56339420e841704aa143c1ec83db00e1014628593d1031e002425a913500a200140b08163005a48e45b681bd1f820d3c08d937b0a1609d4284800900060dfc1f78375010e11fc30a868c8237063c113850b27a2063c13a81730b0a4dec08d82a904820a6c28f877b19fe124c66a429b87163cca120ccfb1e260ccc79340518012000c028800e844f0dd49bd40518a164f440c7804f00a606fc028805300aa013c28582750012000c3099041096a44d49e8818f0a120d3c09f82270cda1a841208207059609e4361405180a6142c13a800900060154309804f208201449e886710f5a15d4228810f049a081c2dc834f207201cc92e82d105360d7225ac50b27a2063c25a81110be217e40298055037e3c6c7b88f79096e04aa2fcc0090006003a2f8c2750012000c00280350bdb15bc33044b58a164f440c78fa487af06f47b387ea853309d41c74247848e279c1518a54848f0abc14c423f847e091c0c94153800e19341f781532279085e590841d1649054e10b86470b72054c2e98634842f16e491d82c5041a09fc0a985d3096a0dd486083d707c612e47b889c71cde085c55c41578026055a25ad23b058a48e4327838502a612d216ccd69043a38e20d2c1a505b1178e0d28f5e8bbf069435b45db8c8e18fc0c345d181ae03540cd424b8d7e092a166c2cd07660ed456045c58c360eaa2c4c557138d151e7678d8904363a521fbc4290cbd0ad615a8544879b10b4382425f84be19bc3368546841700c40b1820a84f70fdc2c4425b8c9a011c12d4157898241e40ab41af832602da0c1c0e704f505f62ba83cc82eb05f40ba81831bcd05f66de817d1a8d044e08981ae837f044c0df425b8226096a28bc1130a2d0ee608983b883f7044c0fd45c182261cca141c1130505089e08982268417044c105443f822610fa1d5c1130755000608980008b63044c3084277822609da2d7c1130c75169e08986228b43044c35945958226181a2c7c1130db51626089867e8b07044c32143f782260fda0a2c113028907d608981f486bf044c1af435782260d5a198c113066115ee0898e0c860b044c18242eb82260baa173c11305cd078e08981e2830f044c0c34129822604a22a3d17f07823c422a2c5e307662c7229ec113077206ea29bc6b113160ed453c435d86ba39120dcc5a721e106d624b84c90c921a22045c113037206d437f808b03c5068e8c885010762068a1cac6a907290b6e09e82da898f0224138435d83be37e429c43018aea46643d342cda53e2672122c2450b49061608982cc814f029c0c241ef93da01a452241859a5a39cc6b28cbd03de04c40c28069131a14044c742fda6d6037c36841d9800e271a040c2c50101046e1ba803307390126180804906b9044e0898c1324162eaa089c3ef0236044c0ec8bab17d61b140bc87e682430104007411b98120bf46068113175604840ec811b24122f7c109864506290bf65f58bab0242044c5cb81d9098e00640ab86eb0e720bf208dc11b00b514b67858e768a234dac1fd8cba85b30b6436e8f9687331a541cc44ed83ba271a0c0c04703010ff608983fc83d7044c0f540d98cfa036226ec2c30d95097e20f825e8273155409c44d9826e001c2f84493800e124a25ec1730d1512de0a984d88917044c38e4443894a19421cac5a104ea167a16dc4250f6d0b361dc81b683834d9c00480030d42194c2e8870a81130704044859c846f30dc8104149a4ba167a044d11501120b0c941820900121c3416d939107fa031406b80d303821aa409d859f1f1615bc7b78b6d046e35fc0a4840f0a721234737414987b60f6400e8149067e1d32077cd7f0b461f1a044c70d01a64a0c85d81c10d52167c07785731ede4454386813b05b6002461b85132042133465d92db028a4b8c60082cd08d21cc404480d706861372166cf9f0e9e0cec16641c18e1a070416ec0d700b5070686d85950e1a070406b80ac8383156c24590bb0aea15dc33c85570e1a4454354813b096e0b741b9837d07024a747388443038203141ca44b7801211a2245c70d01a61aa494190bb195a03bc2d044038806023a233d3a50335119610c84b3074b059410643958a52075c30e839483d34a941d2404d87663d5c02641258afa1bc40888119073607a409280d3066213c427281948817001c4c9439183ce14921acc6ab00890c2e1098e2a85bf0654149901685bb16842ba846684eb14242ad82750aae165c02d82dd213a035438082d102f644d42e242dd8012152426480030f5d09d61f2805a845b044c18541fd8b6228a20e2c0c91491) (ReplayFast.packedGroup 6 0xaec3ff92f7090e0d8c774873714dd0d8e0fe868d0ea10d7619980470133010404c43338f4a0c6e199831b06e6011c09288170c120d668fd8272869f16b4030c42f00c21bc42d292f70ffd0cce18d855b06fa391464481d886370f94069831b06660a1e1b9828700b10cce1be8c8906360df41b984d1008e0fbc2f282a10392126c8cd431b81a60f641f781c90aae016c5b6837d06e6179430684371c960d1c23b8ee883d338b42fe8e4a815702ac20e81d280a700ac02940bb8176043c20841d182d60eec13841c98636359426f81e9039239bc0e8834d1ce50c6e1f781d103921b420f4c0d3197907466b281d11ce207a471a822107da39da0e8c1d103d3034c18d81e883a307442658d651c6a084c10e8e21048239120e8c1c903a20c6c22083f0865b139418c431b8392036c65e84cd1cde0cdc08d8e5e81b7001c37e805901b6004c14341d19aca074406983d903d3072424741d19c6a08841ed8e76839307246b2822101ae38d20e4c3e71ced046e272829481970dcc79f40998a2e003a00bc0170112035c02d80d30ab605ec16885e11c89005e003800301ae4f640698535002e191409c838107de0f641b9801f0a9e49e413780a5014e29bc04c8ce50582032a053c70509da072204cc53714de074479a82231b59005e9cf8319014e035c069939f0c62001c00193d91bca0e0426883d906e6158c92384b9023604040f48799039202647088daf1a76005c79b40a781ae4f6406780d3000e0ff4168927905de3e44137831b0a6e029a18dc7050392070c4e3431989920a52185c4d908fa285a183c17b0ebd0b0e16193ca85ff139c14a42eb899a0a5212fc44d04bd0b8624f849705290b0e79085148553170410742a78aea4e7214fc221061502ae055845c853713240cd42999342265214ac51300261432144c375099a40d407741c58cb60712143c4cd265e420c28640ef88d60e6a06dc3e50006133402c851706c60c6c06d85990939019600982870d4e019407780b680cb106400982870d52293c14386a10d5215dc20c82890dee42841658064851315dc00480030d56130c21f8f3c850f016c7c5427b9c8e0d047204279856e1f7a13bc007000509d6272820a84d3001c0018495093e0a5212ad13b0845082e230801320b1080654a82f3000e26720fdc3e50bd1070e0fd8775038618e20fdc4af0399070e17082c3038640fc0e6c16b0b060a2420041c38a621c1c143827a838305ac38241b78aae166c89181c08323004c2ce41238026065a077c00702fe000c61b8ccf024606dc0a28773019a030c06a848b05ce016c9ca92810ade03ba0a2d02109961a840fd8634824715dc1ac4115800e14da087c00700063e94015817f001d03d6560935d154d03b634b804c80a700941d1401384162db4009403d8012000c363403185960f7c168401384ea0024001805301da03d485d8013193a0d0c6af83ef07d61854018827905963572018c3d907d635a48e4868c8027014c07680f5006242ec13a81730012000c00987e71cb60f641f783eb1d1a185474282230d1a1d6c7264031841600c417f819304da033c0628275001206f42458d7f007a1a22009c05301da082c01882ff032609b406780c504ea002400981bd039a070c0e7848b1d4234a401ec3b9036e01c43508276802703b4105801307de123a009c4c101da082c01881730b0a004c6638dd106121dec01e851f040239aa009c05301da03d40b987e71572082c018819304da09d42c2822300260fac65c874d00de1dec10483df04fe0de43ab401380a603b407a81730446086c1058031032609b413a80090006161430a8013196633040a8868c80271dec0098521024638946fa815b1c9103d61058031032609d40b980090b0a39fc6b38079197e045400983ef07d63a040918e7a81db014c105850b032203b413a80090006030c02080cd087e003c0fa81e1090103b66b38e370442084c10e8e811c4609047234053841600c4285827502e60024001858500a639fc6b384c100f203b43bd853f197e1dfc0c886ed1c6e128c1108e5507de3a02076c5190a3e148432f8e691be6017c06d8193022a0f6413440db81b610aa03cc3d72349014e076805300f200147ea808d090901e6076827500f20f641ea838480f3014c2848275041603b4087840f0cde3dbc0189257263e142c00480030cbe14ac1fb819300f204340f140798012000c00080f5035a0a147b3868900f243dc3cc817b00de0fac724410f822e043c08f84850289014e05d80ed0416142c13a800900061044206852b07b20a64029825485330024001820b081a0f64007804126f509561ea838c81db082c13a8009000603b402a85ed01da0154004800304aa0c64007425581da0dd492b937681db142c2848009000603b43d78255000a0db47ea42558a12002400182750416003c18c82550ade4b7212ac3c107aa0f644e240ed8416142c004800301da14c404a40ed841609d40b98009000635fc0f080bb211a0f6c1ec80ed07aa1c4c30a87988483054c5c2420b87c2082c380420186ea14b2070c20101c2275422289da844f0bac35c422593660ecc29d420b841600c41f28298841700c406880c707ca142c9e8818f02e6002400181f5045a06f41f3800f006a0c541848221065906fe0ff831482370d9c2b84051805a082a018c051031e)))) (q (q (q (ReplayFast.packedGroup 6 0x472c04a922b03b602641c34141824e472c04a922b03b6075c2af855b015a0dcc1be834f03b215840568fcd02761edc336915b07de1a1423b8140812b156c09382870abe156c6348127065a1d54085854f021e3f3404a866d0242456c1a24127853642743548466821f001c1bb810f0ab61ee41c1855f024e02b400191cb03ae0d3c1c54127a76a3792087c45f015a0ddc093800701a605141378089021d051602d8234824f117c1ea80ad06ee001c044813b273e3e74337867122f64e9c1c5410f814e03e2085c01304b60c6a084c42f0c4103e61b881c881db16dc53c8043083a03e40768a810b6e29e44f68043000e263409d810904a6172c1e28a5705e20b040548537001504262db8a7901da2a044f68603008503e62db8a79008610744f680ed1502298c2db8a7908924a8c021400b8892002a076c0070b6e14dc0218a79083a117c4c6832323761d9c7d487650e2e04d44f680eb14c6042c08781ef01da042407c410f88be15844dc8b8b09ba182c1358a5706022942085c2a30572295c522856109b903ae15792b48157004c94582be8003043c84580eb0156415c0ef81e505c201ac2b7800101a6042c04480d7002630dc81080090d860aac158842a80030024001801309ca4a2c044879b019e0414145800081d702ac0048003024e06a40754127821e02ac273801308320742087c55b0155042e0558013186e15640048003028a0d4a055c00901ae016c08581a101561a847b78539039102ae0d080d700b6042c00480ab1c8e072429c8ab9086600f2055c05b04a600240e485391ede1aa4055801103a60ecc14c410b8d1237e40de80091ecd03f60038f66810b02148f240f58a6e0a9c23440e989c60c62054c5b71582001c4ce801101ea02a414b82bd05462b2454e80fd158d02a6560822b1582001c1668011024e2af42298007133a2b040748ab7082e46ec3b4879f059a00440938abd015203d409d81350daa043c564810b0b8e0f6c8068ac71e06475412987b725ad043e56080e9156e105c16684491e5d042e0748ab7082e1a941fa857902161f0c3e3410b82160fc2054c0f502760044560800701d2035c1e783e501aa0f9c1f0822b059a049c55e91c9153a1b4c564861924461a947ed83610af2163c1ab80a881eb001c5608aa7055a03a455b82cd082e03d2085c373244503a60748011084218241ec83eb07de45ec7b8820d0cde40f45608e2501d21b542228abd06220fdc966402784de009a074c007133a043c56080112182097c5648abd01d2111c1008aa702161a4c27c4201821e4b7c56040fd81fa1c9454a82f31489043e087845f04022b1c2108473000e0b3420e8f2e8403108408786d50022111455e92cd085249fc2f58474821f2b2408784490021043e2398007021e2a9c08582cd20c1043e0088ac90d2211cc003810f04de472c16682bd059e049c60a8abc821f2b1c210813b04023c6c135810e8403080452240879f821bdc043443f88a6179a21cca430aa2290c00483b1148910c6105872109c613842ed43fd800e0ff2215cf351b5a088c772415588d2055429c441f8e0a1046152804287a702241c543ad87a6093a1c9c137026a27021aec003085e0e2a154c2a904190ab615782ad00210a7e14f87b286030a8c1ae403d8aea00f20dac1bd03690afe009830082fb12940be414b82960772134c26d04d1097e20f825e829f053c232429d81a61eea0c3c29f0f8105d60ba87dc810b02e4042417d892a13ca059c0e1076a07f2051c361072612e2021c42b08a2028c523847300861b8454189ef016629fc004898f087e002e00590cd0212189c3b340b380862a0c4f780a3148e0ec415f40a380862a0c4f780a314b202cc53f90ff082102ce05989ef014629640218a830d52156c22e86d281672994215847300861b84541843913dd028e23980430dc22a0c4f780a314ca10e421540a38582219c435847300861b840de80a3149a001c4c780b3011229fa051c043150611cc37089ef21ca069c532842b056e00244c7903f14da0eb483040438822010c53f83b70391010e4f7847310d20024350898f089a15640448a650d3e118452c829d08be028c83384310e5a010c3b6861902fa15740c38a6d07ee29bc9804461889a156430d82c508c51176004898f075a3dbc536444d8012263c4f78a4700d2419453691bd0d923ea42268a7505721e32226c009131e27bc523806920ca29b48de8f550e56155c350861908ae196414b9067089905f622b817c887f10fc00483b114fd11468458a7a889b0224532443188620abc4f7443f8766263a218ca7b001210c44c744398012263c15b843187664182215c00714fe263c211c3b503911046003898e857f0afc838414182823b12206c1dd0e09100616091ca87af0ecc59440b381663ec21e9d1731fe90eee21c8437022e3dca1c5c9c70391012e025829f0f0a35ba091c12307a50dc629b911308d10db6044927885cf04641734367a666000c139402782f60b440134363a54200cc33042d985b239221aec0e722dd0c6e634902083d34a2c6db83a080b307a472340278392009c02c831b0b3a16dc0ec4027808e009c1ae83750b5a19f41ec917b09d21c421aec027008e0dd424d40278622009a199c0070599009e1f2833306c20dc418d804706ba1bf423d80450862009c01486710aea) (ReplayFast.packedGroup 6 0x9dc40b427b800e272a139c2770f6d096e13b879a84ab001c4d1400f84ee003a125c007130109160038984846b001c4cf422b84ee12ca10cc00712e9080600389b083f7001c4d241f3800e26aa0f7c007139907b600389d883d3001c4df41dd800e26a20ebc007135d074e00389e083a3001c4bd41c7800e27720dbc00713bd06d600389ac8367001c4de41b1800e27020ccc00713b5064600389c282ff05fc53b81c714e5063e2cc91350329011e272820b0b32139492b802b082a001c06180d3272a472c0c7916125420644207832d052a0f2c0da80470332415c0074199a4da0c1a0c8c007272a034c2cc818f254200ac0669257008e003c217875d0421057e02d80ec80c3001c030414384c2098c021412b88be04aa0a0c00303d904ae04881b6824f0b8402c836e8243000c7b74119a04a43a2077ce891d1618ac74140cb8fce362a059cee50696337a030c00300c1028e6b083351ad5002602d80a3016615d40098009273902ce00981c90012422c23482652311028e0de80a300123d9c00181f28147000c0ff409580ca050a03bc1eb00ed023e269824080bf45841c5405b8006167202cc2bf0a29007e0c8800380be016c00f800301964c7200fc05f16da07242a980090ab6017c02d801723120a942c48053003e0164120800303a23cfa02fc05f00060f9479f405f8aa607240018009002e004c2cb80d500be0dcc1be80ef1ff208c481e846880bf004c2a980170955008625083a4803f007c26b400380060354010801707ca4f6c2f440218042035400140218042004c0a04021865a000c00b8021251607ea010c003002e100c0479161080a0c5c3ba824d2166457410380208007156c004801700064e5405b401f856a14e2001c003226a028a001c01700be04ac02d855b02be007c04a80090006049c7b88f790b8602cc2598527090a0464878820e8167005c0048003053610bc09085170909017e04a855b014613c489a93db24021b5c0498529090a457402f805b208618347e480090006005c2a9913b052204847e0409580b642cc04a801708f602da04ac05b014644d404a90431f91028e00b805b03290256203840900b613c49ed85750b620e5416880170aaa02542a58254812b005c0ca81d70dad018600184d1014643042c48373012a0f9405190c106e616240018273014643042c48373073e15841c0800309a202cc2d680608167134400180a3218215342c48373073e02cc2b08017033102ce2788525078644d2051c5b703a616dc2a789c706e6000c051812503660d62051c4d106fa271c00180a3002e06c423380b283a70b342688373037a18c400184b9138d07461f78017009502ce29b80b30df1070e2d581e1035608220d9c3110f5d06c600b82c2835304a43b0825083174bf42c6417f884e27ac0e3844513e105f62808505008505a626682fe82cb046416b858282931c3c16841458a6645d47d8406180c210bc89781b3036209120a0c017033504e6106804a823735e410a8db881f718641b44081899602040038003052a0c6c97484e521821d240d040b187420682050c397240647da040c431000101ae273829500d6063408d406b80d612640e8406b89924d540a182c503ca196c050808101f61454035932906f20e6c058406b831a44d49008f79006a07940ef82e108de01aa08dc0910a2903e63e181048123155c350859f0ae6082c3508148811b0ee40f040278506136a00fc529106e4b1c2424017803e156c00f8557004e046c0bd82d1002e007c00981c91c820cf47254027811a009c00b408d81f2007e32283ef0392034c00b80070236007c09c808d0b1e065a046c08d002e06340c5936a811b16dc00389c70272046c00f8003002e13441b98141028a046404680910592059404a8121032d05961cf81650ede13c42dd861e82cb086436741458b6e001c4e383730de215f41ce801707b2035c06987770632065a0a0c0070236007c2db89c706e60e7c09c85290a5e4b1c0f141398236001c00f85b7027213441c083730392271c166839f06fa0a8408086cd0de104e606980d7091d049e250816502f9046e13780178b6e005a056c27b1c95005e0e481270aae02b41bb8016815b046c00380ad08d21c14093842d01f102b608d81270a92155c05680070aea077424283dd21b61c1404685bf000e0b4403b8100824f046c00389c70a6e103408d837305f902b609c80070f72156c1b989c70a6e07740568704814f001c053411b85ba1452087c4cd023502c6058838a80af015c02f83a281f3035c02d8de507de0fac2e78016817705a401681e8815b0fec07740538112014a04acc69065a1dba029c053000e02543528561015a09bc873826b027649e41c581c30e0a03e204ac053012a1ee41be8016812b014c00380ad273e0514137826b071603e433981c080a712c40a080bb00a615d41ca405382763e7433782f10176049c0d48141012a043c97785630a4e014c923903f0c620c64915817f0c42003c8fd92930af505fe046824b202d02ee0d4814103de02dc003813b000605fc7ce866f0ce202ec0e982e7074107be0d481410b2604ec7ce866f0ce202ec0e983a102320cc437b41d3a3f63f042d041a983521284200872103a3083c02541a981124e7a0d0c0070715050600380ad07a5043e26884c90da102560938141021e)) (q (ReplayFast.packedGroup 6 0x904726402586823a2200fc00301a6331200ccd6d00063314009c0d3044238f2004c71f2475001e07e8df88007001c72d83e51cfe0d3419b8002800f0cfc0e440039d12043c73240018012006402d80810112007c26382430002000c2bb802505ee01ac16440038012006402d816905c2007c00380032516422402c8005005a03c40f140098012000c009805a804b001c00181488013022400c80012116007c01280b70eb2002416882c902de1a8430d82f71c6e08a42f78ab8804b0064003801f000600940148095007a05b404284a10d71009601a8325004900d600c8007003e000c17084e702d201940b6928b000a01641e34025803201140128e3700e200d467884e702d2082c21a8d9c806b007c9458ecb006a1fca038c01f085a0062022c01f016e00240554025803e422c53780bf00ca016a00cc05b008a006400f85e9004a0bac2b984cd211607241458479044900962f482eb09c6043c845801f046200941f28e36804b10541b54019a116007c00c80f50391006638280250032007c0448045000e000c0388a4f01721efc7fa84a90cde089a038c0db008a38dc210859907a1009600f8039008a01c418c830d0e0a00940018007003e0b8411783c680e30224022908b003e09841328a4f16564a8420b821680330114000908b000e007c001858500e2024401c822f0012037405581750aca2ae49508257063200640bc8f630792146431482d1059e1aa460a8ba306dd02ae00f908b0155037606a8090815710e40e44091808a17a400f83e5016d0116022805b00e300040488070808b022402d801f05c2001c0018091008a4584055838906ca0a0c1ff81048157007c26380010172016c003800305d600c48e140458392007c000908b00b6074427a8253052e001c00182b9059a084434c82e90e521e7c30085d700620412000c05b003e30dc048902100021dca01ec00700060c8a00acfe1058a31e2003d08b002a034c01e81c9059a04ac003801f01120cb402285cb1c7d011600a8039003e072401e8089065a0c64186847b07ce0c9a01ec015003e00960228025049d0056088801f00b6005401e8c37082a072427a82530256022406e85b703a20504168841901560ae400382cd0b964da2055c121050e02ac15481228283007c2638014807b00f40aa814126f505560b4805a828300f400f882f06ea123a088c05b0002005201ecb6d039204ac00f803d052a001c00a805b0102000c9bc834906761d3c1bf8239209605da01ec05b003e0a242474015807a0554039803d02aa000c71e8cb5011204ac2c2825b2116074400a8e2f06fe0dd48f88e39021a04440e4805b02820a0c24282cd000e0ae427a810f087a4544315868d26d100560de84bf002a48b418785411c661cd46f483790efa075471c81891c590556044812b060d00f6095801f065602dc210842506620a8419a83e3007a05540e44335803e17a489a90890d790cc619585771df20a3a195c089003e072402d832b0512422c196c295059a099c15c432b8bd201cc0198cba8647323c387401b89f6176496540198032006a0bcc0030b0a05e46c6922d1b0905e600185850fce05d49168178864301cc19043199c5e32d406a81c9063232d218dc17301b60f3218cce37068e036c71d41799bb236140bc8ec082bf066c192815e862f108435a430b86563a0207cc10501f248ec1f8419f87e6067a16fc66908250b6e05c83ac8587005c6bf416582220592013c02707550ad6001858e853f000c923428b80061e2a141c0030add0476001811c814f05cc05341b9856a06e20ecc5ef05b501460b08050829707640a58705022b065c08a424f88f63e6a0aac155059a001c2e58d6e84230b342e5800683a30a2c26c81d1058507be0f781b707522d220f7c3b5074e07ba0bfc0170421047e26782408207040c2e286568197032c75c411b9c6e0a7c08d410ba1d6014a084c5b700a503a61db890f2421014e0bf80530006005c084858f18d20c64074832d2636042c27381a10742047c127878e82ff000c28a81098392018436880d526d502ee0bf871280a7014c05d855f0006005c06a84668177014c06a80030392018428840538616000c0298515000602ec3828115039102ee00187750342466405d40538abe005c0298195065a000c63481090341014e1858003002e158402986ad05060c5c8cc831b0cf24ba416f431b8006158402986ad06160ac4141c54f27b644d401a84f1014a0c6c1af828286371604623414f800a053a185c31b06161b4218dc003063209a428a431780060682185c06103910c0682b86be85ff0f5c0f442f386660722009c013024f0f943204013802630dc1168089025601cc06a83e501ae17a41f383cf07c2003c1c28035024e47243ad87b085e3099428183990cd20ef20e8c13303a1001e00384d680bf001c02f402f800e00ba13bc27709ed042613b810885cf001c1c94155800e055216ec00706b903d600380f4806f09dc01b42db84ee0d8a166c0072311026613b80988587001c18540e1800e038203bc00700ed01e60038078844b001c11242bf84ee0b6a15cc0070a890ad613b8470827f09dc09f429d84ee0a72158c2770e91029613b80a4855709dc32f42a784ee11d2150c00724710a6e13b87088533001c94a4295800e11a2145c00708f90a1e13b842e8507) (ReplayFast.packedGroup 6 0x17a00ac015166206c407a805d16562864229802321fe2c52011c015166201745958a19089206c407a90750cc62c7c1aa8144802b019405f80e301e62c5408b810d002a18640118b25259a10a4337855d0555008e0d88ae700fa0b5407d80f500ba2cac34d82e7076e008c5848205016a069414685df0086094c3b2925b04e5008e02e8b2b036203d4573802300fa01348288b1e809b06c4573807d01ea15b422b805d16561a6c173805306c2105c026910501d2018c0218039071a09b48f84015817e03ec22b861900ba014c0638b2507824b342108429086e029488185d30029031e02e8b2b036203d41f980c71b86092458f40c780ba2cac0d880f506c2370c58f40bf81ea017459581b1229241ec58f83c11b862c92032c0071551017607a81b118de2c7c1d781c8808302a4003c041021206f40038688808306f402083fd056608b414c828f009e0c1419c82b5035e05a403240418212010406880c7037a35fc05f805b05c2017438040bf8082035406b81ff000646a42e8814700bd017638380ef0b2901060848101019201040018d7d00ba07fc10a80bf0e3e06f4167405d823a0db402e844b234a000c1a091a880bb01046be8d7f234a000c08080c9037a047409d80db235201842fb826f04d60bbc021870500ba12b40e640db823a036c7c880411afe03241b6815b0095047608086870191040602081bd00a903260848688808306f402086890202014c2678b53053d010602080c881df07c40c240c987de06f4064810901de44f416840ef9afe06f4258813b05f23e7416783ed0cde19b414283db065e45ec21d868c8193072c8d2811d0fb102fe6ac81cf1a49021605f83b3076a0212041c01707fa034c03480d700060154168817b00b635746f58d2902e6148403783eb0192020a004c0ef001102fe05f83b1033105261da83b103d9017e0be80ec8003000402f40ed800203b2054c0010151050600082fe827f00041994131800207f2095c00118d104a600085fe824f00040984125800212f2091c0010b4d0486000856a822b0004943411180024bfa082c0012661040e00092e881fb000457240f980022bc207bc00103d103d60008b2e81e3000459440dd80022c02060c001038d02fe00081b6816300040da40ab80022b62053c00115f502560008a0a81230004568408b80022d8a044c001164502160008b6480f30004581407380022da2038c00115e901a604083ef05f901061f683ef002e0e3a004ccc3006e34cc7458033002e000c0608d6b2352002473e822304360f647258e271cf20fac2d48e830082314c0b9870523fa08ec140816503c50106603801700061ba437387810efa0c0c2a184910bea17cc28e851b0692178a004cd6b006e00cc00b8008806f0004019803703920dd406f85b7029500de019801706fe0724034804100020684860803680d3000c077834709d501061ec803306ea0dfc02081c906ce00040698777014e0452020c4890f06121a01bc00103dd00ce0008033006e0a9418d8043008206540308375039209ec092839f02e201a40c781eb03b101a600081c906ce09ea030c001006e0a9401981090636010c02080c3019a01841dc8d7f03c202a4211823480c31afc025403781aa00ce01980371c760884745403780020c940cd80ed039201842c38002806700040e48d6b00c2000c2c3815f00660c6c53e80ed0842063a019c7230391006634481e5055a004415e8773006e01a4019801880d3000400880f704a60af40548fbd21ce2b140d182ad00222aa415182bd153e1d145654059844217ec6b34055a182000402a831100660f9402c84b1006a012c14382c905020c1423380b680b3000422f805307fa01643a286a50ca6185c04582c305e5016601983fd00aa0f941ec845f00a63f8416480cf006a03147e4828702520a0414287c71afe123202ac05300b20a3c02a81f680cb01e465783430e8101660298752806700cc94d40379a6e34a41118d108067014c0bf86a308b6040a00fc059003e0fbc1f380d30079007e022805908be01cc86082c5058e076c5fe8fe1006e003c138800100e6096c1288033003d00de000845f1fc22ff43e1917b23fa034c10780d701f2128416e803706ea4e6202cd0c1008a0b140ed81d500b2019410782090886182416d82330f6a4b4c00080b080cb012c02cc04503aa016c16381db0c5206f42e986470c7e054c032806900b210b4192405980d23f7c0de8059027e0dd41f38e6280b3293c7f28059196901a600087051fea03b452786af0391019624f829305361c145278d5b00b21f9c18c405b8002145202cc0031bd2356c2908156808b0004860805308be0aec022847b05ba02c2022d0c100a64a6c1f783e7007b000428a8de4806b00040d04025897e3df43cb401f805a02c2009c3e50212007c1f080130709007e08481268033064455580691435004e06b80550026000421283e703421dcc21f828709061652009c0d707ce012a004c3e50012004c11080d726c5002600080130012088406b801907ca0c52009c00907ce0f9418f8001002600660b9851480270f9418440098006073c0098d7d01ae002469382131a49004e00181cf01ae088469340038006331406a8d6d0006331400c80131d19006673f801907de396a00cc01f1c7a00647468025099635b41098e29043a))) (q (q (ReplayFast.packedGroup 6 0x1ec06980328037034c00d800700161f9c3e2831480370424003800b018600a411781eb037e088400d830880530334009800f022600a4033403980720c6410e82131d35006e0848099098900460f5808c801705cc1e6817300b500162db803f0082006c5738005008601f450382c5014a03f422f8053002202240368acd04da01340b1831715be13f457080fb001d001601f800b0009017690c8291021a09ca002c01b000a026c029804303ca006c002809b0086018c01f8ae901fa07ec052805303be06749038a070546039c8838fab15c2110491183db2535001600d804115d2006c02180530022022402e80051599017600d803f012603f40fd85dd04b214049a0400583be06b4002826d04d202e415383cb049a33ac35f4041807e027c020403f807e0044044801b15c6017404d401b8b6e006c020cafd012601f200dc26305c60744020869d000e140403c82af25661cb43b6806503e622d445883b5107e062c00d85670ad217342e480710dc901e610c87e3141101c609983b50141010604a80dd008201e486080a701620abc95c40418c5200440448071012209b403e80a70082004c04340418022022403880910c5201f4053813d017209b402082bf03d60ee408481e080e318a4058813300fa0374053825d0bba02548f687270f2a172c2bf85b5083601c412f80f8814314042e582630035026e04d80a900fb01f405040a980220224052909d0cde429c04d8aff014e2bf450483bf0b96041c10187c3228645ec38d8aef0f3e16ca052c0a515b601f42db8ad6814b02ac56d825521822b5c09a809f15aa098c0d140a180162c12002c00503560602049ca0d01362b9c157809b15ce024c06e83b726ba41840a68417088211145768af315ee0d84840407d813e024c0058ae900f2107403e409f883a002c04d809f0022022402e8add012609bc8e58297213a19b4337807924221d9438b806d15a6041c67582031f1e2be43de800e813f026c00580071515026e3528011213a0222049c00b002202241008093000e102c16387248127075c058869503f6098c10c92b30e5a1db4032c41d08a9002e0058065000e102a032c00b03ae01940fd826326320862032c0b10022022410c805d04aa0ec43694043800e2a12005c00b141a025420e8501017d002e005804301fa0ecc13c4043801642f40328ae680170044044800b217e43fc0218065826a11241db82bd0232199c8c8400b8022022406e85cb083a0ecc1e2800b0156017405440439512017456d401182e6004201fc007150d00f600983e88023022401f801100b6148a008c011008602241358065007a04ec085886503c203141dc403d8112010c008939104d6026c01f803900b600dc06b803c80cb127c66781c0807f0044021809f05820b1c0498089007e02841328cb504d602942818064814303740eb8a0d15b643fc582403f80860b04163808901a60a74061803f0e0a08dc025409f808602248e590e704d6026c0698cb7198e088c64e409b81021c840e040938126010c16382c1013643ac021409b808602240538afd077e140c132826b00b638ea049c0431f7a029c0448afd0a063ef48e590e714122bfc15e85cb1c9602047274011800e024c205812d0021024e0038043012643ac5434093800e02a4544808904ca068a021c0150112010c049809b03e6141486082010432016c0eb812f056e1c1413380ff251603240ee409b8846024e02185b7014d010e00a8089008602c41d982fb01b9010e00a808904c200540498089026e1a7c01d850505da05640214093802a0ec410c80eb03ad02260e4824b076a03b203fc007017501ee266810f020601ec1f283eb27b101ee158803480cf0a0401f4049a392054490383ba807f0eb41044025996e0d34725401b85be028200ac12900b616dc00d8007018e005408a8265009203c44888915076a00ec01f815916321bd437987a30f0e00942c64049818e16dc02483b70281012600a80c7003604a409a82650dde4d0422781a30bae0c4c8a88088804b09942c882f10cd2159c2b4809b0c0100560038129018e16dc595801b026a03d434d807f00764d845738b1f0b02024c58f8015164e03d434d83b3026a247450c86df1862209c04f879116f21da43b3807b00ce199c2b3873b1f52162c1aa80490746039418982bd004a0d42063c1b10036099407b85b7036607440d1406580b6330a021c05b0e0900fe382801b80860914076805b02520ed40638a672182014c530841d1676324452587690eca001c3cf87171476034452e89e700361c0c01f866504a6293c7bc820300ca392c0c182c514a9006e0768245008604a40638a672182298420e8b3b1496001c51d80530036019614b8065048d006e0638a67218229841228043025203549a0866501da0ed420e8c9109de016c4f3801b0b9217340038a3b0eca1c5c425884f1c960b1452a80e705ea09f206ac04301da09140638a67218229844f380d114ba0ed420e8c910ece3ea4527821f07f212ec52f40d181da010c09480c714ce4304530841d048a2cec5258dc3033e296a063c5b7018d032622c91c4818f298407680430252107412280bf8b964f1205ac31d030e0dea045c14901160ecc06040a581ba01e40558b5d012101f6131835a80cb069c0ef405d85823172026cff50f7e054c7f040238a0e) (ReplayFast.packedGroup 5 0x4dac00bc00d00f60fbc019400d801a01a400980090016005600e874d06861f1a006c00d00f601a40048028801b01a400a80090016003200ac34b03910026010801500f600248e5808f0065002600a807b00120fbc01b4009802a0fbc00b801b000e005403d800b00320fac00f81270011008600a83ef002a009c00d801500420fbc00cc109000e005403d800b03ca006439f83eb038900860108153023e00c2010c01500f6018400b8039003f005c00581e107be1ae410484a7047a033c00f853c8037008400a807b0016066c0cb80250035009e03d8036804b005c1fe81df0602033c028401b802a0fbc00a807b0016066c00b80210032004c012801a8043005403d800b0336065c11d9321005e00b200dc07b1c96002c0594015807a005400d800b0042042401380b703be069c91d8772802b005401ec01b007a0204009800b00de088c185403d80164daa00ac0050036002c0138773239600540098d73016e042404381df07da01141ed819d00920b6403f80e1026209848a340278036002c0cd819309ce009c2dc84cb041a08ac11f8ceb037248ea013c01b0ee5008620a83e70079006e013802100364c84017c2d703c5009e00d820904fe008410684991ae6004c005802703f23fe40928410804f008400d820d0b7a1eac009800b032605847e480748043006c01f820d264235cc01081e307fa042402a8287006204441778026805b0834250932102e200b40f14021807e006c99087ab1ae6004c08481c303c60a1c1f8804f005e1164010403f803608346b98013007e12840b58c37083d00fe00d820d0932129c3d582091ae6004c084800b032648040a78277057e0fc401081c300730154018402186f20d9c01a401b803600e411d806900260424005801f1f220b2491982070106135427f401f847608f406c8069002604240b381f905ae033c7c88671012e15e40d4401b8072004c0058f91003648cc0418de48037002c0098f910072033c11e80d900d20084084803f058a007c05e801a807f002c0098f910072033c11d823d01b2042401881a903ea0a1c017937a80730084009800b1f2200540a185d4804309b4005823f19d6066c0098f9100420b4409180548043003c00581930042066c084820b00d60c8200dc7c3059616bc1f8400b803600fc0348043000e002c1f787e70071010e01f83db07da48ec8e48013021201a400d804300ee07ac06681df2712044a021c03f00d235cc061804d07de006c003800b0086392c10e80ca809b132c1728120808713d401f83ef00260424034801b001606fc10e80ac80830d1c0e4403f8036034c3b94029815e3a2a00dc01b07de)) (q (ReplayFast.packedGroup 4 0x82002c00100b600b400f805f0002016c382842d028d000e06f800100b600b4012805f06820c6c01340018026000c8608053000a0b840048069020a082c218827509c6139c0ef80350002015c16980171ae6186c02e4009800a01ec004801301a604ac92880148013000c86080532536000c002812b058a083c035807b0026046c05a800b0019000e0018013004a001403d802706860ca401080470031001601680130021000e0018013004a0024002807b08da4dda006c3290052003410a801a8013000c00c8013004a027403d8329004d000e0048002801704240c980c3005603340074009802601a4218819507b60e440178030800700cc00980250016000c069818d00420d340164003803a004c08480030012007c02c81d3084601ca019c0370066009a01bc013004a0d041a1802d004204ac06980c3252e04e2005c00b003900ce03d8037032e034c030400b88b2002c0e440299c6e0ca4014401180820092007c011001d0026004901a800b0024051400180020012018c15d000900be3608004805b00246b540298012360a013c0091abd00960048d668043002464e401f8012356a00ec0091add006e0048d76803300246b0401783ce06ea006c0091b55002e04585cb0109002600b800d00260064004800b009609d49bd40198016) (ReplayFast.packedGroup 0 0x5b7000e072409f80050002016c016805f02fa008c060803b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27624 : (runProg 6 (evenMask 217) (s27624,get4 s27624 0) p27624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27624 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z5085 u78 78),Z1181,Z1181⟩,⟨Z2218,(R (R Z6383 u24 24) u88 88),Z2218,Z2218⟩,⟨Z3093,Z7417,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),Z4282,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨Z2478,Z6668,Z2478,Z2478⟩,⟨(R u127 Z3259 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4510,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5506 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),(R Z6865 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3536,(R Z7748 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z984,Z4769,Z984,Z984⟩,⟨(R u102 Z1969 102),(R Z6004 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2852 127),(R Z7228 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4146 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1303 26),(R Z5179 u78 78),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6444,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u127 Z3164 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z380,Z4322,Z380,Z380⟩,⟨(R u26 Z1505 26),Z5362,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2531 113),(R Z6754 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7587,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4548 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),Z5739,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6939 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,Z7790,Z3596,Z3596⟩⟩,⟨⟨Z1038,Z4798,Z1038,Z1038⟩,⟨(R Z2028 u104 104),Z6080,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7255 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4190,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨Z2348,Z6553,Z2348,Z2348⟩,⟨Z3212,(R (R Z7512 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),Z4368,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1528,Z5412,Z1528,Z1528⟩,⟨(R u49 Z2548 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7664,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z793 79),Z4682,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1832 36),Z5832,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2777 u38 38),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3665⟩,⟨⟨Z1082,(R Z4857 u124 124),Z1082,Z1082⟩,⟨(R u106 Z2110 106),(R Z6228 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2956 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩,⟨⟨⟨Z244,Z4240,Z244,Z244⟩,⟨(R u26 Z1405 26),Z5264,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2401,Z6598,Z2401,Z2401⟩,⟨(R u63 Z3233 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4466,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5459,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6836,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z7704,Z3467,Z3467⟩⟩,⟨⟨Z949,Z4718,Z949,Z949⟩,⟨(R u102 Z1899 102),(R Z5868 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3745⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z4903 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R (R Z6352 u24 24) u88 88),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u63 Z3036 63),Z7350,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z5098 u78 78),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2230,(R (R Z6390 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3097,Z7442,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),Z4294,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1483,(R Z5325 u124 124),Z1483,Z1483⟩,⟨(R Z2502 u104 104),Z6683,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4530,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5606 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,Z6876,Z2680,Z2680⟩,⟨Z3543,Z7755,Z3543,Z3543⟩⟩,⟨⟨(R Z995 u24 24),Z4778,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6012,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2880,(R Z7234 u82 82),Z2880,Z2880⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4166 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z5187 u78 78),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2300,Z6464,Z2300,Z2300⟩,⟨Z3177,(R (R Z7499 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4338,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1509,(R Z5371 u124 124),Z1509,Z1509⟩,⟨(R u113 Z2535 113),(R Z6761 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),Z7608,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4630,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1820 36),Z5747,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2733 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R Z7799 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z1052,Z4807,Z1052,Z1052⟩,⟨(R u36 Z2037 36),(R Z6176 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2920 49),(R Z7262 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4206,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,Z5207,Z1388,Z1388⟩,⟨Z2364,Z6568,Z2364,Z2364⟩,⟨Z3218,(R (R Z7518 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u76 Z599 76),Z4438,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5416,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2568 113),Z6808,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,(R Z7672 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4692,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1836 36),Z5836,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 Z2782 102),(R Z7187 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3682⟩,⟨⟨Z1086,Z4880,Z1086,Z1086⟩,⟨(R Z2135 u73 73),Z6256,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u26 Z2969 26),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3927⟩⟩,⟨⟨⟨Z261,(R Z4246 u124 124),Z261,Z261⟩,⟨Z1425,Z5288,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6611,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4482,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5463,Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6843,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z7723,Z3493,Z3493⟩⟩,⟨⟨Z964,Z4726,Z964,Z964⟩,⟨(R u102 Z1906 102),(R Z5872 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3760⟩,⟨⟨Z1141,(R Z5068 u78 78),Z1141,Z1141⟩,⟨(R u106 Z2179 106),(R (R Z6359 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4127 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1289 26),(R Z5134 u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2240,(R (R Z6396 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z7470 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4302,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1496,Z5344,Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6703,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7568,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4537,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5648 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2696 u100 100),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3572,Z7768,Z3572,Z3572⟩⟩,⟨⟨Z1016,Z4783,Z1016,Z1016⟩,⟨Z1978,Z6028,Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R Z7243 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4174 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,(R Z5191 u78 78),Z1356,Z1356⟩,⟨Z2318,Z6492,Z2318,Z2318⟩,⟨Z3197,(R (R Z7503 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z512,Z4353,Z512,Z512⟩,⟨(R u26 Z1513 26),(R Z5395 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2539 113),Z6782,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3321,Z7640,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),Z4638,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1824 36),(R Z5752 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2745 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7824 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1069,Z4812,Z1069,Z1069⟩,⟨(R u36 Z2047 36),(R Z6196 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2932 49),(R (R Z7275 u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4212,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2377,Z6580,Z2377,Z2377⟩,⟨Z3223,(R (R Z7522 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4450,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R (R Z1552 u78 78) u90 90),Z5440,(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u113 Z2573 113),Z6819,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,Z7685,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4700,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1841 36),Z5856,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2790,(R (R Z7195 u82 82) u104 104),Z2790,Z2790⟩,Z3688⟩,⟨⟨Z1096,Z4890,Z1096,Z1096⟩,⟨(R u106 Z2167 106),(R (R Z6296 u24 24) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2997 106),(R (R Z7319 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4252,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5301 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4494,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),Z5496,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6851,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z7727,Z3506,Z3506⟩⟩,⟨⟨Z969,(R Z4751 u78 78),Z969,Z969⟩,⟨(R u102 Z1955 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2834 127),(R Z7215 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨Z1167,(R Z5072 u78 78),Z1167,Z1167⟩,⟨(R u106 Z2183 106),(R (R Z6366 u24 24) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3068 u124 124),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4138 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1295 26),(R (R Z5146 u78 78) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2248,Z6412,Z2248,Z2248⟩,⟨(R u127 Z3153 127),Z7485,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z366,Z4310,Z366,Z366⟩,⟨(R u26 Z1501 26),Z5351,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2527 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7577,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4542,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5694,Z1809,Z1809⟩,⟨Z2700,(R (R Z6910 u82 82) u104 104),Z2700,Z2700⟩,⟨Z3591,(R Z7779 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z1020 u82 82),Z4793,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2002,(R (R Z6048 u24 24) u88 88),Z2002,Z2002⟩,⟨(R Z2906 u104 104),(R Z7248 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3856⟩⟩,⟨⟨⟨Z141,(R (R Z4182 u78 78) u124 124),Z141,Z141⟩,⟨Z1366,Z5196,Z1366,Z1366⟩,⟨Z2343,Z6547,Z2343,Z2343⟩,⟨Z3202,(R (R Z7508 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4358,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1517 26),(R Z5406 u124 124),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2543 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7649,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4648,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1828 36),Z5827,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2764,Z6977,Z2764,Z2764⟩,⟨Z3639,(R Z7829 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z1074,(R Z4836 u124 124),Z1074,Z1074⟩,⟨Z2083,(R Z6212 u82 82),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z7286 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1398 26),(R Z5256 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6587,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3227,(R (R Z7528 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u76 Z608 76),Z4458,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5451,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6829,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7694,Z3458,Z3458⟩⟩,⟨⟨Z917,Z4710,Z917,Z917⟩,⟨(R Z1892 u38 38),Z5863,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2794,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2794,Z2794⟩,Z3719⟩,⟨⟨Z1112,(R Z4899 u124 124),Z1112,Z1112⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6339,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u63 Z3023 63),Z7335,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3984⟩⟩,⟨⟨⟨Z300,Z4266,Z300,Z300⟩,⟨Z1465,Z5307,Z1465,Z1465⟩,⟨Z2472,Z6655,Z2472,Z2472⟩,⟨(R u127 Z3254 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4502,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1657 u88 88),Z5502,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2654,Z6855,Z2654,Z2654⟩,⟨Z3521,Z7736,Z3521,Z3521⟩⟩,⟨⟨Z974,(R Z4763 u78 78),Z974,Z974⟩,⟨(R u102 Z1959 102),Z5991,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R Z7222 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨(R Z1176 u88 88),(R Z5077 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2198,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2198,Z2198⟩,⟨Z3086,(R (R Z7409 u24 24) u88 88),Z3086,Z3086⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R (R Z5086 u78 78) u124 124),Z1235,Z1235⟩,⟨Z2223,(R (R Z6384 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3094,Z7419,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),Z4284,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1480,(R Z5312 u124 124),Z1480,Z1480⟩,⟨Z2479,Z6672,Z2479,Z2479⟩,⟨(R u127 Z3260 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5507,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,(R Z6866 u104 104),Z2665,Z2665⟩,⟨Z3538,(R Z7749 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z985,Z4772,Z985,Z985⟩,⟨(R u102 Z1970 102),Z6007,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2855,(R Z7229 u82 82),Z2855,Z2855⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4148 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1306 26),(R Z5182 u78 78),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u76 Z2275 76),Z6448,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3165 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4324,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1506 26),Z5365,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2532 113),(R Z6755 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7588,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4550,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),Z5740,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6941,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7791,Z3613,Z3613⟩⟩,⟨⟨Z1046,Z4801,Z1046,Z1046⟩,⟨Z2029,Z6083,Z2029,Z2029⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7256 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3862⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4192,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1376,Z5204,Z1376,Z1376⟩,⟨Z2351,Z6555,Z2351,Z2351⟩,⟨Z3213,(R (R Z7514 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4424,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1530,(R Z5413 u124 124),Z1530,Z1530⟩,⟨(R u49 Z2549 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R Z7668 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z794 79),Z4684,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1833 36),(R Z5833 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2778 u38 38),(R Z7177 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨Z1083,Z4858,Z1083,Z1083⟩,⟨(R u106 Z2112 106),(R (R Z6238 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2958 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z4242,Z247,Z247⟩,⟨(R u26 Z1407 26),Z5265,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6600,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6838,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z7710,Z3488,Z3488⟩⟩,⟨⟨Z951,Z4720,Z951,Z951⟩,⟨(R u102 Z1900 102),(R Z5869 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2801,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2801,Z2801⟩,Z3756⟩,⟨⟨(R Z1127 u82 82),(R Z5057 u78 78),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u106 Z2176 106),(R (R Z6354 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3037 63),Z7352,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4124 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1283 u90 90),(R Z5099 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2236,(R (R Z6392 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3124,Z7443,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),Z4296,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1490,Z5326,Z1490,Z1490⟩,⟨Z2503,Z6684,Z2503,Z2503⟩,⟨Z3264,(R (R Z7565 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z4532,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5628,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2686,Z6877,Z2686,Z2686⟩,⟨Z3563,Z7762,Z3563,Z3563⟩⟩,⟨⟨Z1004,Z4780,Z1004,Z1004⟩,⟨(R (R u102 Z1974 102) u104 104),Z6019,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2881 u24 24),(R Z7235 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4168 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R (R Z5188 u78 78) u124 124),Z1341,Z1341⟩,⟨Z2303,Z6472,Z2303,Z2303⟩,⟨Z3194,(R (R Z7500 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4348,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),(R Z7613 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R u36 Z1821 36),(R Z5748 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R Z7800 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z1057,Z4809,Z1057,Z1057⟩,⟨Z2038,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2038,Z2038⟩,⟨(R u49 Z2926 49),(R Z7264 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4209,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u42 42),Z6572,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3219,(R (R Z7519 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u76 Z600 76),Z4440,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5417 u124 124),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2569 113),Z6809,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z7679,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4694,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1837 36),Z5853,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2783,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2783,Z2783⟩,Z3683⟩,⟨⟨Z1093,(R Z4881 u124 124),Z1093,Z1093⟩,⟨(R u106 Z2164 106),Z6276,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u26 Z2978 26),(R (R Z7315 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3931⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4247 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u76 Z1426 76),Z5289,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6612,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4484,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),Z5484,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),Z6845,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z7724,Z3495,Z3495⟩⟩,⟨⟨Z965,Z4728,Z965,Z965⟩,⟨Z1911,(R Z5962 u82 82),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩,⟨⟨Z1142,(R Z5069 u78 78),Z1142,Z1142⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z6362 u24 24) u88 88),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3061 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4128 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1290 26),(R (R Z5136 u78 78) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2241,(R (R Z6398 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7472 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4304,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,Z5348,Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6712,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z7573,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6904 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3575,Z7771,Z3575,Z3575⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z4784,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1989,(R Z6036 u82 82),Z1989,Z1989⟩,⟨(R Z2885 u24 24),(R Z7244 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4176 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,(R (R Z5192 u78 78) u124 124),Z1357,Z1357⟩,⟨Z2319,Z6535,Z2319,Z2319⟩,⟨Z3199,(R (R Z7504 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z524 15),Z4354,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1514,Z5396,Z1514,Z1514⟩,⟨(R u113 Z2540 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z7642,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1825 36),Z5823,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,(R (R Z6956 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3632,(R Z7825 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1070,Z4827,Z1070,Z1070⟩,⟨(R u36 Z2048 36),(R Z6200 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2940 113),(R (R Z7276 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4222,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,(R Z5245 u124 124),Z1394,Z1394⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6582,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3224,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4452,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5442,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6820,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4704 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1843 36),Z5857,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u102 Z2791 102),(R Z7196 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3697⟩,⟨⟨(R Z1100 u24 24),Z4894,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2168 106),Z6300,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3008 106),Z7321,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4254,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1447,Z5303,Z1447,Z1447⟩,⟨Z2454,(R Z6636 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4496,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R Z5497 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2645,Z6852,Z2645,Z2645⟩,⟨Z3510,Z7729,Z3510,Z3510⟩⟩,⟨⟨Z970,(R Z4752 u78 78),Z970,Z970⟩,⟨(R u102 Z1956 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),(R Z7216 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨Z1168,(R Z5073 u78 78),Z1168,Z1168⟩,⟨Z2189,(R (R Z6368 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3074,(R (R Z7406 u24 24) u88 88),Z3074,Z3074⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4140 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1297 26),(R Z5147 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u36 Z2250 36),Z6416,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3154 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4312,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1502,Z5352,Z1502,Z1502⟩,⟨(R u113 Z2528 113),Z6720,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7578,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,Z5704,Z1810,Z1810⟩,⟨(R u49 Z2701 49),(R Z6912 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3593,(R Z7781 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z4795,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),Z6056,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2907 u88 88),(R (R Z7250 u82 82) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3858⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4184 u78 78) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1369,Z5197,Z1369,Z1369⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨Z3203,(R (R Z7509 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4362 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1518 26),Z5408,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2545 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,Z7651,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4676,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1829 36),Z5828,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2768,(R Z7018 u104 104),Z2768,Z2768⟩,⟨Z3654,(R Z7831 u104 104),Z3654,Z3654⟩⟩,⟨⟨Z1075,Z4851,Z1075,Z1075⟩,⟨Z2095,(R Z6215 u82 82),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R Z7289 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1399,Z5260,Z1399,Z1399⟩,⟨(R u106 Z2386 106),Z6591,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3228,(R (R Z7529 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z609 76),Z4460,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5452 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2608 49),Z6830,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,(R Z7698 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z922,Z4712,Z922,Z922⟩,⟨(R Z1893 u38 38),(R Z5864 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2795 102),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3722⟩,⟨⟨Z1122,Z4900,Z1122,Z1122⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6344,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3024 63),Z7338,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3986⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4268,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1470,(R Z5308 u124 124),Z1470,Z1470⟩,⟨Z2475,Z6656,Z2475,Z2475⟩,⟨(R u127 Z3255 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4504,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1659,Z5503,Z1659,Z1659⟩,⟨(R u36 Z2655 36),Z6858,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3524,Z7737,Z3524,Z3524⟩⟩,⟨⟨Z978,(R Z4764 u78 78),Z978,Z978⟩,⟨(R u102 Z1960 102),Z5992,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),(R Z7223 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩,⟨⟨(R Z1177 u88 88),(R Z5080 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2205,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2205,Z2205⟩,⟨Z3087,Z7411,Z3087,Z3087⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1236 26),(R Z5087 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2224,(R (R Z6388 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3095,Z7423,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z331 79),Z4290,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1481,Z5316,Z1481,Z1481⟩,⟨Z2492,Z6679,Z2492,Z2492⟩,⟨(R u127 Z3261 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4522,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2666 36),(R Z6868 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3540,(R Z7751 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z986,Z4773,Z986,Z986⟩,⟨(R (R u102 Z1971 102) u104 104),Z6008,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2859,(R Z7230 u82 82),Z2859,Z2859⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4158 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1310 26),(R Z5184 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6456,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3166 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4326,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1507 26),Z5369,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2533 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z7590 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4552,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5741 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7795,Z3614,Z3614⟩⟩,⟨⟨Z1048,Z4802,Z1048,Z1048⟩,⟨(R u36 Z2035 36),Z6091,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2912,(R (R Z7258 u82 82) u104 104),Z2912,Z2912⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4194,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1381,Z5205,Z1381,Z1381⟩,⟨Z2352,Z6559,Z2352,Z2352⟩,⟨Z3214,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4426,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1535,Z5414,Z1535,Z1535⟩,⟨(R u49 Z2550 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7669 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z811,(R Z4686 u124 124),Z811,Z811⟩,⟨(R u36 Z1834 36),Z5834,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2779 u38 38),(R Z7183 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3668⟩,⟨⟨Z1084,Z4877,Z1084,Z1084⟩,⟨(R u106 Z2115 106),(R (R Z6240 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2961,(R (R Z7309 u24 24) u88 88),Z2961,Z2961⟩,Z3907⟩⟩,⟨⟨⟨Z249,Z4244,Z249,Z249⟩,⟨(R u26 Z1409 26),(R Z5266 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4470,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1627 u24 24),Z5461,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6839,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z7713 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z952,(R Z4722 u124 124),Z952,Z952⟩,⟨(R u102 Z1901 102),Z5870,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2806,Z2806⟩,Z3758⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z5061 u78 78),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z6356 u24 24) u88 88),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3042,Z7389,Z3042,Z3042⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4125 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1285 u73 73) u90 90),(R (R Z5100 u78 78) u124 124),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2237,(R (R Z6394 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u63 Z3125 63),Z7445,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4298,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,Z5340,Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z6688,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4534,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5639,Z1712,Z1712⟩,⟨(R (R Z2694 u100 100) u124 124),Z6878,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3564,Z7763,Z3564,Z3564⟩⟩,⟨⟨Z1005,Z4781,Z1005,Z1005⟩,⟨(R u102 Z1975 102),Z6023,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2882 u24 24),(R Z7236 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4170 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R Z5189 u78 78),Z1343,Z1343⟩,⟨Z2304,Z6474,Z2304,Z2304⟩,⟨Z3195,(R (R Z7501 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4350,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1511 26),Z5393,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2537 113),Z6768,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u124 124),Z7626,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z760 15),Z4634,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),Z5749,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7820 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1058,Z4810,Z1058,Z1058⟩,⟨Z2039,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2039,Z2039⟩,⟨(R u49 Z2927 49),(R (R Z7273 u82 82) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4210,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1390,(R Z5220 u124 124),Z1390,Z1390⟩,⟨(R u106 Z2375 106),(R Z6576 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3221,(R (R Z7520 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4446,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1550 u78 78),Z5432,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u113 Z2570 113),(R Z6811 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z7681,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4696,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1838 36),Z5854,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2787 102),(R Z7191 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3684⟩,⟨⟨Z1094,Z4882,Z1094,Z1094⟩,⟨(R u106 Z2165 106),Z6292,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u26 Z2980 26),(R (R Z7316 u24 24) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3943⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4248 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u76 Z1428 76),(R Z5290 u124 124),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6624,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4490,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z5486 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6847,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z7725,Z3496,Z3496⟩⟩,⟨⟨Z966,(R Z4730 u124 124),Z966,Z966⟩,⟨Z1913,(R Z5963 u82 82),Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩,⟨⟨(R Z1153 u24 24),(R Z5070 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z6363 u24 24) u88 88),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3062 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4130 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1292 26),(R Z5137 u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2242,(R (R Z6399 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u127 Z3151 127),Z7478,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,(R Z4306 u124 124),Z349,Z349⟩,⟨Z1499,Z5349,Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z6714 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7574,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4539,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1770 36),(R Z5661 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6905 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3578,(R Z7777 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z4788,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1990,Z6044,Z1990,Z1990⟩,⟨Z2886,(R Z7245 u82 82),Z2886,Z2886⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4178 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1361,Z5193,Z1361,Z1361⟩,⟨Z2330,Z6536,Z2330,Z2330⟩,⟨Z3200,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),Z4355,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1515,Z5404,Z1515,Z1515⟩,⟨Z2541,(R (R Z6794 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3324,Z7643,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),(R Z4644 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1826 36),Z5824,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2753,(R (R Z6957 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3635,(R Z7826 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z1071,Z4830,Z1071,Z1071⟩,⟨(R u36 Z2049 36),(R Z6204 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2943 113),(R Z7284 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4224,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1395 26),Z5247,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u106 Z2380 106),Z6583,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3225,(R (R Z7526 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4454,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5443,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u82 82),Z6824,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3455,(R Z7690 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u26 Z875 26),Z4706,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨Z2792,(R Z7197 u82 82),Z2792,Z2792⟩,Z3701⟩,⟨⟨Z1110,Z4897,Z1110,Z1110⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6316,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7331,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4262,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1452,(R Z5305 u124 124),Z1452,Z1452⟩,⟨Z2465,(R Z6648 u104 104),Z2465,Z2465⟩,⟨(R u127 Z3252 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4498,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1655,Z5500,Z1655,Z1655⟩,⟨Z2647,Z6853,Z2647,Z2647⟩,⟨Z3512,Z7731,Z3512,Z3512⟩⟩,⟨⟨Z972,(R Z4753 u78 78),Z972,Z972⟩,⟨(R u102 Z1957 102),Z5982,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),(R Z7217 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3769⟩,⟨⟨Z1171,(R Z5075 u78 78),Z1171,Z1171⟩,⟨Z2191,(R (R Z6372 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3083,(R (R Z7407 u24 24) u88 88),Z3083,Z3083⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4142 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1299 26),(R Z5169 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u36 Z2259 36),Z6420,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3162 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4318,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1503,Z5360,Z1503,Z1503⟩,⟨(R u113 Z2529 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7584,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4545 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z5728,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2705 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3594,Z7788,Z3594,Z3594⟩⟩,⟨⟨Z1023,Z4796,Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z6068,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7252 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3859⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4186 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1370,Z5200,Z1370,Z1370⟩,⟨Z2345,Z6551,Z2345,Z2345⟩,⟨Z3208,(R (R Z7510 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R Z4364 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1519 26),Z5409,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2546 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z7655,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4678,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1830 36),(R Z5830 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2774 u38 38),(R Z7020 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3656⟩,⟨⟨Z1076,Z4855,Z1076,Z1076⟩,⟨(R Z2104 u42 42),(R Z6216 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2953 113),(R Z7290 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4236,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,Z5262,Z1401,Z1401⟩,⟨(R u102 Z2388 102),Z6595,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3229,(R (R Z7530 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z610 76),(R Z4462 u124 124),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5453,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6832 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3464,Z7700,Z3464,Z3464⟩⟩,⟨⟨Z941,(R Z4714 u124 124),Z941,Z941⟩,⟨(R Z1894 u38 38),Z5865,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3735⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z4901 u124 124),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2173 106),Z6348,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 Z3025 63),Z7341,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3988⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4270,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1471,Z5309,Z1471,Z1471⟩,⟨Z2476,Z6663,Z2476,Z2476⟩,⟨(R u127 Z3257 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4506 u124 124),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5504 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2659 36),(R Z6863 u104 104),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3525,Z7738,Z3525,Z3525⟩⟩,⟨⟨Z979,(R Z4767 u78 78),Z979,Z979⟩,⟨(R u102 Z1967 102),Z5996,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2849 127),(R Z7226 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩,⟨⟨(R Z1179 u88 88),(R Z5083 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2214,(R (R Z6380 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3091,Z7412,Z3091,Z3091⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1274,(R Z5091 u78 78),Z1274,Z1274⟩,⟨Z2229,(R (R Z6389 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3096,Z7440,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z334 79),Z4292,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1482,Z5323,Z1482,Z1482⟩,⟨(R Z2501 u104 104),Z6680,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3262 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4524,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5604,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2667 36),Z6875,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3542,(R Z7753 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z990,Z4776,Z990,Z990⟩,⟨(R (R u102 Z1972 102) u104 104),Z6011,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2871,(R Z7233 u82 82),Z2871,Z2871⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4160 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R (R Z5185 u78 78) u124 124),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,⟨Z3175,(R (R Z7498 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4328,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1508,Z5370,Z1508,Z1508⟩,⟨(R u113 Z2534 113),(R Z6759 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z7601,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4628,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1819 36),(R Z5745 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2732 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,(R Z7798 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1051,Z4805,Z1051,Z1051⟩,⟨(R u36 Z2036 36),Z6096,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2914 49),(R Z7260 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4202,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1382,(R Z5206 u124 124),Z1382,Z1382⟩,⟨Z2358,Z6564,Z2358,Z2358⟩,⟨Z3216,(R (R Z7517 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4428,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1541,(R Z5415 u124 124),Z1541,Z1541⟩,⟨(R u49 Z2551 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7670 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4688 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1835 36),(R Z5835 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2781,(R Z7186 u82 82),Z2781,Z2781⟩,Z3680⟩,⟨⟨Z1085,Z4879,Z1085,Z1085⟩,⟨Z2121,Z6244,Z2121,Z2121⟩,⟨Z2965,(R (R Z7310 u24 24) u88 88),Z2965,Z2965⟩,Z3910⟩⟩,⟨⟨⟨Z258,(R Z4245 u124 124),Z258,Z258⟩,⟨Z1412,Z5267,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4472,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R Z5462 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6841 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R Z7716 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z960,(R Z4724 u124 124),Z960,Z960⟩,⟨(R u102 Z1905 102),(R Z5871 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2808 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3759⟩,⟨⟨Z1129,(R Z5062 u78 78),Z1129,Z1129⟩,⟨(R u106 (R u74 Z2178 74) 106),(R (R Z6358 u24 24) u88 88),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u127 Z3056 127),Z7395,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4126 u78 78),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1286 u73 73) u90 90),(R Z5127 u78 78),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2238,(R (R Z6395 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u63 Z3127 63),Z7467,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4300,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1495,Z5341,Z1495,Z1495⟩,⟨(R Z2505 u104 104),Z6691,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3266 63),Z7567,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4536,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5641 u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2695 u124 124),Z6882,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3566,Z7767,Z3566,Z3566⟩⟩,⟨⟨Z1006,(R Z4782 u124 124),Z1006,Z1006⟩,⟨(R (R u102 Z1976 102) u104 104),Z6024,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2883 u24 24),(R Z7237 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4172 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,(R (R Z5190 u78 78) u124 124),Z1355,Z1355⟩,⟨Z2312,Z6476,Z2312,Z2312⟩,⟨Z3196,(R (R Z7502 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),Z4352,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1512 26),Z5394,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2538 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7638,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),Z4636,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1823 36),(R Z5750 u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2744 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,(R Z7823 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1063,(R Z4811 u124 124),Z1063,Z1063⟩,⟨Z2040,(R Z6186 u82 82),Z2040,Z2040⟩,⟨(R u49 Z2930 49),(R (R Z7274 u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4211,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1392,Z5236,Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6579,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3222,(R (R Z7521 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4448,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5439,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u113 Z2572 113),Z6813,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,Z7684,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4698,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1839 36),(R Z5855 u124 124),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2789 102),(R Z7194 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3686⟩,⟨⟨Z1095,Z4889,Z1095,Z1095⟩,⟨(R u106 (R u74 Z2166 74) 106),(R (R Z6294 u24 24) u88 88),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R Z2986 u42 42),(R (R Z7317 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3963⟩⟩,⟨⟨⟨Z276,Z4250,Z276,Z276⟩,⟨(R u76 Z1437 76),Z5299,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6628,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1645,Z5495,Z1645,Z1645⟩,⟨(R u113 Z2635 113),(R Z6849 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7726,Z3501,Z3501⟩⟩,⟨⟨Z967,(R Z4732 u124 124),Z967,Z967⟩,⟨Z1923,(R Z5964 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨(R Z1154 u24 24),(R (R Z5071 u78 78) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z6364 u24 24) u88 88),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3063 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4132 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1293 26),(R Z5144 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u36 Z2247 36),(R (R Z6400 u24 24) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3152 127),Z7481,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,(R Z4308 u124 124),Z353,Z353⟩,⟨Z1500,(R Z5350 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6716,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7576,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4540,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6906 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3589,(R Z7778 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z4791,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2001,(R (R Z6046 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2896,(R Z7247 u82 82),Z2896,Z2896⟩,Z3854⟩⟩,⟨⟨⟨Z139,(R Z4180 u78 78),Z139,Z139⟩,⟨Z1364,Z5195,Z1364,Z1364⟩,⟨Z2342,Z6539,Z2342,Z2342⟩,⟨Z3201,(R (R Z7507 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4356,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1516,Z5405,Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7647,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),Z4646,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1827 36),Z5825,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2755,(R (R Z6958 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3637,(R Z7827 u104 104),Z3637,Z3637⟩⟩,⟨⟨Z1072,Z4834,Z1072,Z1072⟩,⟨Z2050,(R (R Z6208 u82 82) u104 104),Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R Z7285 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4230,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1396 26),Z5255,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2382 102),Z6584,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,(R (R Z7527 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4456,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5450,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6826,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7692,Z3456,Z3456⟩⟩,⟨⟨Z887,Z4708,Z887,Z887⟩,⟨Z1886,(R Z5862 u124 124),Z1886,Z1886⟩,⟨(R u102 Z2793 102),(R Z7198 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩,⟨⟨Z1111,Z4898,Z1111,Z1111⟩,⟨(R u106 Z2170 106),Z6332,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,Z7332,Z3018,Z3018⟩,Z3982⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z4264,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1464,Z5306,Z1464,Z1464⟩,⟨Z2466,(R Z6652 u104 104),Z2466,Z2466⟩,⟨(R u127 Z3253 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z685,Z4500,Z685,Z685⟩,⟨(R Z1656 u88 88),(R Z5501 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2653 36),Z6854,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3517,(R Z7734 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z973,(R Z4757 u78 78),Z973,Z973⟩,⟨(R u102 Z1958 102),Z5984,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2841 127),(R Z7218 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨Z1174,(R Z5076 u78 78),Z1174,Z1174⟩,⟨Z2197,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2197,Z2197⟩,⟨Z3085,(R (R Z7408 u24 24) u88 88),Z3085,Z3085⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4144 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1301 26),(R Z5178 u78 78),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 Z2269 106),Z6432,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3163 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4320,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1504,(R Z5361 u124 124),Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6753 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7585,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4546 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z5730 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),Z6935,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z7789,Z3595,Z3595⟩⟩,⟨⟨Z1025,(R Z4797 u124 124),Z1025,Z1025⟩,⟨(R Z2027 u104 104),Z6072,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7254 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3860⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4188 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨Z2347,Z6552,Z2347,Z2347⟩,⟨Z3210,(R (R Z7511 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),Z4366,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z5411,Z1520,Z1520⟩,⟨(R u49 Z2547 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7657,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z792 79),Z4680,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1831 36),Z5831,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2776 u38 38),Z7029,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3661⟩,⟨⟨Z1081,Z4856,Z1081,Z1081⟩,⟨(R Z2108 u42 42),(R Z6227 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),Z7296,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4238,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,Z5263,Z1403,Z1403⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6596,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3232 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4464 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5458,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6834,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7703,Z3465,Z3465⟩⟩,⟨⟨Z948,(R Z4716 u124 124),Z948,Z948⟩,⟨(R Z1896 u38 38),Z5867,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2798 102),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3739⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z4902,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2174 106),(R (R Z6350 u24 24) u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u63 Z3031 63),Z7349,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3990⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4272,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1478,(R Z5310 u124 124),Z1478,Z1478⟩,⟨Z2477,Z6667,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z4508 u124 124),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5505,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,(R Z6864 u104 104),Z2660,Z2660⟩,⟨Z3528,Z7740,Z3528,Z3528⟩⟩,⟨⟨Z980,Z4768,Z980,Z980⟩,⟨(R u102 Z1968 102),Z6000,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2850 127),(R Z7227 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩,⟨⟨(R Z1180 u88 88),(R Z5084 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,(R (R Z6382 u24 24) u88 88),Z2217,Z2217⟩,⟨Z3092,Z7415,Z3092,Z3092⟩,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27624 ok27624)
