import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s39018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 1062950674377408548) (lf 57349)) (node (lf 1333122668064718856) (lf 1080963977066709046) (lf 129755928952906) (lf 1333122668064718856)) (node (lf 51132458688581) (lf 8265006131814288850990) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161865) (lf 127556167467044) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797112474035109892) (lf 3342667) (lf 8707691956389057855526) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 1080976071694614604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 8265069185507607035956) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 1044950569250971730) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838921751) (lf 3187075) (lf 118759201898546) (lf 5838921751)) (node (lf 102816351084699) (lf 6715425569931664982032) (lf 102816351084699) (lf 102816351084699)) (node (lf 104575551798932480008470554) (lf 8265042170506912530496) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880247) (lf 891820483057057800) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826977) (lf 1080953531236483100) (lf 972888576092618812) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 8855247889082935050268) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123709890961569) (lf 1008919572671791182) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056863) (lf 9002839847275296391180) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3260715) (lf 1044942872669356068) (lf 1204363)) (node (lf 15906201741) (lf 1080971125435793466) (lf 134154915053656) (lf 15906201741)) (node (lf 121509793849485) (lf 1080959575597416494) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449976939) (lf 14966734898) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 3359063) (lf 8117477210822571278374) (lf 3154255887)) (node (lf 11363716799950764785700) (lf 119859854393428) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761367) (lf 9150593965840568942644) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 91262015537160) (lf 7852679251) (lf 7852679251))) (node (node (lf 118759605141654) (lf 102265520676922) (lf 1044936275599523896) (lf 118759605141654)) (node (lf 4362575925) (lf 7600923328666862616592) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 963875879145603136) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 1044946171204288520) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6510092321) (lf 95668451049518) (lf 1062970465587003452) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 864776895999770652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876131) (lf 9150666047623862812768) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 111060070252556) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 972892974139195428) (lf 4764803079)) (node (lf 131403384938639) (lf 963875884313002048) (lf 8707854113463434182744) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 7527109350565335220276) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129722712141) (lf 13154902084) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 97867943788586) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 1008926174237950042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 9150512902146787754038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679253) (lf 11140382728) (lf 7852679253) (lf 7852679253))) (node (node (lf 14698373275) (lf 927831143100301328) (lf 8707773031077955321912) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 927820693713305616) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6510321693) (lf 7896125307828606435400) (lf 6510321693) (lf 6510321693)) (node (lf 9445854497302812360888) (lf 1062970465587003400) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1400995) (lf 878307492533633076) (lf 134153572876356) (lf 1400995)) (node (lf 128106595147973) (lf 8265060165114212745244) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 120959097602056) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 8560280119092047478796) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597722763) (lf 3260741) (lf 7748398214159633039398) (lf 9597722763)) (node (lf 63225878454323) (lf 963880284506996808) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026200147) (lf 7600959377255090946100) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211023) (lf 14966997074) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3375473) (lf 828760191998033970) (lf 12013723795)) (node (lf 106115288719541) (lf 7526974222785304559632) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987498056) (lf 7527172404258653405242) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1117027414004498612) (lf 101159096745992) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14832345229) (lf 837759151358033948) (lf 9003002001051137835064) (lf 14832345229)) (node (lf 55531042086981) (lf 7379481341585722294300) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 9150548940839411433544) (lf 794719) (lf 794719)) (node (lf 1130536563082215610) (lf 6789149493632830849036) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1035927981531652258) (lf 837769597188259894) (lf 111063962566726) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 7527082325669036064814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 105015708942372) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 93462515236900) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 491556) (lf 90119)) (node (lf 10994736874783047434250) (lf 900827140340645946) (lf 8707854105766852788298) (lf 10994736874783047434250)) (node (lf 51132458688525) (lf 900815588623450158) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404873) (lf 1004410480183771174) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472331) (lf 3440975) (lf 11140562982) (lf 13758472331)) (node (lf 31339638579237) (lf 113260637093966) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 981883680853753908) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723048) (lf 76968229961736) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1761431) (lf 3416479) (lf 9002956961756329164850) (lf 1761431)) (node (lf 855786745484361882) (lf 810727103401459728) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733439179) (lf 918839882737614912) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 972885277557686280) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826971) (lf 810743601377476654) (lf 14093533244) (lf 1826971)) (node (lf 118211393167559) (lf 819740899725983772) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564941984) (lf 981902372551442516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909407) (lf 972854491232043020) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3457327) (lf 972886377069330468) (lf 1597587)) (node (lf 25841409253391) (lf 900827140743299136) (lf 129757942218856) (lf 25841409253391)) (node (lf 130305886822541) (lf 9150593962542034059310) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 14966784056) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3178841) (lf 127554489745446) (lf 9731956875)) (node (lf 16443154611) (lf 123158389325908) (lf 16443154611) (lf 16443154611)) (node (lf 65426780905495) (lf 7527136373262611120182) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846332147) (lf 107756703219720) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 734172510832263184) (lf 107764488110136) (lf 3959660571)) (node (lf 516155) (lf 8265006115321614434320) (lf 516155) (lf 516155)) (node (lf 53332555816989) (lf 1116998268757901376) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 14764703752) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813469) (lf 981880387217866798) (lf 108864805060676) (lf 15100813469)) (node (lf 40136939708425) (lf 8855301932278463594524) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 97862910623752) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 115458116829196) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 1044953867785797668) (lf 11208417415)) (node (lf 1974447) (lf 1008911876090232867) (lf 8707908158857985982556) (lf 1974447)) (node (lf 131405532717255) (lf 8855274923874838855732) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144652) (lf 1004418178778546244) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1224996691971768328) (lf 3490145) (lf 107763548586026) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 1117012567442522202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1116992771199762486) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131061) (lf 1062940778772611080) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384602653) (lf 963877532305375248) (lf 127555697705016) (lf 51131384602653)) (node (lf 1153027620231119008) (lf 1008885487811330064) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241755165) (lf 9150503904843137646664) (lf 6241755165) (lf 6241755165)) (node (lf 9445854496202495295672) (lf 747674506507878412) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10773348927598900822020) (lf 918833290969448500) (lf 8707809066472044118084) (lf 10773348927598900822020)) (node (lf 118760746303684) (lf 8265069172313467502620) (lf 118760746303684) (lf 118760746303684)) (node (lf 7852564517) (lf 134153237331976) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 9003056020057410568204) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11476787339) (lf 3211591) (lf 801731997163995174) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 1080973874818842696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63227757748243) (lf 8265042163909842763828) (lf 63227757748243) (lf 63227757748243)) (node (lf 7449927759) (lf 14764728412) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161436819) (lf 3482023) (lf 882803388063383602) (lf 14161436819)) (node (lf 136902151184567) (lf 8043483056850111528976) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272279) (lf 918836584202731578) (lf 15101272279) (lf 15101272279)) (node (lf 8121147507) (lf 990893079265738760) (lf 8121147507) (lf 8121147507))) (node (node (lf 270351) (lf 900809546141335580) (lf 909834881834975292) (lf 270351)) (node (lf 97926681079912863791333380) (lf 8855220867485170778140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 8855446071655795523656) (lf 1843423) (lf 1843423)) (node (lf 7852630077) (lf 91268860657676) (lf 7852630077) (lf 7852630077))) (node (node (lf 3825524773) (lf 900827140072210486) (lf 127556637229126) (lf 3825524773)) (node (lf 129206509478091) (lf 8855247898978539700270) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257831) (lf 14965768228) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 11945787428) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 129749620326436) (lf 1138821)) (node (lf 15772016811) (lf 927848738104918074) (lf 118761349382226) (lf 15772016811)) (node (lf 59928551661581) (lf 8265060175009817395246) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 882798991828877354) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13758505101) (lf 3162451) (lf 1062940778772791334) (lf 13758505101)) (node (lf 64324987412517) (lf 1008919577168183374) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 8043744285419708792884) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194345) (lf 882782497342062600) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429642887) (lf 3539325) (lf 9003001997752602951730) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 7084369458605781860368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 8855355995265201438784) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528305946681) (lf 1098986069003108360) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1564815) (lf 864786796906020910) (lf 15838576700) (lf 1564815)) (node (lf 118210990497927) (lf 7527109337371195686940) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1008926169741606996) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1098955282677465100) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 1062960569982205988) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 918841539252813888) (lf 8707836095766389784658) (lf 11142328850567594819598)) (node (lf 1062962225558880396) (lf 7379517383576880857140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 778300) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3359067) (lf 8560262118987189125158) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 131954482479188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 8265006136212335362102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 120952453365768) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 819744752043212816) (lf 8560172056890246201400) (lf 10537361555)) (node (lf 1564859) (lf 7600959357463881646096) (lf 1564859) (lf 1564859)) (node (lf 6241869901) (lf 9150548936441364922432) (lf 6241869901) (lf 6241869901)) (node (lf 141303956283577) (lf 972892974139195400) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15100813457) (lf 1080959579020197934) (lf 8117477227315245695044) (lf 15100813457)) (node (lf 57730333745221) (lf 8043681221830785957916) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 107758515421192) (lf 1990851) (lf 1990851)) (node (lf 1056833) (lf 129751768203276) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1140924423) (lf 3440961) (lf 1098999263142838308) (lf 1140924423)) (node (lf 1974465) (lf 1080969474624847936) (lf 1974465) (lf 1974465)) (node (lf 1071978770998051014) (lf 7600923348458071916596) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823949) (lf 1099000917779185732) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 3195235) (lf 118758665027626) (lf 1204243)) (node (lf 66524279136309) (lf 1117015865977405536) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 7527136375461634375738) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852564533) (lf 1044928579017981960) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478164998020239958042) (lf 1116982327450206224) (lf 8117513249515194957880) (lf 10478164998020239958042)) (node (lf 614467) (lf 9150548910053085855760) (lf 614467) (lf 614467)) (node (lf 121510733389981) (lf 963880277192114248) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007707) (lf 909804095509135372) (lf 1007707) (lf 1007707))) (node (node (lf 6912598055) (lf 107214463991860) (lf 8707836088069808390212) (lf 6912598055)) (node (lf 127557845983428) (lf 1008892084881096732) (lf 127557845983428) (lf 127557845983428)) (node (lf 15638241477) (lf 14966423564) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 91263491948580) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624500363) (lf 3408201) (lf 8117369124431514189862) (lf 13624500363)) (node (lf 102816485367955) (lf 112161125466188) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438002440724053245970) (lf 918833285667848244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 15571083368) (lf 16175194319) (lf 16175194319))) (node (node (lf 1286277) (lf 3252619) (lf 1098976173398392882) (lf 1286277)) (node (lf 16711622837) (lf 6641611572038928285712) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 1080966172667183162) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986896951) (lf 107756703416328) (lf 7986896951) (lf 7986896951))) (node (node (lf 188431) (lf 927848736091652124) (lf 990899676335603772) (lf 188431)) (node (lf 112713432342661) (lf 7084360458003596869660) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 963882476215369804) (lf 1843297) (lf 1843297)) (node (lf 14020102023849557459004) (lf 801717703512834060) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 7046897703) (lf 927848737836482614) (lf 8560262136579375169606) (lf 7046897703)) (node (lf 129207314800843) (lf 837765193840148526) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 111057050353700) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 1044932977064558628) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 13153894436) (lf 1138823)) (node (lf 102816082649227) (lf 981886984287633466) (lf 134154512400466) (lf 102816082649227)) (node (lf 121509793849541) (lf 9150512897748741242926) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080992019110461640) (lf 105015306321970) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7526974222789667537028) (lf 3293523) (lf 8707745999584586399782) (lf 7526974222789667537028)) (node (lf 64325524299813) (lf 1117005968225271886) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 8265123228703135580212) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 990868890009567240) (lf 17248952553) (lf 17248952553))) (node (node (lf 14564139159) (lf 3441023) (lf 12348522552) (lf 14564139159)) (node (lf 33539064504349) (lf 8264979093723850162192) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191345281055680184474) (lf 8043708263219759530048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445950812216) (lf 1098987168514752520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4362346525) (lf 918841538044854318) (lf 990910671452045372) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 9150422815860589019164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 1117024657037197396) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 8117450174931155845132) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1155205) (lf 3424565) (lf 14764703780) (lf 1155205)) (node (lf 11745419407) (lf 105564055699520) (lf 9003002015344788996178) (lf 11745419407)) (node (lf 1695823) (lf 8855256909476329340980) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 134153237332028) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3490139) (lf 9003001991155533185062) (lf 13892968591)) (node (lf 101717107859607) (lf 1008923977362178134) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 801731996492808200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 864770297789153296) (lf 8560181064089500958776) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 8265042144118633463824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510321749) (lf 8855446067257749012544) (lf 6510321749) (lf 6510321749)) (node (lf 141303956185305) (lf 1044953867785797640) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 319523) (lf 819754099167117364) (lf 118760409858116) (lf 319523)) (node (lf 12101532526851584983048) (lf 7600977378459460927516) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1876069) (lf 778248) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 9002956940865608237068) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1138699) (lf 3547567) (lf 765703200144965670) (lf 1138699)) (node (lf 1466419) (lf 1116998268757762112) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 8265006135112823734324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 13556768842) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1237139) (lf 3211625) (lf 8117540263416377835562) (lf 1237139)) (node (lf 4362543157) (lf 6715317483540607893520) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769417) (lf 8043645209526441345082) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205941) (lf 972875381952888840) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537361549) (lf 810737553593761820) (lf 8560262128882793775160) (lf 10537361549)) (node (lf 1663171) (lf 9150666003643397701648) (lf 1663171) (lf 1663171)) (node (lf 123160135155868) (lf 1117002666804412488) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846315707) (lf 1062926485121433612) (lf 16846315707) (lf 16846315707))) (node (node (lf 127005875364007) (lf 1008913530995081268) (lf 9003002007648207601732) (lf 127005875364007)) (node (lf 58829979639883) (lf 9150593952646429409308) (lf 58829979639883) (lf 58829979639883)) (node (lf 1099008067021611204) (lf 93464864047140) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293443) (lf 972868784883023908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 15944059559941) (lf 3162443) (lf 7231952430489609371686) (lf 15944059559941)) (node (lf 133603213631667) (lf 963882483530252364) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 8855355988668131672116) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 16376127604) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966516678788) (lf 3449251) (lf 9002893911361545863218) (lf 98966516678788)) (node (lf 33539064487979) (lf 783705505637187600) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570696) (lf 7527172407557188288576) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 118753161871368) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 963877533110681628) (lf 13288128572) (lf 1319067)) (node (lf 1026930679425286276) (lf 810733700471226396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095537184) (lf 1117004865827668044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102020550485573692) (lf 7969822179145682452492) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 7046733833) (lf 981884785264377910) (lf 115462277578826) (lf 7046733833)) (node (lf 8634004080183119200394) (lf 7600923345159537033262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161895) (lf 115461539381284) (lf 7584161895) (lf 7584161895)) (node (lf 3375389) (lf 12348489764) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 1098979471933243428) (lf 90117)) (node (lf 1333122668064702472) (lf 864793393975787578) (lf 134153975529546) (lf 1333122668064702472)) (node (lf 59928551710789) (lf 8855301942174068244526) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121032777) (lf 129755190755364) (lf 8121032777) (lf 8121032777))) (node (node (lf 86321394720907) (lf 3391821) (lf 9002839861568947552294) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 1080976073842098252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 8855364995867386429492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242088) (lf 1099000918718709842) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237139) (lf 3219847) (lf 120958225186866) (lf 1237139)) (node (lf 138001260109995) (lf 7084360451406527102992) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 8855337980866691924032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 909834881834975240) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 1080971123422527516) (lf 990902974870536252) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 9150395794262824747036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942040) (lf 1080977167783460942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1007735) (lf 882782497342455820) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3309867) (lf 1062957271447273508) (lf 1335435)) (node (lf 1941645) (lf 1116994973108994106) (lf 127558113624156) (lf 1941645)) (node (lf 130305886871693) (lf 1116988373153251374) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 1044940128856637490) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3408215) (lf 8707773021182350671910) (lf 5301739535)) (node (lf 11363716799950966136868) (lf 123151745450019) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587207) (lf 9150666023434607001652) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679219) (lf 97859890610184) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 107215269134371) (lf 1062950674377441336) (lf 1269787)) (node (lf 4362575901) (lf 864770298930003984) (lf 4362575901) (lf 4362575901)) (node (lf 53332555817045) (lf 981890277923520576) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554777) (lf 1062960569982205960) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319069) (lf 95663149309998) (lf 1098999263142838332) (lf 1319069)) (node (lf 1646665) (lf 7896071240443822080028) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 12818087944) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 8117477196528920117260) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 990907372917112868) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 963877535526600768) (lf 9003002018643323879512) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 837768492375031860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584194661) (lf 13154115652) (lf 7584194661) (lf 7584194661))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 101166478721066) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 1008926176385433690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 981884780365381686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852679221) (lf 972868784883023880) (lf 7852679221) (lf 7852679221))) (node (node (lf 8043618171440365453450) (lf 89619862028304) (lf 115461069619256) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 8043708236831480463376) (lf 12953526433) (lf 12953526433)) (node (lf 6241820749) (lf 8043699260418551283784) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812229816) (lf 1098999263142838280) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1466531) (lf 900818892459933748) (lf 7969939303522319876164) (lf 1466531)) (node (lf 128107668906183) (lf 8855355975473992138780) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 127556167467016) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 8707854071681992327180) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10403029131) (lf 3293509) (lf 8117333095634495160358) (lf 10403029131)) (node (lf 63225878470707) (lf 981894683016511560) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033483997203) (lf 900818887158333492) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584210991) (lf 14497079384) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3408241) (lf 101167015591986) (lf 14161207443)) (node (lf 12416639157) (lf 7600761199080276983824) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987481672) (lf 900822185693216826) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 134706416615604) (lf 882806686598234120) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990879889489084556) (lf 864776894657355804) (lf 8707908139066776682552) (lf 990879889489084556)) (node (lf 46734412128261) (lf 7527055294175667142684) (lf 46734412128261) (lf 46734412128261)) (node (lf 778331) (lf 8265123239698251857992) (lf 778331) (lf 778331)) (node (lf 8255348845) (lf 747674507984289804) (lf 8255348845) (lf 8255348845))) (node (node (lf 1035923583015338118) (lf 878304194132918326) (lf 115462009143366) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 7600869301964008489006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040927463) (lf 122607894986788) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 11408850980) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 118753161871396) (lf 155655)) (node (lf 10994736881380117200906) (lf 918836589504331834) (lf 9003002010946742485066) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 7896107279136445759534) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 12819152934) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940485) (lf 3457359) (lf 972868784883204134) (lf 9731940485)) (node (lf 64325255864371) (lf 113262784577614) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 1008905279020630068) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200706664) (lf 747674506507681800) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12282159251) (lf 3441021) (lf 8117540267814424346674) (lf 12282159251)) (node (lf 1126004372998078634) (lf 8264952072126085890064) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138003542139091) (lf 7896125303430559924288) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 990899676335603720) (lf 2039929) (lf 2039929))) (node (node (lf 1237135) (lf 819750800632234030) (lf 14496235580) (lf 1237135)) (node (lf 127007486189767) (lf 9150404801462079504412) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564909216) (lf 1008923970718318676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457138689183988937637950) (lf 990868890009960460) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 1044943972181000228) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 918839882200645667) (lf 134155988795496) (lf 61026049810471)) (node (lf 130306960629901) (lf 9150666020136072118318) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 1044940129259290680) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3211609) (lf 129753513033766) (lf 9731956871)) (node (lf 16443187381) (lf 131948912214051) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215151174) (lf 7600923349557583544374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 108856349065224) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107144219) (lf 878287698908119056) (lf 7748515317645549535288) (lf 6107144219)) (node (lf 516151) (lf 8855301925681393827856) (lf 516151) (lf 516151)) (node (lf 51133398294605) (lf 8043744292016778559552) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905775325369) (lf 15570108424) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319057) (lf 981891932828155950) (lf 7969885260326791331908) (lf 1319057)) (node (lf 57730333745223) (lf 9150449837458353291292) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 105015708942344) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 118756651761676) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 1098997064119549988) (lf 13355901063)) (node (lf 16174817455) (lf 1008911880586788928) (lf 9003056064037875679324) (lf 16174817455)) (node (lf 113813078204559) (lf 9150422829054728552500) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 972885278027612228) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956877) (lf 3514795) (lf 7969876238833885413418) (lf 9731956877)) (node (lf 1515577) (lf 1080987066810892384) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 9150593966940080570422) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306045013) (lf 1098969576328445960) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 51131384569869) (lf 981891930814890000) (lf 129754720993336) (lf 51131384569869)) (node (lf 1597507) (lf 1080943082922999824) (lf 1597507) (lf 1597507)) (node (lf 105180088500219139439820828) (lf 927851480038883400) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056315) (lf 828739301008506892) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 918833285130903604) (lf 9002956971651933814852) (lf 1368103)) (node (lf 127556839325892) (lf 9150512887853136592924) (lf 127556839325892) (lf 127556839325892)) (node (lf 6778560549) (lf 105012755988492) (lf 6778560549) (lf 6778560549)) (node (lf 1157561459784024256) (lf 9003074034455920082956) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 13624270987) (lf 3227975) (lf 7231925408891845099558) (lf 13624270987)) (node (lf 102816619602099) (lf 1117002671837872200) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026183699) (lf 8855337974269622157364) (lf 63228026183699) (lf 63228026183699)) (node (lf 7449731119) (lf 14967079004) (lf 7449731119) (lf 7449731119))) (node (node (lf 1286291) (lf 3506545) (lf 11945869362) (lf 1286291)) (node (lf 16711622839) (lf 8264843985735028801552) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 8265060181606887161914) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 1044936275599491080) (lf 8121147495) (lf 8121147495))) (node (node (lf 778273) (lf 900827138327379996) (lf 13153894460) (lf 778273)) (node (lf 97926681115941660810297348) (lf 9150368772665060474908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827035) (lf 9150593976835685220424) (lf 1827035) (lf 1827035)) (node (lf 7852499005) (lf 8117315066942334484492) (lf 7852499005) (lf 7852499005))) (node (node (lf 2617548809) (lf 918834390481076278) (lf 129755660517446) (lf 2617548809)) (node (lf 113813212455051) (lf 9150395804158429397038) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911047) (lf 107764957872164) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 945853783786012708) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 134148203708452) (lf 1204357)) (node (lf 12550758539) (lf 102265520816186) (lf 120960372670546) (lf 12550758539)) (node (lf 59929625468941) (lf 8855355985369596788782) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803273) (lf 11409285162) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537246853) (lf 3195219) (lf 1098969576328626214) (lf 10537246853)) (node (lf 33538930286629) (lf 1008919579315667022) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 8265105214304626065460) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347177) (lf 909804095508938760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429905047) (lf 3359103) (lf 8707908135768241799218) (lf 14429905047)) (node (lf 35738222026805) (lf 8264961079325340647440) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003407855819) (lf 9150503900445091135552) (lf 138003407855819) (lf 138003407855819)) (node (lf 66527500640313) (lf 13288128520) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1826959) (lf 878307492130979886) (lf 16375513148) (lf 1826959)) (node (lf 127007083520135) (lf 837755298235498524) (lf 127007083520135) (lf 127007083520135)) (node (lf 876647) (lf 1080983764853276756) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 7453367388276404027404) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 1098989367538040868) (lf 2483134469)) (node (lf 11745452199) (lf 927847087293972544) (lf 9002984000946279481426) (lf 11745452199)) (node (lf 1062970472097464460) (lf 7527091336166825705524) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943787) (lf 1826876) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3391835) (lf 9002983976757023670310) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 136350381572180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 8855301946572114755638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315731) (lf 127550328438792) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 837759150552727568) (lf 8707746009480191049784) (lf 10537361547)) (node (lf 1564855) (lf 900799095949033488) (lf 1564855) (lf 1564855)) (node (lf 51133398229021) (lf 8265123235300205346880) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641238745) (lf 990907372917112840) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15101075617) (lf 1080971124630487086) (lf 8707773037675025088580) (lf 15101075617)) (node (lf 48933166948361) (lf 8265042150715703230492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 108864469516296) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 134149814779916) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1140924421) (lf 3473729) (lf 1062977062656868388) (lf 1140924421)) (node (lf 1974417) (lf 1080971125838446656) (lf 1974417) (lf 1974417)) (node (lf 999912930287337614) (lf 864790090139303988) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177957) (lf 13288333382) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 3228003) (lf 120957688315946) (lf 5570224147)) (node (lf 4362543159) (lf 1117024662070427760) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 7600923351756606799930) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852433461) (lf 97860561813512) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663781805736280076) (lf 1116999919636250640) (lf 8560235107285029503032) (lf 85837127663781805736280076)) (node (lf 680003) (lf 8265123208911926280208) (lf 680003) (lf 680003)) (node (lf 123709890863261) (lf 981894675970031688) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007675) (lf 9395535884) (lf 1007675) (lf 1007675))) (node (node (lf 3691307015) (lf 963877534721294388) (lf 9002983993249698086980) (lf 3691307015)) (node (lf 1663051) (lf 1080949679992766492) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1044940126306500620) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 882796790993436708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7453250302387237781643) (lf 3424585) (lf 8560090982201348735014) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 112155823800387) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020455122562727954) (lf 7896125296833490157620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 15838576735) (lf 16040943823) (lf 16040943823))) (node (node (lf 1482909) (lf 3375481) (lf 107764085456946) (lf 1482909)) (node (lf 16711688377) (lf 7084333429808762830864) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 1116994970223018042) (lf 15101272265) (lf 15101272265)) (node (lf 7986798679) (lf 108856349261832) (lf 7986798679) (lf 7986798679))) (node (node (lf 778263) (lf 89620667334684) (lf 1044942872669356092) (lf 778263)) (node (lf 1026932878649893058) (lf 7379508363183486566428) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332555800609) (lf 981896874993287244) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020102023849557327932) (lf 7231952416195958210572) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 7046750217) (lf 100066497560630) (lf 9002983994349209714758) (lf 7046750217)) (node (lf 120410416439435) (lf 8264979110216524578862) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 1564708) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 1098976173398310948) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 945863679390810148) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1008908582051905594) (lf 120960775323736) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 963865983540953134) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 122607492366386) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3342675) (lf 9002893904764476096550) (lf 1171471)) (node (lf 11363464596172608782372) (lf 1117005970372755534) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544308438262711230546) (lf 8855419039062914973748) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153054011731837160) (lf 1044912086343319560) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1515681) (lf 3473791) (lf 945857082320977976) (lf 1515681)) (node (lf 4094124085) (lf 9150422809263519252496) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 8265069192104676802624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 13556596744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830173) (lf 927837191689322542) (lf 1044953867785797692) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 7379562406379015110684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925349) (lf 8265123247394833252438) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 8560172032700990390284) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 15570108452) (lf 13221601413)) (node (lf 16040452263) (lf 105558753960000) (lf 9003056058540317540434) (lf 16040452263)) (node (lf 61028197556295) (lf 9150404814656219037748) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 134155384815676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 8707908129171172032550) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 1080981569252753494) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 9150485880549023481910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 828753594659684360) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 878307490117713936) (lf 9002902921859335503928) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 8855337954478412857360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332555767837) (lf 9150593972437638709312) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185273) (lf 1062968266563715080) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 352291) (lf 878301994975412276) (lf 120959433146436) (lf 352291)) (node (lf 12101532535098123534344) (lf 918820091528314908) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315726437) (lf 1826824) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 8117540246923703418892) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2885787659) (lf 3178821) (lf 7231889380094826070054) (lf 2885787659)) (node (lf 32439284441139) (lf 1116999922857476160) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 8855301945472603127860) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 14966931530) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3178861) (lf 9003001993354556440618) (lf 1269907)) (node (lf 66524816023605) (lf 6862891436130552741904) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691792317210438565960) (lf 8265006138411358617658) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136355885498596) (lf 990889780730806280) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14832345243) (lf 878300893853155356) (lf 9002983986652628320312) (lf 14832345243)) (node (lf 1728707) (lf 6641611578635998052380) (lf 1728707) (lf 1728707)) (node (lf 1008927827197264028) (lf 8043744296414825070664) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16846250203) (lf 1098955282677268492) (lf 16846250203) (lf 16846250203))) (node (node (lf 127005338427527) (lf 1080962877555081268) (lf 8707908145663846449220) (lf 127005338427527)) (node (lf 50033081278475) (lf 9150666010240467468316) (lf 50033081278475) (lf 50033081278475)) (node (lf 1892455) (lf 105015306240036) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 990883183660941348) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 101166210285606) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 981896882039767116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605092909203) (lf 9150503893848021368884) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 16375513183) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 3473785) (lf 7969885250431186681906) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 8264925050528321617936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 900825484228100160) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 120952453562376) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 981874339434151964) (lf 1044943972181000252) (lf 1319063)) (node (lf 1026932878448541828) (lf 7896017197248293535772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12987084341976450695200) (lf 8265123241897275113548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 8117396131735627300876) (lf 1056891) (lf 1056891))) (node (node (lf 7046897673) (lf 981891933365026870) (lf 118760812511306) (lf 7046897673)) (node (lf 8634058123378647646346) (lf 864786791604420654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161893) (lf 115455096930340) (lf 7584161893) (lf 7584161893)) (node (lf 3391773) (lf 972878680487821348) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 107756703416356) (lf 155653)) (node (lf 1400875) (lf 878307492936286266) (lf 9002956974950468698186) (lf 1400875)) (node (lf 42336231399437) (lf 9150449847353957941294) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820872) (lf 134153237332004) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731940491) (lf 3359055) (lf 882796790993616934) (lf 9731940491)) (node (lf 1482805) (lf 1117004868713644108) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 9150512901047276126260) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657386792662171752) (lf 1044953873624399960) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237127) (lf 3375485) (lf 127555295051826) (lf 1237127)) (node (lf 138001260109979) (lf 7379508356586416799760) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 9150485886046581620800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 13153894408) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269903) (lf 1116982328255512604) (lf 1062960569982206012) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 7084369465202851627036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764448) (lf 8265123242996786741326) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1007727) (lf 909804095509331980) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1098986069003108388) (lf 1597579)) (node (lf 15839084684) (lf 1116999922454822970) (lf 129757136912476) (lf 15839084684)) (node (lf 130306960629957) (lf 9150566940944269787182) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 122607895019576) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3424599) (lf 118758396592166) (lf 5301723147)) (node (lf 12416622771) (lf 123156241842260) (lf 12416622771) (lf 12416622771)) (node (lf 65426915254343) (lf 7527109351664846848054) (lf 65426915254343) (lf 65426915254343)) (node (lf 7718199347) (lf 101158828146696) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946378259) (lf 109964249595939) (lf 1098979471933276216) (lf 1946378259)) (node (lf 4094074909) (lf 7896071233846752313360) (lf 4094074909) (lf 4094074909)) (node (lf 53332555817037) (lf 1008911876090396736) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554745) (lf 14093533192) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805813393) (lf 107214061338670) (lf 1062977062656868412) (lf 10805813393)) (node (lf 48933166964805) (lf 8043645193033766928412) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 105014769303560) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 8707773006888699510796) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 1098993765584617508) (lf 11208351879)) (node (lf 1581231) (lf 981890282822516800) (lf 9003056061838852423768) (lf 1581231)) (node (lf 12322920488879339913230) (lf 7896044232040197341236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722662989) (lf 14966882372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1224996691971784716) (lf 3440993) (lf 909820588183748650) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 1080983768276009050) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1008906378532257846) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 990883183660941320) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 107212048072720) (lf 118759604551736) (lf 1286173)) (node (lf 17248559289) (lf 963849490866536464) (lf 17248559289) (lf 17248559289)) (node (lf 51132995575837) (lf 8265060189303468556360) (lf 51132995575837) (lf 51132995575837)) (node (lf 9187586568371679461560) (lf 1062977062656868360) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3557072901) (lf 900827139937992756) (lf 8117513256112264724548) (lf 3557072901)) (node (lf 128107668906181) (lf 9150503880653881835548) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 127550328922120) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 9003001976861882023948) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11476770955) (lf 3342661) (lf 8707628905994274553894) (lf 11476770955)) (node (lf 63225610002451) (lf 1008916278633300040) (lf 63225610002451) (lf 63225610002451)) (node (lf 63227623530515) (lf 7896107282434980642868) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449960527) (lf 14496292952) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 3441009) (lf 8560118010396182773810) (lf 12013756563)) (node (lf 136901614297269) (lf 702640712344371216) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509769) (lf 8265042167208377647162) (lf 123709622509769) (lf 123709622509769)) (node (lf 136355885383860) (lf 12348489736) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 270363) (lf 864780749122306076) (lf 9003056044246666379320) (lf 270363)) (node (lf 97926681115943860034904130) (lf 783712102706954268) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778327) (lf 8855419050058031251528) (lf 778327) (lf 778327)) (node (lf 8255283261) (lf 7231871351402665394188) (lf 8255283261) (lf 8255283261))) (node (node (lf 1035927981061849222) (lf 864791194952532022) (lf 118760544075846) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 810743596075876398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 12818284580) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 828760191729549348) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 120952453562404) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 918841538850160698) (lf 8707908148962381332554) (lf 12550791339)) (node (lf 59929625468997) (lf 9150485876150976970798) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803301) (lf 11140849702) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537279629) (lf 3490127) (lf 990883183661121574) (lf 10537279629)) (node (lf 33538661834789) (lf 963883583041880142) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 1080962874132299828) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 828739301008310280) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 3473789) (lf 8560262125584258891826) (lf 14429642899)) (node (lf 1126004372998078618) (lf 8855247882485865283600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733439131) (lf 8043699256020504772672) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077785) (lf 1044942872669356040) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1564823) (lf 878301994572759086) (lf 14764703804) (lf 1564823)) (node (lf 113812943986823) (lf 7084387479601361141788) (lf 113812943986823) (lf 113812943986823)) (node (lf 843877) (lf 1080981565829988436) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 1044912086343712780) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3522863) (lf 1098987168514752548) (lf 872488965)) (node (lf 11142112669538808283150) (lf 918839888039215168) (lf 134156257230956) (lf 11142112669538808283150)) (node (lf 1062970472097464516) (lf 6863008549512073887796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 1099000916973879352) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 3277145) (lf 134151559610406) (lf 11745239183)) (node (lf 134152768102578) (lf 131952334995540) (lf 134152768102578) (lf 134152768102578)) (node (lf 103366625961301253300994070) (lf 864791189650931766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 294920) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107127827) (lf 783715955024183312) (lf 7969876246530466807864) (lf 6107127827)) (node (lf 516143) (lf 9150449830861283524624) (lf 516143) (lf 516143)) (node (lf 6241869909) (lf 8265105220901695832128) (lf 6241869909) (lf 6241869909)) (node (lf 141303956283625) (lf 15838576648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1581217) (lf 1008901984982138926) (lf 8560181070686570725444) (lf 1581217)) (node (lf 48933166964745) (lf 7527172387765978988572) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 12818284552) (lf 1925315) (lf 1925315)) (node (lf 1056881) (lf 120955675049996) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 1044956066809085988) (lf 13356032135)) (node (lf 16174669969) (lf 1008911876090257472) (lf 9003074078436385194076) (lf 16174669969)) (node (lf 131405532717199) (lf 7379562419573154644020) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 1044942878508122180) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 3539297) (lf 8707746001783609655338) (lf 10805715085)) (node (lf 35737953558581) (lf 1080987068958376032) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 9150666024534118629430) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305913909) (lf 11408850952) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478020867438799962124) (lf 1008895936393117712) (lf 134152767569976) (lf 10478020867438799962124)) (node (lf 565315) (lf 1116971880478834704) (lf 565315) (lf 565315)) (node (lf 123709890977997) (lf 7896134315027861192776) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007731) (lf 76969840771084) (lf 1007731) (lf 1007731))) (node (node (lf 3691372583) (lf 918841538447507508) (lf 8117540277710028996676) (lf 3691372583)) (node (lf 1044953874296258756) (lf 963856087936303132) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906709733) (lf 1004410478438940684) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 765703198936973348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476885643) (lf 3293511) (lf 7453286337776762372134) (lf 11476885643)) (node (lf 100617462112403) (lf 927853684363739212) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222141603906) (lf 9150485879449511854132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 15570821224) (lf 16175194347) (lf 16175194347))) (node (node (lf 1482899) (lf 3539313) (lf 990889780730888242) (lf 1482899)) (node (lf 12953526453) (lf 8855139796094808195088) (lf 12953526453) (lf 12953526453)) (node (lf 14564384969) (lf 981886979388637242) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 1062950674377408520) (lf 8121147479) (lf 8121147479))) (node (node (lf 221207) (lf 918823944650850332) (lf 945863679390810172) (lf 221207)) (node (lf 97926681115943859833552900) (lf 6715425576528734748700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 9150666034429723279432) (lf 1827031) (lf 1827031)) (node (lf 7315628093) (lf 8560036924712169029644) (lf 7315628093) (lf 7315628093))) (node (node (lf 7046750245) (lf 918841538581725238) (lf 134153707094086) (lf 7046750245)) (node (lf 129207314784459) (lf 819750795330633774) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911015) (lf 108864469516324) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 972875381952888868) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 891820483057057828) (lf 1335429)) (node (lf 15772115115) (lf 107214866645050) (lf 127557442535506) (lf 15772115115)) (node (lf 12249124504285601153036) (lf 9150503890549486485550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9150666052579048063176) (lf 1044940128319766570) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758472325) (lf 3227987) (lf 107763280150566) (lf 13758472325)) (node (lf 64325524332597) (lf 1080977171206242382) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672078421) (lf 8855401024664405458996) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175177961) (lf 9395339272) (lf 16175177961) (lf 16175177961))) (node (node (lf 1515671) (lf 3383707) (lf 9003056040948131495986) (lf 1515671)) (node (lf 35738222026781) (lf 9150404794865009737744) (lf 35738222026781) (lf 35738222026781)) (node (lf 120410684874907) (lf 927847081992372288) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943320) (lf 972886377069330440) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8191210140627507527822) (lf 900815593925050414) (lf 972892974139195452) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 8264979100320919928860) (lf 127008023109831) (lf 127008023109831)) (node (lf 942115) (lf 1080987063388209236) (lf 942115) (lf 942115)) (node (lf 2056439) (lf 107761535320076) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 14093533220) (lf 4630618117)) (node (lf 11745452175) (lf 927848738507571264) (lf 8560280157574954451026) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 819754093865517108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250187) (lf 120959097602108) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3440987) (lf 8560280133385698639910) (lf 11745222791)) (node (lf 101717107957927) (lf 136352529055828) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 9150449851752004452406) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315699) (lf 129749620129800) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 864770297587589136) (lf 9002893914660080746552) (lf 12550643867)) (node (lf 1564847) (lf 7896107262643771342864) (lf 1564847) (lf 1564847)) (node (lf 6241869853) (lf 8855419045659984740416) (lf 6241869853) (lf 6241869853)) (node (lf 136905641238713) (lf 1098993765584617480) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 1116988376039227438) (lf 9002920942854914785348) (lf 1335331)) (node (lf 57729259970569) (lf 8855337961075482624028) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 111063492804616) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 7969939272735994298380) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4899086345) (lf 3506497) (lf 1099005860212703268) (lf 4899086345)) (node (lf 16174817425) (lf 1116998268757737507) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998050958) (lf 7896071253637961613364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177933) (lf 14966898758) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570256915) (lf 3309923) (lf 127554758180906) (lf 5570256915)) (node (lf 66524816023607) (lf 6420169578360718196752) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 864793388674187322) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434528969722038816768052) (lf 891810587452260360) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038606860) (lf 783715955829489692) (lf 9002956965054864048184) (lf 10478164998020038606860)) (node (lf 1614019) (lf 8855446040869469945872) (lf 1614019) (lf 1614019)) (node (lf 123160135155916) (lf 1008916274136907848) (lf 123160135155916) (lf 123160135155916)) (node (lf 8255135803) (lf 972854491231846412) (lf 8255135803) (lf 8255135803))) (node (node (lf 6912663591) (lf 981891933230809140) (lf 8560280149878373056580) (lf 6912663591)) (node (lf 50033081294923) (lf 1116978477548601372) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 1062972117002059788) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 909818389160312868) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155085) (lf 3457353) (lf 9002812839971183280166) (lf 1155085)) (node (lf 133602810945683) (lf 112163272949836) (lf 133602810945683) (lf 133602810945683)) (node (lf 102158438020456222074355730) (lf 8043699249423435006004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 15839518828) (lf 16040943791) (lf 16040943791))) (node (node (lf 1482885) (lf 3408249) (lf 7969876243231931924530) (lf 1482885)) (node (lf 1116998273120780468) (lf 7379481334988652527632) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16711950553) (lf 9150593969139103825978) (lf 16711950553) (lf 16711950553)) (node (lf 7986667575) (lf 111055640952840) (lf 7986667575) (lf 7986667575))) (node (node (lf 778255) (lf 107212853379100) (lf 1062957271447273532) (lf 778255)) (node (lf 918844288368394372) (lf 7527082315773431414812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12987084341976450695256) (lf 1008918473160163404) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 14020102023849020457020) (lf 7453313345080875483148) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 3825508361) (lf 107214598209590) (lf 9003002008747719229510) (lf 3825508361)) (node (lf 8634058124478226456770) (lf 7379562416274619760686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9076870068535266164902) (lf 778276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 101159096746020) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 972885277557686308) (lf 1335431)) (node (lf 1400973) (lf 1008913531397734458) (lf 127557845188696) (lf 1400973)) (node (lf 112713566560397) (lf 981880382318870574) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465800) (lf 882803389875388466) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140973579) (lf 3424597) (lf 111061815083046) (lf 1140973579)) (node (lf 93091568025198314593337380) (lf 117660831105108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 9150566944242804670516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1990771) (lf 1062926485121237000) (lf 1990771) (lf 1990771))) (node (node (lf 1777825) (lf 3506559) (lf 972878680487854136) (lf 1777825)) (node (lf 4094124061) (lf 7379562399781945344016) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 8855365002464456196160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445145505848) (lf 972888576092618760) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 4362346513) (lf 927848737299611694) (lf 1098997064119550012) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 7527136358968959959068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 9150593984532266614870) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 8707745985290935238668) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1613957) (lf 3424567) (lf 15838576676) (lf 1613957)) (node (lf 16040452239) (lf 107215269298240) (lf 9003074072938827055186) (lf 16040452239)) (node (lf 61028197556239) (lf 7084387492795500675124) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1004411581708681284) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3277149) (lf 9003056034351061729318) (lf 1187857)) (node (lf 100617327796375) (lf 1080981571400237142) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 918834385179476022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131123) (lf 91263491948552) (lf 8121131123) (lf 8121131123))) (node (node (lf 12550627467) (lf 918823943845543952) (lf 111063023042616) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 9150485859658302554128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321741) (lf 9150666030031676768320) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 1098997064119549960) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 837768497676632116) (lf 127556503011396) (lf 417827)) (node (lf 12101532535098123517960) (lf 7896125283639350624284) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047258181) (lf 115461539381256) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 8560262104693537964044) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 5033271307) (lf 3195205) (lf 7453250308979743342630) (lf 5033271307)) (node (lf 30240126951443) (lf 918844286085726280) (lf 30240126951443) (lf 30240126951443)) (node (lf 50033618231379) (lf 9150449850652492824628) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211051) (lf 1044946177043005514) (lf 7584211051) (lf 7584211051))) (node (node (lf 1466515) (lf 3244397) (lf 8707908131370195288106) (lf 1466515)) (node (lf 8120639541) (lf 7084252365015470014480) (lf 8120639541) (lf 8120639541)) (node (lf 12691900407449987498068) (lf 8855301948771138011194) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1117027414004498612) (lf 1044932977064558600) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805813389) (lf 819744752848519196) (lf 8560280143281303289912) (lf 10805813389)) (node (lf 1613893) (lf 6715398554930970476572) (lf 1613893) (lf 1613893)) (node (lf 121510666272924) (lf 8265105225299742343240) (lf 121510666272924) (lf 121510666272924)) (node (lf 16846250171) (lf 6272640659568023879692) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005875298439) (lf 1116991674574110772) (lf 9003056050843736145988) (lf 127005875298439)) (node (lf 99740291233317385855918146) (lf 7084360467899201519662) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047274567) (lf 97862910623780) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1062940778772611108) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9887580933094851559428) (lf 3244363) (lf 7969822193439333613606) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 1008918477656555596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361344659) (lf 927840484922605620) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 16376389748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691175955) (lf 3506553) (lf 8560181060790966075442) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 8855220860888101011472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 7896107289032050409536) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 127550328635400) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 1008895937198424092) (lf 1098987168514752572) (lf 1319055)) (node (lf 1630279) (lf 8043591149838238384156) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450662432) (lf 9150666036628746534988) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056887) (lf 8560117989505461846028) (lf 1056887) (lf 1056887))) (node (node (lf 1333122668064718884) (lf 1008906383028650038) (lf 120959835799626) (lf 1333122668064718884)) (node (lf 8634058124478159274122) (lf 7896071250339426730030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 118760074313764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 990893079265738788) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 111055640952868) (lf 286725)) (node (lf 10994520702000933650442) (lf 900822190994817082) (lf 9002983996548232970314) (lf 10994520702000933650442)) (node (lf 59929625469003) (lf 7527172397661583638574) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803303) (lf 134155384815652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246859) (lf 3408207) (lf 909818389160493094) (lf 10537246859)) (node (lf 33538930286643) (lf 1117004870861127756) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076883) (lf 963869282075836468) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723052) (lf 1062977068226936936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1499287) (lf 3391869) (lf 134152364916786) (lf 1499287)) (node (lf 138001260044443) (lf 7527082309176361648144) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825607806998102042) (lf 7600977398250670227520) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577650871) (lf 945863679390810120) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564827) (lf 1116999920441557020) (lf 1098989367538040892) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 7527091322972686172188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005191840) (lf 9150593980134220103758) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 974959) (lf 9395732492) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3359023) (lf 13288128548) (lf 1335443)) (node (lf 1433647) (lf 900825489529700416) (lf 134155183489116) (lf 1433647)) (node (lf 121509793800333) (lf 8855446057362144362542) (lf 121509793800333) (lf 121509793800333)) (node (lf 7181262891) (lf 12348809272) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3490135) (lf 120957419880486) (lf 5301985295)) (node (lf 134702591025331) (lf 123151745450051) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 7379562420672666271798) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 4026826760) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378251) (lf 13086916643) (lf 7453367412465659838520) (lf 1946378251)) (node (lf 532543) (lf 8043645186436697161744) (lf 532543) (lf 532543)) (node (lf 6510321755) (lf 1080969471202066496) (lf 6510321755) (lf 6510321755)) (node (lf 136905775456473) (lf 14496235528) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12953329821) (lf 963877534318641198) (lf 1099005860212703292) (lf 12953329821)) (node (lf 57729259987013) (lf 8265006121918684200988) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 105015306240008) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 9002920912068589207564) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 990910671452045348) (lf 13355835527)) (node (lf 1433745) (lf 981891934036115520) (lf 9003074076237361938520) (lf 1433745)) (node (lf 100949364644899552838074382) (lf 8264979113515059462196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 945863680263340100) (lf 7584194637) (lf 7584194637))) (node (node (lf 1224996691971784712) (lf 3473761) (lf 11408998442) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 1080983770423492698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1080963973643927606) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 1044926379994693640) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 963859940119330832) (lf 120958627840056) (lf 33537051025421)) (node (lf 17248559265) (lf 981863889644453904) (lf 17248559265) (lf 17248559265)) (node (lf 6241820701) (lf 8855355999663247949896) (lf 6241820701) (lf 6241820701)) (node (lf 9445854497302006923448) (lf 1099005860212703240) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6778429477) (lf 918833285130780707) (lf 8560235113882099269700) (lf 6778429477)) (node (lf 1044953874296258756) (lf 927827290783072284) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852564549) (lf 129755190755336) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 8707908114877520871436) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13624254603) (lf 3162439) (lf 9002776811174164250662) (lf 13624254603)) (node (lf 63225878437907) (lf 1008916280780783688) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033618214931) (lf 8043681235024925491252) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449960495) (lf 14967046232) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161240211) (lf 3457393) (lf 9002839868166017318962) (lf 14161240211)) (node (lf 12953526455) (lf 7895909104260166680592) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930391) (lf 8855337977568157040698) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 972878680487821320) (lf 2023543) (lf 2023543))) (node (node (lf 270359) (lf 878307490923020316) (lf 9003074058645175894072) (lf 270359)) (node (lf 97926090784102505085681668) (lf 8264925057125391384604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778319) (lf 9150566955237920948296) (lf 778319) (lf 778319)) (node (lf 7852630109) (lf 7453232280287582666764) (lf 7852630109) (lf 7852630109))) (node (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 120959567364166) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 8264952088618760306734) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 6375833636) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 97860561813540) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 127550328635428) (lf 1106053)) (node (lf 11745452171) (lf 927843788759089210) (lf 9003074068540780544074) (lf 11745452171)) (node (lf 51132458639373) (lf 918829987132964910) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388489) (lf 93464864194602) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479126669) (lf 3539279) (lf 1044926379994873894) (lf 112710479126669)) (node (lf 64325524299827) (lf 981897981551394894) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 1116991671688134708) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194349) (lf 76969840574472) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159239) (lf 3506557) (lf 9002983983354093436978) (lf 12282159239)) (node (lf 1126004372998013082) (lf 9150395787665754980368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003542139083) (lf 8265060184905422045248) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 1062957271447273480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826967) (lf 837765199141748782) (lf 15570108476) (lf 1826967)) (node (lf 127008023060679) (lf 7379535384781250838556) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 1117010363385823316) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 1062926485121630220) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 13556596772) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 918839882200670272) (lf 8117540285406610391122) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 7084369478396991160372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726059) (lf 111057050353724) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3293529) (lf 9002956955159259398182) (lf 13892722831)) (node (lf 1499191) (lf 131948912214083) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8043645207327418089526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 118753161674760) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 810737552788455440) (lf 8117450199120411656248) (lf 6107389979)) (node (lf 1581247) (lf 7527172381168909221904) (lf 1581247) (lf 1581247)) (node (lf 51133398294557) (lf 8855401031261475225664) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283609) (lf 16375513096) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1843361) (lf 1008913530592428078) (lf 111063828348996) (lf 1843361)) (node (lf 57729259986953) (lf 900805693018800156) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 107764957872136) (lf 1925283) (lf 1925283)) (node (lf 1056865) (lf 127552744914956) (lf 1056865) (lf 1056865)))) (node (node (node (lf 891803995751956615) (lf 3408193) (lf 1062970465587003428) (lf 891803995751956615)) (node (lf 1581201) (lf 1008913531800387648) (lf 1581201) (lf 1581201)) (node (lf 131405532684431) (lf 7527136372163099492404) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726093) (lf 1062972120760156228) (lf 15906726093) (lf 15906726093))) (node (node (lf 87970662170764) (lf 3162467) (lf 115460130095146) (lf 87970662170764)) (node (lf 3825655861) (lf 1117015863829921888) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769431) (lf 7379562422871689527354) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852564565) (lf 990885382684229640) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164982626875817996) (lf 1080953530431176720) (lf 7969939296925250109496) (lf 10478164982626875817996)) (node (lf 581699) (lf 8265105194513416765456) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 8855365006862502707272) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007723) (lf 882782497342259212) (lf 1007723) (lf 1007723))) (node (node (lf 3154436103) (lf 927840490224205876) (lf 8560262135479863541828) (lf 3154436103)) (node (lf 127557845983430) (lf 981870486714220572) (lf 127557845983430) (lf 127557845983430)) (node (lf 16443580645) (lf 9396019212) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 801731996492808228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624369291) (lf 3375433) (lf 97867675353126) (lf 13624369291)) (node (lf 133602945179827) (lf 927853686511222860) (lf 133602945179827) (lf 133602945179827)) (node (lf 102157552558725185994768402) (lf 7600977391653600460852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 15570108511) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147990675) (lf 3342709) (lf 1044932977064640562) (lf 12147990675)) (node (lf 136902151184565) (lf 9150287701274697891856) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885015) (lf 1008908577555513402) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 1098979471933243400) (lf 8121147447) (lf 8121147447))) (node (node (lf 221199) (lf 927831143905607708) (lf 972885277557686332) (lf 221199)) (node (lf 125907840344261) (lf 6862999529118679597084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 927853679062138956) (lf 1827023) (lf 1827023)) (node (lf 14020102023849557459036) (lf 9002758782482003574796) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 3825524745) (lf 927841589735833654) (lf 9002956972751445442630) (lf 3825524745)) (node (lf 120410282221707) (lf 8264961095818015064110) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781959) (lf 111063492804644) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 990889780730806308) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 909834881834975268) (lf 1597573)) (node (lf 15771984011) (lf 963877535123947578) (lf 129756465823826) (lf 15771984011)) (node (lf 12249124504285601103884) (lf 927837186387722286) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117024664621465828) (lf 1004403883919212594) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13758603405) (lf 3277139) (lf 8560172046994641551398) (lf 13758603405)) (node (lf 64325255864357) (lf 1080977173353726030) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 9150548929844295155764) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952557) (lf 972854491231649800) (lf 17248952557) (lf 17248952557))) (node (node (lf 1777815) (lf 3408255) (lf 882806686598266936) (lf 1777815)) (node (lf 4362575931) (lf 7084387473004291375120) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 7896134310629814681664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950943288) (lf 1044943972181000200) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214830097) (lf 918829992434565166) (lf 1098993765584617532) (lf 2214830097)) (node (lf 118211393151111) (lf 8855274910680699322396) (lf 118211393151111) (lf 118211393151111)) (node (lf 106994141370981130044981282) (lf 1117015860944044116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 7969876222341210996748) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 14496235556) (lf 4630814725)) (node (lf 16040452267) (lf 105558753935395) (lf 8707854110164899299410) (lf 16040452267)) (node (lf 1062970472097415308) (lf 8264961099116549947444) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846250155) (lf 127556167467068) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3473755) (lf 8707854085975643488294) (lf 13892706439)) (node (lf 135802102669491) (lf 981902379597906006) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 900819986669961270) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 134148203511816) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 864780748316999696) (lf 108863999754296) (lf 14698127515)) (node (lf 1581121) (lf 8043681215233716191248) (lf 1581121) (lf 1581121)) (node (lf 53332555767885) (lf 9150566950839874437184) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641107641) (lf 990910671452045320) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 303139) (lf 1116999921649516590) (lf 115461874925636) (lf 303139)) (node (lf 57730333745161) (lf 9150485866255372320796) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 1564680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 8117513225325939146764) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740205138888510980100) (lf 3522881) (lf 6567806593440074252326) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 1116998271643877440) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 8043645206227906461748) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15906676941) (lf 1044943978019749958) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570453523) (lf 3342691) (lf 134151828045866) (lf 5570453523)) (node (lf 8120639543) (lf 6641530507245635469328) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865737) (lf 7896071256936496496698) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641320629) (lf 11945787400) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020239958028) (lf 878297595318222876) (lf 8117540271112959230008) (lf 10478164998020239958028)) (node (lf 1630403) (lf 9150593946049359642640) (lf 1630403) (lf 1630403)) (node (lf 1008927827197264028) (lf 1080973869248577608) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16846315739) (lf 1044912086343516172) (lf 16846315739) (lf 16846315739))) (node (node (lf 100617059360903) (lf 1008905283517022260) (lf 8707854102468317904964) (lf 100617059360903)) (node (lf 58829174317131) (lf 8265123215508996046876) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547845) (lf 105014769303588) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 11140382756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 15944059559947) (lf 3539273) (lf 828753594928267302) (lf 15944059559947)) (node (lf 102816619585683) (lf 963882481382768716) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 8265060178308352278580) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 16375513151) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147990661) (lf 3424633) (lf 8707746006181656166450) (lf 12147990661)) (node (lf 1531963) (lf 7527055287578597376016) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9150666026733141884986) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 491528) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572614215221262) (lf 963859940924637212) (lf 1098986069003108412) (lf 86441664369572614215221262)) (node (lf 8412634141899923931268) (lf 7600869292068403839004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 1080976068271833164) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020074998952721350716) (lf 101164465455116) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 7046897701) (lf 963877534855512118) (lf 9003056051943247773766) (lf 7046897701)) (node (lf 8043708269824413548682) (lf 7527136368864564609070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 1826852) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 882806686598234148) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 990899676335603748) (lf 1597575)) (node (lf 1941675) (lf 1080966176089964602) (lf 129756868477016) (lf 1941675)) (node (lf 130306960629963) (lf 1008901980485746734) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664621449416) (lf 11946156082) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1140973575) (lf 3490133) (lf 7748542329347709157414) (lf 1140973575)) (node (lf 11363716799950966136882) (lf 119857706909780) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230532) (lf 8855446060660679245876) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7986913395) (lf 1098955282677071880) (lf 7986913395) (lf 7986913395))) (node (node (lf 1777849) (lf 3539327) (lf 990893079265771576) (lf 1777849)) (node (lf 35738221977629) (lf 7527136352371890192400) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 9150512907644345892928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955257345633878072) (lf 990902974870536200) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6509830161) (lf 95663149137955) (lf 1044956066809086012) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 7600923335263932383260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 8855446081551400173658) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 9002893890470824935436) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3473719) (lf 16375513124) (lf 1105927)) (node (lf 96218744414351) (lf 963875879145439267) (lf 8560280160873489334360) (lf 96218744414351)) (node (lf 12322920488879339946054) (lf 7379535397975390371892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584194667) (lf 909834883244310596) (lf 7584194667) (lf 7584194667))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 801734196187250730) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 1117010368419266646) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 9150503894947532996662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306159701) (lf 882796790993436680) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698111115) (lf 918841536031588368) (lf 8117477220718175928376) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 918813494458548240) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 53332555702301) (lf 918844280784126024) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360920) (lf 1044956066809085960) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368227) (lf 864790095440904244) (lf 129755526299716) (lf 1368227)) (node (lf 119310502125765) (lf 8043699236229295472668) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 115455096930312) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 9002983962463372509196) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033517067) (lf 3227973) (lf 93469628776486) (lf 5033517067)) (node (lf 63225610018867) (lf 109964249694280) (lf 63225610018867) (lf 63225610018867)) (node (lf 63227757764691) (lf 7527172400960118521908) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211047) (lf 14093639762) (lf 7584211047) (lf 7584211047))) (node (node (lf 1728659) (lf 3285391) (lf 9003056036550084984874) (lf 1728659)) (node (lf 8120705081) (lf 7379400270195359711248) (lf 8120705081) (lf 8120705081)) (node (lf 12691900403601495457864) (lf 9150449853951027707962) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136355885498548) (lf 1098976173398310920) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 14832378013) (lf 878301993364799516) (lf 8707854095871248138296) (lf 14832378013)) (node (lf 46734412161093) (lf 7084333436405832597532) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160135041180) (lf 8855401035659521736776) (lf 123160135041180) (lf 123160135041180)) (node (lf 16846119099) (lf 6567788564747913576460) (lf 16846119099) (lf 16846119099))) (node (node (lf 819750800901554310) (lf 1116999922052169780) (lf 9003074065242245660740) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 7379508373079091216430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798663) (lf 122607492284452) (lf 7986798663) (lf 7986798663)) (node (lf 3482023) (lf 1098969576328445988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887797105876965343236) (lf 3293515) (lf 8117396146029278461990) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 1008918479804039244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 8043708256622689763380) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974385) (lf 1044950575089516626) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 3539321) (lf 111062620389426) (lf 5838659603)) (node (lf 94905178124557991190806554) (lf 9150368766067990708240) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 8043681241621995257920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880279) (lf 134148203708424) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 1008913529384468508) (lf 13556596796) (lf 1564833)) (node (lf 47834058006599) (lf 8264952078723155656732) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 981897974504915022) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056879) (lf 8707691942095406694412) (lf 1056879) (lf 1056879))) (node (node (lf 1333122666856742920) (lf 1008913531129298998) (lf 127556905664586) (lf 1333122666856742920)) (node (lf 1679437) (lf 8043645202929371578414) (lf 1679437) (lf 1679437)) (node (lf 8121098345) (lf 120959097602084) (lf 8121098345) (lf 8121098345)) (node (lf 3473693) (lf 1044936275599491108) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p39018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec2bc537d9a4e34bc22e8d34a6f717a430b5379880610447d344838d6e120a9bbc56d0e060e3c260448381d2120a9bac5610f7a15e4969833e8a0304ac22e8500a6e70d6431c85b6a6e3169c00f81e486f700ec1bd430d86620c329b7c4f3035e161a46bc62500b6165c10488d7104b212c412536d81be12129b5d36b091a121c80e536ba082124c80d5369827a0c3a9b3c5f10bda1e9a9b2c20d061533ce5ea8cf3062a34a29b1c35b01be120a9b0c35b09054d7e0d58120a6bb041c163535b837e17a40f0528d81420cac33187b925be1a24413d28d104d4d660508230861f0cc41875357826a058a8f8c7ab0d921dca8d5c1bb00b6081a7e1c6790cea16da1b3c34d06cd3e960dd805b0415162e3e2858a9f3b3e748e783af23553e761da83a923e13e4e7c98f9d1f32100c7e14f9d9f263e942008f9ca6ab0ed42de836a9f4b101c7c9cfa51f4610347c95353a5161f929a8c7950f1a1d1a9a7c7ad0ee54d3608484bea4fb0d44313927d26894d2e204840523ad4d2601a9342a68f0cc435486ad06154d160dd805f04154d0e2e1836c90c722fc431534182f2060c090533f8d321a443d34f439e663d0c2488f0aa67b10342078e9ca677168c2d287608ff7230c48487fb02a149a62f99268a6731e6c3cb81db04854cde26a857886930cbc3e481b306914cd63e48588a667198c19680a1045d4cc6483890911c54cbe2b087b90af5495604b808d010e4954022802aa65b171431281bb00b60724104932ba516202a991c7c926454ca6394873b0f4d4c9e121806b01720fe2992c05f041120be480882ea64715a40d9858aa64302bc067531fa63e07d40f78fd2a63f41e40f58ff6a63b4c748df85c724594c762e085c323810ac619582b0a63700c41b480570e931d2442e52cf864e4b3a98cc03106d14c5e1ab804701720e82860c1bb037a43020f1c1bf009a08ec0f1531580ce0fda989c3270f724b4496f9311909a4c3e48a8826a61b05fc0c880cea61715842bd814f2613230c983c9090ff54c160d6930382120482980c6ef25994bfe3dc85610cc2111497ec68925f74a3444252f98c6219f297bc1bf03c54bd603383f8a4d306fc93452e3a5e646fc97191aea5e74bcc20284031f614bce90084111f414bc631a83f907ea008c3ab85b6a5df07ac81e52ed9e0a3cb42018f1aa5d70cbc1a452e98b9e1cd430b52e782de0312972c12b0a094b8e20584031f294b863318688a5bf198c0e6823088ab15bc05c8454a5bb019c1fd52db9e0a3cb42088e94a5b34b648df840f1f614b6620684131f294b5e7d69225082246ea96ac56103424b3c2bd92d390aa232646588c8a5a30cac16992cf83420d02966c32b039a198c118817105654b2e08381ad05ce0482964c755025e0bea963c3310eba19b43d352c58ad60cc43af87a6a5871adc074827e901b178402183868fc720343a4c9030fc51d163a4878f0e894b0646e880ea57f1f3c42d52bd8c924aee2cb88db1202233a0e4c1b70066072295cc6230c914ade0db829903914ad63128648a55b217c46ec8f111b92076956881ca5671c1c08982c4a563180432452af836e072243cc879255b240442d44278b6216741bdc42706f54aae35a875f05014aa63838113097d4a9e0cd81770af2201448a88c0a54b21e448087e4a5471c8439687a6a54300ec1bb529f8e3a20ec48a88f2a53b15a42c5529b8e4e1ce43d3529786b24a5a94cc11b022a065294bc63900e20fe21bcc355078a0de294ac75d0615036606d80d90329115633d8454a52715bc33d845886eb0d541ba525582b20574043819501b206fc04c802b02b2057492a526383860aa493152918ade1152436c8bf10d94a3e3c5868912264a3648a88e0a507240443c486786aa0dea3e7c7cf10cd001e0038005051e4a0a93bc35524ed4a2e480881ca513008407c528790d221ea44bc10903291f5e3eb8896a50b17741c248d9884a0dea3e9c7d311b14a0e17c86a304d120ce3eb883290d31f4c4345281843a3f8a44ac87d11e2225293fc35506f149f61f0927b8fb6208a93cc7ad0d1149de2eb837a90ff037407c47db8fb621fa418c831103f23c440f527581be03e2939c0c924e3231c3f9c8e90fe549be08681110055042e087810b005549b60828103005549ae05080c6a4d301340f247e18ad60f9c22a433f864e0cfa3efc6630f72158c050819f0af6230446387e10fbe22c43f988e70a0a03142058686a4cf01a411a821a8dcb0a9406e827e8dbf1b942ce86dea4cb0b6416e82cf19692d365a68b49099e2d12931c0dd0d5a09fa89fc17b0306058a893d127225e101489f51278812103c89352618346041c0905141826604dc1fd5133a26645042089126a267102c2029132a4bb0d641aa925d230a497e2089168a4bb102c2029174a4b705f40c28162a4b3458414c8ffca1c3126424691549fcb0e9c1da83b11e290a2e7f2828b21c143c692c90f1050e0a4c7f450f1a1d60a248044f719ee23d341488f9085170a2c809828921e13fce3c9878d04260c3a7f2cfe5052a0a1c1498ff285170a2c14b8fe6a1cf0d6c1ac835522ee461c8cb91a3080213f453d50e1a1c23f96873828f05323f92873d003051a439a870cff521c20a448925259a1c63fe41469118a4af011492ac0490329494601d9250a4a700e407c5251883a0dea927c1a10679) (ReplayFast.packedGroup 6 0x31a9fbc8850fd94fd62a38c8ea7e7180497053f18cd608c29f7c81b11d94fb606393eba6ca1a229f4c7f30ffd4f9e3eb8860a7cb1d4428153e3880a40629f0c8a5095d4f7e0c58120a7bb1dd49edc8df11854f669df93d7a4e2031a9eac4f327a706bc94e53d183524a729e7c33f279b2154464857aa797218c40353c9886e10c41f38558a78f234446053c5826e32729e1c7d9100d4ebe2f393a98b9a185a939d273277d4e3e0bb88d4a717031434393658fee23b29aec67108ad4d662e6937aa6ab14e4647534b871213029a4c75111f14d0e05180c6a66f1ebc2a08578a66b239c343532790922332992c0e90d6e0a0298dc00f003603e298cc7730b821dd292ac03924a9090619a824091af06ec46b52a78ac24a9a3efc5250fbd4c2e376938ea6030ccc9ae52f183364c2a972c34d26354b661ac9326a5af0b5c98052d5837e4ea2280c5630a014b463da9336a56f0c9c96a5285a5b24b5a93ec331275d49ae2b1938aa49f102c9a5491f88224d2248ec03126a9246e02f927c92330cb49ac4915866a4d92484c5692669241e1a6934292070d3498c49018c4e4c9247cc56325c923c61a7928491d3172495b48cb8f7a4b4245fc35925e10d061938340845f0cb4117420b8376082a104c1bb04110f961a883e491730674935457b8ac215ea1c0c34f07010e1e1a7838685670cac1594231865a08c2116c32d04590f861a883e0840f06ec1034269837a09a242cc327249d0cf6193833c86770c9c19d4339864e0ce21b4c34d06d10d961a6836486db0d341b6447186a611c21c1c34f07050e161a7838488db0d4c236447586a611d2237c35308dd14162b185048887159c22144ff8ac613fa402c8591009215e42c885690932164424484390b2210a416c8591059206e42c881a8fef21643fb4177919605da44fc8cb113d20064658800911b232c446484b919622e23fac8cb0fe90036425800c9027212c40947eb90961faa3ecc8bf0fb122be45f88ae8fd322fc3f44899917e2262473c8e911cd222e474888a90eb23a443a482991d220a240cc8e91031227647c889c907323e441c48a591f22292439c8f910e5237e48489069167242445948839212220a423c909108d20de484883691a3245446847dd922a1f72458c9151161228648a88a0910b24544424845922a211241dc915107522f646f88bc915b237c456487d91e221f23f3c8f10fcd22ae48188aa9013240440447cd92021f32448c90111211e2e48d878a922f247c3c54913922e1e2a46ac91d0f15234e48c878a91a3244c3c5459791a6165a467c8d10b2d20264678596900f23542cb4177900e05da402c80902ed1f764028176801b1f7400647d98fb200323eac7d500191f463e8800c8f9b1f3400653c1807a219a17fc32905fd0bee19482fa85fb0ca417e45078ac6141a281c5630a0512ae2b284aa895f159425744b38aca12ca256c565095912c62b284b08883159c22044478ace111a21fc567087d11162b3844487bf0d441ef43e386a20f8a1eec35107b911ce1a984728af315842bc45758ac215d22bbc5610aed23661aa88d8a73706849cd458b8ad2162a9b7c56926dd0dee1aa837aa69b15b49a6537383824dca9b6c35b26d94efe0cf932ea59f1ef496753458c4e4d1299cc0b526714c561ac9314a5bb0d6496e53a38b8a0722955c1c325554b2619492c8a5eb0d6497a480d869e2032213c03b084d4a861aa92a086f317441bc529586624a52121c335048511662b78458a4a30d64928437786aa0dda28bc56b0a2d0dce1aa837287fb0d641fe43f786b20fda1fac35907e91b960e186e488a715bc22944518ade114222bc56f08ad0b0e19982c2858f0ccc16342c986660b2223fc35b08fd0c46198831086170cc4185430986620c220f2c1bf03c907860df81e083cf06fc0f352678382499a13dc1c304f509fe0e1827e89030d6c24041df837e077a1cfc357073d130e2b684c2898315b426044bf8ada12fa160c33305810b1619982c48507070c141427d838609f2140c1c30501086e0e0821a87430d5c1d0439d86ae0e721ccc35707310e6e1ab839a87f30d641fc43fb86b20fea242c35b090912ee2b684ba897b15b425e45878ad2161a28fc56b0a3d146e2b5851a8a3315ac28c451d8ad614728a0c359228116162b485848b0715a42c145898ad216229cec35727454e56175939ca6e313b49ca45b58b6a4dc2954c56d25514b0e0e192c2a5670ccc95953bd807a49da9ddc5cf0db94ee604d80ce83c717cc0f153b78b9e185c9dac5a50db9205e47c8816a76714b464748a79196229a41ec8f910794ec6015804503294ebe1068308a75b13142798c8f272e32829d5c11f07a120569878814a75301149d092f6a74f17c42f4874091b3175446c53a5835e13cc09042418f4e09040ca53a3809a17cc1d053a1816a02c4015436b869a0daa9cfc5a7003e4bda9cec3330dfa041c162539b8ac21ef42bc4ff3827a3fca9ccc315272d120e1ad8482a72f14ec9ba539582124dda9c9c199062a4e460948150a71f1ed42b2938b08ba22c4459891512122304451933702ce12ba9c6c5cd0c351fee0cd87fa90072164401537583424dd29c5c12f0eaa1174281538989aa132c696457d8ac215f29c3c5e90c354e16337866d0b6d4e0e199810705814e0646288f791f223da9bfc5610336)) (q (ReplayFast.packedGroup 6 0x166c2d586e09897198c3de82bd0af64adc46088c7261e239c97081ab03e24ee41184b839706312c63d82bd049e091c1298c5d17d6328c19187b10c8e5152625cc4b17060af49d68ca10a824ec48c64c4b9706312c290819b0332328462e854d06924c8c64e93e1191d312e5c18c4b293a32849d6cb83057a4eb49d8c323049e31729d6c2bd049e094c62e8ca30f624eb2625c8cd10ae510c62e824f057930ee45288c4961f3cac75681ed1d81277e2bd9271294127760fa9038857b0af410e93f5010e024c03a8b0f29ca31740ce89df13ba1ec49fd8ca304922fac05094a1298a1fcc6258853066204d4184830f06821e543cc82cb05a630ec0838277058e068c9d853fba9ca31743d893f5057a025c63d8223043a021c03a8b0f033a191ca6f919117d60c5c6258135061e1d7c3ae8c9d07f61154a739200a6ab08141124c97826e4eca636c8b311850af658793f5057a328c64b8c7b26aa06a43e2929d191e4fec27980f118da0d7c1ba8f04a7f701542798c6ca6ab325c63d8b0f057a328c1248beb0142539462e87b1033a4fd4650853d26aa15ec95b83171182231c625930f0fe604d445c81a302c607bc1168555040a528a64bc2bd19464fd464b8ca1278b06a42a99490992f0af4651824917d6539462e8b0f033a4fd49aa8317189604d464b93b38346058a64bc3ff161e0284a728c5d0f6206749fa85210aa215ec95b8c9d191e230446382cb05a61d4498788b10fe630ec45c81a3020e01540f7812118da246411684ed0cd6246c64b845d09fd0af6a728c5d0f622c3c0ce93f50cfe52ac650856903524ecc63d93c50c8e312c198813526ae153c64e93fb041a49f418780dd0f2e1d6413f82bd013602e4a688c84a76706a42a9816326ae04dc6258c9d062e4ecc8c654aba9ca31743d88b0f033a4fd4a559355066a0c5c6258135041a0c3c3ca87990ebe327429392b705960b4c61d81a3020e065411c82c6a9cb4fd4128824519462faca728075012e53c463d54f3833e1ee4a6354f1961e028419687ad0c8e537ca6d819f18763284a77c2e7069153961288ca3048a2fac58780a1065a4fd40d394ab0f5a32841a487c90b12154c63d864729b65392a76c33f02a653ae4008854a9d3028c06254e787aa3212a18c20d04494fee33f8256a7eb4fec62e8b83286201d49fa5431961e065ca21885510021fd419194a1018a4b9c5f580a30a9214d46428c7b284a32729facb0f032e510c42a88c9293a328440083231f0e01ec63d943127ea4632a72c2e718754fee587824517d609446518b83032e1eb49fd949918da527465094e38f924f52a70d47b06d5537e32394a8a9bb042426154cd83ae09dc01540ada4b602b4a668beaa92704a4a4954db8cc64b7c4138686a9b304c4099802aa9270c74a4954d7826e058aa6ac50309161dbaa69c6ab26c50af60ca82bd0485534633083d50d0e4bec22154cf9166221aa66c6630a9e3274a608647110a532e4708686a993180402a93ec8fbf04bc3aa87dea957328c5878beb04ae1ee40cf81a72956531ea4c93bea98b1ec418b9456a78b1eec3238753062e522429085312789530e37f87a6a9830f54a5fc66b088552f63ac830d29771ac43d354b98cd608baa5bc1a726ad52d642a88c90af952ce3ed8806a96300d404054af8c6e086aa56c75d061d52ae2908527278b4f140b154a98142198c9c554438646510aa53d3f70189529646288730775518618e9460a9471d7c18754a181420312a4fc79d048552762a0949b8f5e15eaa4cc8c711ce1fcc460930f0142198c970891903e6031aa4bc32328d952561029332a9271d4c17e54918f8a1622a47c35f235d52362eb927e912f15b444b548b8f62522619f8775290f237c427548590ea231aa25c0f12895520e2749302a90306849e75407a80e1a1aa3fc03b06e951f60b79456a8f7204c4325479a4e215f2a3bd30f0fd951d63aa83d50a0951ce108863aa8e3042c163546f814e1112a36c1990a824f3aa35c75f0a3d51a60928150a8cf194c2db54658116021401554638dea04042585461825215043fd545f820e0b12a08c661282151760518445075e1a22a2dc0a128ad516601c8098a8af0cfca0b80c4a8ab198ca0f88ed0d0d50a632387ad0a9204ac3a883d50eea50a428254538eea51464018910a89f4fa4062544d825e1412a25c0eb00554f769ee857aa5cf4b9c0a954498bd24bdaa23c5d506e551164018876a8871ec419f53e1898a059c27482e7192e30ec22e94050dea4f8445a54418f8a4f52a1fc661088550f602a80c6a87717cc1cf5439830a033aa1bc1af0b094eb65c18c5d0332507c42a88012862214c47381b10b0a4eb4636860125c2091c5f55435825614d4a19c7510a094eb65c193ad18b950c6290854d193a50be0958150a85b07e4796542b89e61612a14c84b121d509e0d78588a6ab4d549e7542587ce1152a11c37d079150860a0875f0a391a2e3ce84c08d0b1a2c3bf8684a83f0664a0ec7bb067d506e3ba87850d0d50663c282fca82f1fd442a54158f7a0cfaa09d30902a54f3e3de93cea823028c221540f91ce1a22a06c153261215eaa05c66106fe1112476c85711d950260d88588a80f4ff42be540582561d44a01c45d0a0550063308688a7ff15ec9fec8c911d54fee02a824504a22fac65180a10f5a180497093f9a6ca) (q (ReplayFast.packedGroup 6 0x1e8461f956b06660cbc17a4c3f8f261e843a080ad03f237243878daa985b098413395a51b8e32946d98c3f075207e46de811f1c5630b410f8e149b7b06343d084c1079a3a1463284a329a639fa616cc2d1c6d30fead281f91cad30b61988333065e0be461e8c2d187e0b541e684f7015936cead28dc31b66371c65295a506620ccc19a83a703ee36f40ef81e11b5600642d1811f04360f346d282f9187d371e7268daf83f236ba133c28504ce371c6ed8dcb1bc223bc1428dc18ba637026e5c2871bc9371e1428ca5051a36f26e0c333066a37043714dbd9c6e07e46d64ca584ce329471148ef86660cbc4774db586620ccc19a8dc703bd09861988333066a09847368db51b7a371e00d82831b8316940f04dbd86660cd40ef4db59bb632960fc8da684cf0cc4199833504fa09ec2d2801b03cd09961d383b51b650986ad2833106660cd40de82671c9a395c7008e87069a370c1d482651ba61044481885b10ca204c9d1826103be078400c85a30bb6086c40486251c290996ad28e570752010401b8333066a329472e81e106620cd42d185db04ca3854032821a994b56943d2819106660cd40f085a308ae4bd2467c05b00fd099e1338dcb1b5e371c6528db52b62233c3128da4919f32946da88cf0d4a00dcad28333066a077c0f08def0032168c6d98dbd0f9e0fec1d3885b0a120da42068dc0919f32941a68dd7037a233c4348defab4a0ccc19a81df03c200fc00c85a31b6636d41fc83a7087223c2652c037069a375c0de84030c46329413088070b2e218c46e92b106d1375ead285dd1b65329620180372b4a4abc408886306d20e9c6d9426186620ccc130825f1949372e6d18267837a56941988333066a07e40ef81e11bd637b4701803f0032168c2d285db069a00c41da821b1bae18941328def07f210e447887cf10d2216c46789030d4a372c6fc42658c4a0d340de83310666100c02f836910b620243e6826704ca32926e5c333066a10342088dff1b961424033848507f6006c2d181e6ab630cc419a95af8c7201c410d55a79c160ccc19a95a70b320782ad6d5a11c1556ae2d183f8ab4f569c70555a98ace029c0bb47d190d21f42ad3c333066a219c00781deab4b0ccc19a95a38be601340f355a186660cd49ad559f80320262ab8c36d2ae22192a75d4eb02a156762e893c0ab3720443f48080ab3316fc01b84890762538495755978bba0e02acac50925b9564e02f862707c5564602e8080ab1f175c1bd558d8852219aac5c6ab0db5562607486b70505561e3168658a54317441e292a0ab0b1744ac1c03b10cd0de601e8378ab03000c002820b106209a2abfc05b010155f63128fa4aaf71f9c407557982c2494a5b7cb71062e2dba1c3c3af0bba01041c35577896a4d8aabac4b5078655ce2f3839e91df55b417a46d58daa23bcab8c813255d55be355936caadb1e4c3d087412ad7047c39f55698cc61a1aab3c32106715596194875311a1558eab18c4d062e30faab1c31b0642333aab0c31702021bd412d82cd05620ce4aafc83b109955763dd9457833a515aaadcb73063a30faaacc47b098552ee35a94baaaaf1d4c3ba55558f8a5022aa9c1af0212161c3c784c0aaa31bb42688714aa9f06c42c554bf814e52faa4ec5270ea21ebc0cd949d064a53c2aa6c06b00c210c2a80c19f014654042be554b811e06940b155498bee0f2aaa3c1410ebe146aa7ac7af29e955163e08742aa8702a4055802aaa831f04a9a553fa82e0d02a9ec1290ea60bea484c1b3121154ee38282c8aa731ebc293857aaa6f14941ea91fcaa6b06a42c3553383624a72a98c7bd2a5954be0cf94e8aa5b067c2be552b8dea040415955298a82054aa29c549063a514a421c843119909b6085802b04da0b12a93c19b025614a4a09d4130af1549637782b2a80317fca0055238226130a904c6ed0e3146c67c9924f2362104490440e381ce038c0ca55218c020eeaa8fc7510a5a4d3aa8ec331026a0652a8dc135061d546633d80b908ad534608094d0aa2f0bf4a8ac847109d50560d09414a9bf1ab437054a38a92191c3d6819b293a528c9ee54cb832e1eb403d94de8c3f2344a65461d8c3a166430f54c78f5a067c29c94c6a5cf065c3fa880125cd544e0cb87b90a76531aa88c0a3032e5274a87d27101895436106830eaa0b541409d827aaa17174c36e5505a586541413e550983365272a83c7510ee9541635a851aaa071e5495582c4aa03110ca7fc88b118d53f604b9356a593096c96454fb81ba09eaa7cc113098153de08484c0a9eb15e4a78d3db0ee5539e1588843122d4f763d793dca9cb0d6c1ac8518a9a31bd415854bd87de04fc28e54b987ce52e29fbd3f7018d52e63c687910a3a061494854aba8a2054aa29c1290ea6514c0a954a3918e1e1499a54a182124d2aa2ac25905894fee0958502a7eb111422185dd29660f8a9f0c1cb04014ee63f588648fa71f4c42e53b1835252429d6c75d194708541874ca1866252f264ed3db0af132160538205297131ee77d908d03d6403262ec7c5284d312e1c6845297d742440f59010970749a41e749dd8f7a3ca44ee92b6857b04dc2a78162815b0af41298ca3048e2fac1278c5d170602340d280cf24b614840568ca10342312a056c2bd170602340d29321190a033c92d809b049e31741298ca30f76154c0568c7a991f) (ReplayFast.packedGroup 6 0x58c62f1963cac5f58c4b17562b81ca58aab13c19b2c4d586e0cf961aaae3172cab855cb806a572aad4c32d2b51530605394c0a8eb04bca3a53cf833e4f3aa02c52f280914062978500a5bf0cb496f56618b965982705c0371c15556637f9558aaa713a4aa9553d863a54f2a21c19928850af60d482bcacc706bca41491f869a247a48ec34d123924060dd890090b31ef442c535d815e4d72b30c03706d1597eb2f831706462582b2fca03063a2592afac5bd2be9597602d965b8c4a0822b2cc5c707660daab2bc50907f559562d985b124de00ac1c884c0aca7036407c54f98e0e53e2b28c5e30bca1e9a153c6ad054e1b82958c5e925614b4626a92d0ac9f1bbc158564d841a569ab25c54f276159262bd94ff0889591e09b851aac8b06a42c256438b4e167c30a564180960e6ab1fc63107f958f631485cd0b6d58ee0238194ac73029c3358446a6230ce49888918ac6f06940558194ac6b58d4b1b9631075e46f2b1bd62f1e0958d6b1a962f1e0158d6b1891a8ac6747b41d3922aac630ed41d491e8ac5f3cac1d38f129c5706dc0f681e91c5558b69b3925703c958ae0c481872c5352ec14056278a5215e2b05c4cf2c1545a68b4840d0806460a8b4d171080e45a2b12ceaf1db20a3477c5623985202845ab562186260c545bf561f84b60a7aa2ec6610146215442987f5111a239ca2e80c6ac3b19cc2db54b98a9a0f9ca5c858902f205f428e87972521586e050950f277d4ade3de92b6ac33028c3308444ac2f06cc3e48586ac2b01bc28883faaae300dcab85613834e4baab08c6612b75583e0cd8150ac1b067ca9c560b8f6a4822b04c4f70dc1581e5e78bd0aa4f1ed4a93560580020daaa62c01b298938262b6856f1c11580e15a82f49cff0ad413f801b1cfd386eb0182890526386ab01ce25051a385aa6fc48d0802537ab00c03b24fd57fe31e842ca4e7067c93955fd82960202af3c5352bcd1f4e3e98368abf701d411255f986da4ee404055f79bee39c40fc8dbaabeb0ed448155f38d5a0aa46ed55f183421ef41a092d3273557be9dc836888d71f342358808a7bb067c9ee4e61ab623982a3cc0a3033e38f6a3c80c69c1338249ce8e3c9c9356c472455ed81ba0a02af5d3fd0d0d57a62a395e78a823642af2c4f70dbd578e29c8bd6abc316fc0e4447389fa11caaefc2f92689577635680dd05520a02aedc2b524c5576638a95d791ee234aaeac0430bc20e12ac6c03b0baa56323eac7d510fa3972ae9d3810e395746311840709fa0f72ae7c4252b9b17549e055cb880a0db231cc0710c720ff2ae4c56b0ade0fdc1fa80110b36219aae3d4870ee1571635686e2ab87195434d55c1833656e42bd485d91562172adfc7bb0cc20674aded40f068156ee3dc93bf2b734ff434455b78fce1f52adac7bb0675503ea078852ab67521c3b955b18ada15acad6c0df090153b62b5856f0c5a0fd2a3ec54900f6065c3d6832328fa53b25e7c527179d569e3af8141061d52263d88751291150ee026943aa5a3158429c86c725a24e0438c55a58f7e1d1aa1cc179287150263e09408ab2b186430d8671265156062f48e7eaadb179c1ce556b8f7e1cfca91c79d0d35537e27e8d72a98b16940f253e78c5a0fe2960c63907f54ac611992f69d0f155409b855e9d0b04dc28f4e5d80ba188c72e43e18c460f8273fc2b503c9397620583e09caf0ad413f4e4d821212f271bc41106d1388e38395229c2b0f441cc4e0b806600bc7484e05842604f4184482f81ae0a34134882f255d380e15494de9bff4f9c1b64dfd8d5637e6284936c9bdf1ef42bd4ded8b9600dc957482f905e202a0e9c1b903a607549e14deb833253b2239c0d70d4a11ca6edc5d30dc5375e42b88fe9ba71084aca4dcb8f6e0d026e4c59b0b561b6a6e3c0a1033a53126dec31d19a910a62148df29b4f16942ce861a9b4b004c010809888530ccc19894fb054a06dc0f481eb1b5506de0db8dbd1be6382c0fc8db51b4d09969608648836f06dc1328da508521e943c995ad0d360cd41978dc09b4b36940db930d066a0cbc32a825684cb39046f98dbd03f2371c6f98dbd0b7e0994957828d1b5909966f98dbd0b7e06dc1ff8e0b2b4a2044431826506d1371e6f9802f1b6d370604882569b7b56b47364daf85f256026d2d5ad0f4a1e4c19a832f261a1a6c12b4c2d866a21b6197930d04ad06de70595a1036d20762d5821a8e931d241b5426790da201a130c81d06d106dead381b704c216fc2de8dea84c339342e58e00836f569c705826104ce30b40db95a51cae39346e183a9008200dc199833503be07846da80190b46176c7118331066a086c70a92af1c6e202c17c928b0f9e4d141c28e5d08720fe2477c5a30cb106de70595a7185a098413388ef1b5e00dc1a681b706620ccc19a81f903be07846da8dd70032168c6d3821b0d463694957880b0f9e20243138dee9b5f569c6d748ef9c16569c61688ef03ee07e46d582ab1b9136ce2e986db0b5619626d1c0dd050530feab48827123130b64778c3f1c0230b4ad28ded1bd638041d382ab1c0a047c6fe83cd092e1c346ac4cc985a63322652c5d30db530fe70082f1185b37840fd8da291df098413388ef1b823804702956d015a1c343878dfd023e3782477c26104ce30b4199832f187e23bc17a8dc303ea38aa477c7930f4223bc3a04c3f8f26)))) (q (q (ReplayFast.packedGroup 6 0x5efeb5b93fda7fa1a12bded4b5259d501e3dc9406af7706843de857d25a65052bdcc7bb0d055ede3dd86832f6b23b4a0e57b382f6062c06757b18dda12aabd7c35706aa0f22bd6c31706462e52bd5c09108615ea6106951aa8a31d4c0949450af4f1d4409585350a055146a288774a64f54249939492aebb0c5c1918b98acdb101489e51338bd644cab05c7b5099e59b4b05564f8306062c039926c8f471e943d1863304365d740348194a81b593c927c16d05f546ce0cf940ca3631b1c26a853929e93e4e7c991b1249e104c20791b2af4b0c6c66857a3909e237caab540d80f614fca06471b9bae1c6abd0c32516055e7e9928e22af170c84bc54adb95b62b7418e8b16af3b191caab579ba6ee16da56dc31706462b6abccc6c92acf1eac0ce82db2ace5e5e6eb9208af2b4524386914caf274514910870f24395e463148658af1f149c5d2578d834215f2bc5c31b19b95a8e46f876ea7d35a8c2bd40c1a7d20302ae9c7b50dda133cae954a189da5282bc4c0e909095e1e77783a92269409e81382972f0b47048f683a91e5d5cde135973706195e0e3d79648ae331b34b8c5781833e5a32b3cc7b72cf15dfe190832315ad5df600a802301315dee1c6804eab3f003cacf569386465a4abbcc319199d32762a08c9caebb01b4bae5485a90a0eeabbbc7b706795dd65d3831d19b55dce18b8b90aee3441c146903ea3034024875829123253e267c49181080a45babb7c317171d5db6323924caed717ac1d05769815e114abb3c7b50f6e34e2bb2c5291a6d479679391e5075e4872bb1c6471a25319e634852718cd5d86bb083b1076e3bc2bb0d17307663bf2bafd19b22de0ed477c575d8c66086abadcf2723720ea48f257599e4e46e41da921caeaf17ac1cc57518b325d42baacba9063a337238fd6fb0e3d5d4e16d8cbaae7f1edc3dd8d6cae7b5cf4b9f84d1099633eaba8c59b0cf959664ec83212cb15d3e31883f8ae9b018c0308194ae97003c00880baae93011c1ce4fe58dda0dfc7f284b0ae8f096ca68574588fa146aba1d3fd2d6d5d0627694f6ae7f34142648d28ae7b34c467e84d71a415cee076802aae7328d45218a3d12ce28143d586c70ace5c1e3769706ae6f060c1624e97876a3a5ab9ac6c90d8e2de2a09c54128255cceb33871aae630f54900572f9c2a0f1ab96c4f52a9d5cae0e6952aae535304b93c88d10a95c8e1bf97230af95c962f18618ae4753fca375721839a3b1ab8fc0dd2af15c760cc831f067949be171926eae3711dc35c571991ee1c6ab8bc19906460ce46eb9184ae2b1eac3639706ae2716942d5867cae03159ca3a87552e015c46ab2884c821f0b14161810f25ed5b7e2a396deadcf1eac0cd96e6ae1f13c4a99570d84d60c32b85c1bf03860b0ab84d3810e355b9e19285410d925b9c2bc5707aaca1d4c18e9705920a1dcab81c565280a1d44b80c8b312255bfe2f18616ac3b19dcb0e51858f561b1c38c4f8fa30a3e3c8ba56fd897e12ec088839cadf70d6c1ab84baadf3070c1ad86b70b6d5bde1ae8430adeb0b54b37535f820e0bac9af526f84de517a810c755025e140a3bed02b0752408238fd26f09811c6e38f877d0e355bce26b8d24ade304dc24253cd83421ef429e93cd05b2559ab74c7af2dd15bbe18b87532ddb1b1c3b956eb83362b72b74c53d0ae95b9e46288c311ee237c38c878323e15b96a3a96e3a99e5302b70c75102565b7e3b99451a8a20542b6ec6d30159327664e9556adb7150c3698778adb3180c1de56d788ba4862adbd5b701015b563da857cada709ac95956d1a1aa0ed486456cf82260b22b66c101095d5b2e3fd857aad930ba43a056c79f5e1c3c7d956c59d660a4476e56c38f5e14e42bc56738a820c8cb3956c189ca53e2b19d63323815afe0c182c8ad7b147428b813b26c15aee46f88f4ad731ee42be56b78f7215d2b5ac83d05653f960b884449f3b3e747f25015876a0ebc80a56b39d5a40641da903aad6300dc1b651eba3d63cb2899c3890cf93dfe8998f7f1ee6100c7ba56af8eda1da48b056ad9e8a3c842058e9aad57050409c8484ad53044c16356a789ae1b1c38f56a591ee1c5a867c491219d47ae8df83a923d55a8e93880c0a53f4a7ca9556a1911a1112b4fc25b21d55a768948ee5075244da8f4c3ad23d15a6e41d82b2a41b48347e3840523b55a660cc969786460ce2b4ac8b3109d5a4e09594ab2a0d055e39e861c82ab05540b28156800300041b4569185ae32cab47c04903c940c6179861ca0474c941644f59a0463d642029030ad1b1ed4b38568ba06e40641d98eacad1305041885687809a4bdab3fc0492cfd409e756902720315a166eb871cad071bbc9684fe59e723f947845681a4d20f22b3fc2b903c959f627494f6a04f0ea48135485a90a15f2b3dc87511f559e60d09670acef0dfc258567581ba09fab39d39b25a62162b38c4d92ba7574c2be566f8dde1c72b36d3810af959ae21092f4acd3575c38e566791ee2392b32c8c711ce1a02889c2f92225596636482db2249405e7c284031f053d467a8901708163d3a7a8c41108063d427c7c4051f1d3f2e8ef920f080a3f2a92ac1bf24a920be352882ea99b070ca6656558dfe5952988c19d262157f602d95fca5a31eac9684c3f8cc630faa94c19b2a51516e0ce945aa617133c98552d9866a4b62b1ec4972cb1) (q (ReplayFast.packedGroup 6 0x792c4fc6a90d4e1e9abcbc19d0f6e5e5c1a0589d8ea214b43b7543d8c261a6a07bc19d287903be07780f7274153c63d785390da61d4ca788574a7e3029c9f857c586465f12c4dc66b039a2462c4cc5cd0c295ef60d097bcb12f1be437b85b6b12b0df4a8c5893835a0bcc97558918f860bbcb09588f8cc21a1aa9fc19d2a7d453eb3397c6a25b453c8ad84912259623637e939505d65774aa2588b85e21872c44c2eb2601621e1c4934b0316115ac42c6132b4954fea9f80c684bb097415858838f7254b2c40c3f308b161fe1c49518b0fb17fc3d980a125c2209c96f587b8f6654b446288c711ee239c38a98798f0e1a22c3bc02307f561d637d84c0b0e70c8c6f5447d88fa147ac38c66301425322c37c03b30db174493f586b8c5a0ff2c34c5ef0f4d619e219842f2f0f175493f513baf0e44eac32c4d13095618e3e084f50b0d48ee24684992475618607880eb066a4e840ca8133289561560ce9560857b615412382bc9abf06fc12142bd8aa62424c2a93c52f3213d427484f30c3a047c15e951928763a8215ed79903524f142a9809709ea13a4279811f01e203ac07986df29fa357c15e927f0b3a0a0414542bd8aa606a421b842f0c9e0af40b1813307f9357e36f861d015a357c911922b0ed6463ac2fc19d2ffd5cce2fe97332f8d527ea4f82c89abf17fc3018d5eaf33154cb224d5f9ada355c6af84cb2f3161560d4855330aa1612c2ec0470735616e33197c6b0b30c6c1908cd4b0ab025c2a981a930aa50e40b15857833a0cfac2ad3c530a2095ac29c6630462209cbe35851823e0d22be3c7b32f8d613e296845d2471612e33087b30bfa1a2447288eb114a612ac26d53f01895e666818d5f16765e64635584b911a3f92c24c6ab08fd611e2fe871cacef1bb42689676b08b352c6ac8b331aae33ec2ff95beb0870e7c02392908e370b7c38d5685ad0a0d02c20c0ef01ee550ac1fc03d06e90fd631a83f4b07b0bb4b09524f90a2213441e8845249e0ac2be4c7b32f91408e08994f92552565481154b58f6e068496784d9296960ee18a833b10aa20049c95839820e0b22c1bc1af09ea60d63e0929cb06732346298b092b7e31f2c18c5cd0b4618ac9948616ab831ee4ae0582f82de110a8f9d245075e47cac14c357305160b65cf831d19a55dd6bd69774b0571804342581b997635748a25767acce1c52985c52326154da61099368ae1f1eccbb3546f8cd651bab1ec0312c795aa63e0970ea4df1c0493756878e0e5aa2acac5f32d0d5566086955888d70d4c23554db8ade56526b0c32d29b53576c0d8d5d1ad6131c6b04cbf997e60ac6894cbf85a60b7c65f582b85ae32a2bead7d52d7132ee65d82d705be329a65dccbb05a63412bf4c68d2fd160a62f585b6a0f7452483d81ed1ff1609e8a58f77082244a2c12c7b50af1608e85481e9207560860f881f71fb5607e2078f76b03b41fc8ae81ed1ff93576c0d84d51ab9606e6aa8d59099e3542c0cc1c10449605e1009815902e214255ecabd158e117455858138bc619f2c08c38929f1603e692980d974214a4691580b892a124c8e04fa188023e82c04c5330a7e3642c03cbf117f60c545b25805a34e424c0f69012b007421480281ed22e560068ee81ed21353f267b78f5b03da3f22bfdd09503da46f27a7cf651e9e07b47cd57f7a49641440f690b8afc306c49904ccbaff60b4c16f8ccaabd71ee4af596b69d8b3b14bf081f903d642d2b32c0a725bd17b62f681e0a117422c77c81eb20154ffe83b8ee103d63fd2977c7b927fe1a1a85dd7f72f8542063dc96650af53bb6776900121763ad2776ceed217607a47644eed9dda07ac84050bb83ea07bc7ee50539e723b0c0f68eae9e8b42ac9778f2c9d773aec85d905303d63d1275dcebb1d6a07b47644ebb83f23aeabafd7612ebd5ffebfb941caffb3a341da8f72aff734ec16b8cb0aff3180c3008d98afef23b4be057f585f220ba79ac499091a3cd2762cec51d6207b479f4f6d9eae07ac7b6508383ea07ac84157f383de3f7a745ce8b03da3a6abf8cf5703e63d22bf0d04d03e63f6aa70cded0b9600dca70547b89124112763c5c720a93aee7ee81f320a53a966f6947b2cc11f8e01780570fc64aba750d7e11d763acc75081f11d493aee75d81f703d23b1a75dcebb1dd55fbe2f692f6afdb40f4201902e9d7707b475d41b9808606e402f93c2afd75fac77e8ea703da3af2bf5d7eb201e07cc7e857eb83d607e4847471b8bfe1c6abf4c5e32fcf173430c57e589a633ca6aec4cb1ab941f67738ffb03d641f2bf1d4dd09f15f3618a97cca14b3c9c81b81eb21495f7676097dcafc35f840fd81ef21515f868a481f320f53b06bef8ec11d595f7e0f781f51fad5f7683d8ff903d63b9296ec67325ba5da2587d7d9161d3b060f48ec0afb744a477283b5229135f630186011af95f66bec81f303f23f5abecd03b03d642a2b68d6d11d994be677b918f076a45aa923c44925f148f69368120a463122424b8f34a39348c48e891df09164722918d2310912125c91e5231a48e124491857898d6e5e22bebc6330cf95f563dc95b8a81f1eeca07941eafa713b498157d18a5235cabe7c4d517755f360948dea8e371edc38d8340af97038c24057c9ad7217f4adc57c78bfa1a22b7ec79d0bd65bf4bab57c5825614a4b0757c38f760d02be0c7bb0d0d) (ReplayFast.packedGroup 6 0x2a848738321147a025c53a82510a6264cc55898930c8e62ac92650e78b620a142cf86e329ca45a455481a9057a618cc5590e6a2d316c4142859f0dc65394550835506b2149c8d198ab33c246848b499e3812e29d2cf0c7af0a4e1d4431e8775201a244414b885710b2624c51e59df85323fb2ceec6fd05864e9c08757058ea250143d586c711625c1223fc6b308fd676e30984eb31a1676632392ee9eb3068ca8e4f519ea23d62cebc32316dd67562a38bc0b3a70c5c8d859d1a29a40fc1499192b39f13642698d288a271e9c2899982b39b107c948567bacf60eeace5c4d919156726274858ab38f0b9c9c1566f8dde59bace2c2e72d0d670e2749322b3830c5caab59bf89b2180ca4259bd80de0ff2c1ac1b1306966ee314862b0f4d66e6053866b2c9166de2e986ab0dc566d614b8293233966ce32b864f0b6d66c65e98d272ce63652cd7c5090ab15d5622a9930972f5d5418b8323172d66b6b6799ab81d24aa2cd4c4032279669e3e093d0a087410c80f59a58f3a1e443a35861834661829b5c335016201bc0ca4fb9a256122c89a4fb59f723ed42488fbea087410c82380df26d5410e244849301be410acd1c6fb097d66863c782c8b33f017403f447b9a1e1354684438f815e02a41fc410d86ae0e3c08684bf08f616daccecfff0e1a400accdd1fb080a3eaacccc41f2b0d665e08486fb09de12faccac20d048565b6095996cb327066c294857ab32340240fa8ef6985f0b5c61754a5a94a5ae2a90d6b9118a21cca9056d5833e5b52cc7c45b26994cc63b78683a6621a0acc6c1072d1d5b3e38396ceb3171424bc45989842a1d74188446980820d4c3e787cd08d20e1ac98d9312739661e1a18256b30b18d428783fab30762a424259818b4a167430a597f8a1e0fd2cbec1f91dad65ee35599798a121212cbbd2b3272a13e2c44c6fd3111505ea0b80c2b2eb6234cb9c26b2729611e37684d1308d65c618a941eb2df04a418e8152b1271f0cc49579faf3e4acacb6c19b0a524cbc6368502971b166c2d586e296df2dbc190831b171965ae04b8162b2d301740a584090101530e2b694c2b2cf52ec14159658b3a1962cb1c23925ed030e0618169019161e63d9885110a623dc47398790e39658636286430edd657e3d8812b0a6a37aacaec52507aa14129fbc0a327ee5862282c57b18da1412a8bc315283e04a4a8b579d8f5a5e72cadc5990b4a1b8a9fed3fd277d20d618d8834b2b3088c0b1595785be4b3acaac1cd0142198c48c9477018d654e37e8746b2a3198cadcc7b92b72620aca7c5a30b560a040875945b28a3ecaa6fd6dd29bd65365188a2d0055652e2ff8200b29345a48c8594787fe0d54c9992e2a7c74f8c8175945a382104491659438c5a0feab36cf772cda44a2c35c42f30d610daca0d8fd055964febc4956f05593b1e2de8ec6aaf7104481e4fb98912125c7dc407d80664abcabd807cb27b173432c993b8b46166c30b59398b4e167c30b59378b52168430b59358b5e168432c59338b5a167c32c4d5f8382357ac98d2a924d164bea7c95952d0d64b616d83210d920a7ac95c6fd058964a62e885e70782186ab4dc31d19a159c61988333054a09eab37c4d90f6a180c16b81cd2cde59c447981672d35649e5dd85411ae94ee69dc8366ac3f1754ac3540d883a00ec04c483585a2096c3a986c9281a20d4b0f540d90762114a0654f58a82066ca7a52d3b1064b4cbe159258a5a49aa9fdc52f27f5228e45988a2b2470cd433c87a6b24306940468162b23f179c1cc58f389da4d3209fc13f31e56476c838770a95752ac3b9591b8ee6521cbbb591988a263c494859178ba61962c8ad8e70b6e0fc428e59139216644647b9184b21f0b841a45909828251ac2419908b21b219c971590b828264263af830cb20f2444c82c857067d4d2e37d84eb2695640e2e985cf0d3564066eb8716b1ff236c95a58fd8b4216cc36d56bbad761c52c7dc6ab269963e620f9876b10f1e443c79886b1ef0bcc12b58f5871252843ce8450b1e704ec01558f1830a112c28f58ef834a4c82c76c1af0b1561dec3b85b6b1d70e2c33b845689871144229879d0316130ac74c08f085d51ae0a0946ab1cf1d5c3ad85b6b1cb19c494858e3815e115ac70c03d24fd637e2f286ff0b6d637625a85092cae16ac23f58db84665652001c5670ac6000ac6cc7c10b05635e191948a90f300d4c61887906d1635601988e8b1a7159c2b1805f0c4e0f92c68c7bf0df61cfac67c44b2e91000e43587cf10fa216c1ef800306d163362729322b187159c2b198c2b197158c2b286a108d9632600d9360b18f1f3c1c158c58ace158c31183dcab2f159c2b29596b18701741ef58c181be00aabcdc35506de5e6ac5fc041070562f63528474b177143424284810dfe53da1f1c62307c562e6330853b2b8162de38586c70dbe4912c3ac4ef30e930eeb5c8c3b096162d619986fd0f4d519e3269466a5831eecc38407180e24b0292bc04d3169405630686070b6d3ace92b81e68efb3acc80a877cb16b17cc1ce4eb39d663aa41d38eaab1671c0c26058b18b46166c30d58afa97609f2c56d6dd18c61b246ac46d58b921b52c55d6dd156a1b244e856dd8d8e5b72c54c6b30d5e1e9ac53c6ff0f4e1acc26158a5891e406ac51c4912085537e63886c91af13e9e7d38fc51f3e537c7dc58a18bd2))) (q (ReplayFast.packedGroup 6 0x513e04692e2a3a31fec527890d0a424eec4c986630f5e03ec4b394bf0aa2291c51e868725de57ac47588e302ca212c46f94d4921b19fc3fd8a4f01f6259c4e88a470a4e211c1aa8359244a63a4c994847a776264c331893b033e4bba402c553012e10ba3fdc0fb12ce67cc52382bd146228f43fd940b146a0f54a20948e8ff703ec4b382bd147a28c4cf98a4706ae0d641ad8a533266191cb988a350986290c22e921681f752fc9dd8993065a0d541ac890d0ff6296cd0187ab28de513c5279703063a5cb4468890501f6065c49d80912f5610bc31e85210ee903eeb8187fb14b61eaca5f890d28de4eec4c9832d3406513c527972d1226211ca9e8259122e04a48e8835906b6201407d96e3148604044f39739148e153428b8795273e0b22b9cd3bb13260cb43fd8a5b34061eaca5f890d28de513c527972d122e5c0c09491d1100a5e74b7182f7028a14d4b9c579da89e293cb718a432e060c743fd8a5b121a52e452385352e0a28f2b96c5630ace291ca5c8a34ae07513c527970314865c5608497f0ae071fec52d87ab28de4eec4c9832d34060d6c1ac8a0528d6291cb818a3cadc703ecbf854bf86b20d6c3a9995ca89f51bc3fd8a5b0f56680c9dd8993065a0d641ad856103361504a2785791182232446a956532b951be9dd899306ae0d6432d866b08a228d2a27d9fb099e28a4cf78a42a3a34eec4c9835706b2028405391d112751feec1b8a4f0a82066c3d7835906b628f4a27946b140a04a418e946f1486131c3fd8578a8df0d6cccb544f947a60dc527835b148e31b4a14d997148531b62a0819b0f5e131ca028c6d0af12436486993328de513c49d94292e5a296aa14c90d3266502c51a9429147a0d6c1ac946b140a4eec4c9866b0ace28c42a49a032e29513e1ad8359121a64cca058a35285251ac50293bb1326029c5188549032e01eca27546f921a64cc1ab8359271652fa486c357121a5b8ca5f946f26ba294aa5fca4f03361ebc51885492776264c1ac835b146a15ec46088c3110a4c1c46f94c1297e291ca358a0532de102ccf856e3921a293c0cd87af146215240a2802506aa005c1ac835b127602647c9857b0ab6230ca359307340a2812a37ca312776264c1ab835928dd243651893bb13260d5c1ac835b121a0c74502946b285228d4a058a5328df532cbb4893aa853291c51885492776264c1ea96e3269124365188145004a0d5400b8359121a294c97182530131502e1ab8359271524369dd899306ae0d64a65893b121a4746bb48a34921b4eec4c994cb1276191c33187ad0a920d541ac835b0ace029ca148a4728d62814bce890f120a2434446956511ce51bcd01868114b65aa4514940b074e0eac52184e723a14eee12393baa91f28c41aa8359291e28a2d14c35506b210c2d13c43125c628c221ac35506b210d47c98a30b44b1ecc9f65a238fe6231c2bd53ed814619842ff93ecb4430aec0f25a1f86ae0d6c2b085650ace2a4c54684e91c995fc61ab835b09d212f2531c35906b62824a358a629edb5fc40fc8f6cb43b27fc7118ab8b437388c4f65a1987aa2a2ad0bc359328d68560bc92eab427684c56887b915a5684e3d987b51599684675d8ec50eda5faad07c40323f94eee12293bab41b257c7118978a7f360ac02a93f8a80f1984a035a0ba8c25422d04da090a8e15045545a0992ea14e44bf54cfa87e533c47c5a07a7620262a27d44f340b01eccb75a0386ae0d6c37786ed13ce388c5215a0193a2291acffc26b055967f62a88a47147a1b1cc4e53bb84924eeacfdc4d3147967e61aa835933ef195421659f58da65b7acf9c54f13a15f2626c97c8b3df0d5c1ad810909da12f2aa4c1af30c54eee8b48a3514a6198449d80a306aa0d5c3d699ef2776293ccf999f5018e53243fa8a2911d6552434459f5832e0af44b359f394a61eb41aa8359326628c43238f0f1e46623c20288eb0fea030acf7d9ef127567c618e9556b3df0154514835506ae5ebc1e584f7327167b603d9272b3d715444e859e78c8e1a1acf1d939078d45a633d9168b2bb28143a8946b148d4eee051819f018e1fcc46393bf2c1a54242908a4713a2259a8b4c35706b202e422c4c5d98ba1d548b493bb33ce0d541ad8f4332ba0d54cf191bab2bb0d541ab995cb3d30d541ad99e0b3cf16c42cf80f30dc567968ae83b51dd1678e1ad84912425678691791cd0922490acaed1f507524762aaec35b09a6135c2648ad1332e2ae29ddc9d10a7214b4561516998ba1d544bf853906aa0d5c8f391bb07523ca2873c7332775274609b94e48eab25d44e88aa927621d548b4835506b210bcc9949d18eaa439c09b8aa1026a2854cf0831b13a145a61aa8359086a3e4c53a4755a1ce04dc5508135142a0614091955d155245a451e87550fbf02344a247558f7a06843aa87df15166574cf147df86ae0d6422c867b0ce2269455887df33c545a61289168a71719c42285169a1ce0614046894522d25574554819f00ea04dc550835506ae0d6455887b908a62a2ca9b866114ea10b431e938aaabb02348738075026a28540c28945121228f48b493b115620c5caae516986ae0d6405080a322d1439e87389d181e62742949c0b9252564ae135992ab3c30d541ac85271f1645c48c18405085e29d28d0c9f51c462a728b4ca8b25262692873d3b30b620a142cf86e329ca) (q (ReplayFast.packedGroup 6 0xc8416d88589dcf0d641ad88d12aca1d4477349bb86ae0d6c37686ef137566e60cf93d6b2bb167c2d3861ab28f56cca2157238cd65c8ac7fc6ef13ed63a612a80d2b05f5ebca758a43291e17f4aec57f181a61f1cb0957af86ae0d6c37686ef34395e76446884b07aa60bca1957398f5a1eac56957318aca158c55b572d84a21962b95c3ff004a005c1ac8251049e0264ca3570386ae0d6c4f88e2315195bee12780d2a7230c749c856e5825a4f92b71c35706b61bb43779a0cad47290c021569384922b4aa14c2512851589655b8e2313f55756b5188c2aabb0b3cb9555378a8e1b1cb7055158cc25ffa8aac1990f765a4a7dcc32332bd21767dc849709124552134c6a504d10d9e42e8366aa1f1ec4a9f54eb864e0cb49dd89ae9dcf2b0ca358a1c94873b9c52184c506aa0d5ca7583c914cd53aeaae8aa8a91f19843318a9322d226baa37d1691515290e52184cd098e51bc52f4ee7898a5ebc773490d814602844864ee79486523c26484d11dcd523e52f84cb306e29aa521c4c51486523c55c8a9d098a5ebc53084d7306e2afaa6ac2f1055952fe07989d2a91f2a742698a6128df1314bd7542f880a461a8cbd197091245da4ecc97f01e62762a14c31701a547463e093d4a2b3261c2a98a86a1eb03ccb6e50b185da0d227f6c35506ae5104cf14f2785ce1b9278ed89301a53c5610682569e130bb40564ee7b06e2ad26ffd4eb30ad31763318a9694df0f549a44a5b942e51ac55b4a53833250ba527c7510f621dca523c05d0c4e082a521c35706b6393251ed5152a7928d60c487a6937726ec71189d288e700dc2e584011bfe11ca418d3bb134909a606b82f904d220c49a24a31826a0c22514d28b31fd28161498dec93cf15942b18474818305540cb80c09383502c32c4925801a22041f245b584a2034a144d3230ab1010e1aa83572eb6010c49285b51e4e264c2cf97af0b4e186c79382f10511264e4b390b103d641224b3c1f903e63f62492cf2700860b8c144d14503ea40da021d7af06aa010c784901d05120d540fc8967239d0a261aa89c50b6200a413f90f505220a248e94043af5e27142d88029124a010c13f900b1fda0a3c144904a80875ebc4928043138a264c16c92cb01a5264e7fd900b1326167c2d393bb01a64e7c1748fd90c3607cc824499386422712492d7af00862714492899322020a340fc89672335264ebd78043124a07e40fa81eb12ce456415a90b092cf167c2d386190c3609249cf9888924b16c4014827f220227141468291233a0a262d8859f0dc5010ebd789c50b6200a4021827f2c49010e75782891dce172c4b397af138a5894bd7835706b6388c53083591e3a3cc478a89250b6200a41a582b505023b0c17b804314c6119c22e836b10b61f3c3e683db2ba90a261ad8f312f5e27142d8802906ae0a2476c827f0502388c17b8a6114c6117452f4967806200dc757493b8cc61984486c99922d229ba423c6630cc22a6c8b489b68ff74afc1b546cf8b8619249568902886b1e543c6874287af0cac196898c82cb1494b7240fb86ae0d64bb440d3a776264c1ac835b01f6259c3fd8a4f0f5e034c31e843507ae1da4423890d1d0a15443ca8a3d14621b3c2ba88c70fe649744e0816512760284491c19f0189243648689229383034c31e835506b2689a491ca47086a1fec52787af2776264c014801f004a005c49d819f0af6230446388850fe6279c51a94c1329a270449149e7a81610d43fd8a4f0f5e24ec0cf857b2776264ca4c8a52938302844e0484781a6211c21ac7fb149e03ec4b385210a4e68021ebc0d30c7a1fec52787af2776264c21a87fb149e1ebc9dd8993121a24ec050819f0af6231c3f983d7138301d406243d78ff6293c3d794bf121a24ec0cf857b1186237c3b9892307ae1552491c0d30c7a68a2486c0d30c7a00a400f802506aa005c1ac816504a6294c32384313299211e31e87fb149e1ebc9dd8993086b10d403a81650bbe24ea0b2c0fb011a259a069ca3d0ff6293c07d896701a62744523852728de1ebc2b094bf2776264c196884711aa2344464884b120a15ec2ba876f02ca122c28148478ff6293c07d896701a627445238527108e294c3d794bf0dce680c3678a5b0aea230446188b111be1dbc35d86d318ba270451489e733b6290a069c0d328de211c52987fb149e1ebc2b080fb12ce52fc9dd8993065a0d6c2908551148e28f448699fd0ede296c35d86d31382248c46088b111a250a44f3c7bf27761bd4c9289e7140a0b9413599dc92471484a5f87fb149e1ebc486876f147a0d541ad8575092e122c8db490d947a1484a3787fb149e1ebc2b094bf2776264c196890f120a232446885750dce1b3e26284c72df6290a34fc08f0caa10c2069c7fb149e28c44238a5301f6259c06989d1148e0d64a0595371469034e3fd80d309f615522efc0a1094f067ca87857a81a703ec4b38a47147a0d641ad8e850f2e1fec5278a31108e294ca5f93bb1326248c1ab8451146a2434069819f04a624ea1ebc35b06b251ac50280fb12ce0c6c07989c081a7029c335853d0f5e1584196834b06aa0d6c2bd99b91182230c44288d111be110c2ef876f07ae1a7c36788071132034c8db84051f51034e253847501a603543ee490d81f605844b348478ff6293c07d896706aa0d6433f890d0a42211c8e88a313266) (ReplayFast.packedGroup 6 0x5cc434387ab0ea60ca45218953155227d412ac0fb1516245c42a88d50cd626949dd831704a9243634387ab0ea60ca4521835706b6388cb98890d12a62aa407d8a8b122e235433589a527760c5c9ba4917919215d207dca4322d203eca0589a5128a2ac4c418663278d24361ab835b1c465cc434387ab0ea616c42cf86db06520d64363890d15725ebc561992508ba212c90291ef11aa10eca478a9328162b32486c35706b6388c42cc8590ea61a1c48691b1033e0684b7d8948921b0c6ca5f4859ae621a1c9858859063603cc4ea4859a6161bb436387ab0ea646c43b9819f034224144a593bb2aca03ec4d5866b151d20161aa83591009095616a885882e705141ac835b02e61484d0485350a8e2a84a72851702f21e342c4417393321a1c5218173151624340cd8199032e2aa406989452e2a1f249ea8255153a297cc258ab0921b05ccd0f89991516254c18e86870f56243448b89a527762a6c33086650cd264144cc8927063a1a1c3d58753121a0ffc1a589110ee64c64cf886bd25792a6e3d5875306522b2248bc31d0ea604a4194835506b219ac48b89131006237c0a98abf33e105ce4cc89530d0e1eac3a9890d02520ca48b480fb281626944a28ab1032e02843318a9b02e62b2648b880327212a6e521835706b20d6c9538aa92972130c22897310cb64e3a4ccc7530d0e1eac18e86c70ee6243c400890b11ee290ca7a81450052005c07c93932776034c176868714864e7c75085f73272657438a87c727aa5eba49fc359342e3e8ca059a18927701d403d9a172aaa2512486c753121a15242a38a74921b1a1c1ab835b159229d43d5831d0d8e1dcc4828911261e215ca2193bb01a626641278251127e2a0c486893b25be686c54d4ac98d0e2b240a2835506b20c74b9580d30332522c31e92e2959304a40a28025002e01d404c824f01a61edc18a8dea956b10149014a9b8d0e29d453c87ab0d8e1594b834a87ae2a29e24a9c68706ae0d6c4a94a6b86ae0d6432d866108a225c2534cf9522b23ea2512c7b306ae0d6c49d88d50dda1bbcd0d8a78936f233442b9956936767bc534498788ba5b324a9c6ed0dde4682423c6610cd626ca34fc35706b61bb437796248d0f290c5358ad10d0e2a1c34f8ad3156a14dcb5b88c711ce211cd0999e68d3f1a7c5358ad1156a1a1c543853714860d641ad8987159251ac51287af2dd2230c46f8953338263a24a9c69f12a61a1c543835506b218f4a27498794d62b443438a8706ae1a7c9ae8a9b156a14dc521825501a64e6c4608885298267f24a9ca6b0d3e1a1c2af825323ad1a7e5358ad1156a1a1c54385370b62167c0128355002e0d6c4a986db0d3e261c04c855f00f63e647db84911f891a7e4a9869f14d62b443438a87156a14dc521819f0aee231c4738f09136e1ebcab48ad30b6a29ac5688687150e2ad429b8a4326ea0c8407980ac9e1329ac56893bb0f7a45a454d89530d3e1a1c5438ab50a6e290c0cf8577118e239cc4796928d3f254c34f8ad31e1209244db4f098c7a29ac5688687150e2ad429b8a43033e15dc46387f306aa0d6405080c500ea4b8a64ec35906b6147c74385168d3f29ac56887b9108e1a1c5438ab50a6e290c0cf8577118e1fcc34f89b722d22a6ca80840b2a5d1a7e3dc8a43033e52642bb468794d62b4455a835506b21a7c5699a13193a2b2429190f5118e239c91b89b70d0e254cb0d8abf2ad11a1e87a88c711ce1a7c569884714d6684c7848686a46f29ac87a869f34262b4c42388c711ce1a1c55a8a6b15a21a7c5698847193a2b2487a88c70fe6233442b93bb22d22a6c91b89531e1318f478452378342148cbe180a32b7607ec06350f594d62b4455a8c9d1592148c34f9a13148615d264ecc9d33d6261a64eca6b15a20d6c1ac946b144a1a7cd098a4306aa327234fca6b15a2290c1aa835906b61a7ca358a250f5e43d42a88987193b066c18e8129193a504c55fc63d157d43d65358ad10d3e1ebc1ad835928d62894521835513a2261c0cd831d2bfe327234fc35506b21a7ccfb4f0986aa0d64bd54abf80ea10c234fca6b1592156455f835506b21a7a55fc95314d62b44b0688c311be1d443d78ab50a460d541ac8161086218f487a876e94d73c2491b8a8733f215345649715157e2ad422e8f0928162a6c3e2835706b64f54535837f23c548de7848253246e3c24a058a9b12a60ffc0128355002e0d648d783d5159267cc4c3809900f63e5291bcf09156a0d7ca208a6aa2b312447d94f099e122a1c5698ab50b62167c1aa835b0c8e1b6cc99922d237e124490b4f09a2b2034c1278f08a2b348dc1ff915903320c8c784854d15921d44290835506b25eac31e948a9e1348dc1ff91590a9a2b2409587512e721484521835506b2254c0cb93fb086218f402185810afe3c24c6b80d29e132ad4975980333ea3c22c01c3251e114fee91b83ff22b2254c0cb854d159204acb9c8521148601d402185810afe61cc9dd80d327f60c9478492eaa7f748dc03a83ff22b21534564812b0ea25ce42908ab506aa054ca5587f911624e7cc9c980309224fea91bc35506b2475c2168223085d475e2d8859f0db62a1c5698ab506aa0d6cc9985430c8e48dc8eb8491249967f612689b6af03180c16b9780acef230444288c5114a59dc1bf81710881589e3da9626b3f70b9c9cf9300b3c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1cbb6412f8d0e0d641ad801f142a51ac55089530f5616c42cf86db025e05cc12a940b15160f544ba920301e662aa12ac9750ea2158cd0b8ab100ea09543ef8327033a52a430f89a50cc251ba12acab10ea2158c9dd89a5065a127a0b9c173003e28542d8859f0db604bc1ad835928d62a8429883ff004a005c0a2855d127624fc04c955515624554b9580d282e7007c50a86870f5616c42cf86db025e0d6c1ac946b154214c43a8856312a60ffc5218aa90aaa1d54b1388c1118622c446f8a6f2a0e2a2c191916901a62694196869f11a104be1ad835928d62a843238ab128162a2c1ea92030ed245fa00fc687065205cc3d5812f003e25d44a9825533e62a8429885ad0c8e2ac4a058a8b2e0219ac2f045ad825e007c0b9825512a61a1c3d5897533e62a8429885630ea60ca42d6944d1162212c48288d533824eec06989a50d3f198c1288ab08b5b25d4cf98aa10ac61d4c19483d5151645a4a0589a51562127e331861e84ab007c0b98975025e0ffc34387ab0b62167c36d8a43155214f412a98ab0b5a1a7c24f80d30eaa155464e878d30791a7e4ba83590ed2100c208875502c23e122d6c5b10b3e1b6c0b986870f5604bc00f825531562aa429e897507fe0d542d6863d0c8e1da4558925d1f060234128894501a6516c2f0c249134916b6554897505ee290c2d88029004a16b41aa849f2776034c10d87550aaa32743c685e12c2645d486682e105f20a0c87b449fb3824f6c9cd4255955214f41ff875314860d5424f869f23be09543b7469f86aa191c558942922ed127e29e83ff0ea6290c1ac81b9093e191c5589429230d127e52183590ede483c12ac90f0bc223249cd80d2837314f420195d52dd1007e09785b10b3e1b6c17b86870052007c01285ad06960d542d3835706b20d6c363854304aa0a0c24f88472776086c0f381b90d0e04bc2a18255093e211c06985b10d8e0ffc2cf86db0d3e157a423c9172f5e211a34fc3ff06aa0d642f081610d3d211e3d58a43122e5bbc4ff890b05aa644234fcfcb26f246d42058f9e8bc3167c2d6972c893f1a1c0b9812f04aa2164cf985b10b3e1b6c34f849e8373482c91c91d923ea444486d90b90d4a035c1b083630bc2189c0dc469f8d8e0d5437686ef0d3d127ecf985430d8e1eac3a98a4306aa0d6442380d30f92584c165918511fa23d444f88df0ede18f49718161093e100c90548478a861b1c3d58a432dde242c47b918505aa27ecb8a884713ed21662a187ab14865b8c4af972b01a60b54c8996ee84ab04bc2a186870d8e05cc2d8859f0db6290c1aa88a310b227448ec99e929ca0d7c0c1811f04aa4e944b54859921a228c1ab835b1c4604bc2a186870f561d4c0b9832910b267cc4bc85651256234432d835706b211445358971130619ac124895690b3228c1ab835b1c4604bc2a186870d8e0ffc3d58a430052157c64e885901a6245cb778ab9121623dc4a5c2df24112436451835b0d0e05cc01483592dc667cc74297af122e034c42cc78d10b1228e157812f0d0e1b1c2d8859f0db60d5445186ed0d3f1a7c8e0835924060ffc2cf85ad07aa100cb8189c12459228e1ad812f0a861a1c36383ff0b62167c36d835506b2228c90591d9080a100c7d382232499228e1ab835b1c461a1c09783ff0b62167c36d855d0aaa228c0b09a1691475cc42a187ab0ea60ca4a0588a3151e2adc49588d10cd626ac9dd824d062e252c0ce82df121924ae36387ab148623cc48292092dde0b2c1a480d29147150c36387ab0652211c54694752e0219ac45889a7120a5bbc9dd48478a861d4c1aa835906b61174c9291cb240a22c420189050edd04be34387ab0ea616c42cf86db0652290c1ab835b025e211ccf9892b14ea29ec36385630a5a228c7118a790dda613c22e9925246622d4458884b0afe23dc4828a2511aa1c543b78a830cb617dc31e869a914724ac53a812f108e1a1c52199f314f627b437788a3150d24ae0978805108d243636387ab14860cf4c8d88510a5a23dc34f9184908f04bc42380d3062e1a1c0b989750d8e16c42cf86db14860d541ab919d22fa45dc2798eff075225aa423c68702e625d436385b10b3e1b6c1aa83570f924f544b5995d2c6504be097825582e61a1c4bf8975122e4eec4ab80d304a2093c4c194c7125504be12a89d1108e2aa4561852d025d211e12a81730eaa274434385b10b3e1b6c17b8029004a16b43638539122e24349dd82830436444486d82f9234509561ac835b04aa1554742878d0d0e29d453f891701a600a44238859820e60f41739502908f0d641ad82550aaa3a143c6868714ea29fc48b80d313da20d4c1e89cc84ab148434387ab0ea60ca45218551121a211c4a98aa913ea158412a48478a42154442c868706ae0d6c09788470dce5372423c521108e158436387ab0ea60ca41aa835911a224143b7863d1293025c2184847922e4eec1ab835906b62524261884718ba26724a4c5b5122f1d4c0d099d2825f1a1c36388590ea616c42cf86db06ae5ebc5618563025e245ca198949159a502c5498999087647b24ccc7ab0ea60ca452188d311a223dc48291852dde0b2cbf849498d8e1eacc1799ef14cd245ebd787ab0ea60ca4458884b120a2354b77948f01a609445664859921a1a1c521891710b22ae4bd78ac313fe228e4c388a3324921664868859122f) (q (ReplayFast.packedGroup 6 0x5c542d8859f0db6030434386c71cee05cc07d843d08761eac2b380250ee62414488885711a21bb400b8a7905960b9c17182bd01a626ecb8e96e2802f5c54012801f0d0e00a400b86e70dda517c50b8a7904d60af407c443d86ae47b21ecc0c10d0e1b1c3d5824d01f6159c00f8a4306b20d6c50e94eb2f5e51ac56187510ee6242c48288f71dce461433589af05be4eea1ebc24d0eca5a8c1b683d713fe09341ec80d306420c8c4ec43d9849a0d6c1ac801f143a51ac56186872f5e53ac3d580fb0ace03045218357066e06b49dd89af0cd63b9c46a88f3114e46144c382cb15724baccf7878f2fc50f5eb5183d730a2034a1ebd7150646030434386c701f616c42cf86db06ae10f41eb436d81821a1c36380fb0b62167c36d835706b6388c1b683d9321e034c191843da3da03541bf80f312f10f661eb94ef01a50f5e012832106462734402895a86db0d5c1ad8e2301821a1c363824d0b62167c36d801f06b2287455c946b2dae2b0a126c36d07ae10f412682e307b109361ab835b07ae388c5218687018214e409788c511ee09343da857106aa1c542fb8043079613e221ec43d27760d5c1ad83d71c460db45218687018214e409788c511ee09343da894b13a510f6343847105be10f2238c43d1486030429c95f0887b0f5c1b68a430d0e030429c812f118a23dc069843d230a26ec17083d8887b0f5c1b68a430d0e030429c812f118a23dc12687b50b62167c36d82cb07b21c549cf81f121590f661ab835b1c46007c34386e70dda26ec50b826b28bd0f5e5218687018214e409788c511ee007c1eb83d913c50f5e5218687018214e409788c511ee0f5c1ecc6ef05ae46121ebc35b06b251ac5218687018214e409788c311be09343da802506aa27b44fd8751313a1dcc31e83d727760c8c4a4895e87af1a1c3da80c1148614e409787512d4623242b880fb0ace0d5c1ad83d7131a19ac46a86e70dda5f8ccf789f686db290c34380c10a7204bc466885711824c3c46288f7049a03ec00f85b100520d641ad828533c64eec1b6827f07b226344f1946b13f652744af8c8514610f6637782d123090db65218687018214e409788cd10ae678c06993bb05ce06b4975878f33f50d8e079855886c3009400f835906b62834a358a7a869711740dcc4af02da4f9207dc0fb018216c42cf86db003e1a1c521835506b20d6c0dc824d23824864910848d244e1eac1a58a11152651ac0978a8f0ab2230c0b088df086218f4c4e434b837216c42cf86db0d0e290c1aa835706b20d6ca05845308a2130c0c2865b0f221e5c28f811f0ab22af407981610862584c31e80d32bd65962126c0c10d8e1a1a0dcc0c10b62167c36d8025003e1a1c1ac835b141a29fca3586c70a72155491340fb81f60e8c1aa83570372502cb219634837303042d8859f0db6007c343835906b62844363946b24322a3c22e9715151903eeb8a80d5818216c42cf86db003e1a1c1ad8361037216b2060c01f0d0e0d641ad8953142a51ac3d58aa10ac61d441b180c1151645a4a0580fb134a2ac45548663251e17f412640c181aa0304126c36114bd03062ba83590b3e169c1ab83a3018247841d3861b23fd03062ba86870f560d6c1ac801f142a51ac550875101aa0d8c2b18953004a29d449385b10b3e1b6c1a5835707b2178436286bd093e478c27e91e70aa625d423886610cd219ac21e8ab110122694126885b277625141b695cb064600c4060447186c60d6c1ac801f142a51ac55087510ac61a1c3d5895314862354453888d1fca11c22f0ca4306ae47b421d83a72bb115d606a835506ae46a41b08a5f093f0dfc238d715153903561ac8355093e46bc24f8a430d0e0d6c1ac801f142a51ac5508aa90a4e04bc46088b128661d4427f80d50ac61eac4a9836311a219a43328927004a0d2c2ba86c50d7a2024403885b11320d94b3b84708aeb16c42cf86db02e5127e5548a430d0e0d6c1ac801f142a51ac5508527025e158c3d588c10ea2254c1b188d10cd6269433486650b62167c36d83570876127c8f693bb03421a1c3d58025124e0d2c36286bd1012216c1b2836d006266fa24fc35506ae46a21b1c327065a20c21b0c4f31fd906e6530845d14c504be3da8574804b0094097801f0b3e0d541ac835b235e47e40dc836106c6480c70190ff205e20bc8bf41b986aa0d641ad91af092247e20b9c359240500960b9812f07fe007c34385b10b3e00941aa80170372178427d99f30db61b1c24f80992a9e47041af84f314c517860dc8173025e0ffc34385b10b3e1b6c363849f004a005c2f09555340d17860b0855c893f0d542f0849e837304bc2a18687003e0d6c1ac861f28d628743da8a43025e0ffc2d8859f06aa1b6c64e874b0d8e06e48e0461f825e0ffc34385b10b3e1b6c2aa86c7244d05ce097801f06b20d6c0b98a2128d62b1c30f8abd06aa0d5c1ac835b09862a5c1ea91af06be26ca30fc687025e1b1c2d8859f0db60d6c90c45ad8d8e48620b9c1730b620d541ac92e3043e3294097835506b2127c9f185ad2406178620291c08b5b00cc097801f0d0e0d641ad86cd0d964abc405928b0b5a124420291f88b5b0d541ac91af268a432224fc35506b629a20b9c173093e091c9cf9939161d127e1ff8025002e058404c4173825e0ffc34385b10b3e1b6cc99854302e509568938f7a82e7) (ReplayFast.packedGroup 6 0x583c4c789a90246127a3aac5410336070417689912d2e215440093912f8a263cad389a88e57151c4d046f98cea090a365c2f305da1b7a041c017035603c4a2595430106033a34fc5ff0c3d1a1e3bc877b0eed19a63ca878f342a0c32014c0292a61199633d974e8c3f0684303c66101a5171e391872f0f4d16d60b0843b80ce51621cacbb30a6a358a1bbc79d0f221cfa1b6c6f90be90d6600b835906da16cc1ca436d86b20db421d83768b4f31a495b8c4c887b1ec4ad9833a86ef005cc1b86710f7e0bcc17880b7016605f40c283770d36088c0b1944b023e573c2d483d1073e10f21bbc0170ce202dc0c8856f0e7a4ca430986070c1a0e7c2288635202a00541bb843d887a15d6bad85a70aea0e94789443d9386299452e93cd144d10ee00b836d06b219c43df95c30c0e10f41f490150d2a025cc0c436db06e19c43df82f305e202bc05b80b30322062c2b786fb332e13bc9a598750f4e0df4225843b002a16849b6927f258a142c37198d106da1a54216436d8bee00542d0927f0b6a171c111994925da0db418b831b137d171e34a92e28b6b009c00a994d14e229f449e8a5d0f7a06842698055290910ee00b8359072b02dc059944a86b3005c33887bf016e02cc0c8818b0ade0d6437d999730ea62a41ca843b0b6a187c2e380953181187e01384848b6b062c1ac9875072a15bc33887bf0322665cc54934b0df660dc17982cb015e02cc04d94590b6a171c53e893d145a297402a85e18f7a54fa2e3c0170f7e15bc0c886710f4e171c80a862b0c6e08922e3c01728ce1a6a21dc01703160d64c3a83950ade19c43df8191332e62a437d87a709de061421d850b0eb6645480a990331a116d600b80b3015e0d64a2c867103164d2c2b787bf0322665cc549875072a16d422592e30876519a2dac7bf0b8e16d434d45c78c1a0dca2dac01728ce194c00a83768b63005c3ac875d20290db64998055140d0d86494805512d10d6633887bf06c2570c00b8361306e0db433882eb016e0bcc17881910e1615bc39e93290e6a184c303843d073e0fa41ac8759202a005401380f88b4f3c142bac3ad076646a21acc3e90ec21a742d986b30d6a1a5400b80b92b5e02dc0ef80af0166089420e8421012a00ac2ba83590b4e489c2d8900d0ed2413a2d8c02f0daa0a4414c90ec8b4f410c2d385ad03d642e22d6c497091647122d3d75b2332490c14c955a86b30d642a38b6f0b3e5d6c8ce86d318cd167e24a8493090e472a2bacf2906b2151c5b78ef109263be21acc359098614d4c078cc31b123224ab08cec86c360dc1b68671016e02cc0c8856f06c24ca43098607073e114431a83fa86c3005cc1b836d0ce21efc05981850d36194c326821f07f615d43ca9897061e0d822bac67101661efc34d864d07f6114410f82eb016e06440c2856f0f4e15d43ac86e5061115d63d387612676627c1cf84f70e7d0db600b843b0aea1d6c3ab90150ce21efcae1801706da10ec2ba87950eb61d5c80a87bf023e1cfc2af818529a614622bac36d0ce21efc0c8817d030a15bc28e87a70df21cac21e858b0abd130e0cd8199032e2ca224fc1c303821d7c188436185e60bc417580af06c224a44b2896112b22574c2a89768877009c00a82f101f10d8605782f306fe16a405c80b7016610f41b0437f8332065c49b4361aefa0bccb2f82f10b6616bc17581df06fe10ec03d8f631e9a0d84238c1ed1f1910f633887bf016e11441cf865528790dfe4988937125e24ccab0894686db005c33887bf01720bac05b81df05e606442b783f106fe4ca43d3869b0df21bdc329821f0b6e569c1b6443b804e00544e4994d14ee282cab089ea87b3066c29f807b27d10f5e2a0877486ff005c22583f107ce19c43df80b905d602dc0ef82f3015e1e543ab875f06c21a6c2fa865331ce0db6b2f97ea86c3005c34a90152efa60621accbd116ca2f345c48b7917425574aaf88ca81f7157c28c40d586420c8c5bc40d38f7656f2021c5cd0cb1005e06980d51486010c00b80fb06fd0d5ea2e97c281a70d840699893002d0d562e3836a81f7290c021836d01f6005c1aa83572c6a1cf41ac83a922510dfe27a8a6686db290c02180fb002e0d541ab96350e7a3b921b0c0fb14860d6e3de97bc86b303ec1ab913682e713d4cba40fb82e603ec1d1859f06aa169c1ab86192c69093637a898682e7502c00b835b332e05cc07d8a4304924e7cc44824d03421ef416989f7131a5c8c4f8424d9486010c00b84f502e60b4c4ff41738b3e16d42d380fb074618641aa83572c6903ee00b9837002e03545338f1d002e290c52f82d905a627144f4939504d603cc504939912d50356521801709ee010a060c8b928ee2462014d2711171009637e82c6803f1b34ab34017802e007c06086870d8e16c42cf86db087a5c5401240178d0e03ec2b387ab0ea216c42cf86db01821b1c00f852d1cee00a4c4e8905087a05cc21d88d10dde1bb400b836d2e2a27da00fc02901821a1c36387ab049a03ec2b385b10b3e1b6c00f835706b20d6c50e94eb2f5e51ac561989d23da2414773843b240500a61ac83550052148431e80c10a5a10b41b0402987ae005e2d8859f0db6030434386c707b239dc0b980fb087a10ec3d585672e2a00943a88773002e241446886ed31fd009607d801f004a0dfc06a402586b20d6c52d401787b2))) (q (ReplayFast.packedGroup 6 0x70c0df906f1fd207b4882493183861eec4a5894f126624bc49f8930929f028ca9f494b8386283c4f789cf127f0c4cb4f461f8596032436e85f7326e187c178893f033a56fcbe180d3141e27bc4e787870f0a0c4c12d924e927f008c06486dd146628b452596110a6e28e2496c0c9048a24b4064461f8046032436e894d1282187c49b480581920914402492d925624fa402c805019224ac451d65f128d2016496802301921b740e08097100a089431e893f1146292c5488a1b129a198418b985e9147228c4a08937126619840d083172ffd228e0e1819f128e252c16590f101e6228a4a5c94b062e28cc33092ef0a7228e24a5ca0f1406252633090ba928f06fc4a1d009211207ac77b493f8046032436e81bf129e2a545658a51143e028c18b9009211207ac0f485e0925b091c0644927af7223b4ada490d83424bba011c0c9048e008a1abc19d0f760d5a17ec19d2f85008e011890d012e070c493878d038206fc06487910486061418887c905f924360e189270f1a07040df80c90f22090c0c283110f92008c48682fdacbe0bf2486c55324b50bf60e189270f1a07040df80c90f22090c0c28311121a1f043e487a904921b74c7e892d127e0bf45568a89142627cc4a18ab2927f25bc4c0896512c226144ae85670cc20c9c2ff893e928b198449dc2df0bfe034a17ec5a90b42032401182490c2e1b742a382fd127628cc52b89e51406250e2b386610bfe0cac49fc6ef0ea64a3a49dc547032e06fca0f8855109e1fd446f893b15325f649a1493b837e5bbc36397f7149e153450c492d929e24dc494894312a224cca0f8547290e5bba495c1c303820c2418581850f2e357a493c0c927aa249a17ed65f0192008c12483ff14a2260417e8a1e924f09242d085a90c32244248bc54d07f924460df8b0e8b0f1a541e28430804703242c382490b4216bc32c802289e33db47458e888047091412380232efa201427880f32ef924360e181bf03821e3c3c882c910b3062c12144f1aefa06a40e181bf09e2228c42c828b02c2047c08a98632a6a668417a48a3937e0c5c4de44f1aefa06fc27897ea8dc30b2417a44f18b4216a430c86170f8213c40b0953480471b742d7802307f21684370489f833a545244cc31730ad1b8600a990c8b0f032412380c90b0e1b82423c0551e551b86124893d0dba29b452e80a31502198412287ad145a0674a6445878192161cbbe86e128822a023adc63d04491b8633f81c1326a08922c3c6dd0b0e5104c9a81c102c208922c3c58727622a0236ec0b90cf6357a2c3c1c3037e07042c386dd020e527a36ec1c3037e062c164878f26dd161e53686610ace06a449e81c3037e07044f586dd0486061427985872a82585c3d4878d150a28b418886ef033a0b541a0971114151b763c8936e819303244aa86dd13220c8c37081bf0eb620c6c0c87df8d2a5faa3adc6dd132203244aa86e104a60c8c3ad89ad0f8a01d4bbe995f13521534a13475b8dba26443de80c912aa06640e181c1064615043ad898f093e0c2c4d4874b32be522c03a863d30311d6e36e8991019225540cc875b00ea5f3217ec75302521ec40cc94432f9a522c426884f108a237c17e931914525972064c6e10fbe26b4064852127611f7e06486e10eaa14f44cb4755812e1954c0c40c9900a263c37086dd1322094c496819d0eaa26b43ad80750dba26440ce87bd0af6231c3f981bf256e5f7c064475b8dba2644c0c863d062e1d4ca454755a78a265c36e89910b4200544d08867062e1d54a2089948eab0d7c8b5472ba346403414890ec8dc326c436e89910e5625540cc86e1131220c442a88531002239c3aa89a9093e263c3ad884713591d5636e8991033220c442a8801064604ac29a81508dc31b744c8872b12aa0c8c0cc86e11362070c3ef969710aa214c40088e7055a1d544d68847131e127c4d4853514a5211e36e8991064606643dd8129272605342a4853500ea265c4d49819297218f4c47899a8fbf1b840e182cb05591cae37081c30e560b2c3ef86dd132206fc16d82cd136a62244c5472b908e213c46f89b101e6262436e8991100a263c18b87bb0e56265c32396db13411cae4c482bd135a1cac3a986dd13220c5c9a785391341211e36e8991100a263c18b95b513611cae36989a08dc31b744c886e106460c5c4aa8805131d1b8642c86e10d761b744c8872b13522264423472b8dba26444d886bb0f76127c4c787530e56651a44cc91110ae510a42cc5b30b421b8a423c535149d20c636e89910642070c0df833905960b349c1898a900b070c0e08a308ef314fca4046e181e6255236ec1c3037e1b74ce3898a8dbb624c36e89b50dc20b5c12889b1326e17fc89046dd85da262436e825113611b7636e898f136a096c37081c30cfe17fcc9b90ee8dc31de436e898f0b66070c2d088051062262412889b131260b9c4da9937131617fc12d86e1222920c617688058dba263c0e1880513120ab418e8955312263f2402c6dd0636263a3bcc1c30d761de414587df855a26223bcc77905da26223bcd89313421b344da476fb26e5faa36ec1c303821b74184817906161e3417692ea8dbb070c0e08a3106120c2c0bc878d25d61dbc4aa8989064a16cc2d081bf31261b743bbd093202607ac77f476f93121b2417989b4893f050424f475b864615040cd93912f8a) (q (ReplayFast.packedGroup 6 0x1fe0df907f13061da415590b880fb0c84011849f12f60734111807f12e201f203fc49f05ee16cc0e18027037e07048518fd520ba41b42e2862512ba121484f40078192070c0e08309026a054c39e891b100625941698023093e25ec0e6817902460c2c3c6874b05ee089400383d3131601f62c4897d0a4e232cb4a9432800f25941908959038606fc0e0807d1e923d7c7ae898d1ec22084945883310160aac7b7800711d101f64b28321004625ec0e181bf038201fc4b68033130e4174836805b1f4a163c333882f00fa141c48c882d1175261e01981bf03824d1402e892f20c6262482d8ded080a566a497c92f12f525b60df81c11f9a4d147ea407f92f606fc411928b0fd2202c4c3898900fe24bc7ed407f8b4216bc0df80332bc201fc32c896d0d2a14c485a4987a516202c41187e90b4216bc0df8987006637b4af0807f212e1a5432c4987837e07047e68fd5130e3f4a4c4c01511b1261e20280352afd200e01180c903860704184813502a61cf448d81cd06161d2c24f82f7037e0c8c1928a450a6a200c4c382251312262c4c88fcd1faa3d249a2898f104610943f48fd3006a01fa4c8c325037e26444c6928b101637b4ae78f6493230c8c19280230066263c32a807f14a21fa433187ad102257844749330931f16842d78a2d0cb201ec1298936931b06fc0e08f5d268a3d9a03fc023044e06fc0e083ff0caa095c05e88cf00fe017482e498b802e16cc2d085af0b5263e24c4c01703820c8c112849f148a14d4192802303860c2409a873d1236073417b85b30b4216bc0df85a920c63f6c7b5805b00662624405881125161fa45238fa52692428433388b730ee20a41ff891900fd26260df8fdb1ed606140bc8023044e578485a8695019e095a4c3c2231307127c17b85a1037e07047ee9065216e25c485193452516202c1bd8ded2131200e24f80c90646291429a8325038218f43b482251306200c1bf8253012229443238a2c9307127c17b85b30386009c0df81c11f9a415c83190670b8a563c82d8037105e12148304803837e200c7eb4971802e16cc2d085af0b5225c2401c0170c4a070431e822500ea127c17b85b3038616842d781bf0b521714401907120ea563c8358ded10164a2c9a2906d12e31084c3b4803893e032452281c303820c24091830b0e960bdc4ae85031176200c0a7495d8d4a36bc417491b93ca0c8c4ae41538192008c48d81cd02a5246e0e181c1061204d4185874b0e7a127c4f289f9123625720a9c1bf1fa2070c834873d0192054c14282cf052241dc84982f50e6a5faa48dc1990a6a657c4ba948a82a7032417b849f03860704185874b061204d40df90590246008c2d0815312ca25ec3d882d306762154426884f10964c3c46f93f1125e42343ba94330c7a246c201822506f64212497c52d12e5054e00b81bf1fa2070482c81c30612061418587970e96127c17b80c90b6616842d785a902a64244497908d12c229144b88a2d30ee421c1ea9291146525c620f8425210e42149a2932b1bd925860cc948a925f127c4974153893e054c497c5470a6a2a7a0a9c0c9093e070c0e083090c7a089403a812302a629143d8987282a706fc84680c9093e070c0e08309026a18f4112892f00ea048c0a9837f12bf02442ae492f80ea657c0e081c306120614185879700461fe498788b127e24d2451983d32521032612780c88e7b070c0df81c106160c243ca96be82f705ec97540c984a203242d085a912c2070c0e0895312e2276c18d8325143e28c44c040c98e7a257c064898312a625c4497498384a216842d489608d071a0ca83497f825267d24b5c097034d032601186630f5e06fc050819f29324efca8495390a4225ac03a94a9018a18f43fa9a1111d603224b5c02301420704112863d1ac225fc0d3896b12b9069e0d394d692ff25ac4fc49758c7a57ea4b5c1c3037e671a40ac1bf038241640f58fe08e7b094440a83490b4216a44a986170e7a4c8a4a8c54d12112056c498951102a1f24497805512d64f544e1496b864a09443e48349023e585c4b593d506c125ae2d085af03820af40b086590449205612883490596008c0e181c129de624c4a89937125e028440a831b064a25d4518896a902b008c05689db137217fc0e692df102a0802497c1c3038224bc18d8325126628c449449798b4216bc0e086592efa08924b5c023037e26044c2896b12b925d601181bf143e288c4f0896b8bfe5c824afc95f12d6275c4b8d89312a125ae0e181c106360c9450d8a3112f9257e0df82511596257cc498acf326e17fc8474961b126185a4afc023038606fc0e699c713f9256e169938313f9255e0f78fd892ab17fc3444953837e5faa4a8c1c305da65024a5c2e31283070c0df9382927f0424c3a49318f7219849f5952e819317dc344402381920924011492d9e5240e40f590a692571efca1e48058f62555ca448a1b093e2b02011c0c9048e008a34fc1bf1e89008e0df80232fb9187e30f81bf20f606fcc11461f837e17dc83d81f103ee3f5a011c02312220bacc9b4023859624b4064892b100a008c36e81bf048a187cbec893f1296254c49882f112aa25344a0869f12a125563dd86dd033a54fc4a7809b1532357c2ff865b01a5254e01180c90dba24dc5198a4b137e1ee40cf82f127da295a4a5c2851262280c12d89e4927f) (ReplayFast.packedGroup 6 0x200ccb741258cfe0ffc0df881509520154bf59593144e1a64309928327aa295c46d8a4b0f564ad42a086c52955017e064837f000e008c113825700fe1d540e08655044a01d4b2f83ff002a510ccaf88550fea049449980a1017e2054313805f2b2649ec1054125a886215440080c906fe04a40a6407f800e16cc2d781250ec200541e980c90046089c0e7825702a608a4522853107aa28cc118965f00fd08c6011822704ae07042388a4b0f5e08c2114c0070192251c114965e88e319c42d081bf0b521f149e8845125222c3cbee83c30322536a114c321062e03cc4de41538192008c51687d9127a1ec4a2d807502a5073e0038253019208a2092c007019216842d78125145a073c1298a510cb2191c34f41cf8192008c11381c104ae251cb2f964b14961ebc0e782318a0e08c41124125800e04940648023044e095c114c1c10b4216bc32c8225011a228a092c00704a6070411482252efa592c09242298d2a24420e8d08908e23d32092c1c104a6089403a80230f6208a409288210a7a516c49e41258fbe520200ac0070192008c113812503a2187c4b287f904ae1d5441882232c96005c51685b30b4216bc2d498770029187e3b780170192597c3fc8023044e16cc2d085af0b52095c3aa88310c3e088c3ec80158b4206fc00a8867213a40bc0f592ec906306fc0e082250d2a2c3a3fcc5a10b5e070404682530ff11dbe3b7873d8b4216bc0e082530e7a02343fcc225057a196239ec66704a6032401181bf0ff226043ff86630c7a1cf44b48601201e423c0f489268e7b06fcb54898531fa1cf44b9466784a616842d486668edf1ec40648023044e095c3b7892901420674c2b885502a61fd403a80bf28820d823b7c0170b6616842d781bf0b521d54b259877210e401c0f58ef48c3f592cc3b41d1800e07443b7861f062e286a30fc76f0192597c01182270c3e14844108257324204dc18b88238a4e2862410c0c92cbe1d5429e87d9862e282a30fc76f03821f6412987df044a1a5495b82cb0c3d1f7e3de81a1004601d418b89df12651f663b780c90046089c12b80c92cbe070404682250c7a0c5c3bac1a10046287c33192ee8edf0324b2f80230b4216bc0e08a0314961d4c3d781cf0462089431e850704a6196452886630bbe2914a269335116d177e09b85513241141e0118227037e24dc12b80a1033e1a542bd97d927ad07460928007019207444b28a031496141c0e7c023044e1484293853d148a28b409b8755039d141e06487af0ea6008c11381bf038208c4112863d2aae243c425944d148a04dc283908d201a64840f682570d2a467a283c63d01921544c9a825327ba24da118c02300ea02342ef893683a3049400387b10456213c46f81d1046201d424f8097011a08a429e853914e108a60118229143512a60df8bea846304943d8822b109e237c0e88231093f25f429c897284631ec4115884f11be074429081c3037e44fc11882533242127c16486fd0edd127e09b8023037e127c0e69088893f27f429389f88463070411280c90046089c0df87df04ad08ae0e181bf06765054165895a83a31ec40928007004607040e887750c7a089403a9481143625f404682299b8e25320e8c7532902286a0e7d54b04ad049600380c9004606d40a2965f045208ac0b78129024e049450189211436510c2a0885110aa213441c8801261e127c3c2874f0e9a08c411781cd03a2073c10589e11046207c4a0894b0fb2165c16589bd038a1b44151449f8382258431e822500ea0552115c0c9000e0514b2f82290456215448794431496127c98388c32a11127e0e08a0314961d4c3d7952912ea0f5a115c8c90192001c0a2965f045208aca848a4a845720041158a1b0a82583a115c07d0a82151c55242298192001c0a2965f093e141c3fc87ff0c7a08ac29a82291432280c50f94b903325454507422b8046089c2d081bf0b52423480681ed233e095ca0486168453151c51c85350a8e04a43a9863d00461ec40cc944310aa21344278853108a237c473953d29261dc4254822b04525f04a5c8ac489530ffc0df8fd1210e0a4420d9571210908a644687b10046070c0df81cd045608a4be08a01152a5b3c2b395a9088e2aec25495648a0f127c06481452cbe141c3a98521028a032401185a1037e07043fc854d0ffe18f4ccc8961210e401c8628a51148a08ac0f686838f5a1a0a3ffc023044e07046e082248ff316840df85a912f25fac333c6172d521862283c52101920514b2f8023037e280c50f81990cc6507c42a884b269228642a68a0b326a191c848901103da5eda24fc0c9028a597c24f8a032886215442585070cce4d2450c854d04a601fe0df81c12efa01fa283c5471425127e064849f0ff21ffc28388038a8e28e2283c5070ccd1ffe06481c100ea089432a898e8ff30324129837e8e7b1b1cc024667837e31ea283c12932de1fe44589433148a1ffc3f98145004606fc2a68253126e5df405080bf1ec607ac7a6449f8f8a01f4290942682a706fc418407f8fbe089203ed443109e237c3d88129038267044ba8dea800f070c0e08309026a05e4091830b0f1a1cf4064802302a6246c0e6880312ca0b4c003807d0446070c0e0830b0f2e0c2409a80c912ca1ec41e9832112b2127c0c2892f00fe008c2838341109a4c3c9f8929112dd141e0ce895f1251)))) (q (q (ReplayFast.packedGroup 6 0x1e9e0c087a6832b06040ca49b38f565bb24ccc1290ea652aa4cbc2df09aa57c24bfc9330e8515b60c0897d073915a629e899886c716942ce8618831313346c741819b7637dc0fa8181023e38a20c0ce671b7638a44bf818106c606240568997031215a42b689ab89aa132c6494997831215a42b6856b9916133c6434363932e39ac2b4856b06c51e661e485e70c2d15be11982248327167430b418185e226acafb87350c2618446fb818103261e640f594231c11064e0c98e51091256c47414193892e122c72441818bee39f40c0848b1cc106060c489971cd6064c2b481810ade0dec6458c7d191a033cb088b0892ff26ac71481890ad215b46ae82f112fd26ae1d183b7075a39c44d58e548f3f09249ad479983125382143c2df2eb9063e2f383c8831357dc14385cf03121cd40c782a71c410a1e73e8e33053237da0c4c189050e38b471282991bc50a1eafb85cf0312063c70b86ad050a1b8a0c7ce33051a37da0c4c9b32bee0b2c3cf818f050e0b1c2f4970b0b9e0b1435685b70f32062465195dc936726cc70382951bd126ce14b82931c750a1e16592631c36377c1438de89363179c1d049af8bd218624aec2f912b926b634a93a8935715b42b7991e901b128c40649a985be33224d3cbd1134b2f342678bd4932f265c4d2852d0ad615a42a395e2934b265c2b4856b2c0e15a42b595e6934313446c54997932e14840c0818932d5267629c8b46932f265c2b4856b1337266c6bd852d1ae9266e29c85271ae526664cc853b2fa126665df85231775265e4cb8e5b080239144cc89971cb61024ac68dd0932f53b44cb4999932e39d42038e5a932f15ac2b793152b92265c72784131b99265e206840f1ba9265626a937e932314f495b47738da6151c3b9492783ee07d4b5646738f3a1e4433b86730db21d0a3b7c2df0bfe249a334ce2b0edd1946bb78b9a82f70b843349737058a1e340bd464b8c9619442db46d98db21b5c2db498fab2a53e24c6cb7f0a6a3262188c1230e960c424c5c39f2c69262629e9480930f1eb43239568930b1ee434449698a6a25a24c1c1970a9268124c0c5cf0dc525fe6328c69098e318a4bec04b2c7525ee308860b0b6d25e603d92e68ee31eb436482db0ee2521cada497782821d7cb86497582821d7caa38483061925ce3c687970b621a6a4b8d11f2236123488b496f816e00aa4b6c75312fd25a609593e52d2a5a624b2d59508aa495a282c12b033614121c2c19f27b1099e133838492bf16a42f485e7009e00aa298c5310cc25e724adc79d0f221d02041c0eb0105256626397ba92a714f4cec494d8bd661a200bc01730c1252e00b99b2928f005cc734941802e637a09fc017027d24f600b94d8926f005cc204933802e625a077c01701dd24be00b94709257005c80a4929802e48f2490c0172c9d246e00b973a9223005cb0e48e9802e58c2451c0172a8509b600b826c9133005ca254879802e3f0a419c017299920c600b9464904f005c96a4823802e4e12410c01724a9042e00b810a902b005c936402b802e00aa2dbc0170b6d20160d7942a900717f4aa847ffb10e4f523fcc82725c11fbe09181508fbf19c449547d98bfe61e23bfc5412b751dd62e192e481930324218476f836e38040f88de08eab061c51a473d833a0d02362c7b1113116b624a85ac88e71234239469f8f626702341c6ef2f01199e19b99d68c3f02bcce645df8f66611a2d7c40510f1141e0d092d284bb067496040fd81fa097207bc0a301ed12a6172992a893f1ef4bc6447d8b963b1a238c06728190f5e20d961e86ff13d4c46413b827611f21b0c0dd2ce108c600b822700464e82115c19b2d9508a629a96e084174b74c7141cf8f565a9a0dac5453011054e05b977a824b1edcb7a40c9886e15441fe40bfa0be07ac766407f833a1fb43f9930f10a624643bf834080fb047c750405f835e672200ac22704ad001e02f807f002a001c06480bf028a597c12987ff0c7a01f45018a510f5a0494525854103365142092c1bf0cce5faa03ec7ff0c7a0ffc0928153036a287c03e8547155906d6a21884f11be213442281990f62008c0da86632f6e17ec30085f90bfe082c03e8535039d082e50396a91445073e1a887532a7a524c3b886a30c4e52ccac94153a886213c46f884d108a06643d88351004606d450d8acb100a1d4ca9e94930cc65edc29a87710d46189cac985fb0bf252ca092d443109e237c3d883d70a821d4c3ba40bf80fe017c00380c9017e597c2ef87f904a61ffc31e812514060c6c07989be824b0c5c50c8a1b0a4e1dd205fc07f00be024400380c904a61ffc31e80bf0bbe1fe40928a031432286c3a881a11046522a092c5df04a61ffc31e89530bee049429081530f625e8c11541538046294452286630d050496a1c9920817f032412987ff0c7a008c4b289810e7a198c4be81a12ffd017e03f801507a6001c0648023044e06fc0e082570eaa1954b2f822500ea017c4b289290f6202840ce833f10aa23243fa80bf06c25fac3099441130a25f424f98252a5e133c4b798f512ed017e064837f000e008c113825700fe1d540e08655044a01d4b2f801507a606fc02f8a03126e1d4c094815300aa0494bf58a270c26510452b8a4b2a4e54442678a3331ea29020a9c023126e0284501837f044e070412b8655044a01d405f87ef260e) (q (ReplayFast.packedGroup 6 0x3d2662c8325174d3c8e06a8f1d864a2e82784c7ab32353bf69b1851e925f5c2c497416597ba30f462b8c5902ca3142168c2d1059a5d4a77ac9df097d3bce072819484e709cc18549a19342365a451c00711452e565d582d717090c665ca8ef318b20c6466d4ef3ac420c7c6234b95974e58845ca4ee984e20c22773c7b730753b1e8cd900b03f23be2761ccef062e349275ec7b12b8e0ce2759c7ab0d921c5a74ed9cf1a0a135467d4e97863a30f2749ce971d26100c74e4e97882210147914e8b80da086a742c5710a7a3a120c4c4d309b206225b9cb7306463132742c539324d3a0e3d795d50af539f608484ef02412ac655887a69cef3fa481a902f1fc609a480443f780de0fda73ac04925ed39c630785b69cd71da47974e67a01655c48b74187826e061a730c50b0aa9396e0cc8340939f1ed436697091329020e08389cf01053956aca83ca9ca30b6416f80ac95a3565475049939326414a0c3c1870eaa04d4568408f834a023c0674e4f9c9e07d40f78fd09c9f3a9c0f48ebc9c9346447c3841122d539167228e49201e07d477e4e4983ee07ec7534e45a2423fd40fc8ee09c37386c7fa8fd103e2403a70dce1b03ee07a48474e3b8f6e0cea5f5c79517d5379677e83ab1de537860db8dad9b5a07ac6f24dab836e36ac0f48df29b5706dc6d581eb1bc138e698f8ee29c6707d40f48ec29c5b551c2418ad29c57072c0f089bf836e26fa714c03d30cd38963df86910e5228b24c7c98f2d9d388683c81f31dc508661868219106506c60d880ce9c3741dc0f691209c33403477d81f9233d385e18280e5050538262a08bae8fa73ba48ae81f91ff918162de87d30c092b36a1c930d26422b32703c26b157935ee2b48d7b1aea14bc5e04e0193b61b6a6fbc9e5316616da6f5d81f228d37a61988194985f49946174a278072274a1caca270729378e3d2869a8097012c08483a09bbf1e3ca914dd58b32169436d43fd87fa144421b4dd1807224a26e6c2ab2af1371e81e8f53081640ba6e0cf2d03ea40f26d7cdaf202d36ee0e0811501b200f40ca804f00da00aa6d7c40b24bd30be05682df185d363e35a82ac9ae702b4ce58c629ac735d495b8d089ac31c141624d5f8e0a517a664c03d2f0d329e21b854d0c7127660d6832f25964d044ec4ca589721e9a086d655021a55623aec75d0eb225ea651c8f7116932869c3953a993b1ecc38e49d98bd2276248dc0f5123532163ce87910e8531f6cd592b298cf179cc594ab386621e9c4dc8ab298bb1e840c684c097d718ec4a04bcda43e3cb41d991be977f1504bc741e7a74e1d0437e81e695a71d7cb444ad193ea1d82567c9db2a152b360c083a095970fac9484ac9989a1b2468249ff8f8627fa563ccb9106a35b2562c181073d2b0e01080ba958301240ef4abf8e0a1e9a55ec2e328bd2aee4df81e4957306b450c4ab78c562ace3ac85b69563530c38185b687b305bc1ec4aad895604ba4cec52713392aa619a894d262d2a964a3971a9543142431c40e381c64d8254fcf790e1a3df254ecd970a822f5254dc53917b11c1638287010b6d2a664a38a97827e147231ac6350f4d2a5639287310f4d2a4e4e286e495231ad43b042d1994e0b446824a8f80d202ea542ca85151e469c388919a951f1c3c389919c951b045c08e819495175b1c7bb4a899f7a3a5c7cb4a87affa3df2542d12522421c3488e4a83a52e4b8a540c6fd0e8129fe2f89a2094fb072c0db89c5057e27d42db4a7b81f6155a53cc27100551a4e2e6873b0d264dea53bc1a3112d29d693483ca94df45e477b83a922d529b615a95a294d75c4c4744a69ab4a1d142e9893294cf24f40ca44ad81ba00aa066c0cd01960652255c8c51182229445884ab095a1e0c0b6850294cb251c5214a63827e146a530c9470a2d009601282c70bca185252fc76d0ed648b252ec033333d28763778a1c94b740dc91082912201295e180822494a3271413f4a4b9802346cb328cb0948f0a641469108948b1a44b924a438c6a0ff2520d211220243448c5826923f528e6c0b8340946b251c28e4307860e086a519c62306a2170435092bb257128b619885b10f4d28a67b481e91eed289e2a085271761289609c802a9447146c1fe4a2180de0fea50fc5cd333128760e682d7253d01fe16981cd00fd286e45180ce94330ccc0838194942f569cbc44a158f6a067c02a99be942703b407a823082f709ac0bd4a11a6e618bc2184a0f855604824d9c5471365283616f96908d0f1b1c2a386869417172cb5846b78462090a024c049008a0652074c0e90d6e395a504d6870905281e4e981590329280e71c82911c312806036819493ff1bf4b6449fd8ea60c74a7a49fb81461984a64497d87f20fdc31a851a830306044be494d830225322e3c1810b8d27e60c098ae93ef06049b549f5830266ea289c1810a2527ce0c0998293e306047ac40178302005a4f7c181253527b60c0996693d70604c9149e983025f2a4f2c181314d278e0c0962893c30604ba649df830262a24edc181313d27660c08eb293af0604c1849d5830262d24e9c1812ca527460c0962c939f0604b1b49cd830259424e4c181267d27160c094ba93870604a8e40e38302038a4e0c181194109060c08240937f06049b34821830220824dec181265126ee0c092a29373060496349b583024a6206cc18101b1) (ReplayFast.packedGroup 6 0x1894132529988223c2a93dc16128b149b6bbf97a115b92dce87f8b72a4cb01ac1fd525fa55a0da292ec55f081149560358194a49b08c40ca523daa36569c1fa513191e61c52534c6950c9a29a253cd36914f20c2a138d369061609c4187802b1fef060c0c2804e9dc744c477181f91fed44b612495949deb28646174b4f923207bc0634b4d93c2026242ec85d2259250663385b712823bd2132c5c504ca4aba4d5cb4d13562d3c2658b56a32b46748b78491232948de6de977509aa423a919c2150b6d368e6d182aca2db53e48b65219b086647a907d21b0a7236f25a8cd7b217126ae26a84c716a1107620e82248ad702b44d5856a995b32b4894508faeba423a26fc01b09bd1d8631b8760a41726fc73a51cba4ae472a902c10915621a2c3ce98fb30513fee01e89d285033fec1404f01876e3c028fec03d12511f1e0d687c725d547e60d68928a3cf479c251921282ff05fc0c68120a3eb0e4402751ef8bce2b127bece511a0a0b746264f4ba77a0f42746cf4b1d193afe0f48ebe9e973df40fc8f4a8ad715ac05651e1a8c226528efc5e70ae941f622b80b72891255e4ab907ca3af17449bd51cbad0e0e64b2085ef058d40a633d91ca9d5f3abc1d79028a39702e412151c5a95a16da8dcc1d914f9137e00c814300910d9e1b384dea36b043c9ad418f831e4ea202bc03100ad46c6aca83cea35318cc31b89ba94132824ac451a1a0da0f3a8cdc1850485461e0a18180a2f356541e45175807a61b28b6d68f098141de0f590769f03623c97d9618953f2a7c7c05169a2923b940fc8ff8a2b70a6488c4e33ac32028ca5349579c66255a8acd083200545560249448a24f1cb48935137a87612ee9549269097612f42f8968ea24f276c4c05121b25e077caca81e1022262ca88ec5e70c31255e4ab8eaea01703941874ffbb36a402c14a904a85033fec88e829922b5038607082809bd737ac894444d8c6a0fe428a844d032927b64888450850727b4141859d2f213e865cb8fa10bfe423a88dcbd11a4a0c546775117af860d04b878da0a2130c5c62351038eba0c2a847d08f063a337a78ec0d51e3a314a87fc321064a2e6a876d0ed1aa942762498495213943e621b84310a1e290a1cacd53072a522467d4fd999f20c8c5d64f5f9a0a17fc6814dbd9ebe36f47ec50f79a9635646ab8cfb0cc21dba844d089073d43d62938d34a1df355495b8cfaa1db57c467d50db8636336a869d5a70ab125a622e8968a19b33ec1918bae994f329c2184fa1972e17fcbae4cd58636199c66a4f5f86463f62675c31719d510267af8fa10811431632a8436a17346ec7529038836b06d45e850b789d653e2853d1c1052243ca81acea5206a124481f50a3a42243448fd82692201428690990d323fa09a4881509fa1a63e9c8fe5091a122313c1918b74a03b0a3487c501ba04a4074245901aa13b426c8ee81ed2049425e24b848b22d9424619083251739423ebae8baaa1134cec4a650878cf65daa7d0c40f1f4141fec858558a0f70e2c1f485b69b13149c6c4507988aa4e7283ac4552e5d41c62af99271fa941be09f851ea0db5d54aca4ef38b324ed2070c0e11de5288e14195890b56288a7bac7c10dbd3dce3e0995284ab449c12a8f7308023dd2835cc6906b631326f4c0e501c237a413e4fc3815a180c2ff8c6a9afb35f47e15065a03255ec7a9506383b2252a830d71313b518d63188634903b5d3c40e505f991657c4629505d8a1212027cad203080a3eca204cf95081246ba82dc05d0fa13fa614782991fd122fe8de88bf23fd27ae5c69916848327acb3f82409577275455d4df7a912354a477c59911dd1a2e3458df69ee7449c7b95059a05e010a82bc6030c0234f2829c78529152afe1998abea09f6674a7091310e1a44d245fc4051f5d207645f87a686030c0440e8282a0871bf4136502f8b46166c30c5023826a3a2a80bc7950f1a1cfa7f7cfef2b5d4056038990b2b5d3fbec858638954310c45508436922f245c21b41938b4a064a7f6c48d24653f961918cce9fbb3a9424c904a9fb745bc752900a9fb32e4c18b8ba09fab473475290469fa718043018bda9f9b59549bb894a9f9746e475290369f8b244422b4fc39a9217fc6a345f58f2a1e5c2fa4fbd978617fc5e24fb79af217fc6bb498fa5525e244c74fad9a260c8c5e24fa98b5665927d3c90124f6564a70bc2991d4928b63df8a2c8a0b14a4282496d863625b200fc4cb003d1dce192877294d705f49ef459588221652346c68d14d5200e3d9880284e71d64139499583364cda3ffc7b51329192e003864a8b6b10842da44e589ca1ffa3abc6b51c2d04ee3ab813a9f4b001c2db49bf839626fa7d1c5f10f4d24961a889249bff065c6ff496186462582367c32533e9165631286ce88d31654234490d8cc224327cfc7b328013e6629797049f2f1ecccb04f8d81ce62ea7c2c31b29e1275e38390228c5318a44eb426dae1609b27c1cd130d8e34227bdce850a922f42541c3ff150532b6cd4914a922f245c21849a9935232b416b8d289ef30b8c980447b88f6344a1fec3fd08613d267a4832106462dfa7b6c299051e3fba7b5c2e305593d9e2a08b9c9ecb0b14b85810a9ec7001c44c4d619ac206fc1604f6190b60daa7afd1fd1f5a10148dd4ca19942186a7aecf5d1ca20b746894f5d9ca2313a7acc3251755))) (q (ReplayFast.packedGroup 6 0x32242928c70872b4b3c47690bb0d0a1e1432e865f0bee3af4bb086d10d8642fc75390051fce240c1a681bd2795078e63a876f0d26047c1cb8007043e18f41658f2314b604547ab8cd50c9e37847f6857303c60bac5c495a7061638d46c48759202e13344bd8394971315045d08bd317262e2496790bb0ea6096c3c3924e83c73d5c3278657000e0bd43e589a50e0a0b2495494f90be6078a7f6c2cb1a4a36545e895b50a6a21346c888452b4e33bc3a9953d0ee2096c6cb8f6d85d63312791cc8b0a822de263ac76f0d26047c1cb821f18ea17c42cfc59f1e4612648e14f238b3e3fb48e94c75905e087c7339213146214e45e745378a6e31d42918c769ccf443c2498495203a40926bdc24304ad2f3e91c832121b51dbe6bd80f305e20b8c1428693023e0e5c003821f0c7a0b2c08a8f570f962a7432b864f0ede2f3c4d28ab11b7a0cc43598fba934b15044d24ab19bc2001c55884c10d164ebcbf5476f9eae34946ca93b917a21dbc29a86610cc636446c08c1f07ce4d7272bd3772f8535ee0798693023e0e5c10f882f0a72419a5e7cf5707fe399c6de95a7179e4b020dac569036a35ea71ac6b30612060ccd141e383c63db2417c82f092612548bb482fa33a12648b74693872e088c16591d9105e4ed43958f231df6403471a81eb1c32037408d908d2b020ad472b869327324c6ca7d86b52f513c8e791913f24b617944f894fb05d60ad40c98ec48bcb068c2f253c5b32e4aa417a53b598a64adc645482f854a20ba7ddc109097e1e3c558482f823e476414293b5044603cc1788397043e0b2c6de93b905ee1acc1858795269a20bc95b8d29099e3482417cf371f764734823922f221600b42e5882ea7770c8469253b99a4a0c8c5e853b5a3323bec8069171076653828ecc11f000e088c2d691d901be068c0788163026604dc49e936d090216ac2ce86af29ee043402683631d8948e68848c58a3b3087c08f85ad0d664e841cb91d90be22dbc333872b1d2d476635982f1246e423c36392428d17072c93481b709821e3c34546b3ab4e5e2435945adb3c216b48ec848924714e868cc91a3092e45c2909c5390a8e2dfa359c30b06121accb55519b8bfe1a1284ec5ff25c12f5e6bd852b0a8a2f5a84dd213244e12448dd5067aeea569c2a38fdd8a5a2f5a7bdc00704e60c2443c919a9edb277c4a54db59b6a4e627abcf7b324d2f3eb398bce8ee31dc46924cd599aa3d2406a95a730190e5e176839697ab409478881eb21352ac63ca879d156114de29b852b19310e5ec498397048a0d141a18bd4986b058c099889897ab0b9c197993d030e2c3a2f8d3a12f1117969ab95ec872f09141a2824f06860cbc1ff82e731260e5c0568c35023e061c2f2861d032626b41d193710ad64d8c7ee45e58bca264a1cbd89305ce09141a28343065e047c1cb81870be218740c989ad26e259d452d872b26c6167a2f8c5e52771061e0f08ac103be17b42f885a5030e4c6a2f2d09d1d890e5e1118343049e0d1412282e73126195c1cb935b032626b4b7f85e52cea1cac9da8bd5153a0c943648776872f088c10f832f0686093c1a2824505ce624c08f93b9072e56540f085f1079a53dc4d0439787fe001cbf58f5702c604dc89f925b026622640278f6d13420e5cc3549a1934235727b6c3ff07463db27abcec517aa2a740a58a8920ce3d5a9dcca5b2732264a7eecfdd33c14ed60c38162a743569c992539f938a252a7b6cec52fd6419c3b593848e573db4395539983c22b043ab89bea727569ca8253859d6e41540f98fdea6ff126424690449d473adc1478ea2a6f301ec061537791da1a129b9d7892c9a4c9286fc07b282d3f26c1b82f49eaf3f243868f56a0cf0a64bfb81c5038e60041b288650fd63f24afe906703da437a618c62900852f7e6188c6b18d22c145ef8fc32519444601a8f52a1d3412c75291d29fd33fa4bb850bf80660a4485f90e9277255fa7b6cf6d20a20a34888510fa21e0a3ccef510fa21e0a34825536f8f2a1e743d08ab0944318b45104de99bd209fa9b5d51924d240a29b3d519287640a24d0c18913414d76814926925253f767ee91d32387123c8e14f55a9c23d542079046942f285cac44c3597ca323461a987d16112f565ea8bd317122d94c3e8ae4a6930a4c0fb81f51d4a3c32744ce8903f63d5a58dcb1b062a2bba9a2c1d724bd4cfe1358e070f2a0c2a92fc107002d192692f8648a67b16642d185a52bda357a99bd33d1e1e104c748533583ea07ec8265331928e147a995c0eb01e2056c1188a8ca65333e46a482db18bd2e569698cba97172e5416f82d31715461e84480190036461a98ac54115b948ce74299d4a38b1ed438a49e5821227924e0c9c124664712034c06915194c2e0c081950ada02cc01552e583020654034802aa5bb205402752d38e0a4c02773ccf91a922eb47738ce0803f33e469f8b2f1a92350400f8c5ea19f3814184818512bd432686490cf21ad0b4616892d2940301a450052d3a5a602b296aca1304854b4e61882d5189947164e091c4a58f03744f14ac5873e2b1400c814295132a249638e9b07623a42963c3b3076e3e6a960cba10a6a348a95ecf2f09223c92956c3d32525459eb5791670ed6457a953c7b132391d861818760a547642c2aa4a2d8f7e001c51689e2a53f45ac8bf84032321363e6c78da2a537) (q (ReplayFast.packedGroup 6 0xd0c197804b010600540f1821f0c3a2f7cc568187031e1a36bf58c752709169e0258083002a078c290821f05960bd4c1b85a70aa6063e66a90d329f504eeab197ea8097020c00a81e30276091417a84f7079260dc10f9269205213dc19a8007031e068c1e8860b009624da0c7c0070abe156432b864f2b4e509449983d10792182c0c7897a8c5348c424484971219069682084912095063ea7d931b154a26c209dc11f027660dc0c7413b823e020c00a8007043e088c73383d107921734305886d0c5216dc09d8cd503c6399c08f83d10792088c43685cd0c16001c31485b702761ca46188551034a1e5c899868d089e1ae4c77998713d1069600383d110da182c39d83c9034a2506c498256921b42bc0f59044834b0694bd98941159904ee30587290b9a020c00a81e3000e087c2ac8a1f2b4e251c09d89bd04f61a34227811b022a1ae428681948c3f50bc7c845539fd24602041c01503c6087c486811f0106091430f8a8905d60ccc003861d2ebe041c0d785752eb2352c2a9815b01e203ac477930a9a973c7426b80ad211e0c8435993c52e792a261758a88994b173488e4a89823e187c0f1890d010615d41228333002a001c30e975f2eb2041c3be81a3126f056c0c080168efb3c742698f488c3f0bac0418245121a0ccc00a81e3020e187cc568b732325187e07880eb04622522041c2e7023e243400a81e3043e088c5448ca5126e5d7c12b861f2fc20bac041931b07363e74b19877d053202b426884d7190d329630e983504ad24de486801503c60bac04189369513047c4868a89194a1734661d1df0c3132965c98a888107056c0414b93ac6a2ac6aca8b0e9513243454482eb0c392a2610f8015023e187c48682cb05d635748358a5b12cb580c587494982be056c0ca4937b15a2dcc8d3901303f23bfa486c2eb1ccd233eb67868b8be24aa230fc9d70d664aa2041c333000e020c12b447d864210f200ac2ed002906c69b6850b194a2e4a077d019212a07ac782401583c6087c111863d059603bc08f81b10cae107c467801508fa17dc30c82570bce11542ba8d4b19f6355cadf8b3288fb0ffc14282cb04ae089c22a847d19f6355c6a58b33033a252223ed75f15125accb688e0b08fa4abc02d880b10224a2c3f48207063a55fa00ac8cf3116088c0f181b12872001c49b88cf083e193c32b811f01de0a14290821f0c7a00543458377202e60d430f830f1b7a5d7c67d8d571aaa24346a5468b844650e4bd9821f0c7a1a2ca9997e10f1a0c3c6de975f21ed1a2e3e5855913420b8cad38dbd156106c6467905903c6047c46781b101de0a14290821f04460b2c34582e5202e259471a99a72a363b0c58792b724d215d467d4965aebe330a345c0f30aba569c6de975f1d7906c6467811f01de078c003821f04461a2c31e88ef0abe1574c1a81b12fc2569cba48dbd0aea43da467c11f07a20f242f382f1135900561ff82cb1bee58d4b5992f92da2382c23e92af2ae236f4405881105ee4a2c3f488cf12ca3d3c00a91aa919f02f41239595119e3d3a6fbc521175e33ec87690cd033215346fb4e359c6a157275ecbaf1aae34fc6ac8b3300f617fc7d74ea796460c8c5724e35ab4e36f2077c2f101dd24de49b808e8d17069449b80ce81df1a2c08f81e3000e087c11182a501e603d407681150236286c12b833514261adc0ca879d0f221e5c33c93d301de15644a5850d0d712ad667a8d3b062a2f62345c11f1cce078c10f822326b22ad432b864f083e03cc1ff82e324d258d41428007054a04543458ea70a9a56b471a4ea78ab23574ad390e91d7a3f6a55ac2cb03c6399c08f82e326b249a4b1a81cb036e148410f822311de59fc0f281e100320114a8c93e701e6046c2ae81952b4e3e347738ecf156a45ac7d08ea6956b3ed424b8ab49d9f666c7c48fa1239d3af6363908e81df157c743815f01de0652753d1bd242a12449154e67823e063e0c783d081df24dc07782569c6b432481a8e7721e645ac8db8e0b08fa5fd24e6c9cd2751365e3b893b49b1320bc733872a905f20bc9d04cd5a9f61b942dfc6b52a350c160ca830501c10b265e98ba115ca227c5e3410b82160b2223ec47d0b9216fc8ee4cc3a01253848b548ed9b7a3d5c70c46d191da1b4263ac28d05323b7c0fc911491db4dfc47646939e861b440fc86929727277c9b14b8983f23bda3b7cf331db63bec76782691e3d16b691d876e8b3f167c2d641e383c606bc08f8584934b2e244178fa1134a124c24a91dc97134e847d0923f2496125c8ea49a5a48a12648e748edb14a40923b7d1c7091e4772368d0513146407a349d24b23aa124491a43979e6a3c1c2478f10872b4d7412b41e3843e088c1cb811f0d261dbc63a81e30be20e5489f925b01ba1b4447687710bca27c4a7d985905d60ad40c997ea91db4aacb2346d184b20b2c6928d9519164eecada8851107220f4c968d973346362ca688f6c872b087c3b781e30be2096463a8693023e0e5c31e82cb1e4633541ca93c50da24e4c9608d89259e214441e94d10a4e330a368c2eb056a2694845439599aa3fb20f1cc750ede1a4c08f8397043e088c31e82cb03c6051451881a302c604dc368877114b661642b98f710a4e14f46c983951a451dc62938c888da30b2c6928d9519162f3c6778d912b6a1d4c4268771108a365c9648f6c8a4b) (ReplayFast.packedGroup 6 0x217478e911e8bb7274432c868d00e6087c7d4993d0abe176c9b1859f1e3a3d5c8cf81f720192a7e10695ec93a31964346822313a11e663cc83d093a330bc0398fa9327a59d414580ad153e2a149368f49212214f403d92b716e119663468073000e0ab406e8ab704de27442ea803d0cb2095a4e8c68d156e274403982ad04d62696c9e855f134a3d5c6de911e93a3095c3468073055a2adc13780dd000e27442ea803d0cb321e411888ef0f96196410f8a7d0df1274655b868d00e60ab41358285074664f42af89a51eae36f480681f713a12ade12b95cd156e0a1434680731f5264f42af8da3041a593435981b522a2455c7fe912f2b32457255bc2571352573434680731f52157c6d1859f153b08343594a41833e5baa4e6d259223d259655b830e872f0e5c7a1470d91de561c54c46b9a2c2455c386915c8d1b64f4ae68ac28d1708c412b46818f661a0233bc2df05ae2c422edc68b2565125634697ea8163005424a8425083602c41118e28892b02c4a238014872b2e3c05640b180e613cc05842c9a31a464c8bf9189091e13f444f40b1802a01ccae7943681074c5c9ce824280e7005466485db09ee00547b683710cee176c10f807301ba03e41758cd480e700541eb85d5044619dc7b6842506e2001c164821f1462095c22a925b00e644fc165811b01d6058c7e681371e9e154c05885f730663cc40418495231902c68d080b0859300547b68371084a19dc2ed83d7043e18f407c82eb01b6037c1ca83090a32199c7aa8f590e560b2424ac495232519de17885da8c4f0e2c33b84508bb7047c00a85d5000e3db432786271ece1f2c11185db0f3a1e5c3d289cd153a0f3cc1489650d71176e00a85d5000e3db432783710c4e045408d83ff1ece1f2c1eb821f0446176c92d80eb13e2058c0398fcd2c563d3c2a9856b1481176e00a83d7043e088c00385d501f2037406d83090bb53d5652d8bb12331189e08f82a5002a3db41b8864f07fe3d9c1eb821f0446001c2ea80f30bb609cc18583091c0a16dc06d802b2672095a039c13300e5176e7aa85b70bb6189c27d936d1f1248dc8c69193092a14d4b034627a1823e3491b90eb2012464c863862722fd3e3686091fb21a240dc91091010c4f0d4431395930b921a8ca594f558b4a4ea47aa9237241e5dd27aad18d1eaa2a6a7c4d21b1f56462c798814b2c0d3db6ae680149ecf573c00a4937a522114c33b839e859324dc1644f59976246327aad18b231e1c348c94d9788aa56546cb491192224a427a7d5ad026e361279ac23f03bd2ebe5d7925b009d3cce8f98f3c953b00f406f811b023e49fc07c83cf02c62ebc09b83912b5926764ce8a9c96372c6c5964f31a436488424792109b3b367417a45f58bea16da3d1c7a308b13c8e5d8856b1fa93c7e3be84569e17429c80c4f07866209ea77fc13f26612b2e015877d15953bc66ab85ff1ab13b9e8bb917d07523bfa523c303258d0a3e5238feb051e41126f0c2f124a531166228de09db70ffcac3925c821709e408540bb808e02ea767c75d06193b0e79e84911e613af696e802a986b1e149774bb1a4263c8a54eca9d16912e66192831b17312d4e70b8f2e953b14b45a94a9b953a151c54d4baf800e30d2299cf0b29c23ac2295c52b175a34fc2978d428a5714ac6a98533175d14ae295854517613a5e84b9196958713cc1e849dfa636274c56180f88363277c0d8450d8a1a20ba733c2a53215187e30f91769c6b058c9ab8e8a8b5b3e842d686929bef41e41e54dc398f22c1c627850718ed2f5e0438093005515a6043889882cb059462741b58ad22f5c0da4d9f8a7a3d9a189cbe506262fc26cec7050169365e2298451016e5fba6c2d3632b5a169451a4d7f896a120a5a3c5ad072e07e4368410b9c0a042a44fcd7f168e348c44f8d9282bf157c7ab815f20e1352e47781e0994b01ac9f34c75acce3272618d75916de0ec41db8f0496df46f41d98f2a95132a245b746518ca230c47f24c45865e0cc43334c3185ee0c743284bdf9a060c8c5da4b9386fa58625c7c3211eb12dbe14c8aa59e8e07ac85e4a89853227a60fc81ed1d951a363468c75051e3a8c7e781f31fe1274680794e122e5199e333832516dd25be2e689ae8ccf199c74b8b6e926f150429a8d9f1a66361444f8b52921b0c240c190ce90db198c46a477d816625ba392d08503d63bc22d3cf2f03d642b2217c313171d0dde91591c1076a3cba0f1d5ed0aa5063e9bd8e5482bf3d548e6408f99f20c7c5d6401583c6624c111801503c60ddc39b873507a21cc410f82cb011e5d7c0c785752eb20aaccdb8ddb268e276cb7e8449085e1484c1b8bcf09a661649da408f844600540f187370e6a1cc410f808f0e4a656c6ed86a9268e0f44ab18c2d0b4e056c0af82eb13a25faa392c2f103c5023e111801503c60ddc10f82f11bb61cdc39a83d1268e558ccad87310e6a30b44ed872524b6023c12b823b2fd51c96ab185a7a6360bac0f297ea86ef1c943989917185a27d20f1c015030f0aac36f40b5b0720bd2058c9930162365c64540b1afd6020e5e784c718aa0c5c622404b89ae13246ce4015843e0054041804b023e061c0f1857524d232941bb975f2eb22e4c1228243306e02c405a8f630ef9078e2ba861d24d22c3a0c7ce411cc60ecc1d88dc2830f169cc49811f0b4e4c8c1228345049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0eb80170552157c14280070e8a03d42e6870d1db62d42346c9cd09ee17c66d9807288ef07c481d43d7a2d20b1e1638f2b03ee3ab2163c1fb03ea40ea12ac6570c9e0b1c1379062810711dc0418349048a095432b864f0caa088c00386df03b20f5c4d689d903264dc496987050a3f15ac4ab43d7810611dc12a86550dbe06b411181d9043e001c28f83d7007a2484090451f810611dc12a86550dbe088c0ec8349065e087c003851f0be20a2c346451f8dbe195c327865507fe0e8c7dd87710a3e3c8c2cf82810cca269c54d8325150911dec49808381061b7c04182550caa088c0ec821f04ae11dc4d693590bc61aa6535824288ef020c12a86550446076432b864f000e1dc4402851f08ee037407c83710f3111de1458d5f015a2ec461786b88107001c11184f7043e095432a825708ee020c28f98371bb61ab49a3866721e23d62041d9b7332e13dcc1b841f084a287c6ed995b26361aa40419087079111de14a8007044613dc10f82550caa193c32b8257306e321421a87450c1625ec23b851f1762312c1eb83c1007a4d0449f80f91b0a03741df4c4b87fe0e8c85c451f834644fc0904477800e107c212808388aa287c2ac93410792147c23b8082943f0cd407581a301e2056c490924c84ab287c12a800718961a5c347869514d219a45674c4b93d6095250fd5e504a90e2e1c58fc484ab09544e6c695049257344764255939a3ea412a8223043e0e8cae684f70e8a10d43089587143e1c142048fcb18e2602c85c4a1f8dfa517caf69341061d273612a84f70e8a287c3088fa911de001cc1b855f0aaa3a1c4e689ce987f088c10f934101ea03cc20f892126624e942ac49f59b66645c397872313e9114e22985390a5a32625f5cf29207207e49114b8fabda0a2a4aec5ab12b92e0e94b923c860301b41804ad185ca410a545c7b927e529f605b8c4a9423011479a44ad838612b2503c4f93035273e4a38efc821b16740864267869e099a4cec79d17d5086610c830e92bb168c50847d3838629f22eac039140d14ce146895c8a2f13544e743bfa14246320ecc11f03b201cc20d8371000e087c490864f078a0efc21285d509da13cc31e8517048a1f2c3e98a8b055a120c568853313392a2e14a8bb10b5b16b48a347d3800e03cc5c1925b009e075c61791688a2f30b412b81ad25d61e343c884510fa6277c15684830a2e267672291690b5a2a6c545814b1297581c29c8fdc8fa706b497587a9000e03cc5c5925b034e013c0e5829522d216b44ce84530a72327c61f8be68b5b4cd47944533a842363c28b41d983b2091400a80730cae16b447641d989e601cc00382570f96193c32b821f002a0cd45c78df703b20ab45098a8d15a226943ab8ea1066a08ec4df939e83b3005403986570c9e13cc1ff83a303b2001c9bd819325a61c146178ab683b3001c12b87cb0c9e195c00a85331d420cd411d89c503b114ce1458d5f176230bc3e941d987fe001c4a581d90e0a39145d885329bef001c0d1816301e203ac0998137159661aa5c7c01500e6195c32784f3000e3aa42ac964d1bee0ab45c789a5161d37de3338073083e13b40038df725a630bc88c4ea9866a4caa72ac65d0cbe20225c1d13f002d27b69ac8b828ee310943cc44538ee2322a13ac9ed08a609d43be4ad195a20b1a714c6ff26d92b2e33d88599b862b2a382d67505150b1e1378705058e21e442c4b8fa6b20f2c2f98b8f24d137de9ac8df69b870e3478f4b8f84de252a299c7d30a664d2499a8b8e99ab016cabf9353041109a6861913d2232450c13490e298833a540fc8fae971f3ac475b84991d512e2e49e8162968f09fc805827c95a308ec8dc45bf81ba16fa561d0e122692ade7fc8ea5225116feb3a85bf04f5288624b947a8a6f288492a99428a4b14dc2928c8a94eb57b4b3a810713e101ce12a80f300e5043e2d28701021d09567b6807304aa573400380f1043e088c9d28ac3227e287c4904821839606dc410425580e63ea4477821f04aa584c122878f0f1a64f4a8d95ed021e17960f08ea084ab088c03982952b9a068c2f28a7502c604dc51082551b8613149a04a75ab9a095c19a932b327a0f422f2c223043e01cc7d4800714ea179492d913f04ae30bc9a2949e94eb03ac07881a302b6095c1188ef493a3313c18b8c40939b068cbe947118f1e4dba14bc19f16050a5638899d1052a0a5c8044073ab9a01ca346c5db0159199633289cc80e764f447780150d1a01cc122931b25ee3a82346cf6d0d1923b672a8ea08d1b5734346469395a20f32346d93d1f520ab406e828500e61a341d181ad0abe5f4c9b08693168e3d5a349c6930a6714cc99a87d28ccb489c14a918c8cb340fca7091c08bb75e4c32c9794850714fccf64073b27a176c346855f1f520a0cae6807309da4d8c7228f491e3a3a1434945ada6f65f72141c2570d1a01cc15685db2b9a0a0c137826b327a157c276936311da16b472242838d1a176c03982ad13a20cd406e82852b9a0e8c07a8a13022e13b408e8a8d169a1d5c4778fa90f96157c14187090f4e59349b48665036a095485c49d1ab9a01cc5c58cbf09da26a4241854513a217342af869293a3573410f89a514ea3a824d2d37b2dfe4b52388d9d122b63fe22edd5cd0bb5196638887132455176e12b86590d1a01cc2ed821f134a157cb2686b3036a) (ReplayFast.packedGroup 6 0x62cc22b92f526c623b4a99878d0616194450f48ed9aba428c76348a38356033c47680f501da228a476d4390356021412388ed26be25365608b0e91db1b7c129801503564c841128a83049e0bd43ba80851862001c12385d911da329c218895d15423fbc7dd82b51aba264a476c08f1afa352469f8c5f0d9a469a3bac085079e091c558477181da2762081c103020a1dc4bd946e38dc61d122abca21203511364a6839e885f5b3ca9d83a0841728a418f842e831f182cbeb89bc810b30fc042811f17620f141eb4085849e001c5d884ed09ee13cc1d181ab04a602f42ab8baf0122021404588150eea02bc51380d9048e088c142891b007e29f46e1838d02a61e743c883cb0416063c22689750b9e23b21cbc39703ea1b42476cca5143d1dd608f8baf01162ec40038085102a024427b83a304a602f46af8285123603b401f80ab048e088c476993b12be4bd43ba4d5f975e022c6af45579762047c0038baf0116021440a84f30122155c27b83a30356094c05e8d5f050a246c076803f0156065412382230a2223b44af87758c2e16e43ba8cad25da07d46b5d7ed2031357e0d580cb13a52ebe08f8bb10356091ca1c8bae924f249c7a8468d9d261a325d7cbaf11d931c69c08c9c9763047c6d58bb0987f06dc6f981eb1b6d2ec61238bb1010a022c0038815023e06ac0658a27123600fc14280d9044630fca3f824f18e213d42778253017a0f5cbee83630e662b349ad80e30952157c6528a6f143d32966de97751d0a426a5d8c11f176131c608f82530c3a0f5a625d827194a59b261fc091048e4c3408f8091176306aca1c8bb0985b001c48d4bb187ae2ebe8aa97dc971330bc7be8755a39658d2183c1f703ea3c32036c06d0eaa18dc183408f811e317a5a9c05d07c52d467e98bb70bfe2ed23f1d7f91de11dd63f1903d20321dd475647e39d4a1f8c7824acd837e01340154a9b8bae63824b2c00712c92a16ba8972494f32eccbdd8b9a80af250c077805725da2d4c7564a69a31e2e248044a6185ce4c04528c78f25d528a6bbc8b9a92fb4a544be4a259d460a3414c8ede944730c4ab985748e933cbc75682911dad015e02b80310e91227e44f8d6a87ef14441fb49d99146033a4e6c5e7159926b6a1d824320525d5a4d3cdaf1f1d104e2098f9b1f8e10347e044138826476c20792488827104c20891d48e631cc4c0e4771800e20c21d7c3af135a27641d689cc875f3ccc1d789a720910ebe3b882911db20ebc87d4a1fa0123bdc8c885c50fc514ce86c919922164904823922f0c4a14ca4f6c9bd0c392766b628f46939b40ac8fb829121f926b61d583b70ee23b541488f18934f0a4488649a58bfa61e24bec2730b6d248682b8f5e913f180c2ff8d688ee33abc1db83ab1d5517d6003830d331217d2398d04d03d242d2386c21310291b6e6f283b7075a45ea36bd76517551ae696282b732151a9e19097a48d1b3c3c781840b1d2119e63728a5a8cd31d4469945f18d8e5e5a2f2cf0714a1146e4be8518884b03cc2af43d9801e006c6e143bf87b246ca17fc6d712f50a5e14b8c5885930c247028a2484d3046c01c811501e62d3212ac1e10bda4cec7d1423f82520bfa0ecc5db052a02b20afc0eb1041020e11f8a8e80e726c41e44017802e020c0c38073002e195404182ab1bb61b2c39a873104ae0cd44ed823b161d020e03980170caa00541b8841b084a088c10f80b1065e09141a1808303b20bb41738007124227b458789ad0782189c5d789de8107005c0398655312602c2039c0170106094400a93bd01060944c4980728107005c0af818702be005c39a808282bf005c0588695010757349d5401782be005c32b864f0caa001c12a808306924f54c1b880504ae1e4c6ea958b083e10947dd89ad20e9020e12a815f002e195c04182850446087c00382c91baa1b6cac58e03135a1a9c937934d01ea03b40798269048a06b497581e10f222164b9784250836298470d83bf1cee252c0a58a2884d3020c00b865704aa0b2470180f302be1b6c353958b269a087c9a38dd5135a1954142863d000e095c3e583351c0219ecb9784250836298413442c984aa057c00b86570c9e19540418285043e18f400398930db21b5c12b860b26e219e49a88a130716090c2f981db078e109420d837101e65af453c9849055209a61df82691cee252c29a81f70a8e179444f42558592020c07a815f002e195c32a8223043e001c3cc841b124209540d6812084ab087c04180170caa195c1648257134a087c04182ad000e005c32a825704aa057c16489ed161d0b2604180ed01ea03cc156815f002e195c3278655043e18f40039893306e1d14642843504ae17dc305897b10b21adc12a96f904e6628400c9341187e288c28d82c90bcb36f45cb977515b614e49fe415f802e195c32a8083044613dc0ec8dd50db626b4937815f048a17920afcc2d09ee37544d684f304ae1f2c700823b1d41005e34680830446087c1d180072b9a005c2f886970ca6092432682510d1e1a54a2083c72b2a4b4c0af86691c01057e14282ad01e6285c2af859f02be26a470d904f1bd63eb22f8d5cd0be2005e003868d14d2624c12b83350106087c00b86b90ba6645cbc8862b13760f4235cd36b055a321407a80ed142e1adcc9883c8802f001c3468a693126095c041822307461bf4c448abd020e)) (q (ReplayFast.packedGroup 6 0x270e9198f56935b1ec4451c7ad1a211f4699182568f2713bca1d438780821f441c34615881647fa247c5cd11de1852214c17f00720cd60b08a3c86673a5478284051e350cbea1d902930ba26b2161d6d328760b0a0dbc1b7158645820dbc1b722a2124489741b7a1c2123c89541918f7e1d0a0c6c0df2af105fe0bf8335065e25ca0bfc793066605fc309917482ff1e4c451833302fe0d842e88007036e072c0c681910f420cbcc9480b5009e246c04493c08667088c19988a31cc639042148df3263a00dc0db89c310ca204c95781eb144a280a4e1ce792c7a36da3c9c7930446378a3d2c11f2fb90cce0428333036e072c3d281910f260cbc4b282230d350cce19987351b5526260e597dc8667228c0bf833324c606dc0e587a1065e0aac05a48a38f361e4c19a88a292e7021412b473f843a52dc122821a8e533c7cc35470da2ce449488f876722451ac6ab18c4d18d2262462f45b1806a57e22b4c0070ad10cc604298f681930cc4064870d022a03c4042800701d604d44f8823105e603cc2d8830d0eb2405c6ed897304ad16c617582f3010a1b9493186b10e7e1efc12b43318e1a04544f880f101d608c41798331010a001c39482570b622722494c00712511c360648c4501e631d407881a3000e29ac38689c298eb04d42df8308988b4984064c1350662001c27a84ef019203ac0788a8d0efa31149518b83090651ac2aa4c4581d6047c0d1935710425f72064c4f7026a0cc40d18007022e047c07580f1151a1df463a8161188a01a45008045042a087c06491751d413116078813506622a34075823101e6047c0d1951b14621e342df9889188a39d263ac1a329f93116cad93a6986708dcc094c19a232463c387919297c30a3475249bf8c4a4aec95a410f84de043a0d5c7950f1e26fc0d542b78f1e0adc2f24bb1a5f63e7a5d7c4c708ba148c255939a95771edc16f9684956302145704aa181422a163da84d900aa38f253fc07526a929f653e9773173929f6191969a901f4d44cd28aba8103171401982930102203c9574a759e2e07d489c4a3d810a047408b8b4c94534e1cbee4a21802e5f9a50fc2e704ad1f9e32a80148103016c40f87e72afa0c740404a1b94363d1c78883b11e79286e50d83b3076a491250dd1dd076e474a4f6c2f51c464c94b6749d9809262824ebc23304ad2736a0b82fc938b5a1caca979e93431ab41548a7492cb08746bd495f810a005a4aec0970126219a48bc2ab276d242e3db871691470ccc08f8e2b2fb9032e0658194906f1df45464831a1263f4414890688e636074c108730903b19843318c188f334d842cf47838b3a166473f4775a586551ca824771841a4daa3b0c12b28051abe38a81b991fa229c42581b88cfb269417e43d587aa50422dcc7ad0c8e623a2abd3ef040101ce03983d08a2744bc7528ffc897300d4af794b0896f28f4a21443da37e46bc20391ba885f1034d07438f818e026c22b433b835e47f215dc08504d1062636397092d85012e4d08d5d0312012a034c0f101d60704015893d00d1091e1d983a51e2d06ae15d81e0834b516493d9534829f065c03d814e831f012453f41038d1a07e47a840ef8cc65cca06dc7872d19033e3c19184819b1bbc63a40cb896e038a05ec9c50ec21e9a046c4b90bde1abc3844085804e023404240af89ae02b2055cc6b0c8e317a054c4531d89021601381ab019e02a40558f62804f06ac04280270f264a740bf8e63015e0bc462240af836e0cc419792371b59015e2ab81a52035009e12380cd00ae45d404281ab0206048406680570ba206ac9e08091007a1dc406680570ba200f4129824f10fe4c6c07c80db2892009c05e860b015e087c4b28667128502be066825300ae174412781ab007a21fc98d944901f2009c05e8ffb019602bc05480db1d9e0894a57818e817b64ec6ce4057810a06ac3ba80cd0356094c00a80573116228c066808504a618749af935b0e6a40bc1b181ab2642033c54289ed015202ac87c956d071e15d449f90a501de4b8c9b186291a7d015e12781ab00ae0bc44518085035603341e4805705e21cec39485e704a600544e693c501be02f4bd592470a2502f60d580cf0152026c990805705e20334308873b0e520214c1a935f0792179c1298015103a4b8c05e8c3318ee31e45f09313189d02f612980cd0bee02141e4837d00ae0bc40d580cf01364c84c1a80150e5202a430885e70e762074971895d139a4f149af92c325d208940c78e611b11015e06680850792179c12992e922f20e8c0d59937032664ec3cc85b902060cec07680f514360244418803f02a60e4497a936304a6005404280bd214a03bc3148056867702140d580cd079245e419d8a27019d0cee042810326360bd4129993b0326179c00a82cb0bee02a405780cb136219f421793c5335a1c1c4eb82592f124b143d4895f286e245c290997925c64244a6f833b015a313c71d843d10a21e0cb52433b853e20e441b8851121623d419d8d1323e225d63c1871692bf094c3e5495d9ade35dc97f8d7491db1574a1b48a38196289a066c085035603343bac103024103360d58775048e0334c1f98e101221664a1c8e75161d033604281ab0206091c127877504a602f400a8c31000e228c06680910116032c10e80db13a63784418828505c60a9401f8b0f24d207842f685a30b4a) (q (ReplayFast.packedGroup 6 0xadc61085fd00aa60acbea987b01865b642e0891f10b61af472a42b78ce2046460f8c09010a2be461187b52a5a231c3f9819f00aa28541be838e823330246118a6318420adc6f282511be62fec3db82cb0f8a021457c832316ca4f4402a953f0232026c4f84df397f60c5c5f84de594c630842f182b70596298c6108c091846021457c819d0f6e5ddc42888f7059663b42748c1b0dda180c38e42b79846298c610825117f61f140118de506462d949d882b727a137965fd82df2231298e604867f0c3a308c2fe8c09010a211c57c4479805611e45314de38f5a514a6f0cc8d0d9236626e1c7350c392afe55f85e49b7704a417d435797f6308460b835715f130fe7b48411215511de23b81e903ee42a223bc4771fad185661f8614857330fc15c4a3d987e28f2500cc3f1401203e61f880e93b330fc4ec444d987e1132134cc3f04d101a661f80689b6730fc7fd4a27987e289a29bcc3f0a6d095661f8254969b30fc5a641b1987e06c24a4cc3f1291277e61f89de998730fc9634acf987e461a562cc3f1589070661f81c0958330fc9854a9f987e482a54acc3f21112a3661f920494ef30fc89340e1987e0382523cc3f23dd137e61f84de943f30fc8d440e3987e038a31acc3f0c6927e661f906084eb30fc13a49f3987e2a324f7cc3f1529278e61f8ac093c330fc53b4049987e01222b6cc3f0ad9060661f81808b8f30fc2e349db987e27e24e9cc3f13dd272661f89e2937b30fc4f049bb987e276a4dacc3f13a5225e61f8896929b30fc4e4494b987e26f24a0cc3f137521fe61f89b481b330fc06c47a7987e1e9a0cacc3f03290ede1db91e8819730fc06548379b26349c7dc8bd28ec30aa443f473bb06e156235cc559084241ba358c94b0a6a57a234bc54103365424984996e8d1f30fc500821a86ff00449444173a72a0bac37e87c102e613d41bf87431ee609e44c0464d998630c215bcc3f01d603c40ad8836826304c434b81a9253a1a5408f83d68263092410f8253002e194c32a8251034604c41b98c3f0d2e1a3c34a842502b603ac2aa95a713c60adc56785530d6211ce1eb8361823e30c215bcc3f03461a549ca894c8263088c0b18c3f04a6005c329865506e619341288131026e04d48a081590d1e1a5c20480f30d4e58ac4f98473231902f608d8a1f0ec21cec61f82a501ba0adc1b092c70d7202f23b0ca1f054a1cec6dd821d01ba0adc51687612642250250fc2a501ba0adc6d98085153e36ec5238a1e9b7b3d6c74f81eb1edd291e61f8691148e272254fc2a5010a1a641a28193153e095a6d9c2a51b660d1417a4a2d987e1a445164dbb987e083411b92c69b6f00f41e44db38dca0d84348819281b75f242fe80da9b5f065c0cc8b1f810a2c7a533cc3f0346299a13bcd9f1a1d004e00982771ec91e8ead787a29b5b0f9c22c4911a0f624426d5c44b0861262e61f878f0f2a1e7418792c6885f0e8c4c541c9851a0722200c42f240210049124473a1d646248b5900908e645fa480c6712a3241f230cc5d124a109862e1840304c22402048c5d10bce0f0430c408b8ba2022c04888669b3b17444334d8f8476512255dc54d100921b63018aba8bc709445fd45899eea1622196c03d061700e421b42159a12191c693413d865a21b209cc1390cce08542f18225010a288209cc22300ea199c3cb8215061e04f409c81850306001c6c78095012200ac12b823b061636741e0804e9b3b199c10a8257047649b4ad38797061e04f4b1f842d0a421e5c3338215061e06140c181790bee1e4432d804f1d820f0c94e8f492b764adc68e951117510c2e04882570476199c3cb8215061e06140bc830b06c61874c448de89b1f199c10a8797061e04f40134215841a0854c094d7b800e087404a82c898fb31f456649f5987e27d23eac35100ba1f526afc08512c93576355957685cb4c94172958898bb56848aa4c338bd246d2549c7bb1cb5298619586ef2cd1255625a895492eb133cc124955a0ba0084c6e49279df23cf43b48f3a921b06646e547a19156136a3cdc30112190ae615c8ac08dab249c7bf46a191c24c3c41d92d68bb732e40bd8ce68bab1ecc4aa42a185460a841659454880f1dec4ba43358f2e59acba2963e857701ac3be83f8805f17548ff8403237a101c1ff803b1cda00bc19a921c805f101cac7903b07fe131491582bb242a122c795922b242a1a84736802f010a05846d29579050a09a42ed86d4857739b40c682bb07ad101e8ff84072445185608489e1004d175630a8fae821b16ac086417f82fe17521b0c36115251d863198c328a5f14bc3b0418f8f42063a388c1ad14c1007600e8710860b1e6c18242b78f3a0ada520c04532c527960599880860304e47744083808a020a072c0e5060127460d08085148109c6003827093834b3c88b4275823636ea0e1c1c304e9042e003810a83c70a140f146498b8619220e0c1c125c916ce00389c0821b16cc0864027804e5162388c00f1b851ad69188ec2860b1ad418245a98b524cf2325c5e72431183e003910289ff1d4429384fe87d319c49b884ed31ea0e24a50988718ba0fa44f287110c96183c6ef46a78d4e2742172c2e5325d329e3a88f088f170cac3d586ef0f152e2e00381a317153296aeb8716988b00f493a4ac39c9e4ffa2f7c4bf097a17bc1ce4a03802e1f7a177c2ef04ad) (ReplayFast.packedGroup 6 0x103c72142f9a57e565a02dc2231b9e38c473d8085044619c402d8017288e37d4c6a881110c6202c44885c9043e0ec4721866f2b96632c2b18e131cbe39643598509331633b417c8e1e8cdf4a0c3e784911c26399472f98d31cb22554729848f8bc636e21d8c3b1092e390a1d8d8d5102222bc4318299002e15942b08e4329c258f41d884dd0e16123c6e2405b843e005c1118e7b288e373c7098df51c6239a4721805b0b9219ba338c3ff043e373c7098df51c6200ccc6a880b10224a0c3f498c32bfa396420f8e688cdf103c24c814b0b6118861d395968c3f00d42f7c5c31c6d178e2b3856500820ea41c1456988066312182c795060a0b1225ec885116211143c2850284bf097c3a694e6896f30fc84a43f5a34a444c86e43e98b9e1ccc30b433dac0608ec4a542bd873e112c44b4093b0b2314c18b8c4280d3024c27984f5057a068c0798117023e60fc36f806902b6056409a8137069210241f44069857a024c279983f01e203ac08f80f309d213d40d18085000e27cc3be833d02c20d2417283f508fa2264034806b2a3612dc97184bd091e58d225ec6df315a558c30f44b78dbe537c00f86a71dcd11f602497dc87eb024c08f833d02c203ac0788085000e27cc3be82bd09e660fc27a84e901e60d242a783f508fa12dc625848f171112de36f94df003e0ddc247c695091d11f636f808525c6537c00f8f5d22751026942853708110cf6042809301d603c44f9823112124ec412b417385fa5c9cb0c409381e605cca2081a3000e0cf40498087102a03ac0b0817f0462585c4b94405833a61321f4c6a729be464a19ec1a3010a05cca208017044a03ac078943702b61f440e9c0070462083c0e942d1846638d215bd2930f45091e0d1856902b206020e2c1c51f3905ce0b9964483a720540ca41738a9e074c0b941c5838a0ec412341c5838a0eb41d58f0c838b3c048d64173856e60dc0b983e9038a0cdc2a78521057a021400380f3315a0b440838f7d12920cf407580f104621df426587b71816353459a8d5b1a825ca439e42d1866e62b4168833d09962cd46328d5b033a0c84653433d815a359c59e8321033a1ec419e9487149d05ce0e2854f0a4235446a9875102e60cdc0798f7d315a11f46314173838a0214599819d019205cc6718cb72ac203cc63143e9856e071419b82bd010a001c07980eb01e20584c1f83e9022a25243be9837315a1b7c00f91d31f7e467420295631706481a1f4c1c5066e4984c1b83e8856f0af40d1815b307e0adc5238c30856f0af4c1f8574838b071499182bd01e660fc15b844324c20c4ccd3857507d30b448a24313a8765f7215bc54f07d20adc18943e9857a60fc07981c52646669c2ba86df159248820e2d32303890c4e0d18007022a03ac078815b12921df4172c1810735074e15b81d2838b153c17281d303890b962a782e52e7a1f040648a95020a011c4a442e58a9e0ade08480070346252407580f102b6011c3be8ac10bde16949b642b18f1e4f4a0e9c109097a38a426041c5b06e5cf208cc37d0bee0f3a07ec85311ce214441e881700aa18043dd86852a7e1a2410182010b8a05c404e87870c42071415880fd04be074a05bc119056e02da08cc0b707d20bc45f282f317f60b940648b65063e0464604808515f201540118ef931ee389436d95952fd50b9608c8c09010a2be405b83e900aa0bcc5fd819d05e22f941758bed05962fc4189825b0672214441e94d11836665c27782e51da50fa605b83e9056f131427a8c1f056e2fec1ad97bb05a60b645f68be50dfa381c079980687d302dcc498bfb0f62021457c819d0232302402a84b70bee0fa41a08851102e2624100419186c61bdc0c843e987d22fea25bc085016e12dcad28256896f4d443c786fd1c563a82221c1a326050fa605b82d305b22fb45f286fd272a4984703825916ca12dc5f84119810a046412b82b7b12602da08cc0b70f7e184c27b808515f2257c3ef8ddf0d36305c3a3866f01460b2c17982eb03c22fecbec950e816f02dc2f180b702320adca208c1e856f0adc1f48991181d0fa605b8119056e02149678855111a1fd442888f718461edc57c8023256e0d6c29084c5099e306c9b883e9182e028ca978075002e10cc1e9844308821e1c1be94f9079e07842fb87170ece3d1215bc0b7056e178a05bc0b712e50ade16f8c22816f0464a718c210232308c0428af9183e067c2ff82b705960b9c17695d317da2f9460d8527182e52843ce80b68a4f1bbc2ff8f9f11ca23dc75940b785ce4dc40f081090a4e02dc8fa452789da0e2472686ff00464db406f89e51b6e00aa15bcc23184217fc0428af9033e06b408c82b717ca0b74ae997d318350ade61081ad25d61e3c3c882b70a42150429e852716ca303c4b58c1c856f308c2ff808515f2067c08c80232c224ff460b94a11836133cae983d930f60b5c35d876917da3064a248f788233021457c8119182e028c6048c23056e307c0428af906af067c54242b7856e13a460d8c090232305c6118357010a2be46118c09056e13142748c1b0dda2fec1c7c19d10d90d5ec32825118410ade61181191812021499198ed17f60b7c1ab41199846302408c84c509b2307cc76808504ae308c6048119098a13649918c1e82333024611899f1346021457c8119183e1ed40cf952d118a231c43987f311ce)))) (q (q (ReplayFast.packedGroup 6 0x1e34186448f937a123600b822489130df41e74487ae8626120aec15d02fd11d60eb8ad088df018400440af815e35ca236c0390fbd10f620690388857509c27c4401880210f2211c1af1431106e2198866881f49c4c41425f800e208a011c227004621e2000c00104bd04f6000813c87bf00043c543dd800229821d8c00119490e9e000938e8707000494743818002559217cc00111a505de000817685ef00043ee416b8002244a068c00111a9019600088d080c712b47b2405b81e2299a023c04903c9002e0058bb30a8e3552005c5391c11002608a811b02fd0016ab18a3116e5000e2e789bb0b6d00063d1800102361d1a000c003000213140688007000a00240ac818111310026001800701a200e42628005102a002472184c500b62a6c7348a0f0746121a004c0d100b6563c721400581a2016c030806700c6286444b926329a60014ac786711c8e0bdc70e40058ac615942b085190b0a366a000c0011ca5000e26280d100b6000c3559363000a06bc00580d10072016c0d786ab26c6001c06f802b001205d2005c06100c6225a002c0d100b6021400380df2ade00e4005816b000a057492981ad050a642c023802b00ce019417c8881104a204c6f68ddd1bce37c4aef8dd885f3034403280670ac25dd471798d31c1d011e068959f07fe37d46dc83b31d49002e068800701be00e400080610056011c729400581a2016c3559363098a00140c1817f00130aac981400580b61aac44b93628007000c1d98db8800737d401b8e5f0aca158424484db0ac6159445488ad11222184236859106d500060028001000636fc74081f91bf5000e00082f900160df40e2891f0f9e216c00180d100b639947378db9123a07ec2498e2701be373473440038016390a000c3a700060be400580d11c86399473985c3074a000472c84211cd2124c207400387fe0be400580d10ace158c2b2842b0846390c7328e691cb20e9424980030b1e16341ee92870701000e2b385630aca000c2e4838300120f7a1d3c05b074e0ec43558e730d2a257c20d441f800e23a220dd93511de23a42e7989910da16da1d8c0051cbd0e9e1d3800b000a016c7218e5f1b72170c00086ab0bc639643e7885b120610346fc8e68874f0be4005866f1c960eb46d840018ace15942e184030ad2000c941838310b6000217cc00b000a034402d8e431cbe0be42cd85d30b9e39cc7378df5074e188443587cf10fa216c2b496611cb210346e98e6885f336e402d80051cbe1a6c73787332b15002e005805b0bae5804068400b8746034401d805b0bae36e43e8958d24ee49444358e7307fe22bc72c400581a2001401d805b291a002c6dc83a310f621a43e84005800a390a005c05b01a2563c73485d70ace56349288e732ba23962002c5670ac6159417c8489074a0ec4237846d000a002a1d8c5670aca224c3eb886910c20e041c1858d2c090be61d8848d08360be445e441b81a2016c70f8e6905525c7a1d8c3b110b61f3c24743b180b6158c2b282f9117a11bc23680050b221a741b583a7075239946d48dc50552439a17cc89310d2123a005c00b0b221fec1c142f7912a22f20bac069263505ae4d0876081a3106c02d816b01a2387c35682a90b8a2604737416b883605d473985c30762373c01a805b0bde16bc42d8e59112205ac70f88bd08e905ae02d86ad02d639bc154898082d705d473982f91ca6373c20d80350bde216c945805b2bba37d417b81ed2afa07dc7068e131c4e08cc53640d19b9e05d473983b100b6106c2e1841f01a2035c72f997b1cb205ac2d7441f9b9e05d473983b100b638c420d84110b8637d40e48be1101605ac448841f08eb37f472f441f8ac61594c5e417580b6106c2b185652be6387c71881751cbe035c23a846f1136204c2a5856502ea397c2b1847500b657cc70f80d708de224c45585610e1612e426e8e6482eb0ec4003805b0ba61aacab7841f2b16142c0ba8e6e88eb38c402d95f31c3e106c2b1856501ae1a9424484751cca226c40984b90a971b7c1558e27140a37d225cc05b0e661cdc7378e2703ee37d21d8ce31097239a420d835d0762373c2b1856102961bdc2a544b99c6239a46e7814b0836123472f84931cca016c35595771ca60d741d8866f1bea106c6e785670aca172cb3084b910b60024c6342f99b9e106c01a83a705f1107e20d85bd00b6373c20f8e590b5e17161da8db8883f107c3169657004265ea20dc05b08360e8c54d8e4282d739646fa840b02d505d6474894082d7159c72e928311b622043f5878902d605d43c085c514ba532495c46bda54a564220dcdcf00b6106c7218a9b07821af2243c5650ac231144a48e5f1126121c3d0441b9ca6106c7214949807a016c2b18565188a1d8407c8e5f1c3e0344c5e441b80b64ef41ff8db90fa221ac43e841b318639cc72c84191cd21db4718491fab2e1f446e248bd8d4a035c4f348af90fa6312436c62b12811f7e04c8115023626f23e8c5670aca62fa338c06700ca19c2207c5670aca15841d284db115222b43e78861081d1e8e732811f0e8f36e471381f51be9016e02d8e731cf61da471846f7917a21845058df48db713b49b146bd9cde36e434dc1f91be90be617c85ee88370ffc20d98c31cb119c670898d31c7d19be1d48db88b93159c2b2887b250621a442d840fac0a0e0a1d8cdcf1cd2) (q (ReplayFast.packedGroup 6 0x26401d927701e6021c030947f2542026410e80cb01f6047c14540fb82b216fc08f898b02be4c02065cbeb09e6149204cc03b1479021ea3f806109e61552030c08702c2021c1bd85a1084e00eca3f80852b3e02642388da5027e018412a80cb09e603ea12ac58101f613b49b04087807628f49e085a10b3a51fc04386db026e591c28d879707b222620e1c7af0af905e633b84da8117022c003986f07821744928958d02f25d0410e899c82f300ecc3783c5000e1744ac1808904aa25741bd880524a2070c1e080750bee05e4309860b05e2095c1569341086a120c51a950d0d62158456d8b972eea24c44ee921b23ce345a12ac2ed23f105e6003803b0ba2560c0448815043a2574c37837b100a563492883c5078205e46e880ed12360a94171825505de137c0c285150f3e013a26fcd850a310bbe35884810a4e137c29942558f3625f20bcc5d112ba61bc1bd880524a2001c1e283c1007605e40be85150c121a4434c82490b6628d435882ef04aa0b8c2b19157208e07d479b4563a46e158677d854ba01a07d488f42ef85de14ce91b8c7a8a4f490492185c10a6514562e891d72dfe2592177d21b0d6228d47fb8a9883871744c3783c103861454c3783c12a32174430c862727160bbc30b41c380760ab492881c28a2b61bc1e085d124a25da2285d1910ece4632283c21104ad1376277936089b72cb41698b1489530eb440644a5adf235821fdc6e700c9062626a818885b7073448c878705650b56390863500050abe9128769244d092e2f485cd0fa5017e16d82af173a017c5e0824b06b50abe12882d480bf0b5415782db00be2ef4376825315c251045d6838f09490b6e16a805f177a0abc26884cf09b50b5602f8bbd055e0b54157870b1f7a2f0c125805f177a1bb464e88fd11fe232442b82db173a0fec57085911782538c2c243fb9786092c157805f177a1bb43858fbd193a23fc42b82db049e2e7216dc24b05fa2ac216ac4cb1775092e16a8bc304962e7402f8bbd055e1c2c0428ae11f7a163c5e084cf32a2159a16ac4a504970b7c157405f80be2e7416d82af07f62eb41258bc100be52d45ce424b855e017c2b08b9c80bf16341fd82af0ad20fec5d682af00be2f040cf80db04962f0a02fc1b300be2e1c173948280bf0fec5d682af010a2b8416a868300be2f0216ac3fb055e1bbc5d68bc30b0a17f45ce856105aa59e45e044a584a22e721fdc56304a212945e0808515c20abc3858bc3021213b40d692cb2fa63ef45c382cb05da4a345ba8b630a4e2ee41c480b92526393444b89f7188a14541e6993b07f51296c668562855f1294165850b178617142b88bc5010a0bac17882f3170e2dd45ce88cb09ba21445de883d2aba5d1c2d78b63055e2e42252c5c50a162f0c2b88bc50a962e7426e8bbd094a12a45c386f505a6232c428884d107a4c3ca9592cd03962d8c814820d14fa4462254cbc50a162f0c2e285710a962e7426e8bbd020e141c16c8b75095229f44ac8bba8a0f2f142858bc30b8a15c42a58b9d09ba2ef40428ae10bae141a252cbc50a162f0c2e285710a962e7426e8bbd010a2b845dc86610b5e2e1cc4484a50b6e072c5ba8b6305b2424498845af8a162f0c5dc86610b8a2b840cf81010dea0b4c46580d30b5e21440f996b48b6f089c04285c515c2067c2858bc30f722ee44fd8bad002e2f14051854b173a622411984a516ea0b648a585af2186101431f805319a912960838bc50a162f0c33085c50ae22e7426e8bbd064e021457087b909522e4453e86c50ea65eec42a884d111a019425296188a9717142858bc3010a2b840cf87b9048a2d8ca4c8e85277d142e128854b175a142c5ce825315c217141248b6300aa00a22a5c5c91772094c5018bc48a1717245dc8b9d178a094c285854b14062eb22a5c5c5178a13342a58bbc8a1717245dc8b9d0b8a2f1416592cf10aa23242db8bad099a142c5de45c984a62b842e28b9d178a17245d684f70ac62ef42f185d706b5178e16582d3310a1bf45c345d7898e2eea2e4c0a30f7a0154a3c85e1099a0b6c5de45c5978a60dc5e045b784a6280a2d7cae117861eec4a78bb88b23133cc41458f8f9260dc5e2867f27aa16122c6c24f15c116162b48bad178602141228ae116c60284c2d985311ca072c47b85df177a6714c3e8b868ad32eb4165834917820214570824b0ad22f0a125c19f04962a845b145698f6a021457084d92a5a231c47385fd25c2159e1228b6285b70b2c19b8563175a152c5e2856105aa0b6c5e08b8716ea13643838e0714fa5eea2a5c337000e042437d84ef332e152c3df87432b4a1aac4958c670c1a19b44dc93030f4e29f40d78947178206d4a40456389da2e742b18bc50a96676c3098f4a8ac72e7416f85628acb06b41798e7c8ac71edc0428ae1033a0d0442a88c90ac22f04be7952c8ac313a4c7696631786021457082cb0ac213945d6867d09ae2eea2b0c08515c22f0c16582fd10a6239c7cf8bb88a972f0cc1b84dd810a2b8426e88cd10ae0bf40428ae102120cdc3dd985714fa424425482d3170d1376084808515c224fc1be8bc10a962ee49a584dd1759152e0ce87bb01461984b0c8f812c92223c42b876d30ad142e084934b175a13bcc768bc109bb127c2698bba89b72f04a208bac855f08341579029039649a4a95893f177912e60cf94068927) (ReplayFast.packedGroup 6 0x2e2c0ed8a2107ad016e078808500b6021c00b97870029021e02d8115009e03ac07880f3010a1a2c4eb809880b7047c02780eb01e2068c043805b030a08c462e91b080b7021400b8115023e00fc07981a3000e065402d80990266013411981ab295e25341e74087822a013c0af804901d603c407981a3010e332493f85990b36209c1688098810f013c0af8049218a013c3298115023e057c02480690346021c0ca81370aea10246a28cf91a7e350c29189dc810f013c0af804924b5013e043804f009203c404280af02165e1c00a822324b6035c12b410b81d603c40798085000e089412b8bd70462041404c40af810e013c01f80eb01e203cc0d18007015e04c4112815917ae025c0c083750f4a071409d40af810e45d4027803f01e65f7408f8695044a1a6434882470aea330c0028942810f013c07580f103460214003848d02b22f5c04b81810f4a021c048cd9d0791021e0278085091a05640d1800701d62f5c0c083ce809f03ac07881a3000e021c11881d3030624f41248091015e013c1c980e7afba4ba458740af810e092404897dd1b862c3a048c08700d203c407580490346074c0ac81370492087c003893d042200fc07980af012266f42198d9d161d0246a8c838d012249fc2ce95ed0153125405440af834603ac078808703a601240348159026e087c0c1803f01e6051421b931d00e23e4c353899b201a3e2c846918322e201742d881e9105e047c88c4087843a068c02480af007e56bc07880f300d238d40b1859b0b5604dc0438b8d2fba0b2c08f841b086e3e4c2cf899b1ac502be110862f1c690126024821f015e02140788049002e2364075813104ae005411880d784865fa475040af810a068c078815b009223640988257002a06fc4ec83d68107074c500810713c501260ad80f301d655e407881a3000e08940e980830092278c44c81071401020e04280f301d655e40d1815b01e208940e98257007e01a400380830cda085c31b889903025f7405789ef191d02be2d595ed044a021412b8521015e154c08f80d70ad255aa06bc9ed0ad502be08f82cb14b6417c4c98569015a1b1c23e408381e603acabc815b044a00fc933887f2fb900fe01f8085000e03ac078813501ce21fc3be83af04ae04c4057815f01060892057c0c901e6021401f83af04ae04c407382f5000e03ac078813510fe1df408a811f275a01a40d1810b015e035c1d182e50096264c1d191750ae9035e36f800701ae14cc4c9856b2fd63aec54487692709035e36f98ad009611f2057d4f90382233a01fc00701d603c409a80e710fe1df408a811f075e4eb406480f300d2068c173825113c631d410981c1061a1d64181875f14861b7c10f821d0e7e4a8c01f85f508620dbc0578562807f03cc07382e718ea068c07880eb026a4eb41d78251061a0c0c0348213043a032436f81150382047c3ca84c10ebe56b4042800710fe1df45218759151e00fc4f185f701ae0a3c31096dd0a350a3e36f85530ad5035e0429107037a11f42b589ab1b7a1ddc1468a25051e3f7c81690330952014c1a980d720b511f68258f3d03d642ca186c2e7000e21fc3be830d0dca1674b898345157d039e1d78135019203ac07880f30346001c073825125d61e3c7f9849311320124497827f03263a821d7c13501d603c407981a304625ea493e8a190eb237a2073c08504ae04c407580f3075e039c11243af826a068c003821308fa2262073cc751042039a057c3cf23ca0ebc05745638dbe158a338cc5b062e3122337c1a1033e2cb2073c0eb01e64e0c07393008ca750ec08480eb01e2001c02692570efa016a319cd951b0256fc692462d87d610c2120c0070e51063e0c782408c4f1ecc84e4111822247d215cc18305710e2e2cc838a821b1bfc08640138042004a00ec01b003906ee0dd89be83b31d140ec4387869e0e1a310c6790501186619b89c08483090454f42c384d60b0a2f7c00712f9178e1d18a228593001c164438b8b4a0e2a2edc2850e09042e380810a837f06fc9a245d7807228f2134c08504d1172636e8aca858309ac16045c587ce365a1b6c36d09de0e6a2e0c6470a8616fe82997fe8b6f0964c8545b3a77a00f4c1f84f71b3a1d122d7c6471bc51686102875a8a6f0894246938c80e314dc03882248b1f150c7ab458d8332067456b4585943e08922b8c9bb1bb515a631986371295159e3e08a808ac762b40304555ae96277a299c6091ce1149ea1886668a4b315cbd38b708a3702dc5848c8b32a232321acc35931c9000e34880028a33382c88890188a2b02145a444df8b32169437144db833a0ce442a87f5268622e45f1406faa9a01bc0ca4471ad0e31f438f431b89e601a447642fb8f62641c527425b8ea6096c18d82fa88af1e1c3404427ab2a17b422b43d98d6246321e2c1ad0f8e624c122861d26824b2c1bdc9e31d410bbe16b85da84ab1e0c9bd416186ba10da0aece4f20ee3b82058c08502ba0aac17680b112be057466480f305da047ca1b811b022a021434a81611862002c70c86511cce19542048fd882bb047c4af815d0d2a095432a865304a20dcc6188b7314d10956098815c82c300e432a8b4c82bb257c6648014827f1a149b2937881f727442618ba681cf1e3c3ca879d2a362722065d98d274902660ae8224810f039cb7840619e5e40fc0fc922a8077))) (q (ReplayFast.packedGroup 6 0x545e98d272886214441e80851696213498782db016e54ac0ea94d1109e237c42288551002123c19187ab155e00fcb268cf10ea6260ca49869f04c64c640dd403f8926114c6cc82d702da363400b801517a6349ca218851107a54ac0ea88551096021424783231696065c5558d93106e50d4bd3830d05f601ec5194017a16205b46c684531b32124c16b87ab010a2d2c00a8bd3032e36543418541099e00fc6ab81593362478435d801704b20bb4678907f0e1905b624984531b3202145a5816d1b2a1a0c6ab84ed092a0bb49824495802a2f4c0b68d950a82114c6cc849305ae4adc693416d88a6366424987ab002a2f4c0428b4b035e42c4693848f0646510c428884d107a4c3c6ff82d702da048c16d8897142602da249ccc7092605ec67881ad05c6114c6cc801517a642c412292eb1b2a1e3c8f09301098a133c8908d8c8927123c00a8bd31a4e331c0428b4b032e124c6788f15267d124ea21885510024e42247c01517a6349ca2188550fea02145a585210a82152429a8d950052364c40294b91aae03dc6c1447d848a02da229c4533126349a229d8371b2a0054a4b8bd2888714fc2534433802a2f4ca848d94884f0bec6c943af96964d0c6c1438f8ef61e14344438b8162257c10d430d81ae5e9c27e948884bf005462240b184be02c47b6425f92be33243f3420399621bd469641258df6528207ed3bf118e1fcc0cf934303f65842001c699000501fe1069028807700ec1e740298716342412f8d3f14e6021459f8055033a04946ba87bd005209246bb860113f635bca8c837d142a52946bc84c5099a35c403f8341147221440e58873102e62241dc8203197a03f4ab8407f8596110ca4b805e8053097c69f8055016e00a405088b9098a13342f0807f1ae20b2cc978cbc824b0e2c6848085167e097c69f81af306e35e409282570b161314274838f0dda35c2092c125197a021459f838b1a12097c69f9837061a06746bc8dcb10aa1fd407b8d6f0c06015442988e7109a21143db8a39039606bc03482490cf602e48148d7712ca2864102821f041a5f1c09183af283233a2092c085167e0e2c684825f1a7e60dc186819d1af2372c42a87f501ee35bc301805510a2205c10188f70f6e28e40e581af00d229cc09281cd098a134405b98ed1ae240a46bb861d0c2a087c07e983f075e55c48b94305860a27521c5c25f1a7e093c1288245167e35dc05b801500be065c3d6987084bf097c684838b1aea1ebc1288245016e021459f8d75033e35dca4c80152a12017a1c5c25f29c6342212fc085167e29c419b819d084e35e41868dcb109a211412f944100d206bc2798d771f6e095c02f95bf1ade19ec05c9437063611541c5851107e2011c96c8205041a524c674442b802a04ca213d83704bf35d4a4b801500bd043e9c3935b0f7e043c12f89d4808f08e450c8046857b060415e40b1802a02c408f98ed0caa157a211c1ed1d71106e0ef8045084d10263e1897e87d302e44f843afa86229f21d3d8370c390e4eb4393010f1e1bf42154375841a4cfa1b7c11f26450d4e0cc85291bdd0c3616f8d7886074c3c53f822e85cb003c00c81d7125d0b4627482b12cf90ade25a98c92ae90a3e15281a684db565448042478a9a160a120ce97232908860948753074d086e1eb8217935e5f72109cda304f908461428b8e821b0dc4086979a83a713ac3a241c58e6637541f441c189da120a0dfce8903ee07d474d41a781ba005407c41a38a9225e20b2c9111f89058ed11937882b71534c6c4159a9a2210c4ba413b83f607cc1594135a07a3a948df41338b1e270a098caa52709042e0cb807b0b5d03c616f85ff12760d043c3990081d74d04535842281af510cb4a9434815f083c24740a985c609b204cc45b332d024e45387f5095e05c40b380c48123198c41488e726661684be0404fa66e013a043d78b0ce1020e285919280b70f2404583ce807700ec1e5404f9d324a647a04049b1624e1c5ca403f899e48249c08974802b01a40d1808501e603c4075803f0092624c128804f002e5e1c30e8015048a4bac1e286df04461e4427c89c529f6016c0d381631716020c099804d0482352a02dc61d02b6278c587404f810e001c07580f100b6061402781a300920944c498bd7012e0604bee8b0f023e024430e408780b6013c0248251312600fc112926732762c3a02dc049048a03cc02d81830132016c09b815b007e03cc024804f0e2253ec128989300d23a2cc9d8c8f0151020e14584530e61016e01f80f30092013c38894fb312601a443f89e113e61b7c145851e809f012401f80eb01e203cc0d1815f044a091402790230106086a027c5a303c20b9c528994e809300fc07580f101e601a40d180850092013c0af805b01ae021c05798db046656bc12b8e35227e058c15b859b0b56048409b95ed2c1213dc1458453015a15840498bcf0b5a265c2c38164815f02140438017034603cc07880eb007e013c02d80d70132060c08b810724d227641e74087810e04c405740d7830a08c441385a913c502be043805b009e057c024803f01e601a40d18249015e38d489f85a30b5604840f095ed32ed02be0af8224810f013c02d80eb01e203cc03481a3010a1a2c0438257046602640c18117020e663408489d90b32137cc70864d140d021e4b980f1009e016c0af8049010a) (q (ReplayFast.packedGroup 6 0x381c328831e89d7137c11243b7832e06745cd43ab876e3c4c1d58f2a89c758bc13a44df81621a541eb44db800e4b4a266c0b12fb912d654d82ac81230214048441b960e317c02a8b0709b6313a14fd519083500860108011053d12be1ae827481a31bbc06841e983d23b2a254d03d201212563b4903e8927478c24891ec891f0d7498e85c30b7a037c914447f8d8e547a23ecd7d229111a661a8e8288a7180444f4449af6a1a12219c6a10c4d040e2ab868880e301c408144278482269c014441d9ee61bf406f95448207040c017920c872f0e5c0db43e38c8e16fa1a7d18b0ed24882020c6230bba0d3c2dd880900820d3c94187cd08d25b941f142af94be0aba1e0c64724490bfe01e81a684eb0b6c1df830d04ea0bfc08d80150bd200f452089b485ff0b8c178935b0492475a13ac2db077e0c3400182ff061a02c47a287691285022e1df8379061a42944a18003054a022c00a80ed22ea0bc417683c1083a09d4c76842684eb0214058803d04ae08941188274884f41fc91b441da14a250ca1b923732161ac449643bf94d20c3458780b1077e2a6c15593bd023e097c1e791a131b610721dfc42701620efa213c0610162109c3b49228884f018405881f90ed240f2186c3d7063e0c341ecc3110ed20d4a1dfcf2d1cd63bda1d7d42d24510d4e1eb80df06050cd686a81f91d990c7ecc89118862337048a5430d8ba21a541c54303a07e3cbc0fa914c85ff169c81f42f5856a0d0c1a28db485b70bd416d91bf12be02c4894901903d207dc84a896f23790bd680c82db237e02c48948695060d0b6e782901905b6470406f81f923790b6e3b4916a851f00e414742d5a82253fc9df40cf819e26ca0dfc1bf1d190b361068ad2839b2fa40e68c38858b5fcc8ac42a78c8e14f49fe429f841e1ada14dccad00ce609a09cc0a10e7a1014181884c81f333041698d1e81bf037c00380030b9e2914514872d0e4203e42f489af15660924aee8c3281f3000cbee40e78dde0a7a06fc0df000e0a6a06fc7210e5a184c3058015000e000c0e285cf01be4ef41e480e70c6a0b5436c879708924c6c546807281cf4ef41e49837002a157c9a08007146a55bc83680e681bf184c3058085000607149a082a7043a0224c498257058a173c0038015007260dc98d8a7701f22e344c087970cf6037c19a81390d723bfc1ec42c58b9e001c30587210072022440a81c5000629ac4af98370e5a005414282ff055218d433a86f9058a18ec934916d128e11fc39d86b10ede42842a542a792be001c153858505fd0a9e042872d12be07140018a6b306e184c00a8a77054e06b41228db313024f244fc42a784ae08dc24640038e6a245c1558002853f242c6eb8dca80071cd42e782a70b9e094439a82f5020e32843048007191e000a14dc5cf1baa3724001861684c706740cc8aec83ab19840ea425d8146198497e943e838b1ccc6e48dd5000e000c0e2425ba5ea10020eac7b30d11071e3cc80df0b3d011600c8045028627ca05ad325016905660d78614812300540488cef3126349400b8bd132e2213442281c7191604a4a9e825b04b205620e3d8931a4a005c0488cef16922f44cb88855100204a488d819d029a2f440488cef3126349400b8b4932e22134422953d04b21d4c88d819d038e4a9c35d94d4838f01d45e8809119de624c692801732e2213442285a1292505669ca8cc482ab0964188409182aa13dc00b9893000e024405b815905e24d04a86816d8eba4d420acc01731262d240aa8091016e03245e88d25033a322c18f941d10aa1fd40b680a31b0205649bc8029284a11546c883d301ad05660aa8b493126005c04880b702da028c6c081251b1634940ce80c917a2322c18f941d10a220f441c8159198a0b34a9581bb839601fa0b6cd25033a005c0648bd119160c7ca0e8855111a1fd4428883d1072031c0ac8cc5059a1dc43198d812c320df449f81f32a56362a0accc8b063e13dc1d18aa3154e1c2c9ca82eb04b20b6414d9145053e071c0fc84e30d86503c72a88a8812334943dd80c917a22d249dc944328b6214c03a809082ab355400b98931a4a1eec5a4819d04ba18044fd8055016e360403f81cb14720b641698c8b32e6331201fd87108f9005e01f98931b3200fc00b8de10dbe091400b8c8d007e06b416e815505ce45320aac0b7002a2f4c00b8c8d064a05546638835039a33c40a089e3212505566c9803f002a05542ac9893002a2f4c29a8017191a0c946f086df2345055601f815529c6355a0aac3a3306e005c6f086df0c3a1f8c915403f802e32340428b4b002a2f4c0cb8d27063e0b6419c88550fea00fc0ac8d5701ee360c24781bb02da00a4c1b94b902a905660428b4b002a2f4c0cb8d27002e323418f82d90672215446481591b2a07541a98d9283ab05640428b4b002a2f4c0cb803f1a4e005c646831f05b20ce442a87f5075e36543de83bf0052509445c80b6837702145a5801517a6065c6938017191a0c7c16c833910aa23242194159807e02145a5801517a6065c6938017191a0c7c16c848f02b205b60cb90df067100fe6938017191a0b64247803f256e365201fc0851a4e123c5a580551aae00545e98197002e323418f82d90672215401f807b02b300a49ea88050f8215340aacde1084d00fe4008154802f124c0b68d8d0202114c6cc82d7002e) (ReplayFast.packedGroup 6 0x420c1624195869a4f2c30f414f81620894036c2330356095c1708343068a28442f6806c829b137c4fa41479a922cbc6a08d3f099617c2070c19f076e01a468040cf819e60dc0709893019d03860d98d02819f005c6b68015176a033c68180e11ad213545ef939681c3033c0248015176a033c681814f1a8e06646b687b7002e03842a68bdf2a6e3592070c0cf002a2ed4070801717be151c88f40cf802a2ed406780171ada00545da8d6909aa051c0a68c6b0d8e27f4177414d9ada0b740a3c015176a033c6b680170d8e00545da8d6909aa066c96896e713fa5a0c3738c6b19ce381c65c40e181c20b2c00b808505da0bc459d8d031ada06746e58855109e232446f8015176a1ffc6b4814717be151c363850b05f6339cb268d6481c30654635832501c103a63568f2681c3005c635814501624c6c08f80e100ea08940a6803d04a609040748a5b1e16125c3bb92b114d103a69b980e9066262b43bb425381c201d4058822501be094c11997ea84a70cc436f414d8236005c63589b5046a0cc46b686cd0dbe464a070cc6b010a046c058814d04da463c81880df04ae3dc4112836301c105366358145010a2cec0cb811b26360b2c2378a2708da025410e84ad030a0c246738129029a4c1c427833904a6340a136ce8f03f23d32129c2f305ce2b1a020c0410fc9093e0ce844881c308d410680e083931044014418d850a002207cc0f905ae0b7c65540bf8a9a52f2030cd05176e0c8c88c403384ea137c136803309be018481e82912011018610e826d04ea19fc01b8061031a435c18185a7017e047c312912d08060e94324418d80c208740c6876904ea0d741578942831b09d401b835d0392137c129867f0ed2463486385b50c4a4a7c3244061849e0924136827506ba072426f9191244a48b41888061023e063414c91c929c10abe8968a6e817f092413681c9017e489c18192030b4e06ac0338421330a2532127c4df04da093c7a28943092a093c4a184df1e8a09b43b485a6852309b424a4033806612a2127c4df05220a941274291817e092413685e91ed60782136c0df017d072626f8521017e037c04140bf817e40ec8c781c905260a64146914924564414aed8b0e8393072426f8225017e48a486a903b04a619fc13a803725360ffc017840d00ce49ec91141c9817e40ec10e81c8849f0f6418f4083855e020a087c075094d02fe124810f039209b41ff85f7049e043c05f867f04ea0cd458783bf006e1894aca96350c9109b6127810f017e17dc26f82530cfe09b413a81f9066a0d7401b8625002a192421d92ec84db17dc271912d161d093e10e810f039300cc13a418787564792087c4df021e07440c3957b04e9061e13a85f72012043c0e88ead005a02fc33f83b50c92164c302876907ae1c2c0c3903e821f043c13a85f706ba5aca087cead0bee0efc05f821d1fc6189426f82530cfe0b6c01886491ad616d421e40bf89be40f426f942c80c347acaca8f4480670d7412484df03a200cc03080df1e5e651405f9785076656543d29220817f0ae47528359060501861eb803306ba07441b085cb09be018458783af2bb6187c432881314d20724cbe9104806700cc1eb835d006607441b084df075e104470b8a6880670d740198613021d00ce1ae84df03a2093c01980bf0822047c5e640bf80660e8c6d3835d09be02fcab88497092209b43b491eb179a0adc90b426da31629bcabb9188817f0d741278033017e0a644a140bf8492565408f85748067093c35d85cb03a200cc12484df0cfe09b41b48ea51c2e217c14888dd017e4d6c15a90ea817f3d1495a8359017d09b6127835d09be4b6c979826d03d630fa136c4df250a0ffc124826d035665fc4a6424f89be0744127841b08220c4220dce17063d093e124835d2fba565435d83a32d3a369c81381f5049d0e9691083a523d90d6605e85528573137c33f922d1e5e165486b4265acba3f8a127c51905b6137c33f92db1e5a3ab479782652ae2188c24884991e363c946fc8f28821f09243df80df04a6001c26f810f26b65f7416586913126389412792e308620bc44ed86a706b2154c20d424f821e4d6cbee80071c4a56bc275410f85d61bf430680df2fba093ca24801b145a5f74a24801901be1834127810f04d652bc275424fafba28a49ad87bf33b907467a98e9503ea07447d98f7701623ec43b48f8683a33a547a981f51882000c7bb41b3866e00545da8bdf28da35a20cac0151769053e19b8145029e35a45ef8778829f0cdc0a28bdf2e7e021459d807b28ae028c6a781af1ada066419b82df12e6372c05c88551002053c09181292a322864673926900fd053e0428b3b002e15140a7418f80f653a20a3c08504ae033e0a3818f019d051e6b2814700d22ed20a3cd6d049e2cec0a38195216231aa0cac1970ea21eac3678016831f093c59d807b12a2351a036c2b900da06520a3c1b30f92048c094812b19ce35943af80cf0692051c0c7861d2fd5033e0d987c90a36033c091812919ce1d7cad38349043a063c0e8851fb1261872067c24f1676005c28d8197216231ac0a687fd100223dc4879323306e13146b682dd019d146e1a4832505da31aa285c75313650b061608ac489fb197c46b42c7833e01ec29f80c502de053a024c2c705965f7465d82cb1efa001c02484fd0b9e0afc15644fd81e6))))) (q (q (q (ReplayFast.packedGroup 6 0xb4462a4297852e043e01d8c530b2600545b881970066316c003866101461ee426a853b2c92131c056837d127e315201dc03b000e164c0198c5b002a2dc4629834f18b214ec16a83d30f72028c21c801104ea0d740878430807700545b88c53069e316429d803318b6001c3308593032e028c3dc964906fa0b541638c4f00f6074401d85f72b0a420420182da869f0b1c629834f0dbe5b742799220869f4744163c03318b631340038593002a2dc40cb87ad13f50a5ec1b8c58800f3144003983708e20a5c00a8b70852f00cc14b9518800f0ff40038c51058e31542769811185d0b1e00a8b71059602b423880b9058e06bc2798c2f26822862163c0b90cf600cc62d859318b2164446088b1058e313c3f0845518ae0f4ca1a42c78066316c2c98c590b22231c3f988c3260e0b1a003cc5107fa02b4003834f18b21354629434f89ca31542658c52800f164c00a8b71032e0ff4056803318b6142c29b8c5909e6001c90f921d01be0d3a29bd5b92d721e1c638450b806617fc62d43fd815a31340198c5b0bfa314c36f96dd07f913e603d81d086bf0d7c13a42978b26316c285807b189e0df462c87b9052e14dc62880a30cc213e4b24453780ea0514257839c8a17316462d87b90b26150431944cf899e1bb461d8171043513e629d8c5289cf003c00c81af1251137e0198c9e82731eec09c4025804a07a20bec17d0aa9063e0cb818e89730c7428540e1833a0382238c03312e50566034815888db00542eb425184a240c220fc4df11dd103e25c804286db13dc1b6439d80864f22000c6f100010e4e18e899887170e8c32641918322369a15ec2bd0ad909fe3838470844712bc1e841578066055a10fc45512e5034619580d08437103c49140fb898603ea10bd89309f1010e4af80430cae137c058821a81f7274423680fa83b3257c26f853703b202c411182170086004432786570b5e1d043e1821f04fe54643c9800684ff076405882170086193c32b85af04461d043e1841e843f137c10f4223842e010c26f98930022195c4d7821f843e25ca10bc2170022087c25c841e843f087c8144217800e139ca1d84b90022137ca8c897283b300440ec867b09be624c4b941d9800e1cbc2b8402588ba0a42008c22312be137c0588011004a085c058838b12be069c00783932be60a5413f84e303b10e4e8e5839d0b4a59d213fc007071602c44af95f301ba15fc13f85e512b6163a13fc0b10ace163a012c0b104fd00461c5800705fe257c26f80b1034e004401280430cae61acae28775052a472c1c981d9135e58d2012c0b112be009413fc5cd07ad00961c5800701ba137c05884f5022e0f5c4d79981004a09fa1c5c95f0716163e26f85378c3a133605883d687170e2c27a8006897302c41a4438b81620e2c1a9c6bb06a50e2e26684df12be02c492b828b199207644b7963483b3001c26284df0c7a033c2c78c6909723182003c95f03b2137c30e81d90b9a137c4d7838b0162321410f902f000e1aa44b9441f89be25ca0ecc1d90717174c26f838a83b302c40ec4133b372620a021c1330162088c10f83d709be3ea447780430a6e107c31589d28267137c058813312be18dc82c87448c6f137c111821f11de02c429b83d68267137c4f580f301be02c42af81330b5918ce978816f094d0a7e934829e8927124c1d492bc84fb12bc1e6427b84f6531413e43fd8c3a48aa037c43100de0ff215dd615057627ca317c5091bf216acb0a926513e5189616e85ff0baa1e1c75946238cc25f1a236c19d05c104e6331813888130054236414f8b063374b0c8cd2810b02140a7406d810a01b20a3c085028d098e04282628177021405d4007800e10220b6c00702d9187e00391f88c2f021433740af810a02ba086c007021918560038ebc8b1b02142c64537810a14da238c00708e11556042855481f7021407d4507810a141a236c08508d91236042848c88f3001c23c4613800e497a0b2c00702c90aee00382ba8677001c19d41a5810a069214bc085052d18360038a968c13001c42c4605810a2c6a2fac085169917c60038f1e8bdb001c3be45e1810a3a9a21dc085087505e60428178803f021400f45dd810a4c522e8c0072661173e042926c8b97021456d45c3800e273a2dfc00714c916f6003875c8b77001c33945b5800e25ea261c085098516c604298448b5f001c49945a9810a567a2d3c0852c45168600388148b3f021449c459b810a24d22cac0851611164e0428b028b1f0214582458b810a2c022c3c085161500ae003802a8b0b021458c4583810a2c5a2b4c08515a9158e0428af08ac3021457b4557810a2bca2a9c08515f5152e0428b428a8b02145904533810a2d5a294c0851665146e0428b1c8a33021459b44eb810a2cba24cc085166112560428af48923021459c446f810a2cd221ec0851681106e0428ae4881b021459143d9810a2d121dfc08516a90ede0428b2a875f021458643ab810a2c4a1d2c08515d10d860428b3c86b3021457f4335810a2b5a18fc08516210c460428adc861302145764303810a2b62177c08515dd0b860428aea858b021456f42b9810a2c5215bc08516b10abe0428afc85230214592426d810a2ca212bc0851659094e0428ae68483021457141e9810a2c9a0d9c61d2c6906ae80181f922c9066675080df03323bbc0f48eb68333) (q (ReplayFast.packedGroup 6 0x4c8c0678069059600d4066801e806b017c05a8a9310a220e462f8d49025204ac6708d430b6e64b200fc0b500be033c275808f0f7637fa008c00f023e63b2007c033001e598c0d78069306e004409080eb26460414c1f85e319762dcc88c4011b06e003cb3181af307e11b40ba8011121216240ec928529be007cbc2957306ed0046008857f001e05d4236983f306e598c13a81d1006a18bc081850f0dbe076422680ab092607248f540ab83b21b7cc569945229a352416e8c5e806b11b413a8439001e05d4c1f98372cc606bc49b818503a200d436f81d9263a4bcca6f922d24063974941885b06d25e1452383768023003c0ba846d307e60dcb318011073609d405f92f30dbe537c916914d2f0a02ac16e8d48817f11b4007801102ea60fcc1b966300d20fdc4f9806b02fa0fe42d198b1191e10bcc569945048a007a007d663035e01a407a80ed001e13d408b80bf0afe053415d85a30b5618d4384815107ee27cc509834908e105462d186310be20fc4a1d82c0829b00cc0a8800f08da13d4c1f806903024b8cb3688bf029a09d40e883331f2a0ed43878bb700f60d820c0c151001e13d4c1f8349043e11f465f87550091054600784f5028f00cc30e40bf801e13d40d780bf2922187205fc147001e13d405f90b10091051ec1f96352cc60c4a05fc00f08da13d4c1f96631bd602fc9b185a50b3a186cb3190b1016a5f6c0a340bf801e11b4c1f8deb005201a402f8285036e0714858897114fa551c05f912f33ca144a05fc14b150e14aa007d43709ce03ac00797dd0492077a007c1af01ea24a4c1b806909ce03acc1f966326464f4c2f187910aba32ec007829b083e07940d780f512520d240108972816701fc4b9400f801e02ccace83cf307d02ce1e4983731da06cc05a814705be3522007d3d30f1e1e343c887c1017e003c1c6943702a264649488483031629ac0598d97185a1b820a8c0290a22112c1f9850910fe30b419d86df1eba2172007c00f073e16942cc80bf27a61f043c68373005237549b181c731e224dc28883f310fe30b42f1932910b9003e9e987a900d2017c6d781af016a003c00c81811252048c0a082cb14fa0d0442a880102a203362909436817f4f4c3e087c5035e02d405f83992c821664090837305960e2c0a340bfa86e4f4c3e087c50f221e3c3d4806900be36bc05a8521017e0b2c1a0885510020654039806900be36bc0d780cc832b02d4034805f1b5e4f4c3d481af0f1e1e443e287c1017e0b2c1a08855100214840ca83a1019b05d40668e6714f906562cc93c0819b1fbc0c040bfa73a4c0406680bf12e6008419d40cd936204149d240bf805238542d28dd5197e4d8c42e40b5817e60dc01480b51a1600ec67c8d1309a21bb430180cd19a202fc034805f1f061eacb5d84b8819b00ec67c80bf00d2017c05a8d0b019a34340ca95491a26180c37684d10f5600a47c1940519461c520cac0cd017e040e034855c819b00cc688803b19f202fc034805f1b5e2c7c4d698712c9a2fda01dc0bf032a344c05a8d0b0052132ca208d110bfe0c6c034805f0dda3e0c4d6871511ea237c25c8cd10ebe23cc987803a816b02fc27498ed019a09dc38380bf035e13a498182e3000e33e4c1b8d130c060b2c9a68b1f00aa005402f8daf1a221eccd1298711a0e2fdc05a81cb3296040c40c878711f63aca05ac07f016909de06680bf163e1394b608d0706fa065468994411a222ec4b0c4195b06e02fa066c0bf306e00a40668195059602fc654832b1a26135c3778cf92882139468888a31a0e17fc7cf866111ca238403288f71f06101a0cad663017d033665480bf09d2033400382cf1f924512066c0bf019a60dc68940cd819a02fc27482d7032a63b467c8603228a622c79c4195817e01a402f8daf163e51042728d11344a341a066c0bf163e0154b318cf905960bc4a2084e51a2634446838f9f0bfe033205fc033163e343c163819f1a221ee405f857d118222140ca8d070cc25864bea837d0bee09dc1e74195832a09de16384f7069e344a0cac015058e100c68981251a16343c58f8d110f72067c05f857d118a20f414b8bf7032a0bc4175800719520404159419580be0a5c5fb847b25260f4c2018d131a1e2c7c1638d110f72067c05f857d118e239c4619307074628ac51785b304fa17dc308860b2b721a141c7865d0cbe141468683f11f4a09dc34e93910c8618cc668819511ae0834865447b858e100c68981251a160a5c5fb8d0f163e34443dc819f017e15f446288a506fa518c6549889002a00a402f853b0c6608cc03a848c88071c2c1a7c0bf1a222c7c68785ff1f0661ea05fc47b098a0b1c6888b1f1a1e02fc68380a304ea0d741e883c90bee0df497f40bf858e02fc68742b38dea0b3cba382b303763342163c01519f22c7c13b80550abe3ca214bc22708e102fe09280be821f08c423840bf9a16131c014403b82822c7cb26830f292a2fda003c007052e02b2003c0070b2600cc62d834f06fa586444388b3021e316401d82c718a600542658c55017e14941fed3d508b61e3cc7940bf98a600545b880070b2600cc62d834f06fa586444388df021e316425c8c3d007606bc2658c550ebe050444b964d000e164c0198c5b069e0df4b0c888511c2043c62c843917ba02ec4c380bf189d0d3e14b810f18b200ec62980ad0996) (ReplayFast.packedGroup 6 0x21c064838c81a70d4406983e5124a4a0c3ed885b100e11941b540d388d6216c1b5846308c24f0a060c539002d004e09a80d3000e004c06b8e508027001c2c3819d09be004c63b85c11915004e2c38135000e067426f87bb01a639441698c373112072c0608be701ae0cfc42a87f5002607ec9a18c81284a005409c4013826a001c2c3819d09be1eec0698e5101ae0cfc42988e700261a2209ccb7f000e161c26f87bb193226340958dfe81af3d240648bce802704d409c88450b0e137c06980071ca20b4c61b9889039603045f3939504b21bf416587850cc232040b18175041a004c13c817f02ca035c7a4824e82cb02e42e4816506e218441e840d781a604d40038e510b0e137c1698c373112072c0608be70cc232040b18b7f0172196c63480552886214442a88170fea07fc06193a310164a0c72e80d70fc232620bfc4f709de4d9a0bacb7f188e0c646dd41638b0e137c0698135000e39441698c373112072c0608be70dfa0b2c17286128273161c26f80d3000e39441698c373112072c0608be7020e06743dd884d11c25074344866119023d241f4910881831eec33180c1123207ec3fc4135b126137c2c3813501a602b41228be70cc6028431388eb11c21fd49878b4e826b161c0cb801516fd034e26f858702fe010c27c8007033a034c72b8f2d03f240f2069c17f09f211c40ba858709be09d4021848f02fe13e400380d30746141c02987bb1d4a0da442d928b026a10140e88163250104d626f827501a60e8c75290090086161c0bf84f9000e04e41ae8135041a2f3a283c9cd1d5a120e2088ea481a705fc26f858718d2141c30084f9000e11c400a87bb033a27344a780d316fe28e403a8c810f0a072c241807f040a545c62344f989be161c12282f305ce13e45f3450798d201542c344f9986e61f405644eba29e177a0bfc58709be05fc00382fd10a6239c27580ad0f66141c2ff87d925c23e7c5f38c8130fe15aa0bfc4df09d602b43d9801516fe141c2c381ad2fa6324c37685ff0a16131408b871d191623f447d884b11ce0754970838f19022f9c29780b9193205fca1284f918ed142e27580ad09be161c9658c3730fa09145f344eb84ea0d74275850798d2161c02a8ee489d7161c00a8b7f09be0e8cc49800728fa2ada268d837015913361228562894b0224316449389ea4c8a241c0b1044911f613384b0845f06a469d8617002a2eaca84854111864c1c117939119bd08beb2682bb180a095c0d48d3b002a2eaca898d28835308bc66f82bb04ae0c3c68981a902162eaa0d4c2bb061e5d8c6898d290a8604dc2a781a932b24892187c2bb2972347c330825700d22eac0cb87ad0146153440294c91a0908be11781410ebe153428e83d308fa0c3a117c2bb1a2605043af82572c9a301433180a1130e2384987822f040a0c3a23ec257057608141068c05266620ac987888d11c250444c38d1f297202d2132c6630efd05f63858667312605f209ac2db026a3a9413243a792be13341d3804288f71154238446f81ea24a2229c5ff019d11369a0816d2a19023ea8c8470806700cc04740b3806602ca0a7c033029d01b6019806c819f00cc067442f8066114a131c03304c5073601981cc874f00cc1d340178066005a048c0330121021e0198086883f00cc283421580660852209c0331abd102e0199812880f00cc5a84403806624821fcc033135d0fde019861887e700cc87a43f180663f0a1b1c03306c5064e0198192877f00ccc9d43b78066622a1dac0330b610ebe0198b96873f00cc506439b80664df21ccc0330f950e360198b80871700cc67b43778066300a1b9c03317d10d3e0198c82867700cc68e433380660efa198c033076d0c4e01983ae861300cc18442c780662ea2160c03319290af60198cb2857700cc69e42b7806634e215ac03319b90ace0198d10855f00cc69a429b806630aa13dc033056d09de01982ae84d300cc613425580662da2124c0331b41090e0198ccc843f00cc69741ed80662f6a0e4c0331825071e0198c78836f00cc64d41b38ed2463a0cac03304a9062e019833083030ad413d417d973202b20bac0330c8e327a0b1c0a1013a596a0acc28d220d05462e885c30b561292098cebb0ed24e144f48130829b146c162851912d211ba090c3a508ba094a00fc01f082504165e48b9f1796265c5e341038a7e058a066c09f018d02fe77b81f9231d02ee00a8ba68157325c07d408fac9a25ca042c2410a961d444b04071a4ae5d24121406b80d602ea027c40b16a500d6019851e803f013c0fd8dea80231024007895f25c60044007801f0812257cace802f03f2371a00fc00f081256749e08599035e510401e895f00d23aec52080851369004620481d1035e003ca20895f08121a3401e8069002256749e096ad0b323ad40f68ec9148226d4036848c8023102c78d400f806a007c008800f023e02c49e98791307e15d461892e302b2192a01ac01f001e047c0d79837286e60fc2ba8c310bce62c4b0a82bc803f60fc007811f2646003c008801f081201a45b98034803f00440078115023e06bc03482ed307e09a401a801f31da622a01ac0b11c91007e32880b11cce01c2008c00f023e01a40089837003e0bb4c45983f1afa463c6188fd8803f60dca6f801f306e0044007811f307e1b7c30e8a1a803f003cc1b8011023e))) (q (ReplayFast.packedGroup 6 0x3fc23384b2803713cc023895f002202d4bcc827506ba006c1888545052219841e885f701be49e404188eb0a9a212c0f494050819006e00880b504ea0d74023895f2f321eb41d18095173e065c00d83c701be020c2a68d192b5a34543a8812b00ae1b3c752401b802202d413a835d12be4e7403983d10036037c041854d0902345431490a4812b09d41ae83c906fa02942fb83d0808f257c00880b52f32011c04a98371a6e095c68f8bab0ea2065c051853504ea533c1ae83d3086201d4a118e32814b1984b0c92fb24f102560ad830e808f004405a804701a2091c3c6854d12be0254a7c8113072202941f783ed08f2043418540d183d206a468c40a592be1534123842d0f1a0dc43064095808e004405a80950352103418f86c70bfe1eb400880b505ae1bbc38b88fd111a2014168854d06fa58640f4409595763462023c011016a5e6404a8b9f014a011c1fe97a6808f32ac377870b01f217fc3d688b511ee011c38b40a5812a004405a9799173e14d409592a908b64f94458890509f634544c784b9153a334a04ac6610ea213ec2ff895f002202d4bcc87ad0352167c188859b03421a04321863f02f222d445b88bb1162212c459889d1116212448280d1063e53e4954837d027a1ba43758597103e05ac04a83d30c72111cb1c80a50412524c3598582812b10c404a8089081a09fc23f82e30b9d05ae22d853506ba1034363849c827b19840b5813d0652155c54e858282f3004405a979906221d442ff870b0f5a5e9c22d92a9063e05e419586ef07ba0ec4245840c83431d4447588e710960f7cbd381a1063d06a62ff81d511d62234b0c837d05a102b622e84cb114222c4bd8850106fa0f4c22840478d8e3452008c01107fe0c6a011c2c7173e02b45d240138c2216d40119472802313cc00981090022011c2849436808f0ac4c794013802660dc0d4401187fe00449d24013840206bc279806912be004c9ea94370f2211c413a80b908aa0d74c758511008e104c25b906503a207ac20881c680271ecc2ff8471045a191c2a4868511c6237ccf8964d0b06004c669422d8f6617fc5d18b9f17421bb47cf84cb040b1b1cbb3420180d20b1c2a4833100f6065c00b9837045e1eac363839300660ad20f7c41104e9073627481090982554c72686ff0a9a4db2056c0ad0b71071e1d38f2c836f0bc400341a38712023a0c7c56f08e1036605c867b01b21822038d02900e105ce156828b000d03de31d85d91f4901ae225806a81ab1bb4265834a8183068c475890f283502b629888ea810f15049c8403f841a38b2009c18f26ca3e7a003c01300d2004c04380072646124c36f803f2dba13cc0a383f1245500fe0098087000e4c8c24980ad02e6005c5bc87b309e6065c631803f002d021e00984d1018203dc0b9819d00261c2c06a80870582005c1c684e52dba151c1919443069e0bec42a81b70fea063c55d81c6810f03543db80c102e60674043973501e1021e0f780f702e6004c191944310aa213c429888d11be239c043802918e6271c4e58547136611fc34384e525ce07343c2874d0e9e0e3c321807701464fd2043d443109e237c42a884b0646004c07b84f327aa20143c7854d010e11fcbd3998f190d021e0b9944310a6239c42788df06461c2c00986df01ee322464896dd13661394910838f010e31fa0f7c0c101ee05cc009947d03de2dec2728b7683df05cc0ce894481ab1bb438580c101aa005c1c684cb1ca25c5a06ac0c101ee05cc00981ef05fa214442a88f7100207c45bc80d528fa00a440285210a9a294c64441f18dda132c8c241ef8e1639420e6c173033a0d3c1f18c6e8343116c95440f781ee068472840f7802660dc0b9819d066e004c056814707e2372c034885110aa205c3fa81cd00aa03dc10081cb08e207bc5bb8323231d07be03f8667231d07363d880ad02e6067406798ad01e105ce0b981a1b06e004a0b9c1a102e653bc00941a1815a0c4c2c581a10866158a0d0c24502e7001c05680c10b1a1654b6e800706261eb407840c180d2004e06080130b29021e26285f70e2612240b94013834211c40d080c1016e00540f780a1010e198c00987b9039a20ac475891925be175434481f303e22db405682e91dc907be009819f010e1ee4a4c9508839b004c46495090399068612281a0839b03045bc41a1800e03040d0801516f10686a4b801282ff4d4406f843481fb1d4c07e996f33e24c9c98c86eb0dd2235a07ec8450f7265bc3a9953d33e20e0418e93271f2e4d3c35184fc8183005406081ef000e004c0e68087066a4f3c0bf8b5b03424cbc466885705fa394446088b102fa0834b2686b316fa665c5bd80fd175e11745bb837d255a13fa0f7c17f018200541228b5a82ff004c29c817e839b14e4009417f818205fc00a833482ff021ca798012818305fc0568013292e0302066c051019905fe009819b010e14ec99788c711ce05fc4cb8627099a001a0bfc01309aa021c2ff81758d8e61ea0b2c07b0c65058e37782d70bfe327209cc4ed302104d603d8442810f004c09a80ad0626021c003824506e6028400a838d0f6a067c02185412a12129c46088c700ea4c3c3f980c7044a0c4c1b980a1040a08b40e681ef03d60b9c7fc4135810e0306c498006810f021c0568013136e02b424f84d5002d021e009808701825202043c3370646) (q (ReplayFast.packedGroup 6 0x197c60080b911fa229c3fa884b019a14bc69994250076191403d8093018a117c0b8847c8173003402e801d1a7634940478d2d0dda1eac2ff80b8820b1bb43d585ff0409035637687ab0bfe346c1028f9e81731b1c38a408f80ba003469d826d003a0044276808f11ca23ac47b888d02c632c4c0894f91726346a047c01100ba003469d801d1f3e068c68d405d803a1ee4008808f045e295452c82570c2e34a469b8523277e2304a4c88851162301406a8107020a34c4935845d098e337c255837d00ba347c05c929313e20f4c2808baa80bb117429193bf118e1fcc06688c1116222149a1952f05aa0f54029805d0ea214bc281812d2b6d041612b84ed027253e45c98d1e81ab0074008808f1a521ee412b822f1a6e148c9df88c1110a23144528cb506560354698810909da040c68f86612c320df4260875107f5040e0d1801081ab131c126408f803a17fc06a840d09aa040c097808f118a231c47b88e709aa1b1c32384572389040e29d80ff802a0c42047c01d016a023c2a28661081a13542ff8486811f103426a8011011e068c238837d052250940f480250a462ab206ac01d0bfe035405a801501fe2e842a0950904ca584446080b71a2a22c422a942507a650d469140ff8bfe03f626a817481ab14f406a40f9802a2e8206ac3ff033e00742ff932f27fa231c32286410fe603340f7801d0bfe4ff40cf80d50a6e135410a40d5803a1ee4008800d05ba001c07980d509aa18cc5d040d58bfe61ec16b87b90c6617fcadd865f2c22067c1d1810512c62e845c286bf0272099c2678ba2816709d420881d0815b191c342409f833e040a00ec01d01030054163401d802e003415d87ab056e004400e80070102087c04f839f341631b415a8977055d027e10f801706621354b6a88c511ee07c2040c011001a0adc15d87ab003a001c29d833109aa5b5446088b1110a2114276808105960e7cb4396d322424acc09c94f925520ad4113825906760df422d9021014611042228785047e04d47d34081802213b415d800d056e0cc426a819f228a0b8cb4182bc803b14ec19884d52daa231447b889d033e0b74366960b09361c6410f845b0dce63ca008c403028e00340088081000e027c3d582dd003a0adc05d8d01002a130c02a89fb1a3602b40e5994b1032205c47d88e50c4902b600680b30632463a00ec09f0022067c040800705ba100c00e819f05ba136406d96d5118a5c6400b401d803a033a04fcd05080600440408007001a34ec0cf82bb0f7227ec02a8015045e34dc15d87b9033e29545d586d733260e1493995c127fa230c04f80790f0a4c1c28287d5064a51a2040c0110806003400a80fb010234ec15d822f14aa34145d587b930e227ec69b86d700aa301468f9993070a49ccae093fd050619ec05c88c5013e027403c878510e665b428283d30faa0f8422c846325060df442d890707710206006801501f6004420180811a023a7406780490a6d020600687ab002a03ec008840300aa02b415b8ba730e2300406a837d01f20b8c1ba8cdb2de60adc02a83bb10de21dc43a8873108a228440d87f711f623949bc80c701865f1c342838f02e21e1c64e84b11a5a4accb438259039636ec11f808103fd03e61be800d056e100c65896f32cf6058a06ac00d015a005407d80110f560adc068c9fb1a3661c4a8c8c00815b004402a8147142a13641be96d5118a21ccb1796d8812b02841ab401d9d3a14da008c25700220054198800d04da146c26c80fb2d72231446088c3118e23dc98388df11ce058c545831f0aae0dd42c1831106621ee42cf85dd0b9603f2008c2570a3600341368331000e0b7400a80fb01b500360068011003a01a404a860100aa10341888547306e051c12b84d70d8e02b4148880311fa23d4453884b11be035425c81e90066160a056c6c7035e13a408498b7141e491204ad837001a003c0068403028e33ec0348b9b0a8e00443d6851b01c20ffc04a8cff0ea204ac36782751d4a40ea04ac54d244501de197820d159d0076c1b801c808f191c09f401d801a100c0a38f2a803766542384011801a033c00882b306be005a008c011055e1534198800d019e01540349549058e051c20180170a8e3cfa008c017306e14b427d8331001a033c02a82bb08061eac36384d70022087c1cd95510dda06e2008c14709d23ce2006c00d066200441578751002e01a49ea9837058e1ea43c7878d0576065c09586cf000e007400d821e803b0b1c3a884cb0a5e3e6445a83af114a381c12682bc803701a416384f3002e0abc19884e5269a0cec22d97892f4e2af445b88b1057a20a4482989b09720ddc48a82b48023004455d80b4801b004405a87ad00361394a5c800d00d24f5427998370f1e007469b8d2b174a17fc36386ed09961c5447a88df097233640238e070dbe4882023c29f195e01fc50e8bfe803b2014290983700d2003400d84e50f5a00745d18bab0dda132c22e85ff0d8e1aba00ec751002202d400d84e529720034034983727aa1e44023801d0f5a065c09586cf000e11c422a83eb1859011e3d6829103d2095c18886ed099602b42ff86c7226100362068011016a006ca5c84e5074601a440298371742257c51d8a371a42348c694827508e2023c0cb86ed091e0d9422a837d10ca0f4c210943503a222d445b807700f222943f980cd001a) (ReplayFast.packedGroup 6 0x67c3d780cf0afa52645fa88c3260e2e6c043964d199d00ee006802d00020044198851b0c0200ec07d83112faa02ec3318661016a03042ab403b819203cc2c180071f0a1032016c04f01fe11c400e805100a600040cf804f005a0e8c0088015058e258cc41821b118a230c0b8809d014622944418b9f284a049401d8d9f1746191c4a997bf08d2105420b87870cba197c2fd807501a612ca027c001005a013c2a087af0c65013e0a280bb016a11c4a128092805b11c40008011002a13dc02e802d0a7a01ec16386472f7e17dc111402d80021ebc006801501f6007402e857d118e239c01684fb016a509405982c7009e2e7a059c001016602e6d05964d056902ce00a80b5284a00043d7800d01f615f44619307003a01742a080ab2c2259349c88cd28157004427b85f703f6451417583cf24d2259a02ec00d01f6000419883110bba02ec05a942500b9024e00680fb00020cc418885dd00bb1514330940700ba5702027c19f0cc25404a0385b90d7a013a00ec001001a024c0558471003a00543d7947900860b1c5cf9425017101d647882670f9e1b047b0401d88e200043d780ab28f2067c049857d118a231c43987f311ce031c061809b00ea02cc5cd82c7173e1804a90867b077a02b41be801d016902ce05580010f5e067c2be88c70fe6030c03a80c5001a010c05a80b31e59031600680ab00021ebc0cf857d118e1fcc0618075008615440b082748157024c1888471026e02ac04b8551276502ae006800101560cc402180b98076191c79640ab8662146c30080ab016a191c29e97be81570cc404b855101560314bea4093812602ec05c80b4818b1984060d4250a8902ee19881450002528c01985ca817300040498995118e239c198800d098611c4a1285450cc2501c4c2805d881a0cc42fc8643044e167c02e80a5ac9a160a02ed32713fa017434b4093801a130c00084710f5e027c05a94790a8215f446387f3018e05bc0a2942504565934c16405d8d82235a01fc65b2b760cec33d8376803b00341ae8011008636b468a8431086e58d428799af01be274c35a4001801a09b40008d01056e007426180110f5a61c460089fb1a36015430080910a8e029401f84c91a5a24fc1be805d0126336c24b9391288a0ee201fc00d0022007400082b71a021804136805509861eb44fd8d1b30e23004052803f0086249a052cd01312a131413684c3056e0eec437887710e622843fb88e5018e49e40b88787096213bc696403f807e0074006801104da000468080910a8e130c15b87ad13f6346cc388c010cf6015430081450d76029426285c70e6e1c8c3a580b906fa0eec43888df269e5dd403f82c324d102e600e800d04da000468084c3056e1eb406840a58d760074006826d0002340415b84c30f5a61c460089fb1a365464049c01d001a004413680011a02024415b84c30f5a61c460089fb1a36051402e8cdb2eea04a43a996de80bb083403f86b3226d00fe006801101220074261826d0002340415b87ad13f6346cc388c010c02015402380b5028a001c7a4896d0da6336c114807f0b8a34ca000c00d007e00740088001000e0bc415b87ad04da346c27b866101220174052927906fa23ac470893f0176212c9878d2d0406292ca0283811a66593466d405d85e209b426182b7008617dc02e837d2c324fdc719888f03e601d441693f1180215bc750405d8bee13dc13e4001802213dc01f801d001a024c02e8cb1059e000202ec09300ba0074192800d007e346c261826d00221bf405c9301020e4e7405d85f703f607dc3a293430d761fc441c82a081771bf498081cb28be096415b87ad0cc209b4021825d24f20f4c470930f108a4fc4a9e8c0119b609f40b68279002502e637e8d2d056e1eb468d866104da45149809341020e4e7413e85f70c22182c12e80a524f20f4c25188eb02a2212cbd38d328127017400e8325001a00fc68d84c3056e09b40088093216e4acc1be8259014a58649fb85f703f607e444481d310721aec14e409389420174008800d04da0adc00e8325011e00fc68d83a30e1632c41678ee5228a1384456893f10c20df493484af014a57d4710405d850a003415b87ad007e346c00e84c304da004416582eb0002665c49f845b25860df4b0c888708e222ccbd38d33059a02444b68cda800332c4195826d056e0c9404787ad1a36028c33084c3149a29246968203020208840008cdb00ba024c420883f107a22340bb88e705f204ac093988f0d121d3c32193f48127040419582b70f5a346c330955d29a204ec600825907060b34334405d82020cac1368d1b01460adc330934332aa1fc43f68c01107a0bdc032820d02aa534201fc011001a017406b8007007e0072047c7ad0c8e1524060403f856e1eb409284c3012225b43698cdb045234cc01f83e7321100fe0a282b704da00ec2af94cb007e300202ec01d001a0adc136801109ee0bc49a085bb01da03d4304803b2996042c6008cdb02fe543200ec00d01750046006805d04da00440cb80ba8023003402e80bb001a017469d87ab003a17fc692826d0022023c26293890126346c7cf88e511d623dc446961906fa53e4ba08ccb0dce1b1c38b4093801a01746928d3b011e040c9c4408f80ba003400e8d3b0bfe3494524826d00220e8c0478d2d0dda035421c81050baa466c313838f0cba)))) (q (q (ReplayFast.packedGroup 6 0x12e02584e90c064872025c001059601a41d189a52b6a24342e58253041a61941979519048100fe1d1800e8077131422a943708322dba016c0110746051c02a9663000211c4301806905be00b4ada890d0b9e172c106964d060209cc242841b0242454a016d66310a223dc2ef81cf07b10046008802300020b7ca5a80110046005407d847100020b7c6e583a3028e00ec01683330fb2135c28a402d841a000407d82df1b9621543fa80432bf600b201dc0010c065eb48c740258c0600ea011c025000e008c00a80110c0600fc02585170336036c00b404b848a012c12a80950611012e06d8169033e15a4331966f30a613ac18181cb338a094a01fc3a30022180c00a8025000e051c8c78847064a0b82012c023002a004430180430746051c17687ab22c63bac02a8025098a09148c7804b007e0ccc2a986630eca0c741ee858502f60eaa025c56906121da4077403f8336036c0c48016804b0bb41e2402385960e8c0a383d68023005400880230c0200fa011c0250046004426283a30096042401d804f041a1acc25f8e4d09761e743818070809f5f9455a403b8746051c8c74025848a008e0088015004a008c124829b04f607b402a81970142031c3f988c72935008e012860100461ee4269803b05de2dac0cf9870807700ecae04025804a00fe12484d3002d009601187b90ae61504177987116d5008e2d38c290a662f6433181970f5a5322008c3a3028e00440118601002a009401f80230c02013cae0819b0aee1e1432d8663103a2304463835911621fcc02a805126f204cc1be8c15013611646d683d311f23092027c0230c020e8c0a385a70a6601540cb80c70fe221cc1de83bb06ba0df4b1a403fa31e008c0128149007e169c299876d27f100fe29d97d50077198c05b402585de2dacca88bd88047092414d827b014201540cf80c70fe6231c0e1401180220924122800106b6394416997bb002a090c0f68375062a0e2a008c3a3004a089c0a3802300220b2c1228ea100020b4c72882d9002a18040e5803b199614cc5ec933f00aa33d455a99710892503c42888550f0a205c3fa951703fe4cb4016403b8396000430083a3028e5ae4bdd88c5118e205c3f988e7305600ec15c933f0c0900ee02a802d03fe4cb476840238746051c11984770045009612280010c2e06742994023828e09141198237046a1804000801b06b633d418b918e8023180401182450021008e3dd834106b6181c42885331b0e205c02a93e1205100361838ee2800300ec07c800100460044006819f007654e446088b12f4e116c01299971a4100960008023002200740068025033e00eca9c88c1116250d41e997a7110a128cb0c847b1a2900ee0008023002200740068025033e1ebc2698523098e4efc46094991162005401d8b9b19fa0264bd3403b8a464efc4619307118222c444284c7033e1ebc262803b17462ff4095805d0ea21b3c66b800705e2113201dd997127e049422d837d2c325e9c5cf402589f6067c3d783f3002e134c26380cf043e665c49f812508b60df419d857b0146230425e812b010100360008023033e0074008800d055e005c2698539098e033c10f893f024a0df419d80a32f0619ac1bb801501720b1a006c015001a0004011819f0f5e007400880251182230ca4c8885260e00ec263803f00ea021c0298b9f009e2e8a029c4c7004a230c98388c1110a017403c8052810f3464695804f809e586203cc4c7004a2304442819f0f5e52642628079127e0df4b0c964d17f101e668b9619023262e203ac00d016a068c695942517f9017629c819f2721014e0a78cd7009f0df449f403f8a72134c0cf8cff17362fd4b269391199d00ee01288c70fe62304442819f293202d42628d231742150401d8cfb00aa18044fd80c7007e345404d87e08077150405b8d23016a509468a961902325842012d3bf2a1214e45d0400d8002003402183ff0a7a00542af83c08047007400080230522131c20640238022000400e802303d2009428d87af001a1034092893f0a8a0df401d80b5017603fa01dc3310cc214e40f483ff002a03ec188932f2c92230405388850aae10fc7d3932701490096269840c804703fc3a884fb06620004008802532d9007600a801d001a156400087af01f62efc2bc8011009e008c157949917fe00eca8c82af06fa014490d84f719fd014602a95208077007400a82af009e00043d7800d01f62efc68c89fb28f258440558cfe8047013c00087af001a005407d801d177e15e446388e70fe623044588885002201441638963174201d41e9805d00462e7ca979479311e5844b0c83db00a600ea03ac4ff08b61174ccb8ba280bb03ec2bc82c7293211545af40518ea2013c00087af001a005407d801d177e15e446387f31186237c98388c11162221400894352f4e0f4c22d99970736526403a94050ee6118c51f8bfd000e014468b805d2722335a02ed97300b901d6006801501f600043d7801d177e15e402788c111625e9c008845b332e0e6ca4c94350ab2231c3f980b700ea015467d84f7243501d61e9934308aa345202ec20d26b90146a9794792c2258641ed8079070d013e00087af001a005407d801d177e15e446088b1002207a418897a7004b116c206999700490106b7b827480770104ac8402d80aa030a00ec001003a00b401d801500aa) (q (ReplayFast.packedGroup 6 0x17e023847104ee0154067805f29c609a202fc01904ee005412a807b0f6a14fc319404780be0064023827704d21ed404f801504a9011e02f85ff003200540318553008e2d9a031c0150032018c035c569033614fc99788c711ce02b2031c2a70031017e02f80070d9211c43e4870b003201a41ff806304ee095403d86df004a0dfc0d28e9e80c7017c00c81d9000e1b2438586470dbe48b202fd0b108e101365f9831d16cd00b6003802505010066238801500320bb4173804d023e4c6c01681df132500b623880150032062c00882ed000e013401694e305ce02dc98d81df00be0c94bf5405f96ce13545b5402d96c2017c0164061864a2d9a02fc4531819013600c811f0032062c0c9847105ce0bb4372825126b6037c2578007068a18840268797079202dc7858d89036218a2026c0190316064c23882e705da1b9400380df095e3c2c310804d04a2538c9ad83bf068a005402f87a70792023431480b680bf12bc20583c9089e00241ce401988e206b4207804d07ae12bc02f9893028e0184237930500321294039406188e20f5cc498193028e037c27680b7095e00749b1839680bf11c402983d73126037c00381930bb50176c49847080a700949654051802a2d9a026c471312601346088c15016e07242ff80fd0ac1013623887c9009a4f54603404d88e2124c0084013895e004c27b83c8802700541e1817f312611c406f895f00960144bee804d0ade49a401c826f095a019c009405188e2257c031856f0a4e2b0a025c0df02e501066168006807b0bb4003402981be010c041400f804a003c00e8029095e00e42148089079603b45668b0e805300a400784f3084a0092014c00f091a003c27980150ab2007408f804f08e23a84012802902f605043af8e2b068e278a014c01d023e013cad7800f09e6010c020401d801e257c06f83790746009414284f3002a157c1ff82db1d4a12a2007c00f023e0074008802908e200f406f872706c600542af85590066010c0128da305ca3de42b78039011202a201ec015005211c4007801d023e157c2ac942509c6495c7504029801e00740088565042d007600e8035019e047c0078521004a131400a811d01ea03b4c49855f0ab24bac3c8824500522ecc217918f063a33940bd814106f500a606780290a520d8416285ff317212642f687e08053033c0148d59298e3032014c0cf0bfe4ff40d9987a803b003c2628471003a033c3dd8521004a131400a8a130ab227ccb2681230ca229e49ba8dff0921003e27a8029004a131400880cf002a047c85882d1001e11c400e854d2a3201241da814d01c20184363871a8053047c014403b82625faa014c34908e215fc2c0801509d2003c2a68076804b009401d84f5005215fc9ea84e9028e50ec03e403b800e047c01d8039034e43c201dc051009600f400a931b023e010c2578025007616642d185eb0be6179c26d80531b560db2029c5a5000e3bcc2ed4051809600f400a837f008612bc01284ed09ee0144218844b00d643e412283991551014608f95e500c5012e01e801526360dfc012805109da012c22595ab0741014601e801506fe0094025844b2b56633a025c03d004a061408f80150052001c53d8d5d1afe0a2a01ec0150052157c014811d002a289c4f98043095e10c428885588053005498d8015007a010c2578025023e00a41e1804b086e4a1402f81d114d2052c2d6404b802a0dfc08f803d0086001c0258026805300541bf811f007a010c2578007009611b4942802880970cb40254029802a00f4003805f005201446a2853b064a4632028c4af004a00442779893212255cc97c404b895a43c201ec4f303b212bc01e8437001d00f627a86df023e018a012c025095e0f2c06f811f052a001a012c11f000e009401e948d05fe0a2a012c11d022e047c00a804b004a17a40288146804b012c08f8015004a13d4029805d00c700e40d3817280bb010c2b7931b03ce1f0c238405389ea010c08f801526360dfc391995b03ca4e5403195dd0072295c52089f2804b1b7c0298015023e001cc5680251c8a0a4c192840720a9014e0259635023a045c08f80150bd20044028ca410e724c6cc508d8f0609012e025807d028e0d8cc4496748097047c003807d007f037c145403b9b565d22012c1ab1dc90046008803b33860e8c01d8011001e0734b3180b1021213a40d78147004a283c1718a6924d204c2012c03b0022598c27483a3028e00949e2825f2ebd009601d8025002201a4ce183948077012c1d1803b08e2051c01f804f84663a82025c03b08e2009400880690746051c025820d211e29a2025c11f0746051c1978186807f0cbc271403b80220dbc1a48010804b004401283a32162001c30181470d921b7c915402d864a463a012c0250746051c008802d0c06463c00082df08e200ec3db83270c0601a41908007007e172c1ba964d06060e9437787510096059c0278717076223cc330883b048206eca92404f8d8e1782025c6ef00020b7c3db832714725f0c07381cb109a1dac3b4807f00ca1984042403f85be1edc0ce80f10ed2395a012c0010646009201dc0010f6e180c034803a805b00043db8603002201a4016803b84c60b7c1a0885111ee073c00b402d800211c430180110746051c01682cb00aa00fc02584d7075a00ec21e86230cc2181c47581692d41) (ReplayFast.packedGroup 6 0x43bc36982a2804f088c006801a80470c84000401f800a40447f08261200d006e08f80070556006c036803a8037001c155803b000e0bb400382f1000e12bc00282ab0bb200442388239044a005415282cb05c61024076887f24d2022400d81432a320f341da86510a1a015a00dcd7b0bde076c7bd4009a01200161d380050056006c01f8008801b0a140124009800a00ac00d8008800b00ac00d804b005a00ac00293bd001a37b4405928b1c8a3a8403980270046003c236802b0b5a01cc750959514ea00b400293bd001a37b440887e9006e391400d81bf044a007ccb490151d4a0ea47904027800a006c113856f0466091401c815f0876009c2d482c900b229f401783f5040e4372011c0231d4100b6015801b02e500ae08f802b000a1022015c4af005a001c178800701e6001c112806d002200d40c9814700060894036800505da046c08a80f501da11c4500802b04620834088815326c24a5c5418a7d084d00d675d84f109065fea016c00500360a140128409044a00d4001802d0e9207ac4188233031e4b2c9ad4035800a02fc016828d050a102400d8015006a0914c4982e700e100d605f82850a4e11c2002c3ff003600141d1803502e6037c03a82851d4a12bc0064035809e0ffc02284af000a0e8c02882851d4a000c01a82e3023e49a402d4035806a1c943b48bd480a3011404b801b000e013c001802d0e9207ac08d88310bd229045134045800a0e8c1ff801b00a205cc06f8061008a0a14031406180a20c32011c02308e101460308051044a001417680f508e2107c11a820f0b42046c06c806f10fd0186028822500da022a028c0070036013c001802d0e9207ac01288310bd215bc0f092cb031d013e25793ab000b006c002835302e5011600d8007001301140304005800a0bc400283ff050a00447528274800b013c02882f3000e087400d847100ce001405f8ef7000607ac418823900110146027821d0022006c0a380bf000a001c365806a809f0ffc00d806900ee0a140b98225096a037c027800d08e20144752407780d201d600d800702e6018406f80459c8a01cc0fa804480474d040d6802280e707dc0fc8ee480d30ffc112806900e612bc17882851d4a01b40a397fa80e7006c0038073000609440168749031e07ac418407380d201cc112818b048a0834ab180be80e7001c0348225028e01cc122820d002a082c05f407388e2001c0a3806b00360b9c05f828d00e301c403984231db901ce00d81eb03f241ca038cef303c101ae01680be80d3004417880678036001c257802500ce000c78587490766296a033c0251861018677b82931dc9011614690e4805b006c14c815880474b2c4f1401b895e006c003804501be008c01681470326019c11981950bd2005410885db2b4e123401c8833019602242ad81b50cc900b600d80450046624c0338061008a008c00d81d90ade08cc00380df005a004c0bf803903222d1c10893410431019e00d804503b2001c03380bd051e0892033c15d05320662030c78303020cf42de83f880370a9402280df050a008c0308245142600549a0806700be0e8c0098193042600cc106950d327e12343cb801b0bd2628406585a90d6215641ff83971352144a02fc0df00be051a033c04500460184122800104d603ac0348013077e010c00a8227073201ac11d823303ae0afc2b78c2d0f4e02240338a91084a10ac22a84fb04b6427a035c15d246e255a034c04301ea051cc4484750ade02240338425085610048c689dd19d5018602280df0046284c07a811d022e27cc030814706c6017427782130eae083419789d3047609c2030c04501be007414283a303820e5ca7082da80bb051c39c9889047608cc23a824b00b9017e0bf81912a1a084a022c045000e008c1228001064202fa022c2a507ad008e022802308e2009402f818b03264b2cb3a405f808a008c23882f5000e5fac0748a8880a3624c008404580460bb423840359e1e07ac84c4023802a008a016c4c5038a00b2011c02308e200d4c49819300a659d201ac0250d260f12011c47106920a14154804500c20874011803526b6624c1d181931b46285c8698051072e5382011c061007211c4142834900be624c01181ad030617d41ff80639d4a0032030c04508e2103c11280e500be4d6c77681990ed2057202fc04508e206b41bd404585520a142388349081e05ec02f8045259600a60078028808b0874137817b055203742ec8107259606b423692eb137a1e3c3c68791185a3de40ee80451f4a0fb407b405f88e2103c11295af00be624c1df92671d162ae202fc471081e4c7470592af1022218c4ff8011001a1b54b30405d937a089202ac19300260d8a028ce39263e3afa026c3392b6a098a024c0110091011e1228019808e006402687af0a7a01741ac801502ca2daa026c47131260064023847105360d64614806900c22daa023c01900be011c2ff82a70032005403540478e16011c026801109290136023855329c611c2023c04700aa0134028805f0bfe0064238806916c2191c2798685259623945ae88f70dde0b5c8588eb3000d013600c805f08e20134030c08f21620c94003404d8032017c0268063000e0514030808e80c711c400c804300be0ffc17686470a9210948af404d828a017c00c847105960b7416b800706922fbc047817b0099))) (q (ReplayFast.packedGroup 5 0x5400280030022051c00483c50692003c00585ac8013051c000804900c201441918406800b02c400d8003028e0bac128801500e20004193870b01be0d8c0ab84af05964c7431080770e923c2c1a683b30062033c87f95b50f7600bc01a80370ec61b0c369884d0c8e18fc1aa81bd06ce216c72a88090de60192001c02701be0024001802700aa001402985da8013000c0138055000a0d240148005000606b497580590c3e4b2c7f98074800b00140018001004a0c8402840058006009c06f817300b2019c00f8013095e0a5c03980050786007408e81170382022c03d80410c2a00ec4d4400580060a5c01380130002037c0b9801f002a12bc004805b007e28240028ac305be33ca004c00302e6009c00f8015002612bc0118057004e000c009802b0011008e4d48a170009007e013800312be037c028804f0ed2012a001c01f3126007c01180270006064c17380150dca00f410e803900f20b240f1403d804e12bc4af803d0046007c1a1800d03260b9c3728047022a00541df82250106642c1448436807b008c01383bf004e257c0018409003e011c11280bd001a0d0c00a81150106642c991855b036a1caa011c03d003f0054013895f00460114026805d043a1024044829700fa00e400186110c1612bc1d1811b00fe01ac3a48f0b0c1e01a4018808f129616fc00f405d808a0a5c4af80870011013602280270046182c4af818f14820632022c1b7004701140118008808b009c0c98297009a009c00184af12be0e8c08a811b00ce016408f807301161854020839101c6001432c80090ed20112026c4af0396013427980632d0101360138001059617dc07d83f7302a0132013c95f004d006602f8018800f006402e800680a70a14029408f850a05f2046c56f003100860108018811702bc00c408780320a142934085803211d40034083844e1a3a02bd9ff000d0016002805681031094003407f850a069a03ed029003101ee00286d080f30a1498d4077850a59d203acda3000d01ce0038a13003101c61db800680df543400c406d800a5a2a035c285136901a611e801880cf03b4003406385c6001a030c0051ffd016e119801880b303d40034051800a3fd2027c0052001013600281fc809700148014045800a40f201fc20d003100ee0eb8018806f00147f34035800a404a017c005202100b6002900c80570a1c000402780360f5a012c2d90001006e00d802505e6004200dc005004a0bcc013801b050a1b7cc56903e804b005400d8285004a00ac2578c308057009c00d8285059600acc1b8005050a2dcc16598ad054620e40008851009900ae0008b73000a013442888390016) (q (ReplayFast.packedGroup 3 0x2c00380050006000400a90ff05b20142005c007001a004a003c00f01be17dc00a80093126004407d84af00b2019c0028003052e0d8c08781730016131408e811709ba27cc00e80070eae01ec4e98091002e196cbea400b8016004e257806c801f003c0054011b06e0022005c0110012624c02c8005002600a4002801101be01640049893002605cc00180150016010c14b817f268200640379889010a1944046802d01120202009c29701be06bc27a841d1252321427398a100410046004989300b200540028003052e00440058a690ca216b4019873a802306bc27a87c112526694273880f0041003e25784728013) (ReplayFast.packedGroup 0 0x93126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39018 : (runProg 6 (evenMask 217) (s39018,get4 s39018 0) p39018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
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
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h62 h68 h74 h76 h82 h84 h86 h88 h94 h104 h106 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7236 u82 82),(R u1 Z3 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4458,(R (R Z7801 u40 40) u104 104),(R (R u20 Z995 20) u24 24)⟩,⟨Z1929,Z5460,Z1929,Z1929⟩,⟨(R u20 Z2666 20),(R Z6222 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z272 u22 22),Z3670,Z7341,(R Z272 u22 22)⟩,⟨Z1286,Z4610,Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z5562,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u40 40),Z6663,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z3866,(R (R Z7613 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1490,Z4813,Z1490,Z1490⟩,⟨Z2317,Z5713,Z2317,Z2317⟩,⟨(R u127 Z3057 127),(R Z6839 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4178,(R Z7707 u94 94),(R u79 Z746 79)⟩,⟨Z1786,Z5112,Z1786,Z1786⟩,⟨Z2493,(R Z5819 u106 106),Z2493,Z2493⟩,⟨(R u63 Z3235 63),Z6981,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7254 u82 82),(R u65 Z28 65)⟩,⟨(R u86 Z1112 86),Z4504,(R (R Z7826 u40 40) u104 104),(R u86 Z1112 86)⟩,⟨Z1959,(R Z5491 u106 106),Z1959,Z1959⟩,⟨(R u49 Z2701 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3716,Z7373,(R u15 Z308 15)⟩,⟨(R Z1313 u10 10),(R Z4656 u106 106),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2189,Z5582,Z2189,Z2189⟩,⟨(R u49 Z2920 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z3927,(R Z7640 u94 94),(R u76 (R Z616 u68 68) 76)⟩,⟨(R u62 Z1513 62),Z4851,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2348,(R Z5732 u106 106),Z2348,Z2348⟩,⟨Z3099,(R Z6860 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z768 15),(R Z4342 u106 106),(R Z7728 u94 94),(R u15 Z768 15)⟩,⟨Z1817,(R Z5141 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2529 113),Z5869,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R Z7278 u82 82),(R u1 Z92 1)⟩,⟨Z1174,Z4530,Z7844,Z1174⟩,⟨(R Z1999 u40 40),Z5523,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2756,(R (R Z6542 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R Z375 u40 40),Z3758,(R (R Z7416 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1388,Z4694,Z1388,Z1388⟩,⟨Z2240,Z5630,Z2240,Z2240⟩,⟨(R u62 Z2971 62),(R (R (R Z6772 u40 40) u68 68) u104 104),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u79 Z660 79),Z4018,Z7665,(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z4876 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u62 Z2364 62),Z5755,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3119,(R Z6879 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4380,(R (R Z7753 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1847,Z5161,Z1847,Z1847⟩,⟨(R u49 Z2546 49),(R Z6014 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),Z7031,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3637,Z7301,(R u65 Z221 65)⟩,⟨Z1242,Z4568,Z1242,Z1242⟩,⟨Z2089,Z5543,Z2089,Z2089⟩,⟨(R u63 Z2814 63),(R (R Z6632 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R Z7567 u94 94),(R u65 Z446 65)⟩,⟨Z1421,Z4759,Z1421,Z1421⟩,⟨(R Z2267 u12 12),Z5663,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3015 u106 106),(R (R Z6818 u68 68) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u74 Z715 74),Z4142,Z7684,(R u74 Z715 74)⟩,⟨Z1729,Z5092,Z1729,Z1729⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5777,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3175 u126 126),Z6920,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z965 u84 84),Z4422,(R (R Z7769 u40 40) u104 104),(R Z965 u84 84)⟩,⟨Z1894,Z5422,Z1894,Z1894⟩,⟨(R u49 Z2610 49),(R Z6186 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,(R (R Z7191 u82 82) u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),Z4476,Z7813,(R Z1046 u22 22)⟩,⟨Z1933,(R Z5466 u106 106),Z1933,Z1933⟩,⟨Z2679,Z6256,Z2679,Z2679⟩⟩,⟨⟨(R u86 Z283 86),Z3683,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u86 Z283 86)⟩,⟨Z1290,(R Z4622 u106 106),Z1290,Z1290⟩,⟨Z2138,(R Z5567 u106 106),Z2138,Z2138⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6714 u68 68) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3875,Z7622,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1494 u94 94),(R Z4819 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2326,(R Z5718 u106 106),Z2326,Z2326⟩,⟨Z3068,(R Z6843 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z750 79),Z4314,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z750 79)⟩,⟨Z1796,(R Z5120 u106 106),Z1796,Z1796⟩,⟨(R Z2504 u104 104),(R Z5838 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3244 63),(R Z6987 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7260 u82 82),(R u65 Z32 65)⟩,⟨Z1141,Z4516,(R (R Z7830 u40 40) u104 104),Z1141⟩,⟨Z1969,Z5504,Z1969,Z1969⟩,⟨(R u113 Z2727 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3725,(R (R Z7380 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u74 Z1324 74),(R Z4660 u106 106),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2209,Z5599,Z2209,Z2209⟩,⟨(R u113 Z2943 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3978,(R (R Z7645 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4855,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2352,(R Z5736 u106 106),Z2352,Z2352⟩,⟨Z3106,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z788 79),Z4350,(R (R Z7734 u40 40) u104 104),(R u79 Z788 79)⟩,⟨Z1822,Z5145,Z1822,Z1822⟩,⟨(R u113 Z2533 113),(R Z5979 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R (R Z7016 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R Z7284 u82 82),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4537,Z7849,(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2015,Z5529,Z2015,Z2015⟩,⟨(R Z2776 u22 22),Z6548,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3762,(R (R Z7446 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,Z4704,Z1393,Z1393⟩,⟨Z2244,(R Z5636 u106 106),Z2244,Z2244⟩,⟨(R u62 Z2978 62),(R Z6777 u68 68),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨Z687,Z4028,(R (R Z7670 u40 40) u104 104),Z687⟩,⟨(R Z1655 u94 94),(R Z4885 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2368 62),Z5759,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3123,(R Z6901 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R Z889 u22 22),Z4386,Z7757,(R Z889 u22 22)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5168,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2550 49),(R Z6026 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),Z7035,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3644,(R Z7321 u94 94),(R u65 Z232 65)⟩,⟨Z1260,Z4580,Z1260,Z1260⟩,⟨Z2099,Z5547,Z2099,Z2099⟩,⟨(R u63 Z2823 63),(R (R Z6639 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R Z7578 u94 94),(R u65 Z452 65)⟩,⟨Z1427,Z4763,Z1427,Z1427⟩,⟨(R u76 Z2275 76),(R Z5673 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3019 63),(R Z6825 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4150,(R Z7689 u94 94),(R u15 Z728 15)⟩,⟨Z1735,Z5099,Z1735,Z1735⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5783,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u62 Z3195 62),(R (R Z6925 u40 40) u104 104),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R u20 Z972 20),Z4432,(R (R Z7779 u40 40) u104 104),(R u20 Z972 20)⟩,⟨Z1900,Z5428,Z1900,Z1900⟩,⟨(R u113 Z2624 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R (R Z7246 u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),Z4484,(R (R Z7818 u40 40) u104 104),(R u86 Z1053 86)⟩,⟨Z1943,Z5477,Z1943,Z1943⟩,⟨Z2687,Z6311,Z2687,Z2687⟩⟩,⟨⟨(R u86 Z289 86),Z3697,(R Z7351 u94 94),(R u86 Z289 86)⟩,⟨Z1297,Z4634,Z1297,Z1297⟩,⟨Z2144,Z5572,Z2144,Z2144⟩,⟨(R u88 Z2892 88),(R Z6721 u68 68),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z556 79),Z3879,Z7629,(R u79 Z556 79)⟩,⟨Z1499,Z4827,Z1499,Z1499⟩,⟨Z2330,Z5722,Z2330,Z2330⟩,⟨Z3087,(R Z6847 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z754 79),Z4326,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z754 79)⟩,⟨Z1800,Z5129,Z1800,Z1800⟩,⟨(R u49 Z2511 49),(R Z5843 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6991 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R Z7270 u82 82),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z4520,Z7835,(R Z1154 u24 24)⟩,⟨(R Z1973 u104 104),Z5511,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2738 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3733,Z7389,(R u79 Z340 79)⟩,⟨Z1364,(R Z4664 u106 106),Z1364,Z1364⟩,⟨Z2214,Z5604,Z2214,Z2214⟩,⟨(R u113 Z2953 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3998,Z7649,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4860,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u62 Z2356 62),Z5741,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3110,(R Z6869 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z793 79),Z4358,Z7744,(R u79 Z793 79)⟩,⟨Z1832,Z5152,Z1832,Z1832⟩,⟨(R u113 Z2537 113),(R Z5991 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7020 u40 40) u104 104),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3616,(R Z7289 u82 82),(R u20 Z147 20)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4542,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2024 u104 104),Z5534,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2791,Z6568,Z2791,Z2791⟩⟩,⟨⟨Z406,Z3767,(R (R Z7469 u40 40) u104 104),Z406⟩,⟨Z1398,Z4716,Z1398,Z1398⟩,⟨Z2250,Z5654,Z2250,Z2250⟩,⟨(R u62 Z2983 62),(R Z6790 u68 68),(R u62 Z2983 62),(R u62 Z2983 62)⟩⟩,⟨⟨(R Z694 u10 10),Z4042,Z7674,(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4892,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2383,(R Z5768 u106 106),Z2383,Z2383⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z6909 u82 82),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u20 Z924 20),(R Z4396 u106 106),Z7761,(R u20 Z924 20)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5174 u106 106),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2570 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R (R Z7177 u82 82) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3653,Z7328,(R u65 Z239 65)⟩,⟨Z1267,(R Z4594 u106 106),Z1267,Z1267⟩,⟨Z2107,(R Z5552 u106 106),Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R (R Z6644 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3854,(R Z7587 u94 94),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u76 Z1436 76),Z4799,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2285,(R Z5690 u106 106),Z2285,Z2285⟩,⟨(R u63 Z3031 63),(R (R Z6829 u68 68) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4160,(R Z7693 u94 94),(R u15 Z735 15)⟩,⟨Z1751,Z5104,Z1751,Z1751⟩,⟨Z2454,(R Z5796 u106 106),Z2454,Z2454⟩,⟨(R u62 Z3199 62),(R Z6960 u94 94),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u20 Z979 20),Z4440,Z7788,(R u20 Z979 20)⟩,⟨Z1911,(R Z5447 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R Z6203 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R Z7224 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z24 65)⟩,⟨Z1063,Z4494,(R (R Z7822 u40 40) u104 104),Z1063⟩,⟨Z1955,Z5486,Z1955,Z1955⟩,⟨(R Z2696 u84 84),(R Z6406 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z295,Z3704,Z7360,Z295⟩,⟨Z1306,Z4642,Z1306,Z1306⟩,⟨Z2153,Z5577,Z2153,Z2153⟩,⟨(R u88 Z2903 88),(R Z6727 u68 68),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 Z601 76),Z3883,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u76 Z601 76)⟩,⟨Z1506,Z4845,Z1506,Z1506⟩,⟨Z2343,Z5727,Z2343,Z2343⟩,⟨Z3094,(R Z6855 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z761 15),Z4336,(R Z7723 u94 94),(R u15 Z761 15)⟩,⟨Z1812,Z5136,Z1812,Z1812⟩,⟨(R u113 Z2525 113),(R Z5850 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6997,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3566,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 Z1161 88),(R Z4526 u106 106),Z7839,(R u88 Z1161 88)⟩,⟨Z1977,Z5518,Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R Z6530 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7394,(R u79 Z346 79)⟩,⟨Z1375,Z4680,Z1375,Z1375⟩,⟨Z2229,Z5614,Z2229,Z2229⟩,⟨Z2961,(R Z6766 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z656 79),Z4007,Z7657,(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z4864,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u62 Z2360 62),Z5747,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3114,(R Z6875 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4370,(R (R Z7749 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1841 u40 40),Z5157,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2541,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z7026,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z194,Z3620,(R Z7296 u94 94),Z194⟩,⟨Z1235,Z4547,Z1235,Z1235⟩,⟨Z2029,Z5538,Z2029,Z2029⟩,⟨(R Z2800 u126 126),(R (R Z6603 u40 40) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3794,Z7479,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u20 Z1405 20),Z4755,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2259,Z5658,Z2259,Z2259⟩,⟨Z3006,(R Z6813 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z702 74),Z4134,Z7679,(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4901,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5772 u106 106),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3163 127),(R Z6915 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z961,Z4408,Z7765,Z961⟩,⟨Z1885,Z5188,Z1885,Z1885⟩,⟨(R Z2593 u82 82),(R Z6175 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3325,(R Z7183 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z258,Z3661,Z7333,Z258⟩,⟨Z1274,Z4600,Z1274,Z1274⟩,⟨Z2122,Z5556,Z2122,Z2122⟩,⟨(R u127 Z2850 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3861,Z7596,(R (R u74 Z510 74) u106 106)⟩,⟨Z1452,(R Z4806 u106 106),Z1452,Z1452⟩,⟨(R Z2289 u106 106),Z5708,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6834 u68 68) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4168,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),(R Z5108 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2477,(R Z5800 u106 106),Z2477,Z2477⟩,⟨(R u62 Z3203 62),Z6977,(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨(R u20 Z986 20),Z4450,(R (R Z7797 u40 40) u104 104),(R u20 Z986 20)⟩,⟨Z1920,Z5456,Z1920,Z1920⟩,⟨(R u20 Z2654 20),(R Z6210 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3451,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7237 u82 82),(R u1 Z4 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4470,(R (R Z7802 u40 40) u104 104),(R (R u20 Z996 20) u24 24)⟩,⟨Z1930,Z5461,Z1930,Z1930⟩,⟨(R u20 Z2667 20),(R Z6226 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z275,Z3672,Z7342,Z275⟩,⟨Z1287,Z4612,Z1287,Z1287⟩,⟨(R Z2133 u106 106),Z5563,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2881 u24 24),Z6672,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3868,(R (R Z7614 u40 40) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,Z4815,Z1491,Z1491⟩,⟨Z2318,Z5714,Z2318,Z2318⟩,⟨(R u127 Z3061 127),(R Z6840 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4180,(R Z7708 u94 94),(R u79 Z747 79)⟩,⟨Z1787,Z5113,Z1787,Z1787⟩,⟨(R Z2501 u104 104),(R Z5820 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3237 63),(R Z6982 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7255 u82 82),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4506,(R (R Z7827 u40 40) u104 104),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1960,(R Z5492 u106 106),Z1960,Z1960⟩,⟨(R u49 Z2706 49),Z6438,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3718,Z7375,(R u15 Z309 15)⟩,⟨(R Z1314 u10 10),(R Z4657 u106 106),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2191,Z5584,Z2191,Z2191⟩,⟨(R u49 Z2921 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z618,Z3930,(R Z7641 u94 94),Z618⟩,⟨(R u62 Z1516 62),(R Z4852 u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2349,(R Z5733 u106 106),Z2349,Z2349⟩,⟨Z3100,(R Z6861 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4343 u106 106),(R Z7729 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1818,Z5142,Z1818,Z1818⟩,⟨(R u113 Z2530 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7012,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R Z7279 u82 82),(R u1 Z104 1)⟩,⟨Z1181,Z4532,Z7845,Z1181⟩,⟨(R Z2001 u40 40),(R Z5525 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u62 Z2764 62),(R (R Z6543 u40 40) u104 104),(R u62 Z2764 62),(R u62 Z2764 62)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3759,(R (R Z7427 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,Z4696,Z1389,Z1389⟩,⟨Z2241,(R Z5633 u106 106),Z2241,Z2241⟩,⟨(R u62 Z2972 62),(R Z6774 u68 68),(R u62 Z2972 62),(R u62 Z2972 62)⟩⟩,⟨⟨Z669,(R Z4022 u106 106),(R (R Z7667 u40 40) u104 104),Z669⟩,⟨(R u88 Z1649 88),Z4878,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u62 Z2365 62),Z5756,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3120,(R Z6880 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4382,Z7754,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1852,Z5162,Z1852,Z1852⟩,⟨(R u49 Z2547 49),(R Z6018 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),Z7032,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3639,Z7303,(R u65 Z225 65)⟩,⟨Z1248,Z4572,Z1248,Z1248⟩,⟨Z2090,(R Z5544 u106 106),Z2090,Z2090⟩,⟨(R u63 Z2815 63),(R (R Z6634 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3827,(R (R Z7571 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u76 Z1423 76),Z4760,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2268 u12 12),(R Z5665 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6819 u68 68),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R Z721 u94 94),Z4145,Z7685,(R Z721 u94 94)⟩,⟨Z1730,Z5093,Z1730,Z1730⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5779,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u62 Z3182 62),(R Z6921 u94 94),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z966 u84 84),Z4424,(R (R Z7776 u40 40) u104 104),(R Z966 u84 84)⟩,⟨Z1896,Z5423,Z1896,Z1896⟩,⟨(R u113 Z2621 113),(R Z6188 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R (R Z7243 u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),Z4478,Z7814,(R Z1048 u22 22)⟩,⟨Z1934,Z5467,Z1934,Z1934⟩,⟨Z2681,(R (R Z6266 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u86 Z285 86),Z3684,(R Z7348 u94 94),(R u86 Z285 86)⟩,⟨Z1292,(R Z4624 u106 106),Z1292,Z1292⟩,⟨Z2139,(R Z5568 u106 106),Z2139,Z2139⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6715 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z550 79),Z3876,Z7623,(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),Z4822,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2327,Z5719,Z2327,Z2327⟩,⟨Z3071,(R Z6844 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z751 79),Z4318,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u79 Z751 79)⟩,⟨Z1797,Z5125,Z1797,Z1797⟩,⟨(R Z2505 u104 104),(R Z5839 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3247 63),(R Z6988 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z7262 u82 82),(R u65 Z34 65)⟩,⟨Z1142,Z4517,(R (R Z7831 u40 40) u104 104),Z1142⟩,⟨Z1970,Z5506,Z1970,Z1970⟩,⟨(R u113 Z2731 113),Z6482,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3726,(R (R Z7381 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u74 Z1330 74),(R Z4661 u106 106),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2210,Z5600,Z2210,Z2210⟩,⟨(R u113 Z2946 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3980,Z7646,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4856,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2353,Z5738,Z2353,Z2353⟩,⟨Z3107,(R (R (R Z6866 u40 40) u68 68) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4352,Z7736,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1826,Z5146,Z1826,Z1826⟩,⟨(R u113 Z2534 113),(R Z5982 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R (R Z7017 u40 40) u104 104),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7286 u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1217 88),Z4538,Z7850,(R u88 Z1217 88)⟩,⟨Z2016,Z5530,Z2016,Z2016⟩,⟨Z2782,Z6551,Z2782,Z2782⟩⟩,⟨⟨(R u88 Z382 88),Z3763,Z7448,(R u88 Z382 88)⟩,⟨Z1394,Z4710,Z1394,Z1394⟩,⟨Z2245,Z5648,Z2245,Z2245⟩,⟨Z2979,(R Z6778 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z691,Z4032,(R (R Z7671 u40 40) u104 104),Z691⟩,⟨Z1659,(R Z4886 u106 106),Z1659,Z1659⟩,⟨Z2370,(R Z5761 u106 106),Z2370,Z2370⟩,⟨Z3124,(R Z6905 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z917,Z4387,Z7758,Z917⟩,⟨(R (R Z1867 u68 68) u104 104),Z5170,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2551 49),(R Z6034 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3316 u126 126),Z7036,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3645,Z7322,(R u65 Z233 65)⟩,⟨Z1262,Z4584,Z1262,Z1262⟩,⟨Z2102,Z5548,Z2102,Z2102⟩,⟨(R u63 Z2826 63),(R (R Z6640 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3831,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u76 Z1430 76),Z4764,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2276,Z5676,Z2276,Z2276⟩,⟨(R u63 Z3023 63),(R Z6826 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4152,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u15 Z730 15)⟩,⟨Z1736,Z5100,Z1736,Z1736⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5784,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u62 Z3196 62),Z6928,(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R u20 Z973 20),Z4434,(R (R Z7780 u40 40) u104 104),(R u20 Z973 20)⟩,⟨Z1901,Z5429,Z1901,Z1901⟩,⟨(R u113 Z2632 113),(R Z6194 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z7221 u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R (R Z7247 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),(R Z4486 u106 106),(R (R Z7819 u40 40) u104 104),(R u86 Z1057 86)⟩,⟨Z1944,Z5478,Z1944,Z1944⟩,⟨Z2690,(R (R Z6323 u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u86 Z290 86),Z3699,(R Z7352 u94 94),(R u86 Z290 86)⟩,⟨Z1299,Z4636,Z1299,Z1299⟩,⟨Z2147,Z5573,Z2147,Z2147⟩,⟨Z2896,(R Z6723 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z557 79),Z3880,Z7630,(R u79 Z557 79)⟩,⟨Z1501,Z4834,Z1501,Z1501⟩,⟨Z2338,Z5723,Z2338,Z2338⟩,⟨Z3091,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z755 79),Z4328,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z755 79)⟩,⟨Z1801,(R Z5131 u106 106),Z1801,Z1801⟩,⟨(R u49 Z2514 49),(R Z5844 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z6993,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R Z7271 u82 82),(R u1 Z41 1)⟩,⟨(R u88 Z1156 88),Z4522,Z7836,(R u88 Z1156 88)⟩,⟨(R Z1974 u104 104),Z5512,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2739 113),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3735,Z7391,(R u79 Z341 79)⟩,⟨Z1366,(R Z4666 u106 106),Z1366,Z1366⟩,⟨Z2215,Z5605,Z2215,Z2215⟩,⟨(R u113 Z2955 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4002,Z7650,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4861 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2357,Z5743,Z2357,Z2357⟩,⟨Z3111,(R Z6870 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z794 79),Z4360,Z7746,(R u79 Z794 79)⟩,⟨Z1833,Z5153,Z1833,Z1833⟩,⟨(R u113 Z2538 113),(R Z5994 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3617,(R Z7290 u82 82),(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4544,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5535 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2792 86),(R (R Z6575 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z421 1),Z3769,(R (R Z7470 u40 40) u104 104),(R u1 Z421 1)⟩,⟨(R u20 Z1399 20),Z4724,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2253,Z5655,Z2253,Z2253⟩,⟨(R u62 Z2984 62),(R (R Z6807 u68 68) u94 94),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨Z695,Z4044,Z7675,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4894,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2389,(R Z5769 u106 106),Z2389,Z2389⟩,⟨(R u63 (R u62 Z3128 62) 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u20 Z925 20),Z4400,Z7762,(R u20 Z925 20)⟩,⟨Z1871,(R Z5175 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2572 113),Z6090,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R Z7178 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z244,Z3654,Z7329,Z244⟩,⟨Z1268,(R Z4595 u106 106),Z1268,Z1268⟩,⟨Z2108,Z5553,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R (R Z6647 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z3858,(R (R Z7590 u40 40) u104 104),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u76 Z1439 76),Z4802,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2286 76),(R Z5691 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3035 63),(R (R Z6830 u68 68) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4162 u106 106),(R Z7694 u94 94),(R u15 Z737 15)⟩,⟨(R Z1759 u106 106),Z5105,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2467,(R Z5797 u106 106),Z2467,Z2467⟩,⟨(R u62 Z3200 62),Z6972,(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R u20 Z980 20),(R Z4442 u106 106),Z7790,(R u20 Z980 20)⟩,⟨Z1912,Z5450,Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R Z7226 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R Z7251 u82 82),(R u65 Z25 65)⟩,⟨Z1075,Z4498,(R (R Z7823 u40 40) u104 104),Z1075⟩,⟨Z1956,(R Z5488 u106 106),Z1956,Z1956⟩,⟨(R Z2697 u84 84),(R Z6408 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z300,Z3706,Z7361,Z300⟩,⟨(R Z1309 u10 10),Z4644,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2159 u10 10),Z5578,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2906 u104 104),(R Z6728 u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z3884,(R Z7637 u94 94),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u62 Z1507 62),Z4847,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2344,Z5728,Z2344,Z2344⟩,⟨Z3095,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z762 15),Z4338,(R Z7724 u94 94),(R u15 Z762 15)⟩,⟨Z1813,Z5138,Z1813,Z1813⟩,⟨(R u113 Z2526 113),Z5853,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z6998,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z68 65)⟩,⟨(R u88 Z1162 88),(R Z4527 u106 106),Z7841,(R u88 Z1162 88)⟩,⟨Z1989,Z5519,Z1989,Z1989⟩,⟨Z2750,(R Z6532 u94 94),Z2750,Z2750⟩⟩,⟨⟨Z349,Z3741,Z7395,Z349⟩,⟨Z1376,Z4682,Z1376,Z1376⟩,⟨Z2236,Z5615,Z2236,Z2236⟩,⟨Z2965,(R Z6767 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z657 79),Z4008,Z7659,(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z4865,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2361,Z5748,Z2361,Z2361⟩,⟨Z3115,(R Z6876 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4372,(R (R Z7750 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1843 u40 40),(R Z5158 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2542 49),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z7027,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3632,Z7297,(R u1 Z200 1)⟩,⟨Z1236,Z4548,Z1236,Z1236⟩,⟨Z2083,Z5539,Z2083,Z2083⟩,⟨Z2806,(R (R Z6604 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3810,Z7485,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1407,Z4756,Z1407,Z1407⟩,⟨(R Z2264 u12 12),Z5659,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6814 u68 68),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u74 Z704 74),Z4136,Z7681,(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5088,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2398 u126 126),Z5774,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3164 127),(R Z6916 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z962,Z4410,Z7766,Z962⟩,⟨Z1886,Z5190,Z1886,Z1886⟩,⟨Z2594,(R Z6182 u82 82),Z2594,Z2594⟩,⟨Z3326,(R Z7184 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z262,Z3663,(R (R Z7336 u40 40) u104 104),Z262⟩,⟨Z1282,Z4604,Z1282,Z1282⟩,⟨Z2125,Z5557,Z2125,Z2125⟩,⟨(R u127 Z2852 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3862,Z7600,Z512⟩,⟨Z1470,Z4809,Z1470,Z1470⟩,⟨Z2295,(R Z5710 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R (R Z6835 u68 68) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4170,(R Z7702 u94 94),(R u79 Z743 79)⟩,⟨(R Z1763 u106 106),Z5109,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2478 u40 40),Z5807,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3232 63),Z6978,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u20 Z990 20),Z4452,(R (R Z7798 u40 40) u104 104),(R u20 Z990 20)⟩,⟨Z1922,(R Z5457 u106 106),Z1922,Z1922⟩,⟨(R u20 Z2660 20),(R Z6211 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3452,(R Z7233 u82 82),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7238 u82 82) u94 94),(R u1 Z5 1)⟩,⟨Z1023,Z4472,Z7807,Z1023⟩,⟨Z1931,Z5462,Z1931,Z1931⟩,⟨Z2668,(R Z6230 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u86 Z276 86),Z3680,(R Z7343 u94 94),(R u86 Z276 86)⟩,⟨Z1288,Z4614,Z1288,Z1288⟩,⟨(R Z2134 u106 106),Z5564,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6678,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3873,(R (R Z7615 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,Z4816,Z1492,Z1492⟩,⟨Z2319,Z5715,Z2319,Z2319⟩,⟨(R u127 Z3062 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4182,(R Z7710 u94 94),(R u79 Z748 79)⟩,⟨Z1788,Z5116,Z1788,Z1788⟩,⟨(R Z2502 u104 104),Z5828,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3238 63),(R Z6984 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7256 u82 82),(R u65 Z30 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4508,(R (R Z7828 u40 40) u104 104),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1967,Z5501,Z1967,Z1967⟩,⟨(R u49 Z2707 49),(R Z6452 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3719,(R (R Z7378 u40 40) u104 104),(R u15 Z315 15)⟩,⟨(R u74 Z1317 74),(R Z4658 u106 106),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2197,Z5589,Z2197,Z2197⟩,⟨(R u49 Z2932 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z619 15),Z3934,(R Z7642 u94 94),(R u15 Z619 15)⟩,⟨(R u62 Z1519 62),Z4853,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2350,(R Z5734 u106 106),Z2350,Z2350⟩,⟨Z3101,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z786 79),(R Z4344 u106 106),(R Z7730 u94 94),(R u79 Z786 79)⟩,⟨Z1820,Z5143,Z1820,Z1820⟩,⟨(R u113 Z2531 113),(R Z5970 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7014,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7282 u82 82),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4534,Z7847,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2002 u40 40),Z5526,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2765,(R (R Z6544 u40 40) u104 104),Z2765,Z2765⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3760,(R Z7436 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,Z4698,Z1390,Z1390⟩,⟨Z2242,(R Z5634 u106 106),Z2242,Z2242⟩,⟨(R u62 Z2976 62),(R Z6775 u68 68),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨Z671,(R Z4024 u106 106),(R (R Z7668 u40 40) u104 104),Z671⟩,⟨(R u88 Z1650 88),(R Z4883 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2366,Z5757,Z2366,Z2366⟩,⟨Z3121,(R Z6881 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u20 Z878 20),Z4384,Z7755,(R u20 Z878 20)⟩,⟨Z1858,Z5163,Z1858,Z1858⟩,⟨(R u49 Z2548 49),(R Z6019 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),Z7033,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3641,Z7305,(R u65 Z226 65)⟩,⟨Z1251,Z4574,Z1251,Z1251⟩,⟨Z2093,Z5545,Z2093,Z2093⟩,⟨(R u63 Z2820 63),(R (R Z6635 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3828,Z7575,(R u65 Z449 65)⟩,⟨Z1424,(R Z4761 u106 106),Z1424,Z1424⟩,⟨Z2273,Z5668,Z2273,Z2273⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z6822 u40 40) u68 68) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4146,Z7686,(R u15 Z726 15)⟩,⟨Z1733,(R Z5095 u106 106),Z1733,Z1733⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5780,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u62 Z3186 62),Z6922,(R u62 Z3186 62),(R u62 Z3186 62)⟩⟩,⟨⟨(R Z967 u84 84),Z4426,(R (R Z7777 u40 40) u104 104),(R Z967 u84 84)⟩,⟨Z1897,(R Z5424 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2622 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R Z7215 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7244 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),Z4480,Z7815,(R u86 Z1051 86)⟩,⟨Z1941,Z5471,Z1941,Z1941⟩,⟨Z2684,(R (R Z6267 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u86 Z287 86),Z3686,(R Z7349 u94 94),(R u86 Z287 86)⟩,⟨Z1293,Z4628,Z1293,Z1293⟩,⟨Z2141,(R Z5569 u106 106),Z2141,Z2141⟩,⟨Z2886,(R Z6719 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z551 79),Z3877,Z7624,(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),Z4823,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2328,Z5720,Z2328,Z2328⟩,⟨Z3085,(R Z6845 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z752 79),Z4320,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z752 79)⟩,⟨Z1798,Z5127,Z1798,Z1798⟩,⟨(R u49 Z2509 49),(R Z5840 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6989 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R Z7264 u82 82),(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),Z4518,(R (R Z7832 u40 40) u104 104),(R Z1150 u24 24)⟩,⟨(R Z1971 u104 104),Z5509,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2732 113),Z6492,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3729,(R (R Z7382 u40 40) u104 104),(R u79 Z334 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4662 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2211,(R Z5601 u106 106),Z2211,Z2211⟩,⟨(R u113 Z2947 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z631 15),Z3990,Z7647,(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4857,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u62 Z2354 62),Z5739,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3108,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4354,Z7738,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1827,Z5148,Z1827,Z1827⟩,⟨(R u113 Z2535 113),(R (R Z5986 u68 68) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z7018 u40 40) u104 104),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7287 u82 82),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),Z4539,Z7851,(R u88 Z1218 88)⟩,⟨Z2019,Z5532,Z2019,Z2019⟩,⟨(R u86 Z2783 86),Z6558,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u88 Z393 88),Z3764,Z7451,(R u88 Z393 88)⟩,⟨Z1395,Z4712,Z1395,Z1395⟩,⟨Z2247,Z5650,Z2247,Z2247⟩,⟨Z2981,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R Z692 u10 10),Z4034,(R (R Z7672 u40 40) u104 104),(R Z692 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2376,Z5762,Z2376,Z2376⟩,⟨(R u63 (R u62 Z3125 62) 63),(R (R Z6906 u82 82) u94 94),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u20 Z922 20),Z4388,Z7759,(R u20 Z922 20)⟩,⟨(R Z1868 u68 68),(R Z5172 u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2568 113),Z6064,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,(R Z7173 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3649,Z7324,(R u65 Z237 65)⟩,⟨Z1264,Z4590,Z1264,Z1264⟩,⟨Z2104,Z5549,Z2104,Z2104⟩,⟨(R u127 Z2834 127),(R (R Z6642 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z3832,(R Z7584 u94 94),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u76 Z1432 76),Z4765,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2277 76),(R Z5688 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3024 63),(R Z6827 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4154,(R Z7691 u94 94),(R u15 Z731 15)⟩,⟨Z1737,Z5102,Z1737,Z1737⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5786,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u62 Z3197 62),Z6929,(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u20 Z974 20),Z4436,(R (R Z7781 u40 40) u104 104),(R u20 Z974 20)⟩,⟨Z1905,(R Z5436 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2633 113),(R Z6198 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R Z7222 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R Z7248 u82 82),(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),(R Z4488 u106 106),(R (R Z7820 u40 40) u104 104),(R u86 Z1058 86)⟩,⟨(R Z1948 u40 40),Z5479,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2694,Z6338,Z2694,Z2694⟩⟩,⟨⟨(R u86 Z292 86),Z3701,(R (R Z7355 u40 40) u104 104),(R u86 Z292 86)⟩,⟨Z1301,Z4638,Z1301,Z1301⟩,⟨Z2148,Z5574,Z2148,Z2148⟩,⟨(R u88 Z2898 88),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z3881,Z7631,(R u76 (R u74 Z594 74) 76)⟩,⟨Z1503,Z4836,Z1503,Z1503⟩,⟨Z2339,(R Z5725 u106 106),Z2339,Z2339⟩,⟨Z3092,(R Z6851 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z757 79),Z4330,(R Z7718 u94 94),(R u79 Z757 79)⟩,⟨Z1808,Z5134,Z1808,Z1808⟩,⟨(R u49 Z2522 49),(R Z5847 u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3253 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),Z4524,Z7837,(R u88 Z1158 88)⟩,⟨Z1975,(R Z5514 u106 106),Z1975,Z1975⟩,⟨(R u113 Z2743 113),(R Z6518 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3737,Z7392,(R u79 Z343 79)⟩,⟨Z1369,(R Z4668 u106 106),Z1369,Z1369⟩,⟨Z2217,Z5606,Z2217,Z2217⟩,⟨(R u113 Z2956 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4005,Z7651,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4862,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u62 Z2358 62),Z5744,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3112,(R Z6873 u68 68),Z3112,Z3112⟩⟩,⟨⟨Z811,Z4362,Z7747,Z811⟩,⟨Z1834,Z5154,Z1834,Z1834⟩,⟨(R u113 Z2539 113),(R Z5998 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),Z7022,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3618,(R Z7291 u82 82),(R u20 Z160 20)⟩,⟨(R u88 Z1228 88),Z4545,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2027 u104 104),Z5536,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u86 Z2795 86),(R (R Z6576 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u1 Z424 1),Z3773,(R (R Z7471 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1401,Z4753,Z1401,Z1401⟩,⟨Z2254,(R Z5656 u106 106),Z2254,Z2254⟩,⟨Z2989,(R Z6809 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z696 u10 10),Z4130,Z7677,(R Z696 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4898,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5770 u106 106),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3140 63),(R Z6912 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u20 Z926 20),Z4404,Z7763,(R u20 Z926 20)⟩,⟨Z1873,(R Z5176 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2573 113),Z6096,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R Z7180 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z247,Z3656,Z7331,Z247⟩,⟨Z1271,(R Z4596 u106 106),Z1271,Z1271⟩,⟨Z2109,Z5554,Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R (R Z6648 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z3859,Z7592,(R u76 (R u74 Z499 74) 76)⟩,⟨(R Z1442 u84 84),Z4803,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u76 Z2287 76),Z5703,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3037 63),(R (R Z6831 u68 68) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4164 u106 106),(R Z7695 u94 94),(R u15 Z739 15)⟩,⟨(R Z1760 u106 106),Z5106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2475 u40 40),(R Z5798 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u62 Z3201 62),Z6974,(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u20 Z984 20),(R Z4444 u106 106),Z7793,(R u20 Z984 20)⟩,⟨Z1918,Z5454,Z1918,Z1918⟩,⟨Z2645,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2645,Z2645⟩,⟨Z3397,(R (R Z7227 u82 82) u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7252 u82 82),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4500,(R (R Z7824 u40 40) u104 104),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1957,(R Z5489 u106 106),Z1957,Z1957⟩,⟨(R Z2698 u84 84),Z6411,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3710,(R (R Z7370 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1310,(R Z4652 u106 106),Z1310,Z1310⟩,⟨(R Z2161 u10 10),Z5579,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2912,(R Z6729 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z3885,(R Z7638 u94 94),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u62 Z1510 62),Z4849,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,Z5729,Z2345,Z2345⟩,⟨Z3096,(R Z6858 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z766 15),Z4340,(R Z7726 u94 94),(R u15 Z766 15)⟩,⟨Z1814,Z5139,Z1814,Z1814⟩,⟨(R u113 Z2527 113),Z5858,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z6999,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3575,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1165 88),(R Z4528 u106 106),Z7842,(R u88 Z1165 88)⟩,⟨Z1993,Z5521,Z1993,Z1993⟩,⟨Z2753,Z6536,Z2753,Z2753⟩⟩,⟨⟨Z353,Z3746,Z7396,Z353⟩,⟨Z1381,Z4684,Z1381,Z1381⟩,⟨Z2237,(R Z5618 u106 106),Z2237,Z2237⟩,⟨(R u62 Z2966 62),(R (R Z6768 u68 68) u94 94),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u79 Z658 79),Z4014,(R (R Z7660 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1629,Z4866,Z1629,Z1629⟩,⟨(R u62 Z2362 62),Z5750,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3117,(R Z6877 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4374,(R (R Z7751 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1844 u40 40),Z5159,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2544 49),(R Z6006 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z7028,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3633,Z7299,(R u1 Z201 1)⟩,⟨Z1238,Z4554,Z1238,Z1238⟩,⟨Z2084,Z5540,Z2084,Z2084⟩,⟨(R u63 Z2808 63),Z6618,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3813,Z7486,(R u74 (R u65 Z440 65) 74)⟩,⟨(R u20 Z1409 20),Z4757,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2265 u12 12),Z5660,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3013 u126 126),(R Z6815 u68 68),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u74 Z708 74),Z4138,Z7682,(R u74 Z708 74)⟩,⟨Z1712,Z5089,Z1712,Z1712⟩,⟨(R (R Z2399 u106 106) u126 126),Z5775,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3165 127),Z6917,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z963,Z4414,Z7767,Z963⟩,⟨Z1892,Z5420,Z1892,Z1892⟩,⟨(R u49 Z2597 49),(R Z6183 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7186 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3665,Z7338,(R Z268 u22 22)⟩,⟨Z1283,Z4606,Z1283,Z1283⟩,⟨Z2128,(R Z5559 u106 106),Z2128,Z2128⟩,⟨Z2855,(R (R Z6652 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z524 15),Z3863,Z7602,(R u15 Z524 15)⟩,⟨Z1471,Z4810,Z1471,Z1471⟩,⟨Z2300,Z5711,Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R (R Z6836 u68 68) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4174,(R Z7704 u94 94),(R u79 Z744 79)⟩,⟨Z1765,Z5110,Z1765,Z1765⟩,⟨(R Z2479 u40 40),Z5814,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3233 63),Z6979,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u20 Z992 20) u24 24),Z4454,(R (R Z7799 u40 40) u104 104),(R (R u20 Z992 20) u24 24)⟩,⟨Z1923,Z5458,Z1923,Z1923⟩,⟨Z2664,(R Z6214 u82 82),Z2664,Z2664⟩,⟨Z3454,(R Z7234 u82 82),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R (R Z7240 u82 82) u94 94),(R u1 Z6 1)⟩,⟨(R Z1044 u22 22),Z4474,Z7811,(R Z1044 u22 22)⟩,⟨Z1932,Z5464,Z1932,Z1932⟩,⟨Z2678,(R Z6232 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u86 Z281 86),Z3682,(R Z7345 u94 94),(R u86 Z281 86)⟩,⟨Z1289,Z4616,Z1289,Z1289⟩,⟨Z2137,(R Z5566 u106 106),Z2137,Z2137⟩,⟨(R (R Z2883 u24 24) u40 40),Z6702,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3874,(R (R Z7617 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1493,Z4817,Z1493,Z1493⟩,⟨Z2321,Z5717,Z2321,Z2321⟩,⟨(R u127 Z3063 127),(R Z6842 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4184,(R Z7711 u94 94),(R u79 Z749 79)⟩,⟨Z1789,Z5118,Z1789,Z1789⟩,⟨Z2503,Z5833,Z2503,Z2503⟩,⟨(R u63 Z3241 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z31 65)⟩,⟨Z1129,Z4514,(R (R Z7829 u40 40) u104 104),Z1129⟩,⟨Z1968,Z5503,Z1968,Z1968⟩,⟨(R u49 Z2719 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3722,(R (R Z7379 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1318,(R Z4659 u106 106),Z1318,Z1318⟩,⟨Z2203,Z5598,Z2203,Z2203⟩,⟨(R u113 Z2940 113),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z620 15),(R Z3946 u106 106),Z7644,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4854,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u62 Z2351 62),(R Z5735 u106 106),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3105,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z787 79),Z4348,(R Z7731 u94 94),(R u79 Z787 79)⟩,⟨Z1821,Z5144,Z1821,Z1821⟩,⟨(R u113 Z2532 113),(R Z5978 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z7015,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7283 u82 82),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4536,Z7848,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2003,Z5528,Z2003,Z2003⟩,⟨(R u62 Z2767 62),Z6547,(R u62 Z2767 62),(R u62 Z2767 62)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3761,(R (R (R Z7437 u40 40) u94 94) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z4700,Z1392,Z1392⟩,⟨Z2243,(R Z5635 u106 106),Z2243,Z2243⟩,⟨(R u62 Z2977 62),(R Z6776 u68 68),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨Z679,Z4026,(R (R Z7669 u40 40) u104 104),Z679⟩,⟨(R u88 Z1652 88),(R Z4884 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u62 Z2367 62),Z5758,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3122,(R Z6882 u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u20 Z879 20),Z4385,Z7756,(R u20 Z879 20)⟩,⟨(R Z1865 u104 104),(R Z5165 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2549 49),(R Z6022 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),Z7034,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3642,Z7306,(R u65 Z227 65)⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨Z2096,Z5546,Z2096,Z2096⟩,⟨(R u63 Z2821 63),(R (R Z6636 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7577,(R u65 Z450 65)⟩,⟨(R u76 Z1426 76),Z4762,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2274,Z5669,Z2274,Z2274⟩,⟨Z3018,(R Z6824 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z727 15),Z4148,Z7687,(R u15 Z727 15)⟩,⟨Z1734,Z5098,Z1734,Z1734⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5781,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u62 Z3194 62),Z6924,(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z969,Z4428,(R (R Z7778 u40 40) u104 104),Z969⟩,⟨Z1899,Z5427,Z1899,Z1899⟩,⟨(R u113 Z2623 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z7216 u82 82) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7245 u82 82) u94 94),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z4482,Z7817,(R u86 Z1052 86)⟩,⟨Z1942,(R Z5474 u106 106),Z1942,Z1942⟩,⟨Z2685,(R Z6307 u94 94),Z2685,Z2685⟩⟩,⟨⟨Z288,Z3688,(R Z7350 u94 94),Z288⟩,⟨Z1295,Z4632,Z1295,Z1295⟩,⟨Z2142,(R Z5570 u106 106),Z2142,Z2142⟩,⟨(R u88 Z2889 88),(R (R Z6720 u68 68) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3878,Z7626,(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),Z4824,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2329,Z5721,Z2329,Z2329⟩,⟨Z3086,(R Z6846 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z753 79),Z4322,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u79 Z753 79)⟩,⟨Z1799,Z5128,Z1799,Z1799⟩,⟨(R u49 Z2510 49),(R Z5841 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6990 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z4519,Z7833,(R Z1153 u24 24)⟩,⟨(R Z1972 u104 104),Z5510,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2733 113),(R Z6503 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3730,Z7387,(R u79 Z335 79)⟩,⟨Z1341,(R Z4663 u106 106),Z1341,Z1341⟩,⟨Z2212,Z5603,Z2212,Z2212⟩,⟨(R u113 Z2952 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3994,Z7648,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4859,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2355,Z5740,Z2355,Z2355⟩,⟨Z3109,(R (R (R Z6868 u40 40) u68 68) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4356,(R (R Z7741 u40 40) u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1828,(R Z5150 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2536 113),(R Z5990 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7019 u40 40) u104 104),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3615,(R Z7288 u82 82),(R Z139 u68 68)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4540,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2022,Z5533,Z2022,Z2022⟩,⟨(R u86 Z2789 86),Z6564,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3765,(R (R Z7468 u40 40) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u20 Z1396 20),Z4714,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2248,Z5653,Z2248,Z2248⟩,⟨(R u62 Z2982 62),(R Z6789 u68 68),(R u62 Z2982 62),(R u62 Z2982 62)⟩⟩,⟨⟨(R Z693 u10 10),Z4038,Z7673,(R Z693 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4890,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,Z5765,Z2378,Z2378⟩,⟨(R u63 (R u62 Z3126 62) 63),(R Z6907 u82 82),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u20 Z923 20),Z4390,Z7760,(R u20 Z923 20)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5173 u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2569 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z7175 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3652,(R (R Z7325 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1265,Z4592,Z1265,Z1265⟩,⟨Z2105,Z5551,Z2105,Z2105⟩,⟨(R u127 Z2837 127),(R (R Z6643 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u74 Z491 74),Z3849,(R Z7585 u94 94),(R u74 Z491 74)⟩,⟨Z1433,Z4766,Z1433,Z1433⟩,⟨(R u76 Z2278 76),(R Z5689 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3025 63),(R Z6828 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4158,(R Z7692 u94 94),(R u15 Z732 15)⟩,⟨Z1750,Z5103,Z1750,Z1750⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u62 Z3198 62),Z6931,(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u20 Z978 20),Z4438,Z7786,(R u20 Z978 20)⟩,⟨Z1906,Z5439,Z1906,Z1906⟩,⟨(R u113 Z2634 113),(R Z6202 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R Z7223 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7249 u82 82),(R u65 Z23 65)⟩,⟨(R u86 Z1059 86),Z4492,(R (R Z7821 u40 40) u104 104),(R u86 Z1059 86)⟩,⟨(R Z1950 u40 40),(R Z5481 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2695 u84 84),Z6404,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u86 Z293 86),Z3703,Z7359,(R u86 Z293 86)⟩,⟨Z1303,Z4640,Z1303,Z1303⟩,⟨Z2150,Z5575,Z2150,Z2150⟩,⟨(R u88 Z2900 88),(R Z6726 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z3882,(R Z7633 u94 94),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u62 Z1504 62),Z4838,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,Z5726,Z2342,Z2342⟩,⟨Z3093,(R Z6853 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z760 15),Z4334,(R Z7722 u94 94),(R u15 Z760 15)⟩,⟨Z1809,Z5135,Z1809,Z1809⟩,⟨(R u49 Z2524 49),(R Z5848 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z6996,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u88 Z1159 88),(R Z4525 u106 106),Z7838,(R u88 Z1159 88)⟩,⟨(R Z1976 u104 104),Z5517,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2744 113),(R Z6522 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3738,Z7393,(R u79 Z344 79)⟩,⟨Z1371,Z4676,Z1371,Z1371⟩,⟨Z2219,(R Z5610 u106 106),Z2219,Z2219⟩,⟨(R u113 Z2958 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4006,(R (R Z7653 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1606,Z4863,Z1606,Z1606⟩,⟨Z2359,Z5745,Z2359,Z2359⟩,⟨Z3113,(R Z6874 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4364,(R (R Z7748 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,Z5155,Z1838,Z1838⟩,⟨(R u113 Z2540 113),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z7023,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3619,Z7294,(R Z163 u12 12)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4546,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2028 u104 104),Z5537,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u86 Z2798 86),Z6590,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u1 Z426 1),Z3774,(R (R Z7473 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u20 Z1403 20),Z4754,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2256,Z5657,Z2256,Z2256⟩,⟨Z2995,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z697 u10 10),Z4132,Z7678,(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4899,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2396 u106 106),(R Z5771 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3162 127),(R Z6914 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z960,Z4406,Z7764,Z960⟩,⟨Z1874,Z5183,Z1874,Z1874⟩,⟨(R u113 Z2575 113),(R Z6174 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z249,Z3660,(R Z7332 u94 94),Z249⟩,⟨Z1273,Z4598,Z1273,Z1273⟩,⟨Z2121,Z5555,Z2121,Z2121⟩,⟨(R u127 Z2849 127),(R (R Z6649 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u74 Z502 74),Z3860,Z7595,(R u74 Z502 74)⟩,⟨Z1447,Z4804,Z1447,Z1447⟩,⟨(R u76 Z2288 76),Z5705,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3045 127),(R (R (R (R Z6832 u40 40) u68 68) u94 94) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4166,(R Z7696 u94 94),(R u15 Z741 15)⟩,⟨Z1761,Z5107,Z1761,Z1761⟩,⟨(R Z2476 u40 40),(R Z5799 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u62 Z3202 62),(R (R Z6975 u40 40) u104 104),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨(R u20 Z985 20),Z4448,Z7795,(R u20 Z985 20)⟩,⟨Z1919,Z5455,Z1919,Z1919⟩,⟨Z2647,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2647,Z2647⟩,⟨Z3399,(R Z7228 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7253 u82 82),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4502,(R (R Z7825 u40 40) u104 104),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1958,(R Z5490 u106 106),Z1958,Z1958⟩,⟨(R Z2699 u84 84),(R (R Z6423 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3713,Z7371,(R u15 Z305 15)⟩,⟨(R Z1311 u10 10),(R Z4654 u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2162 u10 10),Z5581,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u49 Z2914 49),(R Z6730 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z3886,(R Z7639 u94 94),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1512,Z4850,Z1512,Z1512⟩,⟨Z2347,Z5730,Z2347,Z2347⟩,⟨Z3097,(R Z6859 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z767 15),(R Z4341 u106 106),(R Z7727 u94 94),(R u15 Z767 15)⟩,⟨Z1815,Z5140,Z1815,Z1815⟩,⟨(R u113 Z2528 113),Z5863,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z7000,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R (R (R Z7277 u40 40) u82 82) u104 104),Z88⟩,⟨Z1167,Z4529,Z7843,Z1167⟩,⟨(R Z1998 u40 40),Z5522,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u62 Z2755 62),Z6539,(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨(R Z374 u24 24),Z3756,(R Z7412 u94 94),(R Z374 u24 24)⟩,⟨Z1382,Z4688,Z1382,Z1382⟩,⟨Z2238,Z5623,Z2238,Z2238⟩,⟨Z2968,(R Z6769 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z659 79),Z4016,Z7663,(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z4869 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2363,(R Z5754 u106 106),Z2363,Z2363⟩,⟨Z3118,(R Z6878 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4378,(R (R Z7752 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,Z5160,Z1846,Z1846⟩,⟨(R u49 Z2545 49),(R Z6007 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z7030,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3635,(R (R Z7300 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1239,(R Z4564 u106 106),Z1239,Z1239⟩,⟨Z2086,Z5542,Z2086,Z2086⟩,⟨(R u63 Z2811 63),(R (R Z6631 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3823,Z7487,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u20 Z1412 20),Z4758,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2266 u12 12),Z5661,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6817 u68 68),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u74 Z710 74),Z4140,Z7683,(R u74 Z710 74)⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R (R Z2400 u106 106) u126 126),Z5776,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3166 127),Z6919,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4416,Z7768,(R Z964 u84 84)⟩,⟨Z1893,Z5421,Z1893,Z1893⟩,⟨(R u49 Z2608 49),(R Z6184 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3335,(R Z7187 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3668,Z7339,(R Z270 u22 22)⟩,⟨Z1285,Z4608,Z1285,Z1285⟩,⟨(R Z2130 u106 106),Z5561,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2859,Z6662,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z525 15),Z3864,(R (R Z7605 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1473,Z4811,Z1473,Z1473⟩,⟨Z2316,Z5712,Z2316,Z2316⟩,⟨(R u127 Z3056 127),(R (R Z6838 u68 68) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4176,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z745 79)⟩,⟨Z1770,Z5111,Z1770,Z1770⟩,⟨Z2492,(R Z5818 u106 106),Z2492,Z2492⟩,⟨(R u63 Z3234 63),Z6980,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u20 Z993 20) u24 24),Z4456,(R (R Z7800 u40 40) u104 104),(R (R u20 Z993 20) u24 24)⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R u20 Z2665 20),(R Z6218 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3455,(R Z7235 u82 82),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39018 ok39018)
