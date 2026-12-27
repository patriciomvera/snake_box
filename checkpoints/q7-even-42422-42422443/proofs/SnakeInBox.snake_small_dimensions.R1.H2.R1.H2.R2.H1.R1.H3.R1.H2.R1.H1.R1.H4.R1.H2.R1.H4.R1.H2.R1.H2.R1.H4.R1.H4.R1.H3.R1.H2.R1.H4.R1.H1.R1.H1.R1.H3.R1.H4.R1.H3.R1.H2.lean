import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s23801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008885487810928656) (lf 90117) (lf 90117)) (node (lf 3691307015) (lf 9298077831044803428376) (lf 3691307015) (lf 3691307015)) (node (lf 16309248211) (lf 1099000916571226162) (lf 16309248211) (lf 16309248211)) (node (lf 9298276040563618513076) (lf 990885382684344362) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 900803497552822404) (lf 1080959579020197934) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 91268592222216) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 134153975529546) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 9150503897146556252218) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 801717703244398604) (lf 1925315) (lf 1925315)) (lf 3440943)) (node (node (lf 10537361547) (lf 8043618164838932889616) (lf 10537361547) (lf 10537361547)) (node (lf 15638012041) (lf 1004396184519131144) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 882798990016725028) (lf 68727060930637) (lf 68727060930637)) (lf 3539297))) (node (node (node (lf 1335435) (lf 918841536568459288) (lf 1335435) (lf 1335435)) (node (lf 7046897701) (lf 9298275989428408090648) (lf 7046897701) (lf 7046897701)) (node (lf 1613973) (lf 1004413780866187334) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 990885383758381098) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155085) (lf 1008905279020367907) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 9298276001523035996206) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218715) (lf 1044909887320424456) (lf 139103322218715) (lf 139103322218715)) (lf 8658034785)) (node (node (lf 29138736029701) (lf 1008926176385433690) (lf 29138736029701) (lf 29138736029701)) (node (lf 565315) (lf 9298122893429356281928) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 115458116829196) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 10478164982626875817996) (lf 9298167898639304491024) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410416439435) (lf 1004413776973873164) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 115454224302116) (lf 16040943823) (lf 16040943823)) (lf 3178869))) (node (node (node (lf 13221568645) (lf 878301993364799516) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 9297969746852769595420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761433) (lf 884831) (lf 1761433) (lf 1761433)) (node (lf 136905708437736) (lf 13288128568) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 918813498284261508) (lf 927848737836482614) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 9150485879449511854132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 8560280116893024223240) (lf 16980353181) (lf 16980353181)) (lf 3522833)) (node (node (lf 5838675991) (lf 7895891089861657165840) (lf 5838675991) (lf 5838675991)) (node (lf 15369576645) (lf 9298122895628379537484) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 765693304271880212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244363)) (node (node (lf 221199) (lf 8264925054926368129048) (lf 221199) (lf 221199)) (node (lf 59929625468941) (lf 14966489108) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 111057922768932) (lf 7852679219) (lf 7852679219)) (lf 3473789))) (node (node (node (lf 13356032135) (lf 819750800632234030) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 9298077833243826683932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278171) (lf 7453151213295266594824) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 111063828348996) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 1080966176089964602) (lf 13892706443) (lf 13892706443)) (node (lf 3825639449) (lf 9150548929844295155764) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450695200) (lf 1044912086343516172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522845)) (node (node (lf 10330428900450345598984) (lf 9297861653864642740240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466154191170060422) (lf 9298276019115222040654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 111060607123476) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424599)) (node (node (lf 6509830169) (lf 9297978751853001097240) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 1004400584578973734) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 765703203366191142) (lf 68727597867061) (lf 68727597867061)) (lf 138551552344099)))) (node (node (node (node (lf 286739) (lf 1135014318145765392) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 9298086838244058185752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728709) (lf 1826872) (lf 1728709) (lf 1728709)) (node (lf 8121147479) (lf 7305793452179133595690) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 1135002774548742190) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 8264952088618760306734) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605901) (lf 7231889363602151653384) (lf 68725718605901) (lf 68725718605901)) (node (lf 974911) (lf 127557442535506) (lf 974911) (lf 974911))) (node (node (lf 10134659219) (lf 1135019269370642508) (lf 10134659219) (lf 10134659219)) (node (lf 2072763) (lf 9150593969139103825978) (lf 2072763) (lf 2072763)) (node (lf 1876069) (lf 1044912086343680012) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 12550627467) (lf 8855337954478412857360) (lf 12550627467) (lf 12550627467)) (node (lf 58829174317131) (lf 1004411577682149384) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 945849385739436068) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 981891931351760920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064718856) (lf 7895990175650529263644) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12618104422856248672278) (lf 1099000917913403462) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440295481) (lf 990889780730855474) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42333143965709) (lf 1080962877555081268) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 7527109350565335220276) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853149) (lf 107761266884616) (lf 14832853149) (lf 14832853149)) (lf 3219847)) (node (node (lf 10182836931263069331460) (lf 1080987068958376032) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1614019) (lf 9298140907827865796680) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 10537361549) (lf 6641530511643681980440) (lf 10537361549) (lf 10537361549)) (node (lf 8634058123378647646346) (lf 122604942622732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 134148203675684) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375481))) (node (node (node (lf 1105927) (lf 918823944650850332) (lf 1105927) (lf 1105927)) (node (lf 7315218469) (lf 7527172387765978988572) (lf 7315218469) (lf 7315218469)) (node (lf 2040033) (lf 122609640243282) (lf 2040033) (lf 2040033)) (node (lf 8389615675) (lf 15570108472) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 8043699249423435006004) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 666609713080860684) (lf 794719) (lf 794719)) (lf 3326229)) (node (node (lf 12282175639) (lf 9150269686876188377104) (lf 12282175639) (lf 12282175639)) (node (lf 1630279) (lf 9298140910026889052236) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 9002776801278559600660) (lf 7584161893) (lf 7584161893)) (lf 3391821)) (node (node (lf 516111) (lf 6862999526919656341528) (lf 516111) (lf 516111)) (node (lf 112713566560397) (lf 122606955348004) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 884772) (lf 16846332147) (lf 16846332147)) (lf 3383707))) (node (node (node (lf 1140924421) (lf 900815593925050414) (lf 1140924421) (lf 1140924421)) (node (lf 16040452267) (lf 8043744272225569259548) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 666607518889443336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558109) (lf 127556503011396) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1187857) (lf 1135009371618508858) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9298140896832749518900) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 747674507715854348) (lf 942187) (lf 942187)) (lf 3473695)) (node (node (lf 10268876937) (lf 6862999522521609830416) (lf 10268876937) (lf 10268876937)) (node (lf 40136939708425) (lf 8855446081551400173658) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 990873289130475540) (lf 1925227) (lf 1925227)) (lf 3473755)) (node (node (lf 352291) (lf 9150422813661565763608) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 11140849702) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798452) (lf 91266713321510) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 783715955024183312)))) (node (node (node (node (lf 1204357) (lf 810737553325326360) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8855419023669752184856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482323) (lf 1004411581708681284) (lf 16443482323) (lf 16443482323)) (node (lf 16712130803) (lf 8560181056392919564330) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 837768497676632116) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 9297996778346138517550) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555702301) (lf 8117333079141820743688) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056415) (lf 134155183489116) (lf 2056415) (lf 2056415))) (node (node (lf 14161207443) (lf 1080977173353726030) (lf 14161207443) (lf 14161207443)) (node (lf 2072757) (lf 9298276008120105762874) (lf 2072757) (lf 2072757)) (node (lf 7047258149) (lf 107761535320076) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 1286173) (lf 8855355968876922372112) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 122604674187272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 97860293378084) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 1080971123154092056) (lf 1409392645) (lf 1409392645)) (node (lf 3154468875) (lf 7379508363183486566428) (lf 3154468875) (lf 3154468875)) (node (lf 16577650887) (lf 122609103372362) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 11946262578) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321394720907) (lf 1116991671687995444) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987297813) (lf 9150422829054728552500) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305037) (lf 111059801817096) (lf 15101305037) (lf 15101305037)) (lf 3326211)) (node (node (lf 10268876933) (lf 1135039060579942512) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 765693303332306964) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 14832345237) (lf 8043483061248158040088) (lf 14832345237) (lf 14832345237)) (node (lf 59928551710789) (lf 1004393986301149204) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 1044942872669356068) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 963877533110681628) (lf 9597689991) (lf 9597689991)) (node (lf 164933992267812) (lf 9150485866255372320796) (lf 164933992267812) (lf 164933992267812)) (node (lf 2039961) (lf 6272523563778688778248) (lf 2039961) (lf 2039961)) (node (lf 16980599027) (lf 120953527566392) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 1116999922186387510) (lf 5301739535) (lf 5301739535)) (node (lf 135252212498582) (lf 9298077846437966217268) (lf 135252212498582) (lf 135252212498582)) (node (lf 1843423) (lf 765688905285795852) (lf 1843423) (lf 1843423)) (lf 3473689)) (node (node (lf 7896026202252887867526) (lf 6862891436130552741904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217785703672605851654) (lf 9150666036628746534988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161865) (lf 97866467393556) (lf 7584161865) (lf 7584161865)) (lf 3490127)) (node (node (lf 1826971) (lf 8043591147639215128600) (lf 1826971) (lf 1826971)) (node (lf 990904631520952460) (lf 122608834625572) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 120953527566372) (lf 16577880243) (lf 16577880243)) (lf 3539327))) (node (node (node (lf 4899151881) (lf 927837191689322542) (lf 4899151881) (lf 4899151881)) (node (lf 96218744414351) (lf 8265123215508996046876) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 891787497707962376) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 1044942872938086468) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1224996691971784712) (lf 981894683016511560) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957843482) (lf 9150666023434607001652) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 9002758782482003574796) (lf 1990885) (lf 1990885)) (lf 3522857)) (node (node (lf 6107144219) (lf 7896017190651223769104) (lf 6107144219) (lf 6107144219)) (node (lf 1477237857281671176) (lf 9298240000213807661152) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040943819) (lf 765703198936973348) (lf 16040943819) (lf 16040943819)) (lf 3277149)) (node (node (lf 1466531) (lf 8855337958876459368472) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 11409285162) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 11140956198) (lf 139104933028069) (lf 139104933028069)) (lf 878301992559493136)))) (node (node (node (node (lf 1204359) (lf 837759151089598488) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 9150593950447406153752) (lf 3825524745) (lf 3825524745)) (node (lf 1810629) (lf 14966882372) (lf 1810629) (lf 1810629)) (node (lf 16577880279) (lf 11409391658) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 927840490224205876) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 9150512897748741242926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839366271999406604316) (lf 882780298319167496) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067577) (lf 1098999263142969436) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 9298077857433082495048) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 891789699281633292) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 51129237020685) (lf 9298122862643030704144) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509478091) (lf 1004393985764278284) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 97863783039012) (lf 7449731119) (lf 7449731119)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 878297595318222876) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 8043591149838238384156) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 14764728412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 909834881834975288) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 112710479126669) (lf 837769597188259894) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322573461) (lf 7896107282434980642868) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709890863261) (lf 127552476479496) (lf 123709890863261) (lf 123709890863261)) (lf 3408145)) (node (node (lf 6641530511650192507012) (lf 6862873421732043227152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11953940559313576148996) (lf 8265069198701746569292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 990873288056274964) (lf 16040911015) (lf 16040911015)) (lf 3424585)) (node (node (lf 270359) (lf 9297861658262689251352) (lf 270359) (lf 270359)) (node (lf 59928551710733) (lf 1004410478975811604) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 1044943972181000228) (lf 16175194345) (lf 16175194345)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 1117015867253129368) (lf 666607514057605128) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846315739) (lf 7453376426261984362564) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 918841538850160698) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136309) (lf 9150512901047276126260) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 891789696731217932) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 84626873552489231146975240) (lf 7895909104260166680592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 113812943986823) (lf 9150593980134220103758) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803301) (lf 1044916484390191124) (lf 136905372803301) (lf 136905372803301)) (lf 3277139)) (node (node (lf 2214830105) (lf 9297969744653746339864) (lf 2214830105) (lf 2214830105)) (node (lf 120960037978252) (lf 122609640030244) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007157) (lf 134148204101668) (lf 2007157) (lf 2007157)) (lf 107214597963811))) (node (node (node (lf 110511187435657) (lf 981880387217866798) (lf 110511187435657) (lf 110511187435657)) (node (lf 1974447) (lf 9150593952646429409308) (lf 1974447) (lf 1974447)) (node (lf 8191345281055680184474) (lf 1044909887320260616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549853) (lf 1044943972449714246) (lf 16980549853) (lf 16980549853))) (node (node (lf 9731940489) (lf 1135017070347386952) (lf 9731940489) (lf 9731940489)) (node (lf 12550758555) (lf 9150593966940080570422) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 93467883945996) (lf 1990887) (lf 1990887)) (lf 3506477)) (node (node (lf 6107127819) (lf 9150395787665754980368) (lf 6107127819) (lf 6107127819)) (node (lf 13490512009) (lf 666607518017028104) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 91266713174052) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 1368103) (lf 8043699234030272217112) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 1004410480989077554) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641205941) (lf 8117369126630537445418) (lf 136905641205941) (lf 136905641205941)) (lf 918841536031588368))))) (node (node (node (node (node (lf 155653) (lf 1008913528579162128) (lf 155653) (lf 155653)) (node (lf 6912663591) (lf 8265069170114444247064) (lf 6912663591) (lf 6912663591)) (node (lf 14698569875) (lf 122608700391480) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1044928579018096682) (lf 2023543) (lf 2023543))) (node (node (lf 900803498022609030) (lf 1080971124630487086) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32439284441139) (lf 6862999539014284247086) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555817037) (lf 747672312182259720) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 990902975944425546) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 1080976073842098252) (lf 5570207763) (lf 5570207763)) (node (lf 1126002723126591642) (lf 9298077849736501100602) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 882782497342423052) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 14698127515) (lf 8855274904083629555728) (lf 14698127515) (lf 14698127515)) (node (lf 1044945627757707400) (lf 1004400582565707784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389533805) (lf 891806189405683748) (lf 8389533805) (lf 8389533805)) (lf 3162467))) (node (node (node (lf 1597579) (lf 927848735823216664) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 6641611578635998052380) (lf 7046733833) (lf 7046733833)) (node (lf 2007189) (lf 13288333382) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 9003001993354556440618) (lf 2039929) (lf 2039929))) (node (node (lf 1140957195) (lf 1008905283517022260) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864371) (lf 8264961099116549947444) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890977949) (lf 74774038904840) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 10182836931263069331474) (lf 1080983770423492698) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 581699) (lf 8265123239698251857992) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 120955675049996) (lf 134155989721284) (lf 134155989721284)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 9298239956233342550032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634058124478226456770) (lf 9396019212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 120952453529636) (lf 16040943791) (lf 16040943791)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 878304192388087836) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 7527091322972686172188) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255833) (lf 1826924) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 1044943972181000248) (lf 2056315) (lf 2056315))) (node (node (lf 918820095555379338) (lf 963877534855512118) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407757334) (lf 9298059832039456702516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053652125) (lf 9003001974662858768392) (lf 139103053652125) (lf 139103053652125)) (lf 3178773)) (node (node (lf 5838659603) (lf 8043465042451602014224) (lf 5838659603) (lf 5838659603)) (node (lf 15369609413) (lf 8265123241897275113548) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 93468420816916) (lf 1908841) (lf 1908841)) (lf 3260747)) (node (node (lf 516123) (lf 8855220865286147522584) (lf 516123) (lf 516123)) (node (lf 12249124504285601153092) (lf 1004418175557320724) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986896979) (lf 14093533220) (lf 7986896979) (lf 7986896979)) (lf 3506557))) (node (node (node (lf 1122313) (lf 878301994572759086) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 7896134290838605381660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694859) (lf 81372987424776) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 8117477227315245695044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 1080971125435793466) (lf 11745222791) (lf 11745222791)) (node (lf 8120639541) (lf 8265123228703135580212) (lf 8120639541) (lf 8120639541)) (node (lf 1585337444088922144) (lf 76973061996556) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3359007)) (node (node (lf 10330428900450345582600) (lf 6641611572038928285712) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 120956211920916) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490135)) (node (node (lf 6509830161) (lf 7527109335172172431384) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 1004410480183771174) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306044981) (lf 882796790993584166) (lf 66528306044981) (lf 66528306044981)) (lf 734170311808974864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287699444989976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 8265105198911463276568) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2007251) (lf 122609640030264) (lf 2007251) (lf 2007251)) (node (lf 8121147447) (lf 107763548586026) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 1135014320159031342) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 9150395804158429397038) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398229021) (lf 7305676339897124077576) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 14093746258) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094675) (lf 963883583041880142) (lf 10403094675) (lf 10403094675)) (node (lf 12550840477) (lf 9298167921729048674362) (lf 12550840477) (lf 12550840477)) (node (lf 7315726437) (lf 76973062160396) (lf 7315726437) (lf 7315726437)) (lf 3391797)) (node (node (lf 14698111115) (lf 9150485859658302554128) (lf 14698111115) (lf 14698111115)) (node (lf 58829979623499) (lf 1004413776705437704) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 990885382684229668) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1409359877) (lf 1409359877)) (node (lf 1333122668064702472) (lf 9150368772665060474908) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12618104422856248573974) (lf 13556768842) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122617) (lf 1044932977064607794) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5167521805) (lf 1080971125033140276) (lf 5167521805) (lf 5167521805)) (node (lf 31339638464533) (lf 8043618184630142189620) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766861) (lf 882780301003620360) (lf 139103053766861) (lf 139103053766861)) (lf 3285391)) (node (node (lf 10268876947) (lf 1117015865977405536) (lf 10268876947) (lf 10268876947)) (node (lf 1630403) (lf 8855446071655795523656) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 990868891083964428) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 14832345243) (lf 6862891440528599253016) (lf 14832345243) (lf 14832345243)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 891820483057057828) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 918820090991370268) (lf 2617319431) (lf 2617319431)) (node (lf 7315218445) (lf 8043681221830785957916) (lf 7315218445) (lf 7315218445)) (node (lf 1843353) (lf 1099000918718709842) (lf 1843353) (lf 1843353)) (node (lf 8255332443) (lf 884792) (lf 8255332443) (lf 8255332443))) (node (node (lf 1140973579) (lf 1080963977066709046) (lf 1140973579) (lf 1140973579)) (node (lf 100617260679318) (lf 8265060178308352278580) (lf 100617260679318) (lf 100617260679318)) (node (lf 778331) (lf 6272559594774731063308) (lf 778331) (lf 778331)) (lf 3375385)) (node (node (lf 12282159251) (lf 9297843639466133225488) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 8855446073854818779212) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032805) (lf 801722101290909716) (lf 8121032805) (lf 8121032805)) (lf 3490125)) (node (node (lf 86441664369572614215221262) (lf 7379508360984463310872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849485) (lf 122607492284452) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662547) (lf 16375513124) (lf 16443662547) (lf 16443662547)) (lf 3408255))) (node (node (node (lf 1677860873) (lf 900827139535339566) (lf 1677860873) (lf 1677860873)) (node (lf 11745419407) (lf 8265105201110486532124) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 765686706262540296) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 13154222148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035172900632860393480) (lf 1135014320964337722) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11584834533905444192282) (lf 8855446060660679245876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 84122707067016) (lf 7379508356586416799760) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729259986953) (lf 9298167939321234718810) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 1044916484659019796) (lf 7315742795) (lf 7315742795)) (lf 3490139)) (node (node (lf 417827) (lf 9297996766251510611992) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1004418176765280294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 1098969576328593446) (lf 139104933028083) (lf 139104933028083)) (lf 810737552788455440)))) (node (node (node (node (lf 1335429) (lf 878300893584719896) (lf 1335429) (lf 1335429)) (node (lf 3825524773) (lf 9150566928849641881624) (lf 3825524773) (lf 3825524773)) (node (lf 16443400389) (lf 909834881834975295) (lf 16443400389) (lf 16443400389)) (node (lf 16712130791) (lf 891806191956049962) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 878304193998700596) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 8855337970971087274030) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725987057693) (lf 8560054936911655288840) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 15570141288) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 1117005970372755534) (lf 12013756563) (lf 12013756563)) (node (lf 2072733) (lf 8043699260418551283784) (lf 2072733) (lf 2072733)) (node (lf 7852630117) (lf 8117450174931155845132) (lf 7852630117) (lf 7852630117)) (lf 3522871)) (node (node (lf 15944730714125) (lf 9298077826646756917264) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 1099000913752653832) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 11945787428) (lf 7584210991) (lf 7584210991)) (lf 3375473))) (node (node (node (lf 2483134469) (lf 1116999920173121560) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 7527082315773431414812) (lf 7181033515) (lf 7181033515)) (node (lf 14430036119) (lf 1099000918181838922) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 134152364916786) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 112709673787531) (lf 1116999922052169780) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716797751741415444) (lf 9297996781644673400884) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16980386013) (lf 909801898767892488) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 12147957909) (lf 1135043458626453624) (lf 12147957909) (lf 12147957909)) (node (lf 11953940561512800755778) (lf 9298239987019668127816) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257863) (lf 81367618846740) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 14832345229) (lf 8264843990133075312664) (lf 14832345229) (lf 14832345229)) (node (lf 42336231399437) (lf 1004396185324437524) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 107759387836452) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 981891931620196380) (lf 10134560903) (lf 10134560903)) (node (lf 1351139264657915916) (lf 9298059818845317169180) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 15101141145) (lf 630578718380752904) (lf 15101141145) (lf 15101141145)) (node (lf 16980599019) (lf 1098999263142838328) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301723147) (lf 1135007172595253302) (lf 5301723147) (lf 5301723147)) (node (lf 1107986125593821334) (lf 8043708256622689763380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827035) (lf 801717702841630732) (lf 1827035) (lf 1827035)) (lf 3490073)) (node (node (lf 1253401) (lf 7379400270195359711248) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 9298239989218691383372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032777) (lf 8560090972305744085012) (lf 8121032777) (lf 8121032777)) (lf 3162451)) (node (node (lf 1237135) (lf 8264952076524132401176) (lf 1237135) (lf 1237135)) (node (lf 112713499443340) (lf 122609103093796) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846315731) (lf 1098999263142838308) (lf 16846315731) (lf 16846315731)) (lf 107212852977692))) (node (node (node (lf 79791760533807327459983364) (lf 927848737299611694) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403384938639) (lf 8855419025868775440412) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407855771) (lf 909801896485879816) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227553884) (lf 111063962566726) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1224996691971768328) (lf 1008916280780783688) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12550824107) (lf 9298239976024551850036) (lf 12550824107) (lf 12550824107)) (node (lf 1876163) (lf 765688906225369100) (lf 1876163) (lf 1876163)) (lf 3375405)) (node (node (lf 3959644179) (lf 8043591143241168617488) (lf 3959644179) (lf 3959644179)) (node (lf 13490512069) (lf 9298276029010826690656) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 91263223513124) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 434213) (lf 9150485864056349065240) (lf 434213) (lf 434213)) (node (lf 63228026183699) (lf 14966669354) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980582645) (lf 1044926380263669798) (lf 16980582645) (lf 16980582645)) (lf 837759150552727568)))) (node (node (node (node (lf 1335431) (lf 878304192119652376) (lf 1335431) (lf 1335431)) (node (lf 7046897703) (lf 9298167903037351002136) (lf 7046897703) (lf 7046897703)) (node (lf 2007261) (lf 1004418178778546244) (lf 2007261) (lf 2007261)) (node (lf 16577880247) (lf 134151828045866) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 927848737702264884) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 9298140893534214635566) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 891787497708126216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067569)) (node (node (lf 15944596496403) (lf 1080981571400237142) (lf 15944596496403) (lf 15944596496403)) (node (lf 516151) (lf 8855365006862502707272) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 111060070252556) (lf 7852564517) (lf 7852564517)) (lf 3473723)) (node (node (lf 10477894764999764770828) (lf 9298140877041540218896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 113813212455051) (lf 1004396184787566604) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 107756703383588) (lf 16175194347) (lf 16175194347)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 810737553593761820) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 8264952078723155656732) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843415) (lf 14967079004) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 13153894456) (lf 16712130805) (lf 16712130805))) (node (node (lf 112710479093893) (lf 878304194132918326) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566751380) (lf 8043681235024925491252) (lf 134152566751380) (lf 134152566751380)) (node (lf 139103322218653) (lf 9127690248) (lf 139103322218653) (lf 139103322218653)) (lf 3440913)) (node (node (lf 1237015) (lf 7379382255796850196496) (lf 1237015) (lf 1237015)) (node (lf 11953940561512599404548) (lf 9150512914241415659596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 1044916484390027284) (lf 16577781959) (lf 16577781959)) (lf 3457353)) (node (node (lf 270351) (lf 6641611576436974796824) (lf 270351) (lf 270351)) (node (lf 59929625468997) (lf 1004411578487455764) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175186152) (lf 108858899480612) (lf 16175186152) (lf 16175186152)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 8265060165114212745244) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 666607515399782408) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 108864805060676) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 927848738104918074) (lf 9731956871) (lf 9731956871)) (node (lf 3825655833) (lf 9298086853637220974644) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922204) (lf 909804095509135372) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3391773)) (node (node (lf 10330320810210796666888) (lf 8264843985735028801552) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466157489772093634) (lf 9298167932724164952142) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 81371108671508) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 2214830097) (lf 7527091320773662916632) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 122610311200804) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 765703199876530214) (lf 68727597867123) (lf 68727597867123)) (lf 112163272884259))) (node (node (node (lf 684626317392527492) (lf 981891932828155950) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16174669969) (lf 9298167905236374257692) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675162) (lf 74774038741000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105000128732) (lf 120959835799626) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 79724123619464) (lf 927853686511222860) (lf 79724123619464) (lf 79724123619464)) (node (lf 16845856939) (lf 9150666024534118629430) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 8117333081340843999244) (lf 1892547) (lf 1892547)) (lf 3522861)) (node (node (lf 6107389979) (lf 9297969740255699828752) (lf 6107389979) (lf 6107389979)) (node (lf 15638012101) (lf 1004384089891045384) (lf 15638012101) (lf 15638012101)) (node (lf 1126030764498567338) (lf 1098969576328445988) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3473761)) (node (node (lf 3691372583) (lf 8265060162915189489688) (lf 3691372583) (lf 3691372583)) (node (lf 12470512453668770955282) (lf 1004413779524010034) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114357) (lf 9002812842170206535722) (lf 16712114357) (lf 16712114357)) (lf 927848735286345744))))) (node (node (node (node (node (lf 286725) (lf 1080971122617221136) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 8855364980474223640600) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 122608834625592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 93465736577066) (lf 8121147507) (lf 8121147507))) (node (node (lf 900803498022609028) (lf 1116988376039227438) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 30240126951443) (lf 7527082325669036064814) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725987057755) (lf 9002758780282980319240) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 1044946171472969802) (lf 1007727) (lf 1007727))) (node (node (lf 5570256915) (lf 1117004870861127756) (lf 5570256915) (lf 5570256915)) (node (lf 1532085) (lf 9150512904345811009594) (lf 1532085) (lf 1532085)) (node (lf 1597603) (lf 909804095509299212) (lf 1597603) (lf 1597603)) (lf 3506479)) (node (node (lf 12550627475) (lf 9297996761853464100880) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 122604673761288) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 909820588183601188) (lf 7584194637) (lf 7584194637)) (lf 3228003))) (node (node (node (lf 1335443) (lf 963859940656201752) (lf 1335443) (lf 1335443)) (node (lf 7046897673) (lf 6862972507520915324956) (lf 7046897673) (lf 7046897673)) (node (lf 1098999269451923604) (lf 14966898758) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528440393833) (lf 1044928579286925354) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140957189) (lf 1008905279020490804) (lf 1140957189) (lf 1140957189)) (node (lf 29140480991253) (lf 9150404814656219037748) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 1098953083654176776) (lf 14832853197) (lf 14832853197)) (lf 3162371)) (node (node (lf 10182836929063844724740) (lf 1117012567442522202) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 614467) (lf 8855419050058031251528) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 127552744914956) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 10478164982626875768844) (lf 9298275985030361579536) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8043708269824413548682) (lf 14966423564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 127550328602660) (lf 16040911055) (lf 16040911055)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 900827138327379996) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 7527109337371195686940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711868569) (lf 16375513183) (lf 16711868569) (lf 16711868569)) (node (lf 8389615731) (lf 111057922768952) (lf 8389615731) (lf 8389615731))) (node (node (lf 918820095354028164) (lf 981884785264377910) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617327796375) (lf 7600977391653600460852) (lf 100617327796375) (lf 100617327796375)) (node (lf 9298167940976811278492) (lf 1044909887589253128) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3277077)) (node (node (lf 10268893331) (lf 8264825971336519286800) (lf 10268893331) (lf 10268893331)) (node (lf 13758931077) (lf 8855419052257054507084) (lf 13758931077) (lf 13758931077)) (node (lf 7584161895) (lf 8117333085738890510356) (lf 7584161895) (lf 7584161895)) (lf 3293515)) (node (node (lf 188431) (lf 9150368770466037219352) (lf 188431) (lf 188431)) (node (lf 12249124504285601153036) (lf 122605479493652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7718199347) (lf 14764703780) (lf 7718199347) (lf 7718199347)) (lf 3539325))) (node (node (node (lf 1677795335) (lf 837765199141748782) (lf 1677795335) (lf 1677795335)) (node (lf 11745452199) (lf 9150512887853136592924) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 8117233999950018412552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 909834884116725828) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 1116994973108994106) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119897) (lf 8855419039062914973748) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101313244) (lf 1098955282677268492) (lf 15101313244) (lf 15101313244)) (lf 3408159)) (node (node (lf 10268893333) (lf 9297942718657935556624) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 9932996628) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359067)) (node (node (lf 303139) (lf 8264979098121896673304) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 1004411579695415334) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 11140530214) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878285499884830736)))) (node (node (node (node (lf 1106053) (lf 783715955561054232) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 9298122867041077215256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728661) (lf 14966161464) (lf 1728661) (lf 1728661)) (node (lf 7986896983) (lf 8560172049193664806954) (lf 7986896983) (lf 7986896983))) (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 9150404811357684154414) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605853) (lf 7453250292487068925960) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 127558113624156) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 981897981551394894) (lf 12013707411) (lf 12013707411)) (node (lf 16980074653) (lf 9150666026733141884986) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 1098955282677432332) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 14698373275) (lf 9298059812248247402512) (lf 14698373275) (lf 14698373275)) (node (lf 50033081278475) (lf 9127583752) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 1044928579017981988) (lf 7584211051) (lf 7584211051)) (lf 3178861))) (node (node (node (lf 2483101701) (lf 1080947480969109528) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9297942725255005323292) (lf 1400875) (lf 1400875)) (node (lf 103367511432038389123694614) (lf 14966931530) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077753) (lf 97863783088178) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5167620109) (lf 1116991671687872547) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864357) (lf 8264979113515059462196) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733389981) (lf 108860778528776) (lf 121510733389981) (lf 121510733389981)) (lf 3293443)) (node (node (lf 10537312403) (lf 1135030264486920288) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 9150593976835685220424) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1044912086612508684) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 10537312397) (lf 7526974227183351070744) (lf 10537312397) (lf 10537312397)) (node (lf 1679437) (lf 122605478903828) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 909834881834975268) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 918841536836894748) (lf 4764803079) (lf 4764803079)) (node (lf 7315169293) (lf 8265042150715703230492) (lf 7315169293) (lf 7315169293)) (node (lf 2040009) (lf 134155384815724) (lf 2040009) (lf 2040009)) (node (lf 8255266907) (lf 16375513144) (lf 8255266907) (lf 8255266907))) (node (node (lf 1140973575) (lf 1080971125167358006) (lf 1140973575) (lf 1140973575)) (node (lf 135252212596902) (lf 8855355988668131672116) (lf 135252212596902) (lf 135252212596902)) (node (lf 778327) (lf 666609717912698892) (lf 778327) (lf 778327)) (lf 3408153)) (node (node (lf 12282159239) (lf 6420169578360718196752) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 9150593979034708475980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 7231925398996240449556) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 1269911) (lf 7527082313574408159256) (lf 1269911) (lf 1269911)) (node (lf 121509793800333) (lf 14965735460) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 990907372917112868) (lf 16443662515) (lf 16443662515)) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 918829992434565166) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 8855401011470265925660) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139035) (lf 74770549080072) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 134153572876356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1224988445433233416) (lf 918844288233209928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957909034) (lf 9150593965840568942644) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 8560036924712169029644) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 1269787) (lf 7527082309176361648144) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 9298239996915272777818) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 9003056024455457079316) (lf 7315742763) (lf 7315742763)) (lf 3539291)) (node (node (lf 1368227) (lf 7527172385566955733016) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 108862791794726) (lf 136905641320629) (lf 136905641320629)) (lf 878300893047848976)))) (node (node (node (node (lf 1597573) (lf 819744752580083736) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 9298140881439586730008) (lf 2617548809) (lf 2617548809)) (node (lf 14161584277) (lf 1004413780731969604) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 9002920928561263624234) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 900827139937992756) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 9150503890549486485550) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718491165) (lf 765686710691774472) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 16375513196) (lf 2023647) (lf 2023647))) (node (node (lf 14161240211) (lf 1135020368882270286) (lf 14161240211) (lf 14161240211)) (node (lf 16980025501) (lf 8855355999663247949896) (lf 16980025501) (lf 16980025501)) (node (lf 7315693637) (lf 882782500026875916) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 18143888187405) (lf 9298086833846011674640) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 1004384090159480844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 990889780730806308) (lf 7449960527) (lf 7449960527)) (lf 3408241))) (node (node (node (lf 4630618117) (lf 1135014318682636312) (lf 4630618117) (lf 4630618117)) (node (lf 3959775243) (lf 7600869292068403839004) (lf 3959775243) (lf 3959775243)) (node (lf 16577650839) (lf 14093639762) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 9003056040948131495986) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 112710479093899) (lf 1135006073083625524) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170901) (lf 7527172400960118521908) (lf 12148170901) (lf 12148170901)) (node (lf 15101304989) (lf 115457848393736) (lf 15101304989) (lf 15101304989)) (lf 3326221)) (node (node (lf 10537312389) (lf 5756068777307456864272) (lf 10537312389) (lf 10537312389)) (node (lf 11953832472922519257092) (lf 9298276015816687157320) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257831) (lf 882786895388770324) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 8855139800492854706200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59929625469003) (lf 1004400583371014164) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 13288128548) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 164933992267788) (lf 7600977378459460927516) (lf 164933992267788) (lf 164933992267788)) (node (lf 16711950489) (lf 76974940848136) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 127550597431352) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301723143) (lf 1135014320695902262) (lf 5301723143) (lf 5301723143)) (node (lf 3825655861) (lf 8265069185507607035956) (lf 3825655861) (lf 3825655861)) (node (lf 1827031) (lf 76969572335628) (lf 1827031) (lf 1827031)) (lf 3522841)) (node (node (lf 31337759301653) (lf 7526974222785304559632) (lf 31337759301653) (lf 31337759301653)) (node (lf 98531217821735768159698950) (lf 9298276018015710412876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 801722104780570644) (lf 136905372803303) (lf 136905372803303)) (lf 3195219)) (node (node (lf 1826967) (lf 8855247886883911794712) (lf 1826967) (lf 1826967)) (node (lf 120960038027404) (lf 778276) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846315699) (lf 127550597431332) (lf 16846315699) (lf 16846315699)) (lf 95668450910254))) (node (node (node (lf 110510650499207) (lf 963865988708352046) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 9298140883638609985564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003407790235) (lf 9127100424) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025498824900700) (lf 115462009143366) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731956877) (lf 1080973874818842696) (lf 9731956877) (lf 9731956877)) (node (lf 12550824091) (lf 9298276004821570879540) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 7231889365801174908940) (lf 1876131) (lf 1876131)) (lf 3391789)) (node (node (lf 6107127827) (lf 8264952072126085890064) (lf 6107127827) (lf 6107127827)) (node (lf 110514274869385) (lf 9298276037806919712880) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 882796790993436708) (lf 16846250187) (lf 16846250187)) (lf 3375457)) (node (node (lf 303109) (lf 9298059816646293913624) (lf 303109) (lf 303109)) (node (lf 12470512453668972421186) (lf 122606955888682) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028021) (lf 7453286339975785627690) (lf 139104933028021) (lf 139104933028021)) (lf 878304191582781456)))) (node (node (node (node (lf 1597575) (lf 900827138058944536) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 9150666008041444212760) (lf 7046750217) (lf 7046750217)) (node (lf 1810581) (lf 122608700719172) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 9002956957358282653738) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 963877534721294388) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 9150593962542034059310) (lf 1482805) (lf 1482805)) (node (lf 15101305051) (lf 9127264264) (lf 15101305051) (lf 15101305051)) (lf 8658067553)) (node (node (lf 15944596496389) (lf 1117010368419266646) (lf 15944596496389) (lf 15944596496389)) (node (lf 516143) (lf 9150512912042392404040) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 8117477196528920117260) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 85837127537679366701088780) (lf 8855446040869469945872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314784459) (lf 1004400582834143244) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 111055640920100) (lf 16175194343) (lf 16175194343)) (lf 3506545))) (node (node (node (lf 9463472261) (lf 878300893853155356) (lf 9463472261) (lf 9463472261)) (node (lf 837765199679471754) (lf 8855247889082935050268) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761481) (lf 15570108511) (lf 1761481) (lf 1761481)) (node (lf 16712130793) (lf 1044942872669356088) (lf 16712130793) (lf 16712130793))) (node (node (lf 702640716170477700) (lf 900827140072210486) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 8265042163909842763828) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 134149546344456) (lf 16980353229) (lf 16980353229)) (lf 3457297)) (node (node (lf 1677910035) (lf 7526956208386795044880) (lf 1677910035) (lf 1677910035)) (node (lf 13758963909) (lf 8043744298613848326220) (lf 13758963909) (lf 13758963909)) (node (lf 16577781927) (lf 81371108507668) (lf 16577781927) (lf 16577781927)) (lf 3490121)) (node (node (lf 516129) (lf 6862972505321892069400) (lf 516129) (lf 516129)) (node (lf 51132458639373) (lf 1004413777510744084) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 13556596772) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 810743601377476654) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 8855355975473992138780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398278219) (lf 7231790284410349322248) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 7748524331441874059332) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 981891933633462330) (lf 13892722831) (lf 13892722831)) (node (lf 8120639543) (lf 8265105214304626065460) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401457348640) (lf 9395535884) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473693)) (node (node (lf 10330428900450345598996) (lf 8855139796094808195088) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7896134315035445444742) (lf 9150666037728258162766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 7748515297854340235284) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342675)) (node (node (lf 6509830173) (lf 8855256894083166552088) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 14966161444) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306159669) (lf 93469628776486) (lf 66528306159669) (lf 66528306159669)) (lf 117660831105059))) (node (node (node (lf 7379382255801213173892) (lf 1008901984982138926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1974417) (lf 9150666010240467468316) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029609626) (lf 1098953083654012936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 127556905664586) (lf 1056891) (lf 1056891))) (node (node (lf 1204243) (lf 963882483530252364) (lf 1204243) (lf 1204243)) (node (lf 16845856923) (lf 9298276005921082507318) (lf 16845856923) (lf 16845856923)) (node (lf 1892515) (lf 8560054939110678544396) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 85232590957988797898440714) (lf 7527109330774125920272) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13490495625) (lf 122604673597448) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 801734195516096548) (lf 68726792478797) (lf 68726792478797)) (lf 3490145)) (node (node (lf 3154436103) (lf 8855355973274968883224) (lf 3154436103) (lf 3154436103)) (node (lf 14698602707) (lf 11946156082) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 882798990016839722) (lf 16980549861) (lf 16980549861)) (lf 963877532305375248))))) (node (node (node (node (node (lf 155659) (lf 1116999919636250640) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 9150512885654113337368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810643) (lf 778296) (lf 1810643) (lf 1810643)) (node (lf 8121147495) (lf 1098971775351849002) (lf 8121147495) (lf 8121147495))) (node (node (lf 1138699) (lf 1116999921649516590) (lf 1138699) (lf 1138699)) (node (lf 63225610018867) (lf 8043591159733843034158) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555816989) (lf 765686707202113544) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 120960372670546) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 1135019264605519907) (lf 5570453523) (lf 5570453523)) (node (lf 1532061) (lf 9150566947541339553850) (lf 1532061) (lf 1532061)) (node (lf 8929278100447367282850) (lf 9395699724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522863)) (node (node (lf 14698111123) (lf 7527172381168909221904) (lf 14698111123) (lf 14698111123)) (node (lf 50033081294923) (lf 1004410478170505224) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 11408850980) (lf 8389501005) (lf 8389501005)) (lf 3260771))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 1333122666856742920) (lf 7527055294175667142684) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1761367) (lf 1004418178912763974) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 11945836594) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1946296333) (lf 1008913530995081268) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412517) (lf 7379535397975390371892) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353243) (lf 7305793433487435923464) (lf 16980353243) (lf 16980353243)) (lf 3187075)) (node (node (lf 10182836931262867980292) (lf 1135026965952036954) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 680003) (lf 9150566955237920948296) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 9396125708) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 10537361557) (lf 6420169582758764707864) (lf 10537361557) (lf 10537361557)) (node (lf 8634004080183119200394) (lf 1004418175020449804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 7248216100) (lf 16040714415) (lf 16040714415)) (lf 3252619))) (node (node (node (lf 882786900221427845) (lf 918820090991108124) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2885984269) (lf 9150422815860589019164) (lf 2885984269) (lf 2885984269)) (node (lf 1843401) (lf 16376389748) (lf 1843401) (lf 1843401)) (node (lf 8389615707) (lf 14764703800) (lf 8389615707) (lf 8389615707))) (node (node (lf 918820095555379332) (lf 981891933365026870) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135801968418983) (lf 7896125296833490157620) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1098953083654602760) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 10268893319) (lf 8855121781696298680336) (lf 10268893319) (lf 10268893319)) (node (lf 8412634141899923931268) (lf 9150566957436944203852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032807) (lf 765693307761541140) (lf 8121032807) (lf 8121032807)) (lf 3342667)) (node (node (lf 516119) (lf 6715425574329711493144) (lf 516119) (lf 516119)) (node (lf 12249124504285601103884) (lf 1099000914557960212) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577896691) (lf 15570108452) (lf 16577896691) (lf 16577896691)) (lf 3359103))) (node (node (node (lf 40133852209159) (lf 878304193596047406) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745452175) (lf 9298086840443081441308) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357961242) (lf 8559955857719852957704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 120959433146436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892968591) (lf 1116999922454822970) (lf 13892968591) (lf 13892968591)) (node (lf 8120639513) (lf 9150566944242804670516) (lf 8120639513) (lf 8120639513)) (node (lf 942181) (lf 6272640659568023879692) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 10268893321) (lf 6715425569931664982032) (lf 10268893321) (lf 10268893321)) (node (lf 57729259987013) (lf 9298239994716249522262) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449416) (lf 134150351650836) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391835)) (node (node (lf 319523) (lf 8855274908481676066840) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 1004413778718703654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316468) (lf 1044926379994841126) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 878287698908119056)))) (node (node (node (node (lf 1138821) (lf 878297595049787416) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 8265123213309972791320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832787653) (lf 134155384815672) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 882798992701292586) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 878301994975412276) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 9150422825756193669166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057741) (lf 93467615510536) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056431) (lf 14764834908) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 1008919579315667022) (lf 12013723795) (lf 12013723795)) (node (lf 1482909) (lf 9298239979323086733370) (lf 1482909) (lf 1482909)) (node (lf 7047258181) (lf 7453367388276404027404) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 8265060158517142978576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99739700883462732043010058) (lf 1004418174752014344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 1098971775351734308) (lf 7584211047) (lf 7584211047)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 1080947480969371672) (lf 4630585349) (lf 4630585349)) (node (lf 3959808043) (lf 6862999529118679597084) (lf 3959808043) (lf 3959808043)) (node (lf 14430134471) (lf 1004418179181199434) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 115460666966066) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 81000833945388945089052676) (lf 1116991674574110772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 8855274923874838855732) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766813) (lf 891787500258377736) (lf 139103053766813) (lf 139103053766813)) (lf 3318163)) (node (node (lf 10537345173) (lf 1117024662070427760) (lf 10537345173) (lf 10537345173)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1098955282677858316) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 121506572181645) (lf 7600761203478323494936) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688581) (lf 747678908379611156) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 13153894436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473785))) (node (node (node (lf 4765048839) (lf 927848736091652124) (lf 4765048839) (lf 4765048839)) (node (lf 164929563033612) (lf 8855337961075482624028) (lf 164929563033612) (lf 164929563033612)) (node (lf 1646745) (lf 630578717038575624) (lf 1646745) (lf 1646745)) (node (lf 8255135803) (lf 1044956066809086008) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1116992774085738550) (lf 3154255887) (lf 3154255887)) (node (lf 135252212596886) (lf 9150503893848021368884) (lf 135252212596886) (lf 135252212596886)) (node (lf 778319) (lf 747674506507878412) (lf 778319) (lf 778319)) (lf 3424537)) (node (node (lf 14429905047) (lf 6641530507245635469328) (lf 14429905047) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 9298167931624653324364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098345) (lf 7305712375291212873748) (lf 8121098345) (lf 8121098345)) (lf 3457359)) (node (node (lf 1269903) (lf 7600869289869380583448) (lf 1269903) (lf 1269903)) (node (lf 120960038027460) (lf 122608700391460) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880275) (lf 1044956066809085988) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 4899086345) (lf 918841538044854318) (lf 4899086345) (lf 4899086345)) (node (lf 16040452239) (lf 9298122869240100470812) (lf 16040452239) (lf 16040452239)) (node (lf 138003407855819) (lf 882780298319003656) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 990899677409542212) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1224996691971784716) (lf 963880284506996808) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957909018) (lf 9298167918430513791028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 747674511205515276) (lf 1925349) (lf 1925349)) (lf 3424553)) (node (node (lf 3959660571) (lf 7600869285471334072336) (lf 3959660571) (lf 3959660571)) (node (lf 1477237857281687560) (lf 9150666047623862812768) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7181262891) (lf 1098959680724369428) (lf 7181262891) (lf 7181262891)) (lf 3244381)) (node (node (lf 1400995) (lf 8265042148516679974936) (lf 1400995) (lf 1400995)) (node (lf 63228026216531) (lf 122606955462698) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 127554489745446) (lf 16980549875) (lf 16980549875)) (lf 819744752043212816)))) (node (node (node (node (lf 1138823) (lf 878301993096364056) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 8855446045267516456984) (lf 7046750245) (lf 7046750245)) (node (lf 16443400341) (lf 13154115652) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 127554758180906) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 918841538447507508) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 9298077843139431333934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492374438441861196) (lf 9002776794681489833992) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 137455464202462) (lf 1044956067077619804) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 14161436819) (lf 981902379597906006) (lf 14161436819) (lf 14161436819)) (node (lf 138550948823196) (lf 9150503904843137646664) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315693605) (lf 108861046964236) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 51129505521685) (lf 8265105194513416765456) (lf 51129505521685) (lf 51129505521685)) (node (lf 120410416455883) (lf 122604942032908) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 1044932977064558628) (lf 7449960495) (lf 7449960495)) (lf 3441009))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 2483200005) (lf 2483200005)) (node (lf 7181131819) (lf 7896017197248293535772) (lf 7181131819) (lf 7181131819)) (node (lf 135804116066455) (lf 14966997074) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417144) (lf 891820483057057848) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321394720901) (lf 1135014320561684532) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443154611) (lf 7600959377255090946100) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218701) (lf 120955406614536) (lf 139103322218701) (lf 139103322218701)) (lf 3375377)) (node (node (lf 12147990677) (lf 6641512492847125954576) (lf 12147990677) (lf 12147990677)) (node (lf 97926681079912863791333380) (lf 8043708269816829296716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 9932406804) (lf 16040911047) (lf 16040911047)) (lf 3375433)) (node (node (lf 270363) (lf 9150287705672744402968) (lf 270363) (lf 270363)) (node (lf 51132458688525) (lf 122605479067668) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 990900775847247908) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 13355786375) (lf 13355786375)) (node (lf 164933992218636) (lf 7896125283639350624284) (lf 164933992218636) (lf 164933992218636)) (node (lf 16711753881) (lf 630578721870413832) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 134148204101688) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 900827140340645946) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813337) (lf 8855364995867386429492) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 882782497342259212) (lf 1827023) (lf 1827023)) (lf 3326235)) (node (node (lf 31337759285257) (lf 7600761199080276983824) (lf 31337759285257) (lf 31337759285257)) (node (lf 127007486189767) (lf 9298140911126400680014) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 9932570644) (lf 132506789404873) (lf 132506789404873)) (lf 3227987)) (node (node (lf 122056126677134) (lf 9150395792063801491480) (lf 122056126677134) (lf 122056126677134)) (node (lf 990904631520952460) (lf 1826852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309182643) (lf 1099005860212703268) (lf 16309182643) (lf 16309182643)) (lf 107214463729699))) (node (node (node (lf 110510650499205) (lf 963877534318641198) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433745) (lf 8855446047466539712540) (lf 1433745) (lf 1433745)) (node (lf 9224371956933029675210) (lf 990866690986508296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 127556637229126) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731956873) (lf 1117002671837872200) (lf 9731956873) (lf 9731956873)) (node (lf 16845856947) (lf 9150422830154240180278) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 7305676342096147333132) (lf 1925351) (lf 1925351)) (lf 3457325)) (node (node (lf 3959644171) (lf 8855247882485865283600) (lf 3959644171) (lf 3959644171)) (node (lf 15638012103) (lf 1004379691844468744) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 11140382756) (lf 16846250155) (lf 16846250155)) (lf 3408225)) (node (node (lf 827429) (lf 7600977376260437671960) (lf 827429) (lf 827429)) (node (lf 12470404365078690807826) (lf 122607492333618) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114405) (lf 7748434245155675324458) (lf 16712114405) (lf 16712114405)) (lf 900827137522073616)))) (node (node (node (node (lf 1204363) (lf 918823944382414872) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 9298239960631389061144) (lf 3825508361) (lf 3825508361)) (node (lf 2007237) (lf 1099000917779185732) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 8560280135584721895466) (lf 16577650871) (lf 16577650871))) (node (node (lf 7453250302387237781643) (lf 981891933230809140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 9150666020136072118318) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709890977997) (lf 990866690986672136) (lf 123709890977997) (lf 123709890977997)) (lf 8658034801)) (node (node (lf 29139004497941) (lf 1135024766928781398) (lf 29139004497941) (lf 29139004497941)) (node (lf 1597507) (lf 9298086864632337252424) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 909804097791148044) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 10478164982626875818004) (lf 9150593946049359642640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410282221707) (lf 122604942196748) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 458788) (lf 16175194319) (lf 16175194319)) (lf 3539313))) (node (node (node (lf 10000343173) (lf 819744752848519196) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064422562) (lf 9150395794262824747036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2040023) (lf 15571083368) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 107759387836472) (lf 16712114409) (lf 16712114409))) (node (node (lf 7526974222789667537028) (lf 918841538581725238) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772796967) (lf 8855337974269622157364) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 8117513223126915891208) (lf 14832738461) (lf 14832738461)) (lf 3490065)) (node (node (lf 3691192343) (lf 7600743184681767469072) (lf 3691192343) (lf 3691192343)) (node (lf 125907840344261) (lf 8265105227498765598796) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 6567806583544469602324) (lf 15503777959) (lf 15503777959)) (lf 3162443)) (node (node (lf 221207) (lf 7527055291976643887128) (lf 221207) (lf 221207)) (node (lf 59928551661581) (lf 9932890132) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 990902974870536228) (lf 7852679251) (lf 7852679251)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 878300895061114926) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 9150503880653881835548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 67626206978131) (lf 7305577260705321746440) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 891820485607211076) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 1008913531397734458) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 8855401024664405458996) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 990868890009763852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 10330428896601853558792) (lf 9150287701274697891856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486430125394151096454) (lf 9298239990318203011150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 7748524305053594992660) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359063)) (node (node (lf 2214797329) (lf 9150404799263056248856) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 134155384815652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 8560054953404329705510) (lf 68727597867109) (lf 68727597867109)) (lf 119859854393379))) (node (node (node (lf 900799099506311300) (lf 1008913530592428078) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 9298239962830412316700) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956382669815962) (lf 6272640657369000624136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 13556875338) (lf 1056887) (lf 1056887))) (node (node (lf 1812111379) (lf 981896882039767116) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 8855337977568157040698) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 9002776796880513089548) (lf 1990891) (lf 1990891)) (lf 3408175)) (node (node (lf 10537361555) (lf 7600896307069098344464) (lf 10537361555) (lf 10537361555)) (node (lf 128106595131529) (lf 1004393985495842824) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501035) (lf 93462246801444) (lf 8389501035) (lf 8389501035)) (lf 3514795)) (node (node (lf 6912598055) (lf 9150503878454858579992) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 1004418177570586674) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 11408965674) (lf 16980549813) (lf 16980549813)) (lf 981891930814890000))))))
set_option maxRecDepth 524288 in
private def p23801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eea3b3c7bd0ecd1d263de87488e2f1ef438b470b8f7a1c2a37ac7bd0de91e163e487848d631f2435847658f921d923afc7c90ebd1d363e4874c8e2b1f2438a470d8f921c323c8c7910f451dc63c887708edf1e9c3b747418f4e1d02376c7b50dd91a963da86a48ea71ed43a9468b8fa21a2a3c5c7cb0d151e263e7868a8f0f1f3434547858f8e1a2a275c78709d51e0e3c284ea8ddb1e0c27546eb8f1613aa374c78909d5072e37581ca8dcf1ba40e546e38dda072a36bc6e703951ac637181ca82fb1b5c0be400b8d62002a356c6ad00151a96352800a9ecb0f641d442eb86320baa177c31905dd0bc618c82f088cf132c2334429899a10a2216c4cd085910ae266842a87bf133c1ef438f864a0e3a1c9c32507250fee19383fa89bf132426f44db8992136a26ec4c909b93d2e0f78f4a9d7f134c75f4f2583da3c92797c1ef1e5d13860f184e09df70cb477d4efd865a3bf219bc5d7066d3ba61968ee89da30c8476847b786321eda777c32d1ddd3b261948ec89dcf134c77343eb89ae0faa11ec1ef047909060f78240847f07bc11f434786520d1a23bc4d308ed0eae19683aa874b0cb41d243a3865a0e8a1f2c4d707c90f8e26b83e287d3135c1f4420f83da083a105c1ed041508460f68210848707bc1214271812a09c214bc1f1052d10161978404841307b4104436186560d8221cc4d508710a6e0f8829a852b07c414a429983e20a62122c1ef04890d8e195836286bf0cac1af435b86560d6a1aec32b06b90e9e19683a687530cb41d44f458b3e3a7a23fc4d308fd11ee269847a88f3134c23c447d89a611f2722c32d1c89139626884e49e5b0cac7a24f1b83de3c6a282c5051e593d8e2df86709e4f00fc79381389ec3147c3004e6d82020a3473681269ebf05747aec7790d9f1eb43674f5b83b6029c74d81c103351b9637281ca9eb300e419c4f57824e3c2e78583389eab040c7994f5389f21802377c7ad0ddd1d8e3bf87628e1f1eb43874f5189262bb27a7c5e706721cb43d24f4d82023cca7a5c267012a09027a4c6c70f493d1e29e85350c8109ce34b827303ad3d16030853f06c5038e07180df00510ce619083389e8713ec00e820c9e83185c79fc149059d3cf60b7819e8dc31c8c37044e38992138a2cec5350ac5166e2ce859b0a0d3cee0a482ca9e731de43d5c7ad0f553cde29a855e9e6b1a3433d4f33864200e40928f0b06713cc6419806b100d3cbe19685790a0d3cb627d801d041d3cae0e6816a9e53005400e807a9e4f006403d4f2580aa083a791c53d0a721a5a146c1eb05193c8601f816901013c7e1688149029a02023acc1ed0a6a082a37ec7590df93c7606782629e3715e404e82429e331a642f086709e2f261c0538a489a3b267c0538a789a272bc45738f0315e9343e6878d1d1a260ec46954d1d9a1e34741d78d149e2b0db428783389a3b0ed4687cd1f1a3a0eec6874f13968a2d4c2428b4a9e231a6c3384e6f876e0ecc737433b8a2a0cea396c7730e591b1e3b986c69e1f16e434b4f0d8a361d4c3da87a105ce179a785c72f0d931c843644f0989ee13e43314f0789de13c43314ea18a7e3a82782c593063a033c1304f038d36191c2c084890ce616cc780c7bb0f7a1e5277fc5930b0616ca270c4c90d461382736c7090d85025e13a809701ce0e9a384c7b50e11378e2c18585169d35d606e80fa8e4f1c9c10f82191ae91c9e6f182151b351ace3598e6b0a323a52359c5130a2a39b219bc11708090b0618d82c080e700bc19b80730d661c9a329c653043e08546f24efd81260e9277dc18303020e9277cc7c90df93bde3bb86db8f7a1b6a770c60b1dc1194e63a8d770432367a328c7590e99031e32986510a0d030e061800f018d08360f6820c9ddf024c1d34ea183da3a8268dcd1b1cd63bbc7304d1b9a360ecc1d88d269a3739fc1df8d1a9deb08546e44cb1995232ec1d88cb09de707040774ef182e211a2777c3b907623442776c5930b693bae2c981fb04c50f9e26b80e707cd3ba604983a89dcf1964200847a9dcb3b9473583bd1a4d3b961dd83c11a213b8e6918e8f077e399a3bec77f0ef93b8618d81fb0b26098c0e282c28f6f193c0bd82ee8d671edc3594edf8366031276ec6550cf53b6e3af87c90d953b66353872486670c841994ed78cd617a276ac03d01f203023c7c32106751ca639487a70f1d1aae35587a30bd13b4e30f814f059d1cfe39f87b50e493b4628c803906753b3e08181269d9b07740e584df0dc61f243ba4ecb864e16fc08183fa8d8b1e443624ec9808a0d1a763c1410c120584762c6371d871b4c3bf87b09d830e040414ebf8caa11ea042c1ef18d5020e042800d0105042e31e8696821304e4085810903ad3af638487b50f410f9e2d383e69d77135c2d383ea9d73017c0144eb7829205aa75ac4d707cd1cd63b987349d671a2c2da87c70eb31f243c947318f6a1cfa353c6a70e611d162b6856b1b091cce35587588d531aa439946af8d5e1d12758c6f70f361b72757c1e1099201ac2708ead81e63aae3bd86bd8f361af2754c14d029600a2753c147028a00a2752c0cf01e13a8e2c380ab07893a86030820e9d3f134c1cb83e6839307240e0864905e219cc74ec7150f921ee274dc0a701d509c60f68271047939160c08183075138fe71f8e45077e38e271fc3b9076638fa19ac3210669) (q (ReplayFast.packedGroup 6 0x37147c9806b03ba02a407986b90db60c240d0816f15613e464eb8a3f1f062bb40b98f9100e202cc2408491090e2b3c57386551f393e7e2b385511b8d3e7633d8c7501f2107c1ec4f9b8a3e158a7ccc309156202b47cbc16f03413e4e25e8ace9f233e0c5768ac11f2628fc0598491159e05cc19e83cf061209dc5588f1b151608bc6c340b39f2628fc7c18aed02e63e44184827715622a2c1178f97016608f46c54f9787aa3c6c6c54f95812603127c9ca3f1f062bb40b98481097a3e4656780ad03ba0c2413e8ab115e205bc3518f8f83423e3677b84de9f1716441a583de9f0f01bc0794f8382e63bfe25984e49cdf1b6c366417395ea05cc77f8e6f09023e0c576869d091e12145678ae703063e1c4eb812f036a028405c897900de078c0798f898d7a1dec2714f878d3a01c40f08f8712f2138c3bc877b0d9e1af407980f1014207140ad811903693e1e0f0869d04fa09dc5788a8b0f5a3e167ba84e29f0739bc7c0c48109c93dfe0d984e49ef30e1c1a58e729ecf0d2c1b74e6f9dfe05cc57a8307156219247378aed0d3a3d9c4bc806f03c6137c3ba87770ef61c543d186bd0ce603c4079824b1ee707041784f0d80a601fa737c44b15ea39bc576869d13ae07840b984df0ef61af43bb87a300e23bfc1838ab10c9219cc2c18af11ef209e44bc8ea5151539be0b989d700e23bfc1b28af5060e2ac47b38979010639ba77fcaf5147e3bfc7b98f0c9efb03240784f7b8b2216d2786ca3f02e62bd47868aed0d3a07747bc897900de137c3bd80a70d7a03ca7bcc69d04fa09dc5788a8b0f5a3dde26f8f758efa1e72786c44b1dff28fc57a8f0d1dfd3dc63a686b69dff05cc4eb8a3f15ea3bfc576869d03b2137c3bd87990d7a07642bf897904fa09dc7b84eff95ea28fc0b983651eea020c13e827715e22a2c272869b0aa2160c2c985af0f2a1bd43d182570ce602b43238efe9eeb275c0388c749ee7124c2258aec9ee32bc454585511dd93dbe2cc82629edb1b243754f258a6a3c927b1c0f11dc616d2570c1a1116303cc322c6bd0db91836399872a8a57191c23341739582113c45883070a562b0457a88b3115e275c2238aed09920784306848102e5183634e86450c1922c645889d7089e2b02458caf5147e22c457681dd09261a7429586451582183621e84df15c21de43bb81410c1a1d843d18f6308513dae26f8f698ce63ab63d18776954b3aac07848b1888e2b02396c72d0dd122b63c287748f931ac43ba457f80d6029c079452b9582113c295454583c602ac75684de8a5715141838ac115ea22cc45789d70a5612042238aed099207840b9c48f090a2b3c57384d3030615fc4bc817300a601ec01e803f0369014e028805303ad05ce0358ac1087a2b840a0818309a62b3c19e8ab10632064445988af18de31b416d8aa50f9206d462c80a1016a02ec01c8ea9066a075c39780c90d9203ac09386b702e61ac23e4c1831dce04d4096840d053211ec23c868d073e3aa4167457f830602e47b480fb036a036406d8135025a00a2295c3071562192445888ad1ece25e40ef806b088e2bb434e84df0eea1ddc3bd8ef90e2a1e8c35e87c90ce6160c2bf8af104f22a2c067822f04c2097407582f10a5607f405180a502e61ab635686e89cdf31dc0d984b91cde313a7b3c27d1ece1a6c5784f6983060cf407c807500ee06d41e8812d073e00a27b3c64904ee09f45458af1045e160c12886730df61f122a2cac1089e15127a8c0a71de73bcc0d04f459e8a2b627a7c1cb0f113c7607785b31dc71b043cf4545958215147714f158b3e0fa22a2ca3f15ea1514786c48109261394576454580c6275c57a8545147d3bfe567849f15cd15160ec844715da1a7426f87770ef61b6c37a87a30d7a1e642a28979014e1dfc0e081a09de300f405e801700f53b962c18da69dc7275c57a8a3f1582111c7a881d91582111c21e8aed15c21a740a084df0ef21ddc3bd86cf0dea1e8c3cc854512f201ac63b815b0832106c08e8c6f18fa19d628c8f4e8a8b22c4456827704fa2a2c57885930b06094433a85af046614342f385450f2213aa770c0b500513b5e2cf85ba9d9b191c1ca4e9b87c20d8a737c0ab159d1f4634e849309bd1f3e3be84de8f9b1e642d947cb8c8e2b9a38fc2f10baf1c7c3c04117822e175c14c47c98ce2144c33947c7808604223dec4c91d991eee1568f0c80e70c840394097865a025a3dac2dd1dc1194e03186528f5b1a6c77f47a78a263b5a3cdcee51dc51dfe0ed8e9a8ee70ee4737476b805e3c52391c31d1e390cee190833a872b132c7784261863a09821c8c32507290d36191834c86a70c8c1a942c386360b0a131c31d04c5097618e825c85db0c941c8428f86320bb212fc31d04bd07ae0f5828e87f30c9c1fc434f86460d3a1a8c32306a10d56191835487eb0c9c1fa43f7864e0fda234c4cb08d10f7626783dc88cb132c23246e38e461b8a38fc7230e3d1c4e39187128e0f1c8c38346fb8e461bea378c7230de11b5639186d48d831c8c36041cb8efe072a36fc77f0dbd1d2e3bf874a8ea31dfc3a8473d8efe1daa35fc77f0d7d1c863bf873c8da71dfc369417d8e4205f2005c72100151ad639086b48d5b1dcc356475b8ee61d6a3ccc79b0f311d3e3cd874e8e771e6c39d47038f361c0a37bc79b0ded1d863d687608e731eb439c47a38f7a) (ReplayFast.packedGroup 6 0x3fd602180bc9fe7073c23e4ff180a601ea7f7c53b06c122be120823d0af222ba7f6c7610ef13fae65c8c75042e32023b3c7670eed3fa60ef806b01e13f9e06880ee9fcb12f41ec4fe38b22034478e4fe1870a0f9a7efc75f0eea138a7eec17f030200a27edc13f02c13b8e2a8806f0b623b8c0794fd983ae0b1413a46e78d7a1b9a7b1c55100de3d8a7ebc73f06713f5635181e30e46138a7e9c44b01053f461c38fcf8b320f727e6c5d10d2d3f1e2cc82609f77033c2c98f1c9f43033c0774f838d3a137a391c77b0f321af43ba8ef9019e164c7768723043a03c27aec16f0c920bc2774c22f05e13ac603680f08ca7060c3294cf983c601b457ac4e31eba0582576c0bb026a06d2573c6a31ed21382567c64f070e11a2560cea905a12ac606b83de9517124c37e4a3f8cc211fa37ec1dd014e138437e877b03821af407749798b223e82459c043017d1d2e2c0869b092a05c432383870ce61d2c23448af831a11f2372c6db0dc91f1633985ef8dc21f12059caf5062602ca2abc24d19f10e760bd864f05e102ce45788b3073a2bd40598481147e3eec5768acf090e2b9c32a8eb10bde155c560827d12f201bc0ee830904f22ac454580a702de033c11780f30d6e3be438a825d9f060982059ca3f073a09f44bc8fbb15da07741ce8af501660c2413c8ab11516029c0b780cf045e068436c86dd1df21af412e821501d52b3e57a8313159e2bd47dd8aed073a28fc0ee8491061209f413c8ab112f22a2c056816f019e19160d0864501dd3b9e7738ee88bdf12042f7867a9f2712fc7c94fc182920b4257acaf51f762bb41ce80b31f820c1c558864904fa09e44bc8a8b03c608bc7e18acf097e3f1c6ff8221043e084c70b8c8f1bba3f2629a8fc89f832bd41ce8a3f04fa3f044bc4fcb872e0f3a7e4c05504193f1e11e8f1b016a0f527e2c39708f13f0e34e848f0b0e3daa7e0cfbb15da3d460f1869d0926137c3bb877b0db61af47a84fbb9dfe3eea7dfc53504193eee27284b515ea0e742728481147e3eec567849f088e2b9c560827d02e225e40ed806f014e2b827ddca3f09ca12047df897903b602a42238ac100de3eec0794fbf84fa0e727dec14102c13eee35c86db0e9206840b6817102de2b9c55886611d460e1424e847c9f7319140754fb7896a13927dac18308f93ece2c883dc9f6314fc1b04f9f8b0616c27c8c1cf01f52bc60b8848d0f97191c234474b8e7a1f0a1cec7cb06260e72329c39708f90e7651f87cb0e960c247d78aed073a2bc4558816f12f2029c37e848715ce194c7cf46fd83ba3e42329c1dd0d4616de0688f8901dd0e7657880b30e961f2c1848ab11f5e2bb4351839d158215447d98481090e2b9c32a8eb10ace09dc7248a8b0426164c1178eed0dfa097a1cec0b315e21d2c3e5830915623ebc57681dd0d4605bc45988af1f6612042438ae7067a0e744eb85b71f610e7632a8eb109a60c24124867b07b20f3c2f78f1b073a141c79180f90ca6323a7d9c1dd0d4605bc26f87770efa1b6c0d0824d048e3ec6382871d0f3a0bc434282770b5e2a2c10b825e9f5f12dc2724fab825e06d256cc39b013d1f2e578874b15ea1f2c7d18aed060e2ac42c18fa715161a6c13b89791f3a12145738fab15b23eb61cb83e69f57078c2c88fa99f0a16ca7cec69b1f3a13827d3c6490f5a164c1178f738f263be438a8f7304c10726324867303921ee477c82609f4712e427247cb95e22bd434d8a3f0f962bb424981dd09be160c7ce47cb95e21d2c57a869b0b06111c56085510b621e543d184e50902127c3e586729f3312c42724f87872e3e060c6866108f9344e3e787c28e973e643a58fa715e22b042a88acf0b0a02b42d8879d0d7e344c4bc81db1f0d344e1848ab115e22b3c2c28ac10aa216c43ca86f504aa16de1178fa28b6316dc34085b08e972bc47cc8ac10aa22b3c57a869b0b0216dc3ce87950efa1d2c3d18fa9147e344c576848f0ce619241838ab09a272b3c7cc8ac115e2154457a85810d3616dc3ce877d0e961e543d18fa9147e3e0433986851a26128c7474fa995e22bd42c0869b092a19cc32186850c92344c558818d015a0f141c2847d093a2bb47d2c1dd09bd3e665678af1088e2bb43518fa515ea3e647d3c313147d3e660ee849109be1ddc36d8f989f4b1a8c2c0848f1f3a136a7d1c27715153e763bb877b0f461e6433986850b653e4e19e83d89f071a141784f458b1609820b9c22f04c102ce0b983130165275e3be84e2816705cc45988af147e3e0c57681dd13ae02cc2408491090e2b3c57386551d623e744bc8f930cf617bc2ab8ac100de3e8c07880c901a23d127d1c6b90dea0c2413c8ab11516029c117824e8aaf166c19e83cf0b760e742ab85069f3f2b641cb83e704fd3e7613e81730166120451f8f8315da121c57386551d62275c7c9caf1089e3e7c5604eb18bfa19ea059ca3f1f062bb40ee8173016625e41848eb115622bc4053816f1f23138477b81a09d630c2413c8ab11516029c0b7822f03423ac412749d7947e3e0c57681dd02e6275c7c889791f2612042488487159e2b9c32a8f9d06ca15fc22c86b70d7a0ff43a6877b08ee138c1c283970d022b647d0c0d107b93e7651f8f8315da3e4c2488acf09023e444bc89d700d62b0419e83d9079e024c05e803d18e93e4e0b98a3f1f062bb44eb8f9112f2))) (q (ReplayFast.packedGroup 6 0xc8c35386ed0712426a864c5c10519431e26884d31646292c2498b289fbf1a840f08fdf2085431615882a917953d661b38f58a18713542698491090e2cf2534c4d109aa134c52b8a69090629aa85ec485140142460819090a12f1d4c1fc4c2f820604045ff45cb89aa134c2e58404984317343004c15820617141508f3305b60a325edcb9703322f6a608c2f3059d2fd63af87a88e7f00f439f4be78d4240fa39fc0550e7d2f261108bd68d5f15ac3574ba1803e004405e4b9b897e06d25c2c1ad1fe92db601e80f900fd2c9e01b8124920f00f4040473f81f201ea374c4d309ae0f2477e4669973642c45d04569986211746244499893229fa01ac6690ad200d485886b584962f22334c56917b9179600f81388ad300d485883f289332db42438b7087e709341238bf4876f043409c4035806a10745e0438f857e2f8a1bcc6a507e61bb2057c3d3098900d65e08421187642f40508c3f0d22103437483210a1e00d41de80af06f230bc61985bf0f1e1c941c786ed0cf60f5c618866b120d0e3e26a84d70a52149c5f38f2d18410de661f850f06f20ef401a83b70e7e1e3a1bcc40d186d02be20680af185e15ac62440af815e30b20a1c4d509ae0de2057d0bd0ad6313427490bd18761ba41de8035187e143c3c787250ea611741fd83f5028603f43988089071e425c2b7872b0ee21e4439786b50ad22f5c24c85e50bce0ab4334822317062e0405782f3001e090a334cc3f0d2a134c2278641170a0db459345e58c5a088c5c244998112028426884d300c600fc0b480af0c5a0f445a1902b13f102be2f285e70cd20a7409c8191015e12643a1c0d120311ba62068c3f182a307c60d850d0b7e304486186af88ba0c941db87430d5e1ccc374800907f5304626a84d70a52149c5f18f2d1821430e2b58c1ca183015404050bf821a0a6285ec423217a2f1284bc45d212d42f61268bac8573173408682b905311e1e3d58786a17716fc5078ecea1733ce431b50b78282078434e8f5f09bd42d61738ec680030ec42b587570e661d04395839300020cea025c04b0d491aae355872a874b2b2c519848715910e8e26a84d309ae0e941d1801f09fe1012859d0990e5d42c626984d7013a15e41d550af8b9a0a6206ac0170179034e06980d50d493d2626a84d3066d283e7a485e8936326c48578a0f09262852857c487091a286a7e3c0d71f8d2d0626a84d3167a12145a050ad8d2217fc33d5037866e10921bcc379206d42ae0ee90a709bd42a635184e1214f3dd42da50a5854a2e7219bc32f066d40de02b835c9f6301847d849b1936240dc4d9508784ca08321dbc089076e421a64ac2471929428e34985baa143195423b509f848213dc106509d8af20ea284dc52706d601341a850998d920492101c61f207108060f3820104061ab284bc1070b8a0fea84ad07d0f11424e1dd833aa12311741fd508f83220312846c011003e0302845c01701814226008801f0189421e22e83928e6b1cd437450858e4a0ce283dc23f20f608f2841cec302b9420631680b2a0ff13fc300457d8afa1bb2122c579013a09124ebc56f05d91c464eb8710a0fb133c06b81caa0f713dc00b8210a0f319942f4434d8a4e0d3283bc05706c141d6045856f072541ce1bd8564a0e30dfc837c041068d41b6290837b1d9141ae0928f490bcd0a562e6829486a701341a95069883e1902217c42f06ee419e2998360a0cb1e442f34eab9d5641227e6c3190c921e122eac5d51f99418e3248672a0c3355c72682b11b3d417e304862e9f9f035c7e7505d8e6613aa82dc1c101e141663e1877d09b540260f180d12012138a75cc1d702223ae282bc543070541560c6866108f53ab634e8eaca0a7036406d8028a0a305bc827c64905dd413634e848509bd412e24183871cf53f9e0f18fe6a093078c2715047845e3d72822c4930341410e0a0860908514106754802905220b3a81fc1dd02e2121c7c74e8385be3a0a81ec2df027e182c1614de39bc62dc42c38b4aa077182481887b10efa1d8c27181b908513dee2a78f7aa073053c21c5037890a26e281ac6471ed540ce0f08160a06318243194e83827e40aa731cd0f0ee6398c1df8e828223045408881d694eb123c248848314e940be2c28a1ea05b40b42478493135940b65008491137140ae3508af583c22bd2814c06d1fb505fe25f8aed02fe00a2813c6a30b06191c2428672a04b169c07383e8a047060456cc0e115b1408638a82f09dc3193c77047cd867a12f47e54567892a160434d81dd0fa21f347b545658aca13b42b34ef383b61afc36f8ef2a03b02a480e501f81a240760ed87d120373aac0774fe38d46078c7f146e78dce03ba80cc1e31f133e240785017807a02f2458c8b103351f2626481410f92138a80ac06d02c1404e2bb8242a023047c0ec819ea01f191c339500d8da61c42805d00b14f212545a6500b8926123c52f500987ba401e3a7877a82ff05fc09681b4a00b0a0c3db4ead89be3ab43384ff7880a10920e4c22f03913dae34e8f6a9e0b0cbc19684789dc308bc7828ff705e1051e1178f04828b12fc0e68147028a3eac5768ee088fb062c23e50039cde066a800c69b03b6160c0538f1c9fff061c0eb4ffd88fa073c75a4ffb8c92191c5834ff98bde06827fbc7170dfd1f160b786490f8a06827cec5831f391f363bd86850f99) (q (ReplayFast.packedGroup 6 0x470c6408c74a387086410f8d76a38337946cf821519393fae8db8fea9903084c64051bf9b4a379c10a8ca0a37b154c2a88b50a37746ec10e82231ae146ee6c682151bbd46de8db91b9843a088c6bb51b79b8e08546f74c5198a2092462751b58496361a8d9c24919cd38961238e24992b315c64a8c7aa36300e433a4c5d806e31726fec5151e65366e6fe82491b3546be35190a6a31f07748c751a98d4646a28d6c71b0e063f1a8d5c013004203128d4c5851f51469e1178fc6a34b450c2a690a6a34715342da50d182e2121c86851a1845e097a8cfc6a31f5117d62fa8640a33b0e5c1f2519b83a603ea1ffc3ff08b1455e8ab86728baf1dac2eb8f5ca1f31a8487c90cc9ccb129c33d4e6383063eaa687c1e323351dce24a898e877b343c731877307820ef4732519b815212447c75199822e080a7a7c4cd0c123d3a8cbc11902b946562c090629d3b3a747ae47e38fca1f8c75451938d42182487e46678f0a199c3174355809e0d528c8c1e3225d44263509108a20f076408f9106a31f05bc8aa4d138926344a89ec1e1227916a619585a8a31b0c64456516f9a7a0aa46cc4d6da2de35b22d4c32d0b52462e06e83e4a3130a9c6aa518785ca456a8c2cac3157a121455d51838a6e0d6a742ce85075e39c28c0c17102de2c1a8bfc495091a2d0a2d4c4fb0b5145f6047808d03ad45ee02280bca2f3016c1af43df8c120d2c1ef842aa2ef15cc12051758132075a8b9c00d002e03128b8c48f09bd45be2ec86349d3b3a7483148ad899222b441345ef8c8e12340b885eea2db123c2428ac8a2d7121c0b887bc9f1b124c7c69028a2d315cc11f50838c1205048418636a2cf160c2c28ad08cff12a433f4f1989021092558c34b1562138a297c52f0ac12ac68038ab08bdf067c2f78f18a2cb0b3c166814d0419456e34c915a833b04640ce515b83ba456a2d4c5010b511006200839708ed458e0218138a2c307b40f882cca2b7124c2f0915b09bd11fe0b6847ea2bf14bc2af50db8b4a436a6dcc0150046031233fc40121d518e66dc83691b6118d631c867f0c69457634e848f09b5456e3bc87770f561e8c31986831e3145568aa84dca2b302b481f50e9827e43a28abc5ef033d0a3e324828e9a27344c8314163815a058a8a0c69d15e939be7248e4106ce38ea257c4af1f69056673781589baf420c3194d978d42138a169c14f05a535b66b691411b2e375a71ace351b9634dc1548d92a2ab3bdc8674d9785520ac46cb515386120c4414c514da29a371a76dcedb02c14546316902aa2731a7c2a685ad22723d9a8a7c119084936b634f8daca29b43946d7514b815a12448a442c1827e0b028a4c1dd1f2d451e08f9002a28b1824215471183c21c428a1c6a309c545066b68d3aa0070764801815c87bf07141ef47118e2240f26d5c36d06d636aa89fcc751b5e0db46e34163823e058a71fc03b0f1d341630582df0c6d340e08981d68a5b38fc6858d03076234121fec3fd08b10d562968354a27b1a84761c1611d8618ca89dc14f05a144e6390879c9cf3331473883691cf1447e71d8c9d06d23902161c70d05853fe6089911e834b05c47fc900e83470e040404163834606dc0d2415f82c606e40af5137897e0f5a89ac48107b144ce02e820ea2630aa46985115811e44526e0c1b3079d0ece6d98ce307663702897c6a121f944b62c18585163144ae255867aa253160c6e446fb8df61e7a893c061041944960568ce29d8b182c7628e76a2471784598510f98ea443c6d75121831a060c18b443380be10cc1b0511f85ea0a6268fc585015a0e1c68f511d801e005c040511b8c1604fc7a751198d42445e0f084e281ab003406a5115835202f287fc04321fd444e3238784a223023c0d480c4a1eb003c87a510f86d236d2886c02b18dd034e06987a0a2170be4121510983ba43f27afcf5f09c5441e0ae81bf033544160d980c2a20712f426080c29cbf0dac1b68e5ea203178472b48ad8c9e22b2718c2831c6143fe0d68139003e02f2088c111080943f685c84e2a1f7182c31b50f99e72138a6d6c5ad0c6e1eac3cb4cdb8f3216b21dfc3bf1b5a0ee466b43bf877e0ec466d50f78122030287ac01700f9411608090c88f9307843e4457f83b615fa81ac485206940a60ee90449cef077c8144cad9cee32b2870c11321c1209e0ee8826a1a7121c869507d81f2405a7acc50f1eb140e618e907c9fa3035c7e84acf82f62b3a576c4bf15d93bae18e8eea8fa3187c81c476b83ba1f42329c4ad0ca50c86190876aa1e7037478a4ded8a4e14a46f64f95808a0f247ca50f18a3e18fc1c0859ca1df14bc2988696a10f14d484350718a4241c2160c60b058143b626f900707bd43ae0c1847aa1d301c416d90328abb13ec279855ca1cf017c1ae4e5b80b6075a06dc0db03ad329e6538e5b1cee0dac7344e5b995a32a2653ce5b195a329a72dce771cb543961b38db4a1c7315465d824d18e938d671a82a5056238ca71acd67054e35426b6cd6d1c6a0ac46a94d6d854e0a946b64e7786da0da473b4cad99720d9c65650e183a2437e2ea8298a073102c81c4827890e137a412c825104e141a86ec76f0ead436e2d08506893f127c27250d98b061a6c2d950d78122090a86ac68f0cf53ffe2698ffea1a705c486750d183ba067a867c1dd034143363509030a19700dc15890ba8713) (ReplayFast.packedGroup 6 0x36541518da2a4db0cb419790a0a4d716448cf5001a4aa0ca419683d7077a23ec42680d104f2240c2c880a720022424188889703e63372934c387113d499e068859120014996932848d09262482932c855090a214a931c0a91f2d49860d68424a4bf1dec35e8fe6a4bb04dc212525b817a0f4292cc1e301e2495e35e877b23f949562d3832b065a039c1f5525380d61fb2928c59f07c5493e0c18f049d77039c75d51cba15e045c0898ebe829b185c16782cd03aa05348e586969e8f185c1668f4722c949360b781dd0d42209c3bc87750eee1eac38a86db0f6e067c15082a920610ece1df83b2a4972a0417389b8a493004400781ab031d491e89082fd1e110b0e30582c2a48b05bc24880ad1f1d490e24981dd1ed547362378424a0ff04fc16f90329d3b02b40d24e718d3a124c74e4db389de41fa6d8ce71239a36cc2858db0a2c706b48b141eb8b8207aa76dc1411db64512920c58509223dda8ffc5510d4647fa91fc66d247b3c042d75133829244ca785cf0b00050b4e30f82d29c0f395c7038d0ca47715d423583a88af302742bc82408afb144c2df857d238948e630b8fc0a3d318248f441a5891a06928ccd1991da548de05e8556848b08f40708244a46b17cc33d4acf89f213c42b14769a0421b623a7c5d505350f761c3864f02f62b3c234876903761d3c1ee506b82de0baa201c5bf020641aa0c3c187080611e2919c26b041903ce17a829a81db03b40dd80f28dc70c6c09f86e28ecf120c1c3846989be1d9c23452318dea1bfa917c219043a18da8cac69b23291bee12886fb0b5d381e1258e068f9f1a8c3e75175847a02548ba50a78d46429c8fe522d89ee13fc14c9164a4570b8417380b29043208440f80288b8b041c2e252298d2614e416851ef8b0a161c5ba50fd89ee13bc2af50fb89f613cc2af4e0f89fa13d42af4d1583de47ba681c14b1a06185c167429185220b2a66bccd71c1e36cc1238d149f3718fc7cd42c38d42154c16e81fb21f643f43d481b90585474e0f391d2a44f0dec2ce52258b7e0fea911c49303ba3ab2910c66f0d0a16ba7c7c1dd1f1d487e299835aa43b062c90e441388260f3a90ec1870051486e2cf852e9d8b0b7c7624ff387c60f943478ff2947f063451f46598cb21974283521981ba0fa230cc5310c32141a90bc265224d1d6e3ad87a4a427133c265808b0ade0e428f1c0931da945e6020837523c543761f09178a16b024c06043f58b7e132c26683f49fdb132c26685bf092e43741fa44978996132424b460d899613342df860d0675125e33584968c1b18341fa45f1811a024c75a434d899e13341a643f78996133408183f68b8b171414643938ad60e4a215d1431fda10aa091c0d7024509168b482451d6917ae2f585f121b5427630b86969dcb07cc7724e0d83be01ac85a4e09813a42726d5c061242532262ac85550a0d185630a864098df3824706836b191118e66378dab0c7148564e5806b12d5484e29f835e98df31e4637836718e14846038806f126d404e17d9012a41f13dc2778562a41b2ca41a58b568ba70d2c53345cf8ba6173c34b498783b2076c49e45c993da01ac4c345c78b92171c34b520b83b6029c0d044018cb2100232bc657060504b6096813501c53dbe06b8f6ea4131df482452078d0e18da902c3492049480e2c885b2a403182431b5145828245121aec0e70b4e0d741f351ff9f0a3bb280ac1df202947f63519048a3f71a7c82487790ef61eac3cc862f0d0e16d28fcccc90552334a898d1311af947de0f98256a3eb164c0678f62a3e714ec34b51f187560f528f7c1ed04e90d7678d827480b7016c1ae51a38b26098e34f91a2824716647e7812304c521ae43588d71f4e23e28f6c5910d3e15342da87970f3a1d843a883dea3d70cb419483cea3d3153431b405180fe014402b83e8a3cf07cc2a782e31b4947961ad836100b63ad28f1c05700fd47860ed80a7034946962f98640a1571a3c2dd41298d3e4692091c7510e09000e094800302451cf635190aa8b5b0e1c2c8869b0b02122432385ad0f3a1cf43a8846923bf07041ee51d9865647625b4cb6916e2123453b51dd8aa216c2865c51b2195473628e91cc85830b7c160467f8cb219fa257c655095d44ee30f913aa24f14fc8934379864e0de275cc32b1d710e262938388a35f46bc8a151db96562c942438a4ea3b314dc2834de59c92379410b8d9e8e531a8426f43338b121ca419951cf9a0e37fc1238d9e9c3337bc6c0c2131b8d33d600880190101155e2ab8e191a4e091c6e44cd799ae09341258d8099af33d41248cd69c4b37547128d2ca36b085c692453980aa14e2238c09b08e2063a73ad1b51c0932d67448e7506d632d270cc5571c313dde3518f770b6546d66bf824b19a9155e8da82490aad46d68da8cdc9c0b369c68582471c0946ce12691b298a3473c62851b3842a46ca77acdf11dea32ea8e7c24b049a31aa641cc831be6375410a8cc49907473c63d82171905473e11191cea3af01c40b051d58aa6154450e49d78116275a6f5c21f042a37aa6bdc2191af5474e02786aca3a33a9c0b54f338206146479951cf9af208746ea51cd8a2a143c6ea4e718a22145c28e8e708a7314e410651cb8a7209b41064675805e19d28e4cde90492376a8e3cc93042e31fa8e2c5bf0bd1470e248915583ba45528e0d1c11903)))) (q (q (ReplayFast.packedGroup 6 0x12a4493923f10b605ec18588eaa4d30cb4197926902e205bc4938a3f11d549a641a81e112661a84933848109be1dd491fc83511c60784264923f0112222a91fc31d0d62033c06b923ea4cf20d4471893303c23fcc194832f084a046488c87790d9e0b9c0ae48e386560cbc0a0813f11c5494606887c89fe717649288835126607843508ff30836493c493926709be120c8f589089fe7494449986a1106a07842ec885b1fe6120426f92678ef21eac9334ff38112222c7f987b124cf0b9c9334ff38d420784195832d065e1df441389271e0a11dc7f9816d039a1a3448a90390872050448f52678d420cac1978633219a182c4715251861e106c928486386560cbc431820310ed4996195832f0c12182c93852518bb2494434e84d909920cac196832f092649944058859147e3c1423b81e1108605b40e681cf0d1a190c347831907d610e442788510282182484a8089107142562cc9094a4a30cb419792510c8619243238477060a237292fc9170406231a928d2231d5a0784405523f9012152448a47cf8f9e1e728f3c58b07c5474e06e83eaa30f0c748adc08910fd44a62c8859321db243c92a887ea19f433c25f84c11211433e42684bd10b542e6194832d1a3524462c989109d9b0e1c76650a981123d0c79d5027863a022442f501b83a21a5a800c61705993d0692f91fc9dcb0344772889b24aa217a781c02320f93b9606780d70fda152444d4ded8d3a3e326dcc329065a0f4a68fc5930b2221bc92a88fa98b712042478483126649b4492493184062472471c8d50406247a45dc2d922b51fee255926c8a930cac196918a8987129c93644b983c603ba251c1e307bb406c26f43b386520cb4143cdb91a350a16195832d24a1053649888ab125224bc418918710ad02be194832d097a0f3a044c27701110296194832d0172130c1eb4089a4aa05341ee80af0ff6238c13c8c5b0112226c45582850f3a22ac44d85910046140400a90d9014a22da142c0d109021df43a884e11f66229c25c84a324d2225a052c30d0986090c0608556811312d40f988bb003a0af427d820f0a06009c14b83dd0902495418f832906560cb425f83b311f6240c48080d10b22078c35190ed215233746f68d931b7a35dc6e48549014a022414382850ad6474a62dc27911c60f74240925500460054427883d10ae03442c880bd03e6347c258885503c61a8c27090a91ec61dec2a788450d7a216462d84571015347e194832d07662132471c279062212041879255109e238c42d4c5ba4aa213c0688fe88ff7053405787fb18b60c443fd4c5b815e05342409255061e213c42d827911c7215c2c8869b21b21e543d183050fc6210a45dc023002a12fc06047fb8ff6316c45d8d1e919b078c7bb48bb84f2120492a8503004e06ac0d88307053222ec7818823106a206c4098f29106207cc2c1864918f61a6c2c88ee522de089491f48bb9182235446688e311753c0e0a48f3f1e761a5413581d69a3f20f413c885710b607cc8944c5b8ff6248c62d8313107a09e442b90fb23cd316e491831310b1248e28180270626202c42091531e811fee1ee81530ff63ca400a8153004e0c4c41e813900d60b8462d8c6d056219e465247fb8ff6054c1ee8f2911af01ac46b48e38d36164478187e291af0b840f98c6c8ff7054c1ee80230a0220f445b8f2900d609e40d983071156090c2c18c94815f05343fd8279015d0efe196832f11ae28fc47840af87ba029c0c88023002a02f40ed848124aa0cb419780af1222034407786b90db6482c7cb817111c628fc49140af87ba029c0ed848124aa02bc1df891511d603440b78644877f029c0ed869b0b061f1493388da815f0cbc1968a3f07ba0c1405381db015e0efc0d2c8b7113e1a6c2c181a4877f0ca419681f319c60efc2c184b1121102be0c88329065a02ba402c2db11991fee0c88023002a14041848243246d1d2e195832f027e050425dc8c9096f080c48c44a191fa1b8c10188be87bb49540118015065a1fec1ee880304f2201425d87e7017a1d2c25b84a10ff2347c3ff474b900a1d2c4044f039e02436225dc591097212ec25187f910123c0c3ff474b896212743fc874b0ffd0f761ee827910090f761ee87e703ba120435184df0eee1b6c3d190010fea0cbc1968a3f0ffe05c424090cf204e02b440484bd0ff140063518481229202b43fc87e3097a20223f1c58320c512be3f882030ff90f7613c84810fc61fc418787ed05aa49543fd832d100a1644351900109860c3425787f90fea0f743ff500190123b9440247e38a06009c01180152002201c18786170fda09e41898307100a202414c8ee5059e3cfc17087e2a003400418787eca0030cac19782030ffa182435082e304f220142a790b909b505360a682792002113440388050a9e201c80084471006113c21e87e50ffa07841739192a0031fdc00e84f3065213ec00a832b00fe1584653414da0020c4c0a645058a0a24ac351892e8a0b1a7c3508928829b09e428184f300461404194832f060e0c3c121814d0c0210940d6812f002a009c00e802306520cb41eb83bd10422424481922b0b0638120a6c503060e009c187829909e60054280924f0cc6007427d814d0a0a09e4226807f1cf715847f543b1876239ea800c023002a02f480052719082080c428526f8d3e153c7064d959ba6) (q (ReplayFast.packedGroup 6 0x243c06b8599033d070e0ce819f225224a4142890f0b32456a0cfc69903b21d2c8c3832b065a0cbc0cf8921094a3c1423b816d039a1a3432184391e9e24620cfc69903b21d2c8c3832b065e132c32381710396446c3c488c90c1212da0cec0d1019e43b20bac191004600540ba80c502f312c48f54175809610ec194832d02ea12c41eb4175804e00740118015120a208447e869903b213340a08609011221bc18e830511b219240b79047212a1c5c47d878b050a347c481404b832200261d683b2800b0ca4196832f09b23fcc91f8005032200240ba83ad033a28fc26284250232012c0bc8924833b05d491f80051fe6124c34e81dd09be1ddc36d819d0232012c79e817711b906761d6819109b20ca41978425098a05de0ee869d065a0cbc7e180ad0c8611fc7c64175a47e0014249869d03ba137c3ba87151fe60cb41978175011205dc43788ff147e411c46c417789261a740ee84df0eea1c540bb887b060a411c46e417989261a740ee84df0ef21b3c195832f05ce057485b813f24bd05de249869d03ba137c3bb86db06520cbc25284251e0a04640b6819e82eb064426c8329065e116c0258119084a131409ec69d03ba05c47c680a11b7103fe195832f1182080c48540dd86560cbc257406783ba137c3c084c906560cbc3de86e3028224c4468404b89261a740ee84df0eee1b6c8684009a47e0014249869d03ba137c3bb86db1fe6009c00e8023002a00244108067105205c434e81dd00963e32033c329065a0cbc51f84a5103610940b78119033d012e050801d002a009c0118db910410026249869d03ba137c3bb86db03221364194832d065e0eb400487e524c602a440d8a3f105213140b8819d08490026195832d0012462c411400989261a740ee84df0eee1e8c36d87750eca1d34196832f1d9a20a451f881b1f2e418c8ca83b910623f3c13d880e800b48fc34e8ff3004e00740118329002a0cbc002880b026e109424084bf0952208441486470012208c1c384db0eea1d343b28fd10f96203c0e08fb31062012c13d87e480971a7426d87770e923a8a004c8330992140c279850109f60cac1969255101e0c74004843d0a9220943f2860903c6137c025877480134954407831d10661364264832b065a0cbc22c820309b6205c3ba877b0c161af43c2858b07d6032406e87e503c602ac0774005a47e1a747f9832906560cbc0f0800510b204dc2128481097e12a426f8905124a1de43678009123a080c21e88d121d223da004c1e10d3a137c3ba874d0c8e050400486870d12019c4898767070e477a033c1e1099249542a48887100e033c358817b0616239a004c4d9084e116434e84df0ef21d84323877509920cac196842907de00244899255110e0c74025d1e70f0900261b2829d070e0ca41968e811ac246c47304005800a1b3c3bc9118800b078491f869d1fe6136414e831f06520cac196832f0096080c1738067026e109422c8481097e12a41b284df0ef21dd43d58765000a181430386090fba23f448b80090c6a177c09e903302ba00ac07f86c30d8a1a9c376872b07160ce41a98e5881ff049c76781750a550026195832f0406182447e868303c21a7426f87770f4618942c3866c800b078434e84df0ef21eac3b0832b065e080c194832d0c6e03fc00280090fbe1f743ed8141216e451481981270d861b14353872b21360c841c38e3881ff1a740f084df0ef21eac31985df0bb618dc3ba87650ec20c7c0bb86850a4a04f4819815d005605e482188fd122e14ac23280ff07163db40934179805614940818ecf0d861a9c3a986ed07f2165484d9144827b0c7c0df8141027a23f448b852b0f960fe41c5905c82ef1a740f084df0ef21eac31b86330eea1d943b0877d099205e40f5817702c2071c0a081c283d7078434e84df0eea13240ae90b7038e070e889891682f3410c48b86470a56070c3c441778056176c3bc87610efa0c7c194832d02063b3c36186c50d4e1d4c395922507f20c8432391450f12013484d8c13071a1a92033c1e10d3a1364194832b065e49944288141206605740318119084a116424084df0ef21eac82b863680970b9c0f0869d09920c7c194832b065e019c212848109be1de43ba87ab00961d9483f816110821f6409d81bf038e050409e84bf0952230c45f88c70872191c3e5852b0c061e141c581770c6618dc29283f90bbe4172033c119026e057409f884080971a74387804b24ce3412025c69d009605dc3b081e1053a0c7c194832f10821f6409b8425090212fc25484df117e231c3bb874900ce040c01581270d861b1436387530e561e941fc9145219a48042938f590bbe15f41c483c282ef170c2ed863280cf078434e84df0eea1d94195832d065e057485b813b037e230c3e5843d08720e1c45e8693118201b41f580dd0fe1012e387876103c20a74194832b065e410c025815d027e21044618137087a35746af83691179012e0f0869d063e0ca419781190056109424084df0eea49a407f81270d861c240258e5d02f605e40bb87d911861a9421e8067117905de30582c103d618ca025c31f065a0cbc51f84a910861f4c4208177009640f2934c765090214ac72e84a924ca210431b9267843a40f272ec32906560cbc48b88c7087a3414478836b06da397291fc8351266078435092670902137c3ba926910b6) (ReplayFast.packedGroup 6 0x58e08d86a10c1213340f58853108620e40bd864f045e0bc438b878b0b1616640b1884e83d71a840ee8211046621ec0f58549121908ce243924c8423077443381eb0a92236a0ffc6a1089e130c19488f1062621148ac903f11da02847f2416386560cb48e940d3800a058c06983111025047642a9187100605c40ce86b081a7001418880d282370c6418e886681a705041438163000a130c813883d01a6227c3f682b3114e1a84772916a81a7058c1438015004e04e441e86090282076415988a71fbe1a843eb9027000a199418f8549113608440ff823321f2464c08e811b094e16fc286889f0bd2034c8b542b39dfe0012143c313000908ce0a08329065e1a840f090f91ebe17648a741fd89820ca419785ff24b9058e002831302c505de2c98591101e4954411416382c600140bb829d004e00740118329002a0cb41978139101610942ec81fd10563ebc14388208463157465341fda4da20a414e86a1104e1de43d58211219905de0b18005004e00740118015098212cc25e84a7101620ac41088290d4245620b1c00506260504172829d0c1200140138015027205dc0ff816303b207f442a41638c120b940a0829d002a009c09c81ff06520cbc0ae86cd0db61c2c0b184250bb207cc1594163890212cc25e885502c624020ffc329065e1a840f08dd702ba176436784250ef212043944177800a047c0fe885503c2047c0ff81770fcd07fe04488390cca07fc13e885683ff1524427859906520cb48d4884d219e0f3a0fec023065200541968faf018a346c42641c398a232520bbc6a102820b940bac06b15e904f66988d3f054e3522090c32d065e04840ba817708ba04f20bbce1d054e37da0bace15054e37d209ecdf9054e388a090c32d065e36246c2841d08ba362a002c0230a020224120813d111613cc00288b7126605d441a82e50fc2140c300831f06560cb41978f4303e636a46ce8d7f1b4235cc2f185dd045e08cc11881fd03fe07ec47586eb11aa28fc1018927123e11741f88da3001610740908d3282eb001409e88b71266140c279860105c6110448f860906520cbc225844f125a23e4350855302ee18dc42d81750f6106960408ca682eb1df40978f1909b5053619585930b3222ac879889a827b0ca428184f3000a18041978015027a009c0ba8139084a12040118501011209041968317147e0c840a681a51066204c2f08e571ade0aac6ec41a58386140c2798601034a0ce20a6c3290a0613cc0028601065e005409e8027027210942c18587120612c40a641a586a6409c42f88ab107a227c2c981d90996191c80781a50f721f0405087850f32381431485ae86a70b948804339838602cc42c8925125e076408f864702e2160c8ab432182ea008c2808089048204f42798015000a140c300827d017a3ca419082111c0a0ce47988c508673381c70285e124a63142190c83310260b8c2f08e06842348ac41982e3102505d62798005004614040448241027a140c300817504220c8485c8905004e00740118015112e0b94410432186520cb42968e07112e1784482421186520cb489b417586520cbc0d99260827b05d409e800508960ca4196821106423c0c1e9432180460ca400a832d018a346c44b8901120a213445d88be8423113c0ba90a9029202240028503003a005403f8f431f821a5407b8ff903ad05d6044844f06163d0c7f5413d825e113c185813d0112007427d8eb704223faa09ec50309e60014300812f06520cbc21284bf02ea04f2185c4f309f6158a0bac503004e42a41838298827b008c280808904820ca41968ed51a36225c48288bf0bc20b64703404b8c8e488a002c0050896001409e804b089e23e2025c13d12660014220891f0c12012c3508133061e216c0ee8089111605d42a4891503d7166455841778c1244220bac55306ca007400a880900fe464475b82dd11a904f6187804b000a04f40ba844f108905d642c92650882214434e813309e60ca427d832f06ca154c2b1808902ea3d0c3cb879d0f261eac3be871520be18dc2ec82dd084a21042408f3b060a1ca41408843036e413a0bac365003a005404488391e863bb442b827d00fe3faa09ec329000a04cc19784410096113c0ba842509261a740ee84df0eea1c540bb84c5027a07aa0bbc329065e1094249869d03ba137c3ba8715065a28fc25282bb050241440bb88d883d70aec140830520a223720bac4930d3a077426f87790f560cb419785d908363ab432186490c8e11dc1df8917124a154c82f404b861e00142208919125a113c47984cd10aa24ac0048699230e13cc27d85630aa6012c494912902ea200c0f580630a92243c7b391390e6e1cec3d7866683d70ca41958ca682eb44a40ed819d1ec5012e47983290656329c00e801504fa01fa004c32b065e182430584ba800b00140258009061e2152025c00906560cb4025817503d6111c2ae830f10b2211442b854d061612742588853109a462c2d6884e8617215c194832d23d621342c08e851d2d07ae223800902ea007419480150656157403e830f194e21120e1c69b0d3224ba0cfc4cd0996245a0bcc54d1d8905d6223828506560cb47db84e51f32213c422884d093a10ec4298f7910a1012e0048fb710b500260028191009624b40bc80091211012e002804b02ea20ac49589010386200c044887f0a92))) (q (ReplayFast.packedGroup 6 0xc0a002c00502a607fc2d5801d09e613ec00a80891e86058c2b0819e800b00240ff85ab00fa001427984fb0046115c2b080891e8648e401380d3112a15446f3402783fe16ac00284f309f6115c2b0807d06520cac18883051cde21aa011c1ff0b5601f400e84f309f600540b185610102207404485511e8646fa004c14d03fe0674004882b0d46008c0ee880b004e136c240924f105212141898834804f0674004882b004607740dd800503fe022440787750ef63be43cc8eeb0f5a248c41a4023801207fc0ce882b0112203c7ea87e50d4605dc013801d004600548a18fa923521dd43bb858310423be436d88350a9202943fd8823101620a47e3824b21a500260ff807d011207ac0f091430ef21dd43bb877b0f021b3c77c86db0f321a8c00481c5037e071c09f814100ce218c7ea87ad04c23ea48d480dd11c6092c06b9107014a03fa004c07d15ea0014004844d042100267a181ff03c2450c3bd87990b560cac196918b001246e42da41eb833a001422688f302a60d9400e801503d601f419481fd06d238ea118c36b1c6d07ae04081ea83ff053400281ff089a20c403e801d09e60ca427d8015065623d4040856100e2069464c41ff829a07fc7948163046207ac038806f0fc908c640e81eb042301c403587f683ff0014226814d002a0074040827b1e8647020fec07d065639020f5c07d1939069664d83671941046e1b4836d1c8501f608d808900fa0d9400e84f309f600547a18561029a067e0408fea829b1144002411b81123d0c00a827d003a01f41b2807f190101f603e800502c6114440e407d829a0014281802709f601f414c811b0c2e02248b2407d82c607ac2d5807d033e007427984fb041e39ea03ec163034a01f20f5c16300fa07ac0d2c4f309f609f42b081a483d701f413e8804834b001430b84fb0112190415b9164833f054c00e801502c6020203ec16301123d0c00e801502a601f4640419d889200120bcc36d1c21058e226800482c3185c168414d860e0c140a682e110790536182811b05c20764197832d147e0cac101819f000a185c1828309011213ec45b889f10be409c44e848d02e205040a687ed04fa3d0c8b282d105ee07542d4909c829b033c372920a82370b6c170888e80130024488887281ff1324195832f0f921b8c93840d789920cac19787c90941034e42f81fb111d02be34f817880cf16442c980ff24aa218a004c5910b32220a002c0050012019c77f892a80cf002400280af0012019c40380d71226022444380d31066077c00284c3124a316c7e8900709b9035e0048089110e019c4038fd5050a24ba033c009056624ac0338089110d02be057890480cf002418e85491226035c0028313001213640698833000a130c492885902e2121c033827d0a09034e004800509862494225892b0112221c189830910b2239c0ee8171090e193c117871f09b9002608d844f0012046c0028503004e0c4485483090531002606982b30012046c22088ef11860b0c04488768243154c16e91908237046c21e84f309f6158c159832b02360cbc1018009003a0ca400a832b034a207488c87790f561a8440e88bd0c161c449178e82823b07847af411b85660ca4195811b023a116487d8382823b034c1598005015e23f422c838100c6034c08d891b0566002428084fb09e6140c41281e1000a130c48b832b065a4464741877b0d7a047407f918b07ca3df43fe411da2321dd43a6904b070e3ecc20d8e7d038a4544740411b8566002428084fb01a613cc281882503c2001426189170fba1a8418f832906560cb408d80af050a23f4485848320960e1c26f84c11ce639843ba885108b20e0420e8765072a39f46b0864d0c96143c7ac85270e59046e15980090a0213ec06984f30a0620940f080050986245c35084590236120426084bd09be214447e877902e21eac0f086a106520cac14283831216150c3b3868305ce18da08dc4c3122e0cb4057828511fa412c485400981a60014195832f001224641018441119220ac16f811b04fa14144949129023a215409086d30f62153c31b4121888220ac0ec832b065e080c464813f06520584031843d046223ca08ec8c9098624842659187001207f4453830d11be193c141868b0e260b0208dc44110560cac197820311920b7c09f84c31242200c0ef811b0d9639dc21e88f28237200c0ce84cb230e1ac408e817b061a237a069c00509860cac19680d30896046c490814d015e0a14480890f070e39cc1a58120829b0014069844b023624a48948505230e130c4908609099a0cb4197844f11e615742a68e7d1d12118c7594121889e23ca08dc11b000a008c1948015065a048425e828724b50486350812120921dec35e80050986058c189814c82c7078c0538fa1011221bc8ac887a829b1a8409090490ef61af40f1884d015602247d0883882431a8408d800509861ffc09084c1097a1f9c8ac87f88243046c00284c30ffe034c09087ed050e1f9c11983090fe90486194832f0bfe04cc212411b81a6113c225811b11e60a1c08d80d3089e00142618503004e008c280808906220c2c22582410612229c42a892110fe0a6446f81710c9e08bc17887190f560b8c0a68423083a04820a6c5531ad9046e0698005062207fc3508609000a130c044830902360c4c0b1889f107a224c42f814d1159) (q (ReplayFast.packedGroup 6 0xc241c4430382be07c40f68f3b004a07bc44681fb04fa0c847f580f90606068e66781a31af10c8627a84fd0ac2115c7074237804a07b40f781fb037e07cc11b8ddf0442376a0dfc02503f607b40f78d731ae20b5411b415f82be06fc012801b0042004c03d8387027202f41838085045e08dc3f988d7103102160f681ef010a35c209cc1ed1dea0e1c0f7813906420864195cccf0347092c6b8415f837e057c0f884f503da13f413e855f2002068c01281ed070e3bd419581fb065e35ca195c02503de223446588150b060b844698d7f061208bc45c408583de35fc10c8084837f057c0d1830f06220c141a9815f004a07c427a81ed09fa3bd40df827d0abe400419581fb11960e262c188d2865700940f681ef1ae635c4117832a837f009401081ed03de004c05e81bf02720c8411782191ae10d4e00d801306a601ec1c3435386a603e41c3c1ed03de3bd41248339042a087c8e4433983da07bc643821318fd03fe0f780ff03da07bc19c435382be07b40f781a3027208548d983399bc2091c67741a38036004c0d1432f85b60b54408432da376471c635432b91720b6c40c432983da07bc6b8821b1b190c860f78e74863f154c884427b84f60f4a181c1ed03de0c0c110821319da091c6ef430b99c236341258dd4860707b40f78303048e376c10b8e02860733a410b8d088513077414442d983ba37b2090c60b02410b5e34f91e885a707848ff42c38caa3992079c11301e50a460a5829085671294200428b8122404a071c00504b2009407142898d3a344a143c6a120750a1616f8e7684f70f6425683aa846f00941178890846705ec77042118156161478e4201890e0e520fbc69b03ed07fe383876c83fb111c26241f7a47a403a0fac1f103da3cea0f5c69d09c506fe3f9881900d604e20cfc54f0b69035e69e82a11b310096012827901ad05de67591b519b901e607c807882bf057c0f68de503da38620afc1ed0a86379406ec21b044235da06bc15f02ee00840f7801301ae0c4c91b40d781ba009406b802103de004c2ab80a1017a06b4187819f0fd6228c45a88990b063f8a0cfc1f1033b07cc6c98d9f054234da0bbc15f03e2006c01081ed03de004c8e0807b1e76232c2ab80bd060e0c3c454816311c1057e13b802482b337a472a82171b4d04e60f781c281bb3e6406e40ff8426381206ec0791efe46aa06bc0e70b4e345203cc1ef0aad012e08f806b02bd009603c880d004a218409f80d7009621940f682db01fe058c42e8311061e222441b81390bf605646f5811902ee037209cc0d70bf636a207fc025033a2182012c079101a07c40f682d310ea05040258865004a07bc0099001059a0b2c44286030d26074c07f888906260c4441b813910ba05bc08f82e51a66451c1238d4081ff01e440688850282035c02588650c921a6407f8881038e01e440684cd0096219418c87bf0f721d843c291450b220d241f4887081ff01e440680d704fa1fa40ef806b05ce3b0a03cc1f103da01e479d886080f3035c0258865004207b4009819d033e2174188830f111220dc324816f03d6414403c87e9017a029c0df86df0f86071c44080ff057e17ec6784079809621940cf885d06222224187883703d6414427a802103da13f40f7827d1102160c77a907d00f238144348561057e15446f941eb809621940ce819f10ba0c3c41b816f0622222432480d70e3a1c5436f87b9037e1fa413e8881038f1a6c2c1866e837f029c814845510f9067e025816310c9067644281ef05ba03fc4408e0f0a9e369470182491ca903fe02588650faa07c401081ed03de004c13e87e902c621741878837017a029c6748cf31a02335411b823505160a240fb81f50401035e07f885d01ae22242f08885009621940f881ed200221840b1c28303e20b540b140d781ae0c4c41b40ff81ae0c3c41b40d781ae222407f831110b9063636686d10db61af47ad40ff831a203407f888503220094009829d05ca047c09c81f11a960a9c699418d81fe221406b8889009621940f881ed0622217479d886105b20a0c0b1c1f31b2103fe2ec80d711120c440258865032200940098451101a04e40ac40d78322012c43281f1003600840f6801301ae03fc40681d902c60464800886102ee3cf436f87c3029a220413e87e9017a01ec16d80a700d6314a0bbc493089221f20b1c5d9009621940acc1f103da400415d886110ba0b5c141811f1a9503fe33285d901fd053634d87e281ff012c0c8831703e203fa06bc5d903e222142f0885d01ae203407fc1330575035e06b8493092a21f47cc886c81af07644428699009621940f881ed05ce03fc06b886105a621d415d8141232d035e0258865110a1a640ec80ff05ce035c7ed40ff8c9205bc36586cd0e2a1b6c3d18f5d0342092c33940dd83b2056479e40d789ea07b427e806b0fd246dc13e855e80970c1442e8307106e002443c817106122224246804b101a0764808811f0bde1b84442844901ae21f2025c85d0096112c43e404b8612222402585e108a22212025c30911120c1c41b8009009621e206bc00910f2121c0ee87811f0500260c6800881a708bc2c98f730b5d02960bd864f05e20954044c6f70e3501f69008bf52289019e4ea858313b1009e31d869680472cbc526848d16450076020807e802b001432d865f191100260f881ef0cc2) (ReplayFast.packedGroup 6 0xd626884d3078204745a184d7006a0c7c09b8efd05c90c7e01a83a3026d00d620584d109a60f0408e8b43006a0b9618f82e521620fcc35a8bdc85cb15a412682e4806b00d426884d3078204745a184d71dfa0b941ef845d17fe06b41528bc287bf2fec0d682a517790c7e5d48b97174e092422e8668806b134408e83c114b600d426984d707be0c7c77e827d131e07cc0538b9687bf04741e084d114b6105c2e5908908be0f7c5cb445f83322f021efd0a517290c7e26884d3078204745a182ed83e60b965e9845d17b104de26884d3078204745a18137096e1034172845d18660a9c5fd42e598960a9c5ff413797a611745ec8f49081a12da08ec11d026e0a1c25d4137823a0c44280411d823a0f04269813706260e54170830f09f504de1878313026e13ea143c1f317ad057613c8a26823b04740ae419781f200f4845807e823b04746044143802e01fa08ec11d02a60f0424081d503a2134c26b812f1f5605ac77e803d089e050c07c80c121ee021c5e08c2d17e630942b78197053a0c540018b410d861cc483a82ed090a0d2c58c4197832e0aac5eb419789aa135c5638ac506962ad20aec11d0782114452f815d0a020c4417184ba82bb140418884bb026f07cc5e6411d89a60f042438191218613f4188845109762d1c30482e3063e057201ac3c109a604dc0c884a1006a04742358487168a16440ee84d308a22d1c8a187790eea1d843a683df02bb113c589411d89a22d2c2288b4d023a153c61f411d88a2113c2b240358782134408e8137032212845a585910a02065c08c84810d220c4425d80350d3e48d45a6403589a227ec17081d909aa134459f814109a62d0c0b88b4b02ba400c36880350f32150c2da411d826e0644280819702320f04240869109a611ac2438b4513f21a8c08e831109760b9491a8b46826f0a1c26883c108be065c1898de3026e2b2c2638c0d055a2f72263c4231899117e22f83c109a2134c1898f1288bf117c0cb81190782134c351831316820e5409b84fb05c2047222fc12f032d04760a0811c872b42f44fc4287832e04641e084a114d2297414389ad08a2297c52e91ed089e2922143c3c109a2296c3518a69028204741e084d114b61a8c0f084e30ef61e6425085910a021a5418884bb05ca0e5452f85432349065e1e084810d2207440cb81b509421404282850314ba1644351867b09a60f0452c846b0a02131c2ec85ff0be612ec52f860905c60a1c87c903108be06f43c34503832e140c5e04505978212040e88197036a0f042688a5b0a0706645d245018782134426984c5169e2d0c2468a5a898b13f4530848514b1065e5e0848109a2065c26285011bc6310a280c481032e1314280840b1e9212ba280c4fb09a60f0427e8501090a0c3c52c4501861e298227ec48709262d2227dc3c109a2134c279c3ef15a1131634884c3881619ea0cbc19709a6135c77e8c2c832f30dc1e084d308ba2d140cb8b490b06310a0cbc4d109a60f045a184d5167a1204348867b0bb217fc2f98ac9168e0c4c52c819705c643e225dc3c109a2134c1d244b7895e2f1c5d682a7176912be8628c01054a2f7a250c3c109a2134c26b8b371672121c52a447f801a422a1e0c3c118860ed461643c189a6135c77e8c4307822e92235d0c314d1119623591cc88c71a7482c8f1088b745bc158918888ab33341588ce2887300f47f844038bf217b40104401821a458a1fdc2af02ae100a19dc519077619ac355833a87e30f2c88243efa2da2b2c2448ae287cb28ec2468ae28787335468682a71a010efe32a912a877335f41258d988767092c6ec43958d4616d21c6c22f235a411a1c5c05f1cb50e2624691e0870f1a8c7d243798be60b0a1a9c1ef03690d4602686ac86730de4842432f81ca0092194c17103ba11a2190c73506a10c0e08183fa84b3077492042378d26190210ac53723e50016002865883f7001430c41f5800a4872096c005025907be0028fdc837f0014560417f800a17aa0b1c00523a1057e00290da828b00148294139800a410207fc00502fd031e0028144817b00142cd4085800a031a03cc0051d5100a60028ea6804b00140144021800a141a009d1f919c90026012808503f601e401281ed004208bc009800901f23bd413e8305062223842c188e88043009404281fb03da07bc0108d70810b057c0f881ed1e7600240f780bd1b0e021401240bd82be07c40f68f3b001200940108085845e0c1445c4021802607b40f780211bb6087c19c80f900f1008600981ef042a084c64380f901fe093467940138012057c012802103de004c182830f03ea02f404281fb0fde22e441f822f014e33441098cf2810b00840098009061e02f403cc1ed03de068c0f681ef01fe09241268ce68013057c012825903e200840f681ef00263cec03c827f001207ec0428139060e02f40b187eb1076029c6678ce7049233ba0b1c1f3065d04e644881f3037d021601281fb003607b40f7801305d208bc0b18237037e376c1c382dd00fe156c0594009804a006c0f78013111a07cc00488b9045e35fc194808505c601fc2ad88ce801300943f780cf0042004c00483070612231405e883f11a604e40ed80a702e212340318fb9241501e60af81f103da3cec012830303e601e477a8085045e0cbc13e8320865f00940f681fb05aa35ca190c8b91196))))) (q (q (q (ReplayFast.packedGroup 6 0x5a6278855e806b146401a40fd81fa2eb2092c01f048503f6019841d1875021e019841b187500fe15a8400806730240198bc9187d00d61548f4c806700cc01f8421006a021c0928b90810f03f401f8421006a021c0b481e703a22f020f3c03f00662e2c85886e91702092c5bb41d182ae3022092cbc502ae303201ac03f083e1a44240867b006a021e043866b188500d601f80350902074421084d103aa00cc0b584d3136206d41e480fd08d6285207ec1d5007e1084019816b0812107c01a833d07e6120434884d509ae309c5e18c0b171e055c07e867b141228341a589f481fb00fc204841f189619ac6244033807e10240f38bd903ce00cc07e81690249079e01a803f067a0d141a1828d07e6079c602821317c9079e01a803f067a0d141a1828d057e0b9401981e701f90b9601f84091816084c5f542bf807e107c1d1428d80aa1674228808083cf05a401f841f0d22120433d8035067a079c61986e9049a2eaa0f3c10309a2135c2df82b121961e9c0c887a107261d4c91283f9090e0f020b4c03f083e1a44240867b084200d419e83f309aa134c26b845d16ae2ca45b1834b180a30a45dd82af0b7e42443ad87a6824b00fc20f8691090219ec019803f084200d419e83f3090207445e88bd30dd206d417684a1072503f6019803f0842107c01a8c4d178a30342df82af17ba146c86591c503321e845d4875307924244618403381fa19ac0198bdc81fb00cc01f841f17bd00ce019803f084200d41e480870b7e19ac5e28c0d1862040c01b82b121221d743dd9098810f00fc20f8c46806700fc20f803506860cf4043815308a200cc60782130b3a2fb2019c03f006a0d0c19e866b01fa00cc5cf82130b3a2e6207ec3df007d00ce01985bf007e102408182b1024a1b0c3a982e50605021e01a803f067a12040e88421036a107c1a281d50d2a447467a90c105a2021c07e82bb060a0a6a07ec03f0842107c26884d303ce0a5c25b4087806a120426984d709fe47c201fc4d109aa021c211840d01fa300c60d8c1f0b7e0a341c08169007e1164311831f179e146c15685e70f421c2415f83b7035a117a18fc4d1010e0a340b484d507021164311842301fa307c2068c1b0b7e0a745e7851b0bce1e8438482b5057f300c0ea8695059e2fe4792838f0b890a3607e8c03170e087c5e741e787ca124c2428a3881fb2f5c60480870846084c10f80fd055a117c0f3816901f23b020f3c42301fa00d41d6851d1c7e1cac3c8840d171e131c8e240fd97262fb41c080551e41021e27d8481066a10947a48501063e105c2578c09082e00e40ea86951e920b3c7928381006a0eb40438c0117da0afc07e878f0a3a2f7a07ec10109aa134c392872f0e121b2414681250b7a054c67a8404810f075434a8f49059e3c941c08323006a0eb426a84d30a323b4439587910a062f84027808701fa101427c85bd09e2179c3118562810f00d41d6850317c2079c768872f0d921c9401c86a5024e021c0c8819920fa2e72281ced10e4a1c240808502882f075434a8f49059e3c941c08035075a2edc5e38bb51762146415182bf082e38fc5d644178b82135426987250e561c243c890c90bce03f43118acf08090c7e28081d509020cd42128f4909f605ac20b831f176e2f1c5da85c105460cec5e2431f9e920c7c6078bf70b820aa419d8c0c863f3d2418f82af0542300218fcf49006a0eb426884d509a60c7c07e8101080a2e0c60085bd06d2055c28c8ed11e161cac0c8879120f226c218fc035075a0c7c28287090a062e4c626836902ae37f2282c035075a1b0c39281251da2055c5c9431f806a0eb45c18c0102ae0c7a281c5c1208a1464768831f0e560b7c832450183aa1a542408335084a3d241678c031772307c5fc82af020217042818505170e055c09286c70f4a1402282c5c10202300c1578f2517c60afc86487090f4214063d38c1c866b0cd42808503977200dc5e74501807200ec5d64417882e00e40178b7a882f2ee40158b86866b306431f840b006a0eb42408507066a147471f87250e5e1c24364850106ca0e04282850302062c9c20b851d043e48ac60a82b71705140e605821f171d140631f851f0816075426884d50d2a11642ce8acf02a60b442818b2701fa30bc15b8296866b18fc20584d109aa2f645d68103066a11640a981250d8a1cac2804335979a00d41d6836507020cd45be872f02ae4262283cbd7006a120428382ab082f3034124841717dd141e01a8481178a092420b8bb28a0b2edc10f8b7a8a072edc1098bb08a0300d41d6878f0a3a2f5a27dc3f317a20fcc602848103aa135434a84d30426087c5f28b89070243c47928055059e3c8481b44c7972619ac5c844bb8a6a1582250c4d509ae174c537446b88ba30b222fd1350069105e85883ce872713442698023218e121c2428a52800f0e4c003922487e7135426b8377243d0e8e1d183df88422f121d1c035067a1a44240867b09aa134c26b842108122f1c33583a3241a2d8a1d1cbc308ba0e8c5de43c186962d6a19bc5bf0b820cdc5ec43a38dd20b9219bcf4917950c7e768803921650bb65ed8bac826f164435189790ca216ca08ec0d10b22160c78e4035826e047426883c1006a2b2c24090ac826f047426883c1006a2b2c1878500806b134c26a8035066e13441e0811d1686135c1728efd05d9) (q (ReplayFast.packedGroup 6 0x160c500427185f641ec8b4827103ae0b2421b429b82260a6a062c09101891c4604983ce8e1f0e141e2470b8b061a6c1c4470984f2449a383c279137d1bb67248c9d0446367a0f3c0f503cd1ba604886e584d245da371c7cf0b611b866ff8e4b0492367a366cdeb1b511b1e21c8fbe8d8b3efc00c922c8d8748ac4f982e31395071e86c8685038d1a562c181c71e0216c216ac11305310a9691582e305a904f609e8695054a0ac46fd46b59e360f9a042d0d501091ab66e38d25049a3a4a12ac0ad04a91aae0d481d48b871a4c2e146a789da3d4a344c68901651a5e01c8f568227043c0894695a262363a344c2e70d111a466ac8da5054a38aa345c0b30aa6153c55f4667a37a199a16ac2d513bd15c632c85cd0a0115762b8855c8d130b744e346698922294a09cc6170271158627b84ef0ac105a627c81688ccf2c5c2a78b148cbf29742a78a5e8b9f3c24143449989b21262194c487065113f624884fc80a31a7c2e7401d80a2007232dc69f1ef504e68b081388cb311548304143801e050a1ffc37b0849080e22c83ff040506fe8b081be8227044c0ea4651891e1a747b4915c8c9b10e410641fb8d1a07ea325c4b71ff23cea31bc21f221d131e0d484d488cb08541b0432b83ae0d2c232832a86d70dac63a40238046131c5298487165107d60fa847888e7073404f8078831711cc2124189831606243314635a33605aa319cc9f1c9e088c6d140ff8172466c7c880fb01b603fa2d9cf911aea16ca312cd2519ba088c62a45eb8bd609241268cfc8c3b107c1c146078c0e372230cc2b718410c2e0e1830b239d181e65d860584463a4a28ac2210bd90f561ea834687f700ac1fd43338a2a19ac19946019b5e092473545ff991e092463a45f99b36392a195c5750cc508fe2bb823e8433473c0e1821f04320cac77a4569804215a417291648bdf15dc0eb45ed9b3e341c1268e4a8617089410f830a8bd733841258d8c8a0f14c431044558a0e11541568d668bcf077c4ad45e3871e2e122eec099221514ae053852a8bab14d421c85248ba71a7c31b45cf8d421a645b845cb8a3e0cdc30040ff81b203fa2bdc5832069126624c8493090a29ca0fdc57b03f5171e75e87a68b871a342e14437886e0f022e2c16721e90bf617e846d24910bee2bb82fa8b8715ec2b443df807a44541ef45bd871e03122d9c03306c516b67698fb085f70bec11f45a987363ad21f0c05f07c207522d0c0a71479166e19e838286c300cc1b04209887208222ccc68d05ee0b3a2a4cda70a92356a2cac287041d15f62498a328adf161c81745698c3a186c010455d8aea075a2a4c2a51c59100e20182ba8a83345c68883671a4910de17c81d480bf017c21b43d588320f52093ca0f024d14de73c8e5f19560d9c657417998de14dc0bc8c8a8a6f0d9c1b48c928a5f02b405589528a5b05940ea40858a820212295c16f05b1149610781ef00f2075228ec43f1f61146e34686408a3310f47fb450788aa34da0b3c16703a914161c780c089ab03d40ea44a1a12e1b0a22ac2ab055e372a1bfc4551a5d0a5e1728296803b106400e837f00a5117626a845d1a32091c709445d8492093467b437f8a420dfc282845d0d1a14c408584a08a0b16e4297445d88ba03e400e801720e2075c28283d5075715d41d5450583ae11d41ea445d86fe007402a80410a4214142b185311e3e483c22e85b90032005c8388303083e108419a850706020eda283c2bb222a491c1ea8655075514161bf850388a2020a22ec37f09a2020a00ac01503ad0c962df9090800f144c2b5832508ba16fc3c184eb0e821ccc003439f83ea0e7c04f45018a020aac14f8d508a03355c1528e2689f733546d181991a65135e67582131a0d135666c8dbb0496360a269cd8b19be092c6e8401d86fe0104040801d09a311442b244c789261214525418583120614012401d86fe09f400e40518a420dfc90d804100a110de21b8fee898b051407d44b782920752257c5932341014690c8050894314841bf856288d7147471f40e381c609d222fc2650af110e602e805903a9105e0e78efb1c8a16841f4403180620664767441185524112202c0e71e29100604c81d487f3185c32043f381a216447b143e5a25a2c542c38b3287170c24556403380660e2a1efc033087108560198214804f00cc013410980660422085c03302150f060199174876f00cc3a743a38066340a1c9c03321bd0e3e019917c869700cc2e743378066171a19ac0331e190c7e019909c81b700cc06d4303806643ba176c0331e1d0b9601985d4857f00cc75c428d80663f62029c03300a509ce0198272850f00cc79141e780661f1a0ebc0330d2d075601981d6822300cc2e78110806b29d42624033988600d45eb8033187609341248ba517e602440e8c1b320f903f622680b2810f13e42788560806b021c0e88b7701fa30fc01a8c0903aa1a541098b7f172209245c0809104ca1d64608823c83a3021c0e8803481fb00d41108c08810f00d410f8c08806b2df460480331876021c07e81570832188c1438bcf006a30fc1f9863f17a22f7c1b483372361021e0198c3b010e10745d6408796fa302414380331876075426884d50232055c0b5808708b22f7c20c840706ca2f3c7998bd883a309345c84035850e00cc61d8bcf0a1e0db47aa8bd908223d245ef80351795) (ReplayFast.packedGroup 6 0x18a4069415585ce48ac18886ed02aa0ba40ec80f904ee03dc03a807704fa002416d847303922bf4550814b045e164c2238b7304b22d540128b611f8e1c143be9142839309f403b807501ee03e413b86ed02aa0c4400482db08e60b6c00481d90b0607241488a8d045e3e647388af885230724174814b052107262c1869b032216a40e487c5015a2a522d4c48109ca1f72148c58305d200943ff85a9071a3e641488a9c8b532a641178f991ce22d62239c2e9153e2dd457d9047045e052c38d86f70e0609547e38b51004a2d720aac27d02aa20549154155a4560b6c0aa830515ed055618888110dda03e403a8077060a160c0aa8b01015a349a0aac0f704ee0c44182814b102203e42c188e50d36204c2c981d9004a2c140aa849f101e0a462498f7682ab07645838ffb2302123480791570f86055481c4025848a00920a5c29102963ffc2e74025804a16a41cd8473245120561828b0c8ddb1bb49158305061e291a409c305151d20461828b10901f0c1458446eda4560c4413b830f0dd907262c9858303911bb6095827d14fa28ac92586ed0f7308bc324858301a6088410d8251246212ba30dc6490d3e3f343c987b90b5e18b433742938526186a0b2c0cf0d4201bc7c440e3803e003c11c80e2817f04ac0b280be8b3b01541be807e83cf16748e0408183ce43fa03fc07f0256020200ed17900390cd601e91150669203689d912723310d4e0048011003242341a947c98f92423414c480b8a4212ea404d0d70bba06d2403c1db01523b8a402c1db014e22c2401c305031d1ffe2c8859315311ff6809867a8ff7153c8fd47f980d60b9c8a041278b82040409343d1a056071480c43578282475a19fc6a31f0a196a002c39707a23ff41ab833f00091fde09580f904fa0e042b2911d0c7a1fd62ab87d7a0261f5a3f9cccb199a092466447f185c240ca3f7ce6b1cc20ed473343b187760ec23f6c98b014e2942160c285201a0b023f5ca53091229223f4cf1b07ad079e09581e68fcf15dc1204489892a122452547e58d0e44ba1a3c521068d17462e88e968fb7372c74a824d1a511e0e691824d1b891c4e8f78b550b062d422b7c12b04fa15bc095827d0e25001e0f28527000d1ad60f48006810b19ec79a808487570efc1d5867a8cbb09346f8464b8d0618c213acf390ba5026e04d8275203517ae2c9918c8347473c2f5821b0442068a31ac6b50f0518ce7008da3049239422e8cdcf0492387a2bece1b0492372a23ac63f0ac90bfe17f863284eb11d41d44163825e00240b141459e763f042e8864a826304c43ed865c82632b442be8aca825704ac07c87e6825704ac13a80f702cd04ae13a8635026204ac296800902891a2e3f28b2c88bb070c66b836908b90dfe157908084eb073c0e68277086e155a09ecfb104ea1cc48c140138d1604f41bf83b30026092c22d47e784fa113c22887d38aca1b221bfc24704920dfa32eca4109222bba279d17303e90e963e984f30749090e82a8f1b0486197423b468b8d161f8a3f2c5530a9e2caa2f5c5eb1c4909562c382548fc7371c74982491c2d13ce279848b15c51d2e0ec874a8fc3092467f47118e22030a3c5c6491ed514062808d370542364a1f7c3ef0f151f7680587dd16a91f7e2498491132519b64ad8955091e2582279c7d31475120e34c866c87df13cc1f7848315d10f8e1f1803514b629ec2448a708fbb402c540849116e51f6e247849514751e4610d8dc68ddb1a7c34d8a808d931bb427ec4fd1972088463a44fd844a087c6e342ff85fe33041108c7681b7036c23f4007876a001a08ec69b02390f8e27e83e28c8b02d4811423b89b21e4206fc0df047517560f685d48a4b07b4292432383b61912190c323064107ee34981fa86670eec19941258dca04921acc5a906b21b223ecc0a71475179600785e48faf1b940eb4125824a075a180c5a701ce0c02344c1e10d111f56055894e8c3713e430d91648f8f120c50a45a58a9e36b21f1d17f0f8d0d5e1ab85a507c506060c0809e8fa70e94241849114711f3e4a7849112e9057e197815f1d691f267fc81b48d930cbc1f445a9804a0cbc2d440038d92000a3e3cb4f09162daa3dec6091b59045e08b8424805f00bc01c8c5886030c0480d81d48f77111c2b247a58b261e223c8c0510d3a1a8c5ba432f81c20cba180c1d506020b522e7c5cf04191e3e2a785b08f170fbc5774471830611e208ac11508e11e1e7ba91dc8f07409475087308f031cc47508eba8edb15d477742ff843e08946e741258aee0bfc09283b68bd31a8431745378b0e17a2200c095080114be1248d42805302ec05a80288a1b0e3c7fa43fb821a0e4a118c52f1e2d0696316850d07f5046e118811b034905e629b8179049218e2036c06d03c62a9488b475b83c63e0a0d7c1af116517be2f790d6846338f41188c9888e7074c239412d825a06d23a7d22b139a0b8c4ff474d8d421d0a3a5c1db12891a260f181dd12690a9615286888ca3161c3248650817f0e3c05f472f80321cba39dc5fb062d1cde143864c86b736ac1ad41f78b26160c0fb43618a660d8211dc23b04e903961f480e51f7d1cd60d680c286b744ec1ad90e70a760b42398c5a701ce09d2388c7111fe91cbe00b818f08711cb64d58fa7134d1c7e8b28758876733941d98d8e8ceb16fc33a471993e2153c4f9471393fa))) (q (ReplayFast.packedGroup 6 0x962e682b71ff219e433b81f107ee0ae409584e5004a17f410a861f029e068c26a87d123b215cc2ab4215a46a1162012c2b90b9a0adc7fc802509aa043c8a94025857209f433b80250a3e0c0c2af40258572009433b861d042a10f42d943cd8a5a059c02342b987ee0adc2e683f505720a640088019080e0f3475b844f00fd0f3633c82b70b9a0a64087841f079a1e6c1ec8ff90cee1d3c30b80fb02c1101e15b83f50b9a0a641e6801f02260da48e743f5879a0fd21fbc2b706120a521fac2f30aad0f3618485cd056e0c4c5d08298850f0a1c10643b59b92392c10f8cba86d3099c11e420f858e14f41078019076d0d9e92b80ec86ab09a48b440018002192a1a7c0011d650d360008fcc854f0004373427b80021b5a139c0010d6108260008788835f00043c241a38cee075a07dc2730e6d03d621c820e81b3394c6d182a71c5100fe28f83370041000606c803f06ee00042998f9a81b3301c61e822117a900fe01f8c22809b023404785c4807f00040d1803f083e000201fcc17007e0fdc07a8bbe807f1d54354803f01b203ec000804d187a43c42118bae809b013407a8b78807f1d54354804d171a00fc3aa86a901f600045f490f11879068e2058c3481eb108c000403f86ce03d47ac400184f608245d18c450002305c02283cd007e30d41fa87570e8216a40d98bf124263e54615403f84f600042078c16800309ec6228c4104122e8c5ea81a30076132c1fa860d00020eb429b851718562efc1538093035e2ff4095803e84f731146208c3904f6305c1dd84970ee21cac2358bd484f730e46208c4504f62efc2658bd5069e14dc1a6434f9fda0d362048c3484f708245d1804518723104622866b0996132420a8c351fda0fd41d683b50eae30ac3b78093211e126a104cc41049a2f520d1c407186903ee26784cd06a903d676c834c81b30d9c1a6404d899e13340268369069d02e616491c0816302c413b80b901f204ac012911d0fee0c1c11e81a2817304ac012911d01f2015484f8556816303647f580b9016209dc7c8820881b302e413b8759238102e6058812b04fa09dc07d8d7523363e4406c84fd0d8e058483990fd04f60c3c1d38d1b0e9d02c60588c80816f459c566858715e502c605880b7017203d400491110d5601e413b82088abf18fc2af40e586ee03941c091c08e2f160c7bb47118fe6092c1268d3085df05bc17747059bca1c1410982211bdd1c163c88d768437086c10982211be5086e6ea821b1af114e613685388e07255452f8a550e9a296a02bc05716d91c0614f82ab1aa635341b38d4e8dff435c3f446fb814e293a376c1df1d61167e095827e876307840ec8a5a825304a42a687e486eb01041ba43af876239fc1d78e8e81cb167c81280e48d8b0f2485a42fb84da3efa03ac26505f601d439b45a38b4619ba334c2e70b49192e18e87a48223073c0c181108c5314d438f461b8fee37922e4c5c900de01c449e407b804a01ea1bac05706ea01fa297cd650a5e34da12dc25b1a6e00ac63a419f8d3e067a2d1c67d0c95145e28b87530f42168a2e7c2b7215d16a60488ede8b47161c8e245378562144c2df8ecb0ea61e8429b4075839e01d22bec7e7115d016602c9232895f07743a544998fee020a239c7f71d81037e2d180de886f1b143ac404b85c2012a1cfc18309520e560048653072e1a3c2388187065e0fac0048aed057e02d42068b9a865f2bb4197438d8382343a1b5c69f0d362cd2196cdc706d636d2175c22f06590ba620c84e485230c3c401425f8afa3a5212dc02d006e318a12aceab097107fe4b580a71461072e05982dd154507262248564832b015403f401d8fee00720c9c29f1c6504f609e8495091e293209ec669165d016e7d8873100b604f20c2c421083a06b4388415589322da20a5c2790b9d042679682cc81ef04745ac40d3872a123c3e3409f883a139203bcdc107a501d60e68436804b009407c85ec80cf392c1268d9e804b113409580f901ee01dc3fb806302aa0094188831302120c2413b812b04fa019c17189bb13aa27242c9869f0a9e08bc6c084af0e023be43778793044e16bc1268cfd04e233b2033c12b04fa28744e280b3136e27a40f9816f0f2208bc25786ff0e2e0bac1408500804b0554095827700ea01dc13e8025143a2714510806713d2027c18282a4813f04ac07b800904fa287413b89c501f2288403389e9030a075409d8593063a1a6c2c187f7060a02cc03c81f317aa0c1c4db810901a6027c10d85af0df6338469d879d04b606540c981ca813f027c11682512462097a04fcad9013e0e7c503838514263dbc0ff8af081a704ac510827d143a160c89289fe80cf1a6c3dc40258256055407c827701ee01d403b827d05c60b740338a1f13c22764182814b061e26e40128447143500964f5869f00120774922833f1402009450440678d320b8c095815504ee09f40698305060e26ec4ea80671352164c2a785af0f3a1df4223876b13a5034e0aa82770fee072418782dd0256002407c827701ee01d403b827d01a6270c4da89e713ba08bc823838d02961c6c50286f7004a09544fe40d38d3204ac13b85830a9e034c4de89ab0b2616bc3ce877d088e1dac4f240d38fee30f42c1812b04ee034c4d38447051227020e4c2e3025609f44dd89d51392153c61e80d38b061a7c2c986490c36) (q (ReplayFast.packedGroup 6 0xc3418a80db21ae074c16a8e3504b6097c29790bb024e38ba003c4090832108420f906d008a001c8888f951dfe11e4188865900570e9417f40079f2a3b2427a8409083201142798045018a05cc764850908121064210841f20da00c40ba80c1005632fc0038cc3022231da015c0c5018217440ae80c1018a088c0158dcd1ba6373c6df8d8b0e8a36dc19381030b7e149c04581e906a105d60b984090832108420f906d008a00c465a80c502ea001c0be8c7718f231f46398c6b18e2149c35a417d8222092464b4111822209246484111856216fc3d387a10ea6424408840079ace31646328c6118ce001c62f4175818601c42b74173a0da05cc6628c7b0442328a0b9d06d02e6375410f8e5482e7088c1128da681b7131c28240c181821fac246848b163103065898489165100c61b980c10832102406d8e8b06e6036c018817502e603867d88c82806305cc06d83751b9200c4696822318ad00c620f80db01c21084213837502e637243028c69198e0ac408185bf094200c2070c0db1ba205cc74b82211ca1036e1ba837302fa030676484ed0866011488880db09aa0d7c06080c301c21aaa0bec1730832102420f817d0f0618943ed85130b7e09346e38557242e05fc6bb8dbd0a521aba0bfc09d048638220bec4091a4209346e14175a0de13b483b417386e6148429983470ac6003421f906682db03441534165855a064a0aecd451a7209246b4413f808a1b12094c37b025200742908ec9008a470429a880b00b2445409680b50ba904b629a812181aa0482094c01d04fa202c8e0412184f20832088ccb304923232084c1cf025904164ea858113b103c617990d7012213fc1b482d480c314fc030852481d73b4c1b1853b0211005618780150b720c4c2e582a5060e09e407587090a6a19348cc81ab034e044427283ff08b103ae23991c0802b16e42aa80eb04fa002400a8559061e156c13c820b01063202075c5b90d1a042a057c16f045e0972051c0a301e20484094827d12aa04fc4d680af14ae050452481730aa6296c70684e50d32125a051c13f135a03c40578a57025209f44aa806b0242077c7de86cb0ebe410c1f686cf0ef21b4435e8edb069205043048623108e212c2238a5b0e061ca478a8405090203240e78a2701d60c74051827b0d4244f40828e0d08c216fc91285470a9629643ae87331d7e05f42758a610b2e0d3209fc12904fa112c0788623027e150c0ae8ed70e05057609f854300c61b2209fc12904fa25542258a5b03c603c409080af2326295a094c0f10c46197c52e8121015e295c30485d30f621df4094895524de47f44d683f514b504a652e812101e202bc52b86090c46197c2e987b10efa04ac4d68129088e446452d412994ba048407880af14ae1824311865f0ba61ec43b1812b135a45141a487b30de21ea477c86d3149247b41ab807114aa06ec11582772432289c2c58f4504921692090c1210252113c4d6412985ce03c2090c0f1080e29241f080f0815f02bc521843d149203c4090895504fa04ac52e840f135a15341fb87b30de201c411481f92275048607881210252296c2218406825310f40788121081e05945244121887a2924078843b14b6078c094816514b902be21e8a4901e202bc4d6812b12aa04842218a5a815f03c4524813f14ba02bc4aa815d149203c416f813f14ba182c2a685d30f521c3477c87b4827f03c409f831b04fa255414281df05821b2c1408ef902ea1a0434c8a6104f2289c067826104e608b4117816d0cae29120bac0f104fa25542a98ec482e703c426c86a119f210dc4aa827d14b9057613b8a2681e305744d6849b01e2297452f817304ee05fc513417392aa126c0788a5d02ba26b40b98a43027e1a8c16d817482e7297c30b817305a204ec24d80f114ba13640ae89ad0762450c3bc86cf05a6289c13b895500d611ac3f88a61062228ca169c49b01e2297452f817f85a610e20b9c49b01e2297426c815d135a0ec48a1877b0f321dd477c86a314be21240fc817312aa09dc51391271dda3dbc3d6854314aa29841fc817f243105ce24d80f114ba13640ae89ad0762450c3bd86bd0ef21b3c52f86170d4601ac3918fe901da289c0e280a10fe228cc2358a610bea099423981c282bb297c22b8a5f093604ac4aa81e301e229743518a4923ea0fcc5138a55204a111417c40f194be132424d827d12aa078c07884e303d61a045308279144e033c75286b706123be40b98a4481e3132413e89550ef61af40ae80f0899309f44aa806f00d6292422b89ac82bb033c0ae449b94be112452d449789662982229c69b08a61eac2d186310f821a1c66d44538d361e5c3df922087eb114c1fa446b94ba296c8fe877b0f323e7c32f85510873113452443f787ee10de52d83b10251103e17383f51359101e17389ac87eb29241fa83e187c2112c52d43f5949229742a6862307e90fde16b843b14ad0fd62b28e4887c304ac4aa816514ba0f841718a3282cb078c13c8165144d0f861888a610d4204ac4aa90490ef61e642a68f9e85f30f9c02d809d0fae3c6c17c83e087a30d2475d43038eea1dec38a86bd20b60bc2105c20b086e15a209cc205027100b60168c5c857319b43ef877313410ade1d787ee842b0e047cd853105da09f40a19013066a155a0f8c3550726007c1b4811283471a8403582e707a1) (ReplayFast.packedGroup 6 0x3cdc227800f05ce09e459d8123152900ee12e8381070a320431f851f007607b429a8f3700ea00fc27f81fb04f218a212ec381238201d4370425b88360f3a10ac2152381017602e82ce84ab01ac3f84137870a04da128c69d091e0f72117c22f248a452c0b7867d0ed1093e33e86850b69091e2048dc2848b1c3c1f34205895e1a242f341fb83f6170c28341bf88e60e04268418d9fc21f2a00bc00d002e08140df404b80d6012c08f818c845708ac2a042438b221a8c804423d84ca155a114d14d1cde08a4115c365034e329a114c2210d59064e74a83b3049a1f820c0c6c909764702088c1110302064a0fec2f92049052e27284b3093a12d40a58f9904fa07f47e9414b9f6e1394259849d04fa3e64061844b03fa112417491c100ea052c18291c10e12117436191ce82971cbc0a5421b884606d2106c33d041712947e541f78d3a0e3480e41f5825607342868f2a8237046c380863882cb05940a883b305460ee20b9c4d302e609241268cfa83bf13fc283855c838f0ccc274833a835b0994138409b8aba026a0d5c0f91de104961c081248207156c0814095812a0da201dc0250c3100b601d802c82b3086c0ac40bf81f20f7a021c043017d069e07c8334834b0a5c16380c482a30f0c0b2815119c9064e053896c830302b4088417f814e25e47b88fe682fb452c77b83868213029c7a040d383c63f0a057c69d22e102268ea871880f7484490a405380a601ea007c0af13f6003c500808913fa160c0be893d1516028c0d289e30c922b9c24080d3061e19fc4e6817f0212028484691f70dee1bd48b187c10f2a116c0e34109815e27ec0078a01011227f40be893d1516028c2c181a513c6192457380d30cfe12040c1830f02fe27340c989bf103e06d4084813503aa060403c8e3113b5060640f80af13f605f449e808913fa003c50081a513c6160c3248ae709022a2c0518193137e04240d380d303020e141d0813713ed069e05789fb001e280404489fd02fa24f454580a30b0606944f1864915ce120406981831e363ed4238868d0d1e17bc20681b4834b02bc4fd800f140202244fe817d127a2a2c18380a2832702bc4fd800f140202244fe817d127a2a2c0c980a282fb09dc0be80a3001e280404489fd137e064e7d3830713c505f60078a01011227f405789fb02eb077424985830e2e1a1492140bd893a34aa057c0af088e27b2057c0af127a02244fe800f140202f405189870b06029c77140bd801e280404489fd08920c1c18789ff13c627342a686490bc21a52057c08913fa11244ff854d001e280404489fd09ca120424e827713f207dc4df400f86222734184831313c6028c05780a1014e24f413b89bf045e02f411e83c1001e005c03d919a817b07cc6c340af8626028c18489e3139a07cc05782770186261c05e822d139a07cc66a874f02ea33247938c4f089a17220bac2af0be60eca05ec16f049e1be437986df0e2a06840cd906b0902046415084fa815f278c0b789cd03e626fc117824f0df21bcc36f8ef90e2a02bc8d3906b037627dc0cd8245054235fa044c27d127a05d44e6808906120c4c4f180a3014e09e44df80cf045e07cc05786f3049d022604489fb089228040ba89cd13fe17840be80bd04fa020c2e481f318f905f6044844713f502f604489fb088e107c4f68175139a09f404185c903e6470463687090e9e18fc31c4089940205d44e6817d060e278c0c9848101a6060c33f8089034e07cc05e81a50e9e36a20d3c27d02ea0c1c33f817f030638cc05ec423060e278c0ba827d103e06d423f80bd0d4e36cc7b0880904f20f7c4df820d05d502f62fb80bd0c7e16ea0bfd0bf0f9102260ba89cd0bb2178433589ff03e606940bf825101120a3a0d2c175034a27320c9c64904fa24f40f18175139a3ab42ec85e113fe064c0d2c2810506276c13c8f46832709f449e81e30d3a137c3ba8715051e05fe117870682fb2804051902d0ed61ddc36d869d04fa24f4053920b038209520bac27d127a05d44fd8311061e0c1450080a30a56278a0bac44704fa24f413c89bf019e172418780a3060a278c3bf80af0d6d036e36480db238105ce69582471c4105762d6900082a30a8c66941278d1a166416782b507f5040e3fb8502807f16e401f40af9df21c5405740d982060362092c21508e9030629980c080f701ec03f401b801a006c00c91730989038e00f80e3053104463ea80a2820705946ca40db8a42489a02ec05d210e1b82060c3770865025e0d381d4805f00ec0174037807200dc886408b8c4648ac0ec80711d8d021638887f31a7a091c6a3404d875248ec2378243012d00ae2008124800f001c1be8196800f022c003841f005606b432c81b320da1024223804d061e0c4c1f7404d9ac6391c7438cb71d1a0694748402b8056030a022c37d009900ae0608421008a41b4018812b01f2001c0458419083e111c21e834122e642242de91ab02a200ac162808507c60bfa062c1d705ee0e4a015ce350055030606180f90182111c00340c18832022c83682ff06220f8a045c4190062022c20490eb08e21a3c060876c811701148d591731f2a10240fa400780621064764840909de001c045847121d6024c1d3868f0183486409f408b883241b417f841f08421064204800701160c3c32c84e507dd022e0c88ec909e213bc28480450cca)))) (q (q (ReplayFast.packedGroup 6 0x2462e085c7082102367f5803b011a329411c8c7c811b37ac09040738a92048c06b4071804a0234031868b0a9e097c4c5402580e600945928091149e01c459580a121a61b6c3bb81dd23b61372041c01b010501ce00d8989004a024403891db00e61bec691409180e22cac0128b2501222c54054812b13120c1c0f18aff0c9e0c4c7e18b32815301c459589f103c202440128b2506262ccc1f29034812302441898b32812301c45958009016226240f18091015201c45958025164a1214323845122463ab2058c08d01fd024604880a9861e2afa048c071165627c40128b25090a2624039808300d60b8464f40738036009459280731666191c0388b2b0d3a12044c481e301222c54058876708d22c6c1c283e71526033c05440b180e22cac0f181c1015302ac1284091804a2c9425f8a4f02e201c4595898900e62ccc37d82d880e712f458a84c1149e01c45958073131202a4061827080e709dc5498309045e2bfa038cfb7004a2c9452781d91dfe2cca012c025093a1392012c07316560094599869d00e2078c58a80af091e07dc3bb8a4f0f460c1c57f83e520c501ce595802516661a7403881e300e62c6c2db8071165600945998f51149e02841304073804a2ccc0388b2b073e01ca012c07101d20c4c1888abf0df602440e681770bc600946cf85711ff20672048c4a71d7e195426140739ea2293a038c01b1311015e226851c804311243dd401b803602340488c7500e2008402b82e105ce01cc13981df081a19d46e1409180ae087c05c40738036015c0398157017101ce0488056809305d4396401b811a006c3644025804a115200dc057016209cc0468277238204a48938fbf0092006c1d68073017302348e0807500b101ce13981df01d2085c03940919a6e023410f8c62804b00940ce40578dc201d402b408d81f21fdc11e40598bfe32ea02bc61b238101067c0857d047e11f2018ce35004e36ca00cc2f303e1005613e801900621b842ab804100ae005409640578032010429a80590062155c13e91330d5604b2020c0310032155c0b491c08063006403a80312381006600c80db0fc500c60b480b8803300c400c804101ca150c2dd85390492031200cc041006203942a18249003101062a180410122079a020c515006300c405c8c7504e2039410e824b1aee01d46c34031806234dc13e81848063010401e8d9f006209f406e873f03a24454022c08d02cd01062a186c88063371401885d90042150c6cf80dd2156015413c8286806300c4072827d0b56372c02281df027e01046de40459b96046401c8333038e15b414e8e3501e2361a020c56b06660032018c0e50a86010413e85ab008a015c63a913f06da04fc00e8dbd1a6e00c420c841f0ad60eb46e28dcb0cd616243c68753064a091a02bc04506ca015a022c0a10a86428c13e822b065a439400e8d37083e01146cf90691b960c3c1bf40e59c9608846e440b981ca08f413c8fc904e217b410980b881cb08f4081827904fa09c46e4824b1b0e0e040a180e480831444020423d81b6155a0bbc177001a0cc414285570af2346c1e9859f001d05de13d8cdd02ee341c10f8c5508a211ca0bbc23d02ed09ee1458283070209ea145c56505050a1613d815308e60a0e6928d070442337213dcc5519ba087c683427386620032138ccdd09ae099603a855684c3060c25683d9084206d20ecc66504ca26240958f9913e211241f28b1503b2098474e4265891a05c40c881db24161bec36c86dd0eca1af43e583851f4203bc54980d107ce2c6a130c36b04c21a640a58b3084c3052c599425f8e862c7205ec495017909760808e6d09ce1a5a126c5a112ed09064bd8975090a25ca11cc2131909085e006833100c618dc88f421584721f5a0fdc5850dc507e6144876b0eee1b6c24991490496175a094c6b3007636c2020c50b1b91007621081de801b077c00680410b3a077c00e800d801a04a40ef41ed8792001a094c6c90a4209e41bd8180801b077c00680410b3a007600e870481b701d438240c59c2e085c6ee400d83be00348e040218d9200ec0f640199c2e088c647400d801a1b2431487590c2e036a006c0090d92148429a8fbf0eb2003400c82c7018a04a414981f9004103161638521018a0dec25d40c58b7203120fcc37b0aba0f520f6cdcb197a087c72641e78dca16ea0efcdaf03be39a41108e3a83bf180470581df1b5e39ac1268d110dd20a2c08541df83be180470584730702483c7a585dd02cd077e6548daf043e38ea0b4c381034d0496313862b0c5a0d3a022c045202d017602e82cc81af035c6d3412385560a7c6aa41219af61b32082c105001d03969078240817319746bb403f8f3216440914037806e34d201dc0090c7e00ec27c84ff007e05a201dc1250012147c01d80210a6a470201dc63f03ce10f420d803b083e0f641e7812501ca13dc87e857523820bb402c81df01721aac09041e7824a18fc28f81e681cb09f43fb863f0a3e3cdc8e0403b807618fc2b2803b1f3614d410a403b88360dec01d81ed0f36039431f8377056e030c20b830f1ec236cc77341ed81ca0dec01d879b0626030a072c27d00760e041bb837b0c7e147c79b915f21fa106c90c879b1dde32c41d7872680770ddc01d90250c7e147c072915f243209fa091c69f0b6900ee12e863f0702147c01d8c8103f2) (q (ReplayFast.packedGroup 6 0xb8c0d18ac313ea008c012830f14a5008e187821d03c6136400a8a53004604f40538b1908822c84080831b06920324068919d163d009610e86fd002b005401241d9802a0932082c0150209022600a80888393005438940b7802a02da0aac01502a906fe00a823a810f005404341ab802a15920d2c0150525065e00a8a3c832b005413b4189802a2aba0c0c01513cd05e600a89c282bb005456b4157802a28120a7c0151439052e00a8a76828b005450b4139802a07da099c01503b104b600a812c824f00544ea410d802a2b7a085c01515d5040e00a89dc81ff00544da40fb802a040a075c01501fd038e00a8af2813f0054508408f802a20b203cc015105d01c600a8b6e80bf0054536405b802a29fa02bc01514f9014600a8acc809b005450f4047802a2d9a022c01516a500b600a8b70804300545af401d802a2c3a00cc01515c9005e03c82ca802706ac83e808f008900260758ea0800f09cc00a800903be004c0038cad01f60c4c00b4007802a09fc1ad83e70b4e002400386170c820c7c0ae82e500ae17ec071804c800f004c003401787ca181a003c007003a3adc11384588027001c00a827f0012020c228801308820512009c19704e209fc812822901f60bb4189805107ca01c47494009802a007401d800704fe06fc2b280870ac23adc30b8017001201d440582fb04d6196408583a30072004c15d807b016e32ea009c1a5051a0c3c0c480c3008e04e2004c1bf2381001e0a5802100120c3c07d8325000e44ec0fe835a8013001c89d814b04fe11242b2801300320b34165805f0011004e02d80099f6e03ea003c14b0012001c00982f521c209b413f40138296001c16281d504d609fa003c09f0296002403a801d021a00b420f800707f2004a016c01d087600240a5810d0626112c0c88fb100ea0af42248083005a05e436183e51aae17e4039825d1c5904360a58020813f052c0e4843b1f6203ea004c43b1f62052c00e8311061e0c94103809f02920b140868127046208a42b285610011049e187814b0892020c061856504520f946668d0b1a5a315c0ab8088813f0c3c21d8fb10296027c30b856501f5043620f82ba81f7030c1388231001a0cc4114409f864a09ac0ea826d060a0c440a581d709ca0bf423681951e0e060200ec01d0c3e053c769913b021a049c15a80fb05f20bd44064043802a1f4a00ec015013e010c2288083003a0cc420e82d50f360a948714043803a0cc42b2823504521164021841d02661e6c3338b17156a0b8c7244235841e05167d8835b00b6099c1f38459028a0c1478d4227887a0054041843f0fa507fe85391430d0e09d20d0c54d0d3e06843cf87b3240e098a0d0c6c10daa1bb40e290148203182421581c50635013e061827080730c44226803906120c4c2f98aa7050a07fc5188abd02de470c18a8ab5077e2aea01cc311089a00541848313064e28ec13d88a511422ab457581db014e05bc03785511dc6201407686bb0d6e1ae435f87390dde1c5436d879d06e20dbc0d0824f0072424c17882ef04921c9411a8101044e013c3524327862617cc19381d903820a2c351855103ba05bc92284e3235e071c3ba877b0d0a0efc38a879905e202e48ee824b207d0c9e18981e3064e28bc51e832d80de450c2a8877b214e1af43cc868501da47741258302864f078c18a80a7064e1dec35e80ed08a201ea193c5f32286137457284811db90c560538314855301ac0e3404d8d1e0132048c2a90121083e00a827e840b1a4c1074043825e010a0a9c1530409004e2b28012809b15d4026408b8aa6022a093c68f024d0c960a5827e85a7073c169431ba4ae12e218ac171090e4552186c4870df90c067d8843308620c0476942f984da0692088c0c302210bde0a980828223044413842ed962e02ac0e842eb890a3e72020c57900810ba600a81be85bf17c483e403793ea00be035821c805b00bc01680368037006c88142418036090216dc01b0a05093600d824c80f7006c03d4205803608120ffc01b03fd0b5600d87348223006c08840098012100a169c009065d061600d818485a3006c8bd42cf80360d4a002c00900090b1e00d87ec8583006c25742b980360ae215fc00906b10ade00d87ce82bf00240af4231803608c2158c01b17410ab600d86888053002401442ab803611fa153c01b1a390a9600d85c881ab006c06a41438036050a150c01b17090a7e00d83f083df00240f7429d8036423214cc01b22290a5e00482be818f00240634079801201e2061c01b018509fe00d827e8527006c4a3428f80362002145c01b12d10a1e00d897a850b006c4b542838036259a13ec01b12e109ee00d897484f3006c49b42778036260a130c01b1309097e00d8938848f006c4a6423f8036258a11ec01b12c908e600d897e845f006c4ca422b803624fa110c01b1295087e00d899e843b006c4c64217803624ea109c01b132d07de00d899c83cf006c4b741d9803625da0e8c01b1315071e00d896c8383006c4a74177803625120b4c01b1281059e00d8948827f006c4d2412d80362572095c01b12a104a600d89348247006c4af41218036256a081c01b134503fe00d899081f3006c4ac40f18036255a074c01b12c1039600d897c81bb006c4d040db8036266206bc01b1325031600d899a8173006c4b940b18036250a054c01b1301) (ReplayFast.packedGroup 6 0x193c41383290eea0e1438a8ee907ce08fa020c019000a000c02880530b22042405c84870e7a153c020405383ce0c345694051804a079c00180050032164412c81c7021602cc0ee833e804b19540018019000a1bf4240867b06f217643fd80b28033000c00281910266076400c815d1ea23f9c07186b90d7a1b6c3bd8025000607741bc8d9701650066002819103b2000c0288061003205c45f382d900a50146002819103b204cc00180511ea2470c071816f06120622030cfad041d014e0718041807202ca002c00300a60014099819706260c1c07181890c92034c028820f1f5a083c00281330006065c18980e3060e06240298019090a05ec3ad87750eca0632011c6530d1e12b40c18fc5072e2bb40c3807a800b001401181c106260a1a011c00500da0c1c1898ab3000602440118061008227640d180fc8083014c1078307008101860018091000a01b418983071566083c351805315d205ec327806115a202dc1f780ab014a3abc2a28469045a276403183850f0204bc75b406181ce169c03080c680470cb401140618d5602d405d83e900c20304382406d800a014c5208309145e01b451c82331446169c07380c905620fa41c982b10b4e0b7c31a85f10d923b4c0c7837706c10326048806d000a29041848a2f147208cc51181110c9e05ec00186a300a6031e1f3800d070a0e6c1cc833108d212047b2406d800a2904088865500a60e5c1df84ab082611da002c09100a6000c3328583206a03247ce8481000a28e418b8f870261001600180c91f3a02442c1866500a60c1c002812f041e01041f780c702d602fc8a18787230901060738183096e18d2002c307000603247ce848f090202442c1903500a600140368fa7150a2a1c3298397030601043478479030e2bb4322807b85a60a5c1f5406d8d462aa455589c91506194c1cb8183019e1a3c0c38aed00da0afc5534005860e000c0648f9d091e02442c1903500a6169c073800515523a7c55540058122032402985a700f6039c0018f9d091e160c33291430ef21ddc3bd86cf0dea1af43cc8f9f000a0284076822304ad001624080051f260fba002c183000a07540da800f02760464154815a80f71924001807b0106450c3bd83030d7a08b407680a10385032604880030b0640d402981c101720c1c0ef828b047e19242d380e71f863a7c0e3409180a6000c0f081e304f204cc0e08313060e0a1c0ef828b0b0608fc0738091029a1f043cc878f23ba02cc22b828481230a1c00184810482123c73181c700521aaa029c00300a604cc0f381c10d4616441898307050e0a2c86c83190c921e743c981af0efa1c543019143036e0784827827901220a0479f860f0505014e00181e30192014c0cb8a350d4616440688211014603bc24084ab0e2e2902077c003032e16440f186a301a2084405180ef0216290418b8583026e3e02085c5f3077d03be0cb8003067e02ca029c00303c60c4c18380ef02162b6c7ce848f0b061204562805301423b8c55b831b089a113c0e280b30ff2273a029c18315da3eac0da89cf00a604740358f1b0385042e00180ef0626078c2c8810b0142049405b919e824b000c0c184ad036a04741c28242823b11e420a83d6821703bc189800303c604740cc40ef8626000c0f1815d01c6034434e80ef014216da077c0030626038c18381890c92078c7e18051095a060c34e8fab024e01b47c980148193000c0f180c902160c4c077818902ba0064071864902f6034434e904d090a40d43ba84a304964082077c00301de2b6c1758ad281df1644077879d024a436457440ef81de000a092c59100061a8c38e879d21b2480c559839d04960662085c00303c6032418b8197146a28e451786a30b22193c18c810b0f3a08242da865b0c06150c8d280b28217065c077c6a3241103261838309032e28e42bd8a40812309e4220827c804b07640cb90d30031000e085809115de160c34d81ff1142229406480b3004a06441838aad063219240e5922b0a9e1e3c4e98795025e1e8c75b866f017e04942ef85db0356163c2c686eb000635aa012c0c90216024457785830d3607fc13d8a3b004a076c3858fbb023a2b8c5448ad52242039c0ea81cb245605244e940c983fa042c0488aef0192160c65d40c984f601bc0358abd08ae274a048c039071609ec0ff83131476076c012810b0166072c91582dd13a6024407780ed0192018c25b81f504e102462a7869f02de1aec35b86b90d7e1eac38a86db0f3a3e5c0cd819f0f1e093c34382ef012218ba0ffc1ff193a09ec035806f13a6113c55e41ff83fa02fc05981ff157a042c13d81a113a507fe059810b017e2af42a6806308822b7416b87b10f5e1c843cc836f1ece468c1a48ad5204a2a220fec0bf05b507de05f8c9c83bf3e9c14540bf87021c1422781de80670c4c0f681a90d4e10f405f838300663a6a05fc44f017d077e03a873f0aad0666071828715de3d0456d413d889a00ba01bc2210b060692017c0230b060052012c7d904f5008e0118b2f004a112c4fa4025804a0b9c59a802308922cba012c02f05ee3272011c023006e008c4fa8015043a078c8a192590ef20714367802504aa2b0a012c21d002a078c8a1877b0d7a03b492c81c5004627d43bc86cf02b60c3c52981990049008e228821d002a2cd40f180230a9e07fa011c21d166a))) (q (ReplayFast.packedGroup 6 0x83c01481ef04d60752008c44f0015001e003845f00b1001e22f86e1044a001c22f87e2800f083c135826d003e0014003803b0022003e187800e802314d400483c90796024c06a8425085e013481283aa800f117c2ab809305410016027820f04d600cc01d845f000e478c14e80c303da061400486ab053e0c3c18985cf0006003c35380410d2232742fc8633226600441dd800500d603aa003c033041e09ac136845f000e00ec185400780aa107c05f800700fe020c2ca83cd0d1a026a027c449006617cc107826d08be009c31d841b0136013c0b9821b07c6198439d404f8be600ec8f1829d018607b40c280090b9e0c3c001800f00e632742fc869106da04f2026c1150656075416480f48067007c061830f0025007e22f85568023153c0e4400f8026002400785cf052a044c087801102c209ac107401180260c4c353800f0012173c089818503660b3c00f8011052a00ec1398fa300ee00cc86e8203034e058a007c04d00050016002800e809b061428040138366000c13981850012045c71a4009830a0c141848009060e004c026803b00060ac41398feb041e0be41368073066e00bc08d853f1d420c046d54009860e004c02683050612113c01d8003018600241078fad07ce0f2c27282ff136207cc1708d9e80130c1c009804d060a00ec06a82b104e6013c10782f900120e0a027c5d90119013618280378cb2000a011ca2d14f63f5402d400b800a00dc011809f001603fc012814503c6013c026869d090a41343ba87770e2a1e8c3238307061e19c40c080030bb217840bd904f200a053c14082a30206185c02e83f8809f001401b8023013e014c005c145004a029c0b884870016055c0688322801705141ed8025014e121c0b881e3011e01e47a8804d0612434c1918ef315c2060436c80cb019a01a438e864f0f6e0e743b2820113ae119c3a381070015008e01b8005001e013c01182b100a20acc105839706860d140af4051800a003c01b804f004603fc05084a5028a00940ab901f009a0c44184800301020efc8e5819c80470284012814503c602d4189804d00461a742db8156809f001400784a504e60f6201bc0051f32003a002c005009e013401b814500a21244029c31301fd0146002804f009a0c4c00280ff000a009401b8145009e01340558309231e0602027c025000a00dc0a281e3015602bc247858704a21ddc06780d10e9205e41228156806f009400280ab075a3bfc02685870892053c34c8fb701fe030c24a83891a56127404f4005804a00dc0028585004a02ac3c787950dea47dc18780028083000c2118072800b00140208a190b0a0094055830f000647dc37a87950b62111c0444041800a161401280ab08920c3c00181f304ae1bd43ca91dd089a27ba00cca211dfe2862002c0250156083c01280190082001401285851fc60c4c50440058b0a0eb4002843d04e20aac48383b4800b00140278a0d06260102027c0250033123c7ce40058b0a00941d68019000a1d7c3ba91fc803309c481282ab120e419c0704005804a01041b28005091e0c4c902802503c604042268a20800b16147f181e30d4613840fd8545094623343bb81c50196033403486870b1e163437a8749000a0f1c1e2850f00320e141e8842c8083009401bc3ad0156013a012c025025200dc00780c3015a09c201bc025025200dc0588171034a3e640bb82c10d46121c41381750eea1ddc11087150db612f4184825f0c9e3e5c17880a1045a05ca01bc041093e010477f803704420094094800f018602b405e4041834a05dc012812905820104110837902ce014419f822a80a3010411084a700a20de43e6839707fa4282028c177004a04a40d2800f018602b42c284911a550106012812902ee05d40d24025808211340124041834a3edc0bb86a3061e000c0b3831304421784020800f0b02123c02880b10c8e416424140519f6e05dc18982210082003c24781a50b020c3c00181670bc219fc2548e991ec2153c74b4041862608847db817702ce00940d286a3097e01040b4860900a202c40c1820d045600dc2c8926b21b206e40de87970f2606bc3b0864308520fb423d405182ce3edc1878003062608842f08177034a191c2428462808310f4012c02506260882012c0251f6e085c0bb830f000606943cb87ab0082059c2f0854d0bd21a0c34a40418f3a1d443be804103763edc10b81a502ee1a8c8ae84db001e120424280b1030610fc0b48f8b072a08aa020cfb702ee07ac3bd8799004b199410b81a5006e4772001c00309ca12d4020800309ca009477f84470962112c082800f139626a440381268083000c22480b3004a01040cb843b24de28da020c003089202cc77f8041087601440718015021a1a640454051800611240598025245649bc0d08ab8804b00942248002804b009424084e50005009605981330a9e000c77f82870d3600942c18f9f04f21e543d186730d061a143344041888e000a012c44b0005006619c8fd7072100160f281e904a5000e0018005032200640ba8025050e0c5c37e84810262121c5748f871f022b6c1c2817e804b0104028802500a6071c1cb83bf0956104c8504053861200941458019000a064400182b702f90096012805180820c2400180190d46001402886fd090e495c05380ed0afe01bc4e8844f1575014614580b902de) (q (ReplayFast.packedGroup 5 0x3e3c0228155041a4944010401789b2003c0748a81002e078c00a833f14cd005e01180e880272c0c54b80d7028e0112000c6090b260c7400081af0ec61e4c8a285af0692150c2cd4011888e0044009844d00e1004e009844700220064107800f017e005c2c1860706ee4094226821f054e03da00cc1db0582115c10f40178022005c226844f0031005e0088013088e083c21e801f0096000c1828015002d007e226821e802f029c025800306222d945858b5b02820c640b7816c8023007c00b80bf0022160c1da401f802e004400b8447041e10f42a7844f1416286c304831100060c2417180150ba6280c01f87ae802f004c223843d001e005c014869f02a6153c173801f04260374841811f004d00a601681390096009e1888002802f005c09c801f80d60b9c0fb40178d320d942c1854f05ce07dc229806b00ca177c2ed828f042601f43de85910b1a163c1904013888e003c009844f1365004e0078121029610f453580bf00d649bc53c81f7001e052c00282e1007229ec2c18ef4801f0034187830700260d540f880030626003c2bb803100260014107800f01be1f5c27f84f7061e0c1c04a81f1012e10d42268135002e1882007c307061e004c0f88f1b0006003c00f812f0362108437f83bd089a108c3a7806702a1007e0f880031c6a106c4044013801a02fc00780050431003e002800d017e0c3c0078013193a00ec8db4015800a0d72006c00d0c4600a2006c00d030a155c00684230052009c32086110c26007c2918f2f002a08dc30a91e50451009e00282e92381007e210800d84e6003400f80290286069c31d87f4801b007c01d80290be60054002820f0c7600343eb821504d2026404e80df004e0cdc2058663083611e200fc029005e001400f9239093200148e0401f803e00dc182802f0056074c019402b805200bc01b863d007a007c187830503aa00ac107826f076e0ac42ab403d803e00a401b8305005e00140e681cf02c200ce043829a805f00a400a851b0c2a19041fc8611003e03cc2328228801b1f8c02c836d001900a60d580050e09005600a84491dfe00a200ac015005e0b6c189803c805f005401783110be6000c22886590622000c2f98309030a10742f290d50ffa0fec019402f800a00bc01e82e902b100f601783b4806705948e74015808600a4189801500c62cb40e882c706cd00a6002802f03560562002c265001206b400280c3001e1b82002c02904e6001412d4029841e01d40c2800904da09ac00f820503ae044c17c83b7058a0a340d4838f00520b440c5829080530bf414c401f8576001e71a8002800b001400f8093000e015483e803d0e7e) (ReplayFast.packedGroup 4 0xd000200241828003000a001c179800b0326021415791ce8017000400382f306120044004800f084210742069055001605ca003c00500020c14001830900220024007800708421074206905500160362003c00500020c14003400b87b200d2000c0050002003c161800b04e60614158801b084a146486a834a801700041888005006e0004002844f001e179420e867b2026155a002c5d9000a02fc0464001802210f4007844f089a004c000800b002a3d440fc8194802b015c096805f02821fe2000c0130022003c22782ad089a10f42c1926b00022a2c00a89af14c649bc53240158026004400091fd0ef61e647cf85430ef21d845458fd5089a113c21e800f017e00540248a2b144a28a48a286510692166c05140018022003c22782ad0026160c935844d037e136421e80bf004a005c00a80190256048c07c82470c921e2c00082b88033160c1448567206a039410680a8802f08e414480f08027004422681bf001e113c156843d0032005c009813f01b6182400e833f045d007622681bf04c2491406b8015041a08f42f580c480270044226800f087a113c0df8019002e47f47ea80a70eea0c6c77c80d1003a00545488015037e491418a8013041a2a6a00ecb610346282200cc4d900b603ec023800b003a029c18c816f248a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23801 : (runProg 6 (evenMask 217) (s23801,get4 s23801 0) p23801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4033,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z925 20),Z5028,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u106 Z2115 106),Z6448,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3013,(R Z7430 u92 92),Z3013,Z3013⟩⟩,⟨⟨(R Z191 u84 84),Z4358,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2348,(R (R Z6772 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R (R Z7802 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4608,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z5678,Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z6959 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3539⟩,⟨⟨(R u79 Z646 79),Z4844,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 Z1864 108),Z5972,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2767,(R Z7192 u82 82),Z2767,Z2767⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z985 20),Z5056,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6572,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,(R Z7484 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z247,Z4405,Z247,Z247⟩,⟨Z1291,Z5508,Z1291,Z1291⟩,⟨Z2377,(R Z6826 u92 92),Z2377,Z2377⟩,(R u63 Z3270 63)⟩,⟨⟨Z473,Z4696,Z473,Z473⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5778,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩,⟨⟨(R Z695 u30 30),Z4900,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1912,Z6072,Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R (R Z7232 u82 82) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u86 86),Z5114,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R (R Z7653 u40 40) u92 92) u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z296 u86 86),Z4440,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1364,Z5549,Z1364,Z1364⟩,⟨(R u106 Z2393 106),Z6878,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3399⟩,⟨⟨(R u15 Z519 15),Z4745,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u106 Z1752 106),Z5806,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,(R Z7070 u92 92),Z2645,Z2645⟩,Z3665⟩,⟨⟨(R u15 Z732 15),Z4962,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1944,(R (R Z6144 u40 40) u104 104),Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4318,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z5164,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2302,Z6740,Z2302,Z2302⟩,⟨(R u127 Z3166 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4502,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1408 20),Z5575,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2478 u40 40),(R Z6914 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3458⟩,⟨⟨(R Z590 u44 44),Z4767,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1815,Z5837,Z1815,Z1815⟩,⟨(R Z2696 u84 84),(R (R Z7145 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3719⟩,⟨⟨(R u15 Z765 15),Z4990,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,Z6244,Z2016,Z2016⟩,⟨Z2978,(R Z7305 u118 118),Z2978,Z2978⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4048,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z5035,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3024 63),Z7444,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4366,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,Z5427,Z1247,Z1247⟩,⟨Z2356,Z6783,Z2356,Z2356⟩,⟨(R u63 Z3243 63),(R (R Z7820 u40 40) u104 104),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4620,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5703,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2541,(R Z6979 u92 92),Z2541,Z2541⟩,Z3553⟩,⟨⟨(R u79 Z658 79),Z4865,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1874,Z5996,Z1874,Z1874⟩,⟨Z2774,(R Z7196 u82 82),Z2774,Z2774⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z5096,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2212 u44 44),Z6600,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3080,(R Z7574 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z262,Z4410,Z262,Z262⟩,⟨Z1298,Z5523,Z1298,Z1298⟩,⟨(R u106 Z2381 106),(R (R Z6841 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3320⟩,⟨⟨(R Z485 u42 42),Z4712,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5782,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3635⟩,⟨⟨(R u94 Z705 94),Z4907,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1922,(R Z6096 u118 118),Z1922,Z1922⟩,⟨Z2855,(R (R Z7237 u82 82) u92 92),Z2855,Z2855⟩,Z3858⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,⟨(R u22 Z1083 22),Z5148,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6668 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,Z4456,Z300,Z300⟩,⟨Z1387,Z5554,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3420⟩,⟨⟨(R u79 Z544 79),Z4749,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨(R u20 Z2660 20),Z7081,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3672⟩,⟨⟨(R u15 Z738 15),Z4967,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1957,(R Z6176 u82 82),Z1957,Z1957⟩,⟨(R u113 Z2943 113),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4330,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1159 88),Z5178,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2319,(R Z6746 u118 118),Z2319,Z2319⟩,⟨Z3189,(R (R Z7751 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z353,Z4510,Z353,Z353⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z6920 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3464⟩,⟨⟨(R u108 Z606 108),Z4814,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1822,Z5863,Z1822,Z1822⟩,⟨Z2700,(R Z7168 u118 118),Z2700,Z2700⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5000,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),(R (R Z6267 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u42 42),(R (R Z7341 u92 92) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨(R u106 Z2168 106),Z6536,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3045 127),Z7458,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4374,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1264,Z5453,Z1264,Z1264⟩,⟨Z2363,Z6789,Z2363,Z2363⟩,⟨(R u127 Z3255 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4640,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5707,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 Z2545 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨Z671,Z4873,Z671,Z671⟩,⟨Z1894,(R Z6024 u118 118),Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R (R Z7215 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1026 22),Z5105,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u108 Z2223 108),(R Z6624 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z275,Z4415,Z275,Z275⟩,⟨Z1308,Z5530,Z1308,Z1308⟩,⟨(R u106 Z2385 106),(R (R Z6856 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3327⟩,⟨⟨(R u106 Z500 106),Z4728,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1712,Z5786,Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z7038 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3642⟩,⟨⟨(R u94 Z716 94),Z4916,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1930,Z6108,Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7254 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4168,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z5155,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6716,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3151 127),(R (R Z7683 u92 92) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4464,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5558,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6902 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3436⟩,⟨⟨Z562,Z4756,Z562,Z562⟩,⟨Z1788,Z5814,Z1788,Z1788⟩,⟨(R u20 Z2666 20),(R (R Z7100 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3686⟩,⟨⟨(R u79 Z750 79),Z4974,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1972 u104 104),(R Z6200 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7288 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4338,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨Z2339,(R Z6755 u82 82),Z2339,Z2339⟩,⟨(R Z3200 u30 30),(R Z7766 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4572,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z5584,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),Z6931,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3515⟩,⟨⟨(R u15 Z622 15),Z4820,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5870,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),(R Z7173 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5018,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,(R (R Z6323 u40 40) u104 104),Z2096,Z2096⟩,⟨Z3002,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3002,Z3002⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),Z5052,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z6544 u40 40) u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4390,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,Z5486,Z1286,Z1286⟩,⟨(R Z2370 u42 42),(R Z6819 u92 92),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3265 63),(R Z7851 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5760,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7007 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨Z689,Z4893,Z689,Z689⟩,⟨Z1900,Z6040,Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R (R Z7225 u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,Z5110,Z1063,Z1063⟩,⟨Z2241,(R (R Z6639 u40 40) u104 104),Z2241,Z2241⟩,⟨(R Z3097 u44 44),(R Z7644 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z288,Z4422,Z288,Z288⟩,⟨Z1324,Z5545,Z1324,Z1324⟩,⟨Z2389,(R (R Z6866 u40 40) u104 104),Z2389,Z2389⟩,Z3393⟩,⟨⟨Z506,Z4739,Z506,Z506⟩,⟨(R Z1736 u42 42),Z5792,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2633 113),(R Z7049 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3654⟩,⟨⟨(R u15 Z727 15),Z4920,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1934,Z6132,Z1934,Z1934⟩,⟨(R u88 Z2892 88),(R Z7262 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z5160,Z1129,Z1129⟩,⟨(R u108 Z2293 108),(R Z6731 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3162 127),Z7733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4480,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1398,Z5564,Z1398,Z1398⟩,⟨Z2454,(R Z6908 u82 82),Z2454,Z2454⟩,Z3451⟩,⟨⟨Z586,Z4762,Z586,Z586⟩,⟨Z1798,Z5833,Z1798,Z1798⟩,⟨Z2684,(R Z7115 u92 92),Z2684,Z2684⟩,Z3703⟩,⟨⟨(R u15 Z759 15),Z4978,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6212 u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2965,(R (R Z7292 u82 82) u118 118),Z2965,Z2965⟩,Z3922⟩⟩,⟨⟨⟨Z185,Z4350,Z185,Z185⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5188,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2343,(R Z6761 u82 82),Z2343,Z2343⟩,⟨(R u94 Z3222 94),(R Z7794 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u88 Z391 88),Z4588,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1481 94),Z5648,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3533⟩,⟨⟨(R u15 Z633 15),Z4824,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u108 Z1853 108),Z5959,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2745 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩,⟨⟨Z917,Z5024,Z917,Z917⟩,⟨(R Z2107 u42 42),Z6412,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3006,Z7419,Z3006,Z3006⟩,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4036,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z5032,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u106 Z2116 106),(R Z6456 u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3018,(R Z7431 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z192 u84 84),Z4360,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1236,Z5419,Z1236,Z1236⟩,⟨Z2350,(R Z6777 u118 118),Z2350,Z2350⟩,⟨(R u63 Z3237 63),(R Z7813 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4612,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u95 95),Z5679,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),(R Z6972 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨(R u79 Z648 79),Z4846,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1867 u104 104),Z5980,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u22 Z2768 22),(R Z7193 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),Z5088,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6575 u40 40) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,Z7485,Z3071,Z3071⟩⟩,⟨⟨(R u22 Z250 22),Z4406,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1292,Z5517,Z1292,Z1292⟩,⟨Z2378,(R (R Z6827 u92 92) u118 118),Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z482 u42 42),Z4700,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5779,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7018 u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3620⟩,⟨⟨(R Z696 u30 30),Z4902,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1918,(R (R Z6075 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u127 Z2847 127),(R (R Z7234 u82 82) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4144,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),Z5118,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2275 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3124,(R Z7657 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z297 u86 86),Z4448,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1366,Z5550,Z1366,Z1366⟩,⟨Z2394,Z6880,Z2394,Z2394⟩,Z3412⟩,⟨⟨(R u15 Z525 15),Z4746,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u106 Z1755 106),Z5807,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,(R (R Z7075 u40 40) u104 104),Z2647,Z2647⟩,Z3666⟩,⟨⟨(R u15 Z733 15),Z4963,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1945 u40 40),Z6148,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2926 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4320,Z141,Z141⟩,⟨(R Z1154 u24 24),Z5166,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2312,(R (R Z6741 u40 40) u104 104),Z2312,Z2312⟩,⟨Z3175,Z7744,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4504,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1409 20),Z5577,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6915 u82 82) u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3460⟩,⟨⟨(R Z591 u44 44),Z4799,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R Z2697 u84 84),(R (R Z7154 u40 40) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3722⟩,⟨⟨(R u15 Z767 15),Z4993,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),Z6256,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2980,(R Z7333 u92 92),Z2980,Z2980⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z5043,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6472 u92 92),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3025 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4368,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,Z5429,Z1248,Z1248⟩,⟨Z2357,Z6784,Z2357,Z2357⟩,⟨(R u63 Z3247 63),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1532 94),Z5704,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2542 49),(R (R Z6980 u92 92) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3564⟩,⟨⟨(R u79 Z659 79),Z4866,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1879,Z6000,Z1879,Z1879⟩,⟨Z2806,(R Z7198 u82 82),Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z5100,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2214 u44 44),(R (R Z6603 u40 40) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3084,(R Z7575 u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u22 Z263 22),Z4412,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1302,Z5527,Z1302,Z1302⟩,⟨Z2382,(R Z6846 u118 118),Z2382,Z2382⟩,Z3324⟩,⟨⟨(R u106 Z489 106),Z4716,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5783,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2607 49),(R Z7032 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3637⟩,⟨⟨(R u94 Z707 94),Z4909,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨Z2859,(R Z7248 u82 82),Z2859,Z2859⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1086 22),Z5152,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6672,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3136 63),(R (R (R (R Z7671 u40 40) u92 92) u104 104) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4458,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5555,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6886,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3432⟩,⟨⟨(R u79 Z550 79),Z4750,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,Z5811,Z1770,Z1770⟩,⟨(R u20 Z2662 20),(R Z7095 u92 92),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3677⟩,⟨⟨(R u15 Z741 15),Z4969,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1959,(R Z6184 u82 82),Z1959,Z1959⟩,⟨(R u113 Z2946 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4332,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1161 88),Z5179,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,(R Z6749 u82 82),Z2329,Z2329⟩,⟨Z3194,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z374 u24 24),Z4512,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1468 u30 30),Z5581,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4816,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1828,Z5865,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z7170 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5001,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6272,Z2029,Z2029⟩,⟨Z2992,(R Z7342 u92 92),Z2992,Z2992⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),Z5049,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u106 Z2170 106),Z6537,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3049 127),(R Z7459 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4376,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,Z5470,Z1265,Z1265⟩,⟨Z2364,Z6790,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4644,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5756,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2546 49),Z6997,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3579⟩,⟨⟨Z676,Z4875,Z676,Z676⟩,⟨Z1896,Z6028,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1027 22),Z5106,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u108 Z2224 108),Z6628,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R (R Z7617 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z277,Z4416,Z277,Z277⟩,⟨(R Z1314 u30 30),Z5531,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2386 106),(R Z6861 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3352⟩,⟨⟨(R u106 Z501 106),Z4732,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1733 u42 42),Z5787,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2623 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3644⟩,⟨⟨(R u94 Z717 94),Z4917,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7255 u82 82) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5156,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u108 Z2286 108),(R Z6719 u92 92),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3152 127),(R Z7684 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4466,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1393 u95 95),Z5561,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6904 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3437⟩,⟨⟨Z565,Z4758,Z565,Z565⟩,⟨Z1789,Z5815,Z1789,Z1789⟩,⟨(R u20 Z2667 20),Z7104,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),Z4975,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6204 u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),(R Z7289 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3902⟩⟩,⟨⟨⟨Z163,Z4340,Z163,Z163⟩,⟨Z1174,Z5184,Z1174,Z1174⟩,⟨Z2340,(R Z6756 u82 82),Z2340,Z2340⟩,⟨(R Z3201 u30 30),(R (R Z7769 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4576,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1478 94),Z5585,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2528 113),(R Z6934 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3527⟩,⟨⟨(R u15 Z630 15),Z4821,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 Z1846 108),Z5871,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2739 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨(R u22 (R u20 Z875 20) 22),Z5019,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨Z2102,(R (R Z6324 u40 40) u104 104),Z2102,Z2102⟩,⟨(R u106 Z3003 106),(R Z7395 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),Z5053,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6548,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3057 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4392,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5502,Z1287,Z1287⟩,⟨(R Z2371 u42 42),(R Z6820 u92 92),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨Z460,Z4684,Z460,Z460⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5765,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3594⟩,⟨⟨(R Z692 u30 30),Z4897,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1901,Z6044,Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R (R Z7228 u82 82) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5111,Z1065,Z1065⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6640 u40 40) u104 104),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3100 108),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z291,Z4424,Z291,Z291⟩,⟨(R (R Z1338 u82 82) u92 92),Z5546,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2390,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2390,Z2390⟩,Z3394⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨(R Z1737 u42 42),Z5794,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2634 113),(R Z7050 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3656⟩,⟨⟨(R u15 Z728 15),Z4952,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1941,Z6136,Z1941,Z1941⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R Z7263 u82 82) u118 118),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5161,Z1141,Z1141⟩,⟨Z2295,(R Z6736 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4484,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1402 20),Z5565,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6909 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3452⟩,⟨⟨(R Z587 u44 44),Z4764,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1812,Z5834,Z1812,Z1812⟩,⟨Z2690,(R (R Z7116 u92 92) u118 118),Z2690,Z2690⟩,Z3704⟩,⟨⟨(R u15 Z760 15),Z4982,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z6220 u82 82),Z1977,Z1977⟩,⟨Z2966,(R Z7295 u92 92),Z2966,Z2966⟩,Z3938⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4352,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1218 88),Z5189,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2344,(R (R Z6762 u82 82) u118 118),Z2344,Z2344⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7799 u40 40) u104 104),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4592,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u94 Z1482 94),Z5650,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),Z6942,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3534⟩,⟨⟨(R u15 Z634 15),Z4825,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 Z1858 108),Z5960,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2750 u118 118),(R Z7187 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3761⟩,⟨⟨(R u20 Z922 20),Z5025,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2108 u42 42),Z6420,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3007 106),Z7422,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4040,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,Z5033,Z960,Z960⟩,⟨Z2135,(R Z6460 u92 92),Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R (R Z7432 u92 92) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4362,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1238,Z5422,Z1238,Z1238⟩,⟨Z2351,Z6778,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z7815 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4616,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5685,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2539 113),(R Z6974 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3542⟩,⟨⟨(R u79 Z656 79),Z4848,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,(R Z5984 u92 92),Z1871,Z1871⟩,⟨(R u22 Z2769 22),(R Z7194 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z990 20),Z5090,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u106 Z2187 106),(R (R Z6576 u40 40) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3073,(R Z7486 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u22 Z259 22),Z4407,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1296,Z5519,Z1296,Z1296⟩,⟨(R u106 Z2379 106),(R Z6828 u92 92),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3317⟩,⟨⟨(R Z483 u42 42),Z4704,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5780,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3632⟩,⟨⟨(R Z697 u30 30),Z4903,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1919,(R (R Z6076 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R (R Z7235 u82 82) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,Z5129,Z1075,Z1075⟩,⟨(R u108 Z2278 108),(R (R Z6651 u40 40) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3125 63),(R (R Z7665 u92 92) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4450,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1381,Z5551,Z1381,Z1381⟩,⟨Z2398,(R Z6881 u118 118),Z2398,Z2398⟩,Z3417⟩,⟨⟨(R u79 Z539 79),Z4747,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u106 Z1756 106),Z5808,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u20 Z2654 20),Z7078,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3668⟩,⟨⟨(R u15 Z735 15),Z4964,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1948 u40 40),(R Z6164 u118 118),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2932 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4322,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 Z1156 88),Z5170,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2316,Z6744,Z2316,Z2316⟩,⟨Z3177,(R Z7746 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4506,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1410,Z5578,Z1410,Z1410⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6916 u82 82),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3462⟩,⟨⟨(R u108 Z595 108),Z4812,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1818,Z5859,Z1818,Z1818⟩,⟨(R Z2698 u84 84),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4998,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z6260,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R (R (R Z7336 u40 40) u92 92) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4062,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5046,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6488 u92 92) u118 118),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3030 63),Z7450,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,Z5441,Z1259,Z1259⟩,⟨Z2358,Z6785,Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1536 94),Z5705,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),(R Z6981 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨(R u79 Z660 79),Z4867,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1886,(R (R Z6003 u40 40) u104 104),Z1886,Z1886⟩,⟨(R u63 Z2808 63),(R Z7199 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4109,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨Z2215,(R (R Z6604 u40 40) u104 104),Z2215,Z2215⟩,⟨Z3086,(R (R Z7576 u92 92) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u22 Z267 22),Z4413,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1303,Z5528,Z1303,Z1303⟩,⟨Z2383,(R (R Z6849 u40 40) u104 104),Z2383,Z2383⟩,Z3325⟩,⟨⟨(R u106 Z492 106),Z4720,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5784,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z7034 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R u94 Z714 94),Z4912,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1924,(R Z6104 u82 82),Z1924,Z1924⟩,⟨(R Z2880 u40 40),(R Z7249 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1095 22),Z5153,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6712 u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3138 63),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4460,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5556,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6899 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3433⟩,⟨⟨(R u79 Z555 79),Z4753,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,Z5812,Z1786,Z1786⟩,⟨Z2664,Z7097,Z2664,Z2664⟩,Z3680⟩,⟨⟨(R u79 Z747 79),Z4970,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1968,(R (R Z6188 u82 82) u92 92),Z1968,Z1968⟩,⟨(R u113 Z2947 113),(R Z7279 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩⟩,⟨⟨⟨Z159,Z4334,Z159,Z159⟩,⟨(R u88 Z1162 88),Z5180,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2331,(R (R Z6752 u82 82) u92 92),Z2331,Z2331⟩,⟨Z3198,(R (R Z7753 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4556,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),Z5582,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),Z6929,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨Z618,Z4817,Z618,Z618⟩,⟨Z1834,Z5867,Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z7171,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5012,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨Z2995,(R (R Z7363 u40 40) u104 104),Z2995,Z2995⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z5050,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u106 Z2171 106),Z6540,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3050 127),Z7467,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4384,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,Z5479,Z1283,Z1283⟩,⟨Z2368,(R Z6791 u118 118),Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4648,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1545 94),Z5758,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2547 49),(R Z6999 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨Z682,Z4882,Z682,Z682⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨(R u63 Z2820 63),(R Z7223 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4120,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1031 22),Z5107,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u108 Z2225 108),(R (R Z6631 u40 40) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3095 u44 44),Z7631,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z282,Z4418,Z282,Z282⟩,⟨(R u94 Z1320 94),Z5542,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u106 Z2387 106),(R (R Z6863 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3380⟩,⟨⟨(R u106 Z503 106),Z4733,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1734 u42 42),Z5788,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2624 113),(R Z7043 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3649⟩,⟨⟨(R Z719 u80 80),Z4918,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1932,Z6120,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5157,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u108 Z2287 108),(R (R Z6724 u40 40) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),(R (R Z7685 u92 92) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4468,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u20 Z1396 20),Z5562,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6905 u82 82) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3439⟩,⟨⟨Z568,Z4759,Z568,Z568⟩,⟨Z1791,Z5816,Z1791,Z1791⟩,⟨Z2678,(R Z7105 u118 118),Z2678,Z2678⟩,Z3699⟩,⟨⟨(R u79 Z753 79),Z4976,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3915⟩⟩,⟨⟨⟨Z174,Z4346,Z174,Z174⟩,⟨(R Z1181 u95 95),Z5186,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2341,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2341,Z2341⟩,⟨(R Z3203 u30 30),(R (R Z7776 u40 40) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u88 Z382 88),Z4580,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1479 94),Z5586,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),Z6936,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3528⟩,⟨⟨(R u15 Z631 15),Z4822,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1848,Z5872,Z1848,Z1848⟩,⟨(R u113 Z2743 113),(R Z7178 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩,⟨⟨(R u22 (R u20 Z876 20) 22),Z5020,(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R Z2104 u42 42),(R Z6344 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3004,Z7415,Z3004,Z3004⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),Z5054,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6564 u118 118),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),Z7478,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4400,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,Z5504,Z1288,Z1288⟩,⟨(R u106 Z2375 106),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3267 63)⟩,⟨⟨Z470,Z4688,Z470,Z470⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5766,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z7012,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨Z693,Z4898,Z693,Z693⟩,⟨Z1905,Z6052,Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R (R Z7230 u82 82) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),Z5112,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6643 u40 40) u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7649 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z294 u86 86),Z4432,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1341,Z5547,Z1341,Z1341⟩,⟨(R u106 Z2391 106),(R (R Z6868 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3395⟩,⟨⟨(R u15 Z513 15),Z4742,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u106 Z1749 106),Z5802,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2635 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3658⟩,⟨⟨(R u15 Z729 15),Z4954,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1942,Z6140,Z1942,Z1942⟩,⟨Z2912,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),Z5162,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2300,Z6738,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4496,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1403 20),Z5573,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z6910 u40 40) u82 82) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3455⟩,⟨⟨(R Z588 u44 44),Z4765,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1813,Z5835,Z1813,Z1813⟩,⟨Z2694,Z7131,Z2694,Z2694⟩,Z3706⟩,⟨⟨(R u15 Z762 15),Z4988,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R (R Z6228 u82 82) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2969,(R (R Z7300 u40 40) u104 104),Z2969,Z2969⟩,Z3950⟩⟩,⟨⟨⟨Z189,Z4354,Z189,Z189⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5190,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2345,(R Z6763 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z406,Z4600,Z406,Z406⟩,⟨(R u94 Z1483 94),Z5652,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2533 113),Z6943,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3536⟩,⟨⟨Z643,Z4840,Z643,Z643⟩,⟨(R u108 Z1859 108),(R Z5964 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2761,(R Z7189 u82 82),Z2761,Z2761⟩,Z3762⟩,⟨⟨(R u20 Z923 20),Z5026,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u106 Z2110 106),(R (R Z6423 u40 40) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3008 106),(R Z7424 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4044,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z5034,Z961,Z961⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3023 63),(R Z7433 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z194,Z4364,Z194,Z194⟩,⟨Z1239,Z5426,Z1239,Z1239⟩,⟨Z2352,(R Z6781 u92 92),Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4617,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5700,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2540 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3543⟩,⟨⟨(R u79 Z657 79),Z4859,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1873,Z5992,Z1873,Z1873⟩,⟨(R u22 Z2773 22),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z5093,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨Z3075,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u22 Z261 22),Z4408,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1297,Z5522,Z1297,Z1297⟩,⟨(R u106 Z2380 106),Z6839,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3318⟩,⟨⟨(R Z484 u42 42),Z4708,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5781,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩,⟨⟨(R u94 Z703 94),Z4906,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1920,Z6080,Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4153,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1082 22),Z5136,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6652 u40 40) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4452,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1382,Z5553,Z1382,Z1382⟩,⟨Z2401,(R Z6883 u118 118),Z2401,Z2401⟩,Z3418⟩,⟨⟨(R u79 Z543 79),Z4748,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨(R u20 Z2656 20),(R Z7080 u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3670⟩,⟨⟨(R u15 Z736 15),Z4966,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1950 u40 40),Z6168,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩,⟨⟨⟨Z150,Z4324,Z150,Z150⟩,⟨(R u88 Z1158 88),Z5171,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2318,Z6745,Z2318,Z2318⟩,⟨Z3182,(R (R Z7750 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z346 79),Z4508,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1414 20),Z5579,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2511 49),Z6917,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3463⟩,⟨⟨(R u108 Z600 108),Z4813,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1821,Z5861,Z1821,Z1821⟩,⟨(R Z2699 u84 84),(R (R Z7157 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4999,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z6264,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u42 42),(R Z7340 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4064,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z5047,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2167 106),(R Z6492 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),(R Z7451 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4372,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,Z5452,Z1260,Z1260⟩,⟨Z2362,(R (R Z6786 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u127 Z3254 127),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4636,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5706,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2544 49),Z6993,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z669,Z4872,Z669,Z669⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R Z7201 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),Z5103,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2217 108),Z6608,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),(R (R Z7612 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z269,Z4414,Z269,Z269⟩,⟨Z1304,Z5529,Z1304,Z1304⟩,⟨Z2384,(R Z6854 u118 118),Z2384,Z2384⟩,Z3326⟩,⟨⟨(R u106 Z498 106),Z4724,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R Z7036 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3641⟩,⟨⟨Z715,Z4913,Z715,Z715⟩,⟨Z1929,Z6107,Z1929,Z1929⟩,⟨(R Z2881 u24 24),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z5154,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6714 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3140 63),(R Z7682 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4462,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5557,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6901 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),Z4754,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1787,Z5813,Z1787,Z1787⟩,⟨(R u20 Z2665 20),Z7098,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3684⟩,⟨⟨(R u79 Z748 79),Z4971,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6196 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z7287 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4336,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1165 88),Z5182,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2338,(R Z6754 u82 82),Z2338,Z2338⟩,⟨(R Z3199 u30 30),(R Z7764 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4568,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z5583,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6930 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3510⟩,⟨⟨(R u15 Z621 15),Z4818,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5869,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),(R Z7172 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5017,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2095,(R Z6304 u92 92),Z2095,Z2095⟩,⟨(R u106 Z2997 106),(R (R Z7380 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4072,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z5051,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u106 Z2172 106),(R (R Z6543 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4388,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,Z5480,Z1285,Z1285⟩,⟨(R Z2369 u42 42),Z6792,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7849 u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5759,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2548 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3591⟩,⟨⟨Z684,Z4890,Z684,Z684⟩,⟨Z1899,(R Z6036 u82 82),Z1899,Z1899⟩,⟨(R u63 Z2821 63),(R Z7224 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1032 22),Z5109,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2235,(R (R Z6632 u40 40) u104 104),Z2235,Z2235⟩,⟨(R Z3096 u44 44),(R Z7643 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z284,Z4420,Z284,Z284⟩,⟨(R u94 Z1321 94),Z5543,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2388,(R (R Z6865 u40 40) u104 104),Z2388,Z2388⟩,Z3392⟩,⟨⟨(R u106 Z504 106),Z4737,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1735,Z5791,Z1735,Z1735⟩,⟨(R u113 Z2632 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3652⟩,⟨⟨(R u15 Z726 15),Z4919,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1933,(R Z6124 u92 92),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7261 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z5159,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u108 Z2288 108),(R Z6729 u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3154 127),(R (R Z7687 u92 92) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4476,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1397,Z5563,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6907 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3449⟩,⟨⟨Z579,Z4760,Z579,Z579⟩,⟨Z1797,Z5831,Z1797,Z1797⟩,⟨Z2679,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2679,Z2679⟩,Z3701⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4977,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1975 u118 118),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2958 113),(R Z7291 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3918⟩⟩,⟨⟨⟨Z180,Z4348,Z180,Z180⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5187,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2342,(R Z6760 u82 82),Z2342,Z2342⟩,⟨(R u94 Z3210 94),(R (R Z7779 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u88 Z385 88),Z4584,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1480 94),Z5596,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),Z6937,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3531⟩,⟨⟨(R u15 Z632 15),Z4823,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u108 Z1852 108),Z5956,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2744 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩,⟨⟨(R u22 (R u20 Z877 20) 22),Z5021,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R Z2105 u42 42),(R Z6404 u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3005 106),Z7417,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z984 20),Z5055,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6568,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),Z7483,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z244,Z4404,Z244,Z244⟩,⟨Z1290,Z5506,Z1290,Z1290⟩,⟨Z2376,(R Z6825 u92 92),Z2376,Z2376⟩,(R u63 Z3269 63)⟩,⟨⟨Z471,Z4692,Z471,Z471⟩,⟨Z1659,Z5767,Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z7014 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3596⟩,⟨⟨(R Z694 u30 30),Z4899,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1906,(R Z6056 u92 92),Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),Z5113,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6644 u40 40) u104 104),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3111 108),(R (R Z7650 u92 92) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z295,Z4436,Z295,Z295⟩,⟨Z1343,Z5548,Z1343,Z1343⟩,⟨(R u106 Z2392 106),Z6870,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3397⟩,⟨⟨(R u15 Z518 15),Z4743,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1750,Z5803,Z1750,Z1750⟩,⟨(R u113 Z2636 113),Z7069,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩,⟨⟨(R u15 Z731 15),Z4957,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1943,(R (R Z6143 u40 40) u104 104),Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R Z7268 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4316,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z5163,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2301,Z6739,Z2301,Z2301⟩,⟨(R u127 Z3165 127),(R Z7739 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4500,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,Z5574,Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R Z6913 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3456⟩,⟨⟨(R Z589 u44 44),Z4766,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1814,Z5836,Z1814,Z1814⟩,⟨(R Z2695 u84 84),Z7139,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3716⟩,⟨⟨(R u15 Z763 15),Z4989,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R Z6232 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,Z7304,Z2976,Z2976⟩,Z3954⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4356,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5191,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2347,Z6764,Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4604,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1491,Z5669,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6945,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3538⟩,⟨⟨(R u79 Z645 79),Z4841,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1860,Z5968,Z1860,Z1860⟩,⟨(R u22 Z2762 22),(R (R Z7190 u82 82) u92 92),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3763⟩,⟨⟨(R u20 Z924 20),Z5027,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u106 Z2113 106),Z6428,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3010 106),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23801 ok23801)
