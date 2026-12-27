import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 828753595465138214) (lf 57349)) (node (lf 1564815) (lf 1008923975214694486) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 9150422830154240180278) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047094321) (lf 1004418179181199434) (lf 7047094321) (lf 7047094321))) (node (node (lf 11342585993) (lf 3178861) (lf 828760193877082162) (lf 11342585993)) (node (lf 12550791339) (lf 8043645186436697161744) (lf 12550791339) (lf 12550791339)) (node (lf 1712335) (lf 936823495659749384) (lf 1712335) (lf 1712335)) (node (lf 113643749955258445950943288) (lf 1098953083654275080) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907429036952849072136) (lf 1116999919636250640) (lf 1044943972181000260) (lf 82209907429036952849072136)) (node (lf 4093943829) (lf 981902372551442456) (lf 4093943829) (lf 4093943829)) (node (lf 1126021967331868826) (lf 108864469516324) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 974959) (lf 936830091722620948) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 138549740404771) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 1135007172930797622) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 127550328922160) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 134148203610148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3342667) (lf 7674692304856976687146) (lf 1204363)) (node (lf 15100813469) (lf 819734300642705424) (lf 15100813469) (lf 15100813469)) (node (lf 15570960582) (lf 9298140900131284402234) (lf 15570960582) (lf 15570960582)) (node (lf 16443662515) (lf 127556167499880) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 3408249) (lf 97863783186482) (lf 11476885643)) (node (lf 26941189349415) (lf 9298275985030361579536) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698602707) (lf 122604942295052) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315186360) (lf 891789696731217932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 113262784528408) (lf 134148203937860) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 981877088213221404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 127556167467044) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 8560117993903508357140) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 981880387217866798) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 1117005968560816206) (lf 8389107741) (lf 8389107741)) (node (lf 9076870068535266164902) (lf 1099000916571226162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 101162317971492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 1044936275599491120) (lf 10000343173)) (node (lf 56628540203047) (lf 8264843985735028801552) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 8265105228598277226574) (lf 14698504331) (lf 14698504331)) (node (lf 16980582645) (lf 846751500763168776) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537279629) (lf 3473791) (lf 945857082321043512) (lf 10537279629)) (node (lf 1466419) (lf 117659019165720) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1004400583371014164) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250171) (lf 828739301813977100) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 783715955829489692) (lf 1677910035) (lf 1677910035)) (node (lf 3825655833) (lf 7084387479601361141788) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 860290894061338662) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 9002947938064399990804) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386186389) (lf 1116992774085738550) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 8043600166933097791534) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 1004411581171810364) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 936857579513495588) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 5906137136) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7600842263873569800208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 105015709261880) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 801715505026449416) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 103360267583548) (lf 13892706439)) (node (lf 4094107699) (lf 1116992771199516696) (lf 4094107699) (lf 4094107699)) (node (lf 1549291054346977304) (lf 122606686879780) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792886373586534460) (lf 801722100888141844) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18143619751945) (lf 107214867333178) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475176) (lf 9298167905236374257692) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990851) (lf 105014769516586) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 828755793682972708) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 981891934036115520) (lf 778267) (lf 778267)) (node (lf 9445602264933595545760) (lf 7896134300734210031662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 127550328922180) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 134148203937828) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 1044926379994939430) (lf 90119)) (node (lf 2214830105) (lf 1135024764781297750) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 8265105215404137693238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380159482921353264) (lf 945870277333106768) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1812045835) (lf 3342701) (lf 9002839868166017318962) (lf 1812045835)) (node (lf 15772115115) (lf 7896134284241535614992) (lf 15772115115) (lf 15772115115)) (node (lf 14027448465) (lf 1044909887320743944) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 74774039166984) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720655664502898824) (lf 11274575896) (lf 1098989367538040900) (lf 720655664502898824)) (node (lf 11363464596172407341076) (lf 1008926169741606936) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 53332555816989) (lf 122609103093796) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 1098959680723877908) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 819750793317302307) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150619963546) (lf 1008908582387449914) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798663) (lf 105015306387506) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 936846584397053988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490127) (lf 846774590507466800) (lf 1089541)) (node (lf 1008911880453062800) (lf 963849490866044944) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 7896134310629814681664) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 6789032397843495747592) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 3539321) (lf 1044932977064869938) (lf 1155085)) (node (lf 131403384971431) (lf 837755296490422296) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698569875) (lf 76972190040076) (lf 14698569875) (lf 14698569875)) (node (lf 8389615707) (lf 76973061996556) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 119859854393368) (lf 127550597431364) (lf 14161240211)) (node (lf 135802102669491) (lf 6715398554930970476572) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555800657) (lf 7248535588) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067577) (lf 846758099712180244) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237069837) (lf 1008913530592428078) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 1117010366607327318) (lf 12685107357) (lf 12685107357)) (node (lf 1621361843598311524) (lf 1004413779926663224) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309861) (lf 103359999082532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3293529) (lf 891816085010481200) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 819747500822282256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 9150566958536455831630) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 945830694041714696) (lf 2023543) (lf 2023543))) (node (node (lf 10537246853) (lf 11275624515) (lf 101162318069816) (lf 10537246853)) (node (lf 7718002739) (lf 138549740404760) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215151126) (lf 105013293121556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 846753703007846412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175955) (lf 981874339434151964) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136281) (lf 8043645193033766928412) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 936839988334166054) (lf 1892581) (lf 1892581)) (node (lf 1157563659344150720) (lf 1098959680724205588) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 103914654638221) (lf 878307492936286266) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 7084387489496965791790) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 111063492804676) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 108858899480612) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 134148203774000) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 9150368766067990708240) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532684431) (lf 122604673597448) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880247) (lf 9002812823478508863496) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 878304191582781456) (lf 936852082492309564) (lf 9346855575561)) (node (lf 4094058533) (lf 981886979388424216) (lf 4094058533) (lf 4094058533)) (node (lf 67626206978131) (lf 12818186276) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606975676) (lf 936830091722522644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31338296188937) (lf 113260973285454) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 864786797241565230) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 122607492284464) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 97859890708516) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 1135012670153392192) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 9298086850338686091310) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 14966161476) (lf 16040911023) (lf 16040911023)) (node (lf 3440955) (lf 1099005860212703268) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 801734195516145706) (lf 1106053)) (node (lf 2214797329) (lf 1117012567442522202) (lf 2214797329) (lf 2214797329)) (node (lf 13893165191) (lf 9298167919530025418806) (lf 13893165191) (lf 13893165191)) (node (lf 7852679251) (lf 122609640079442) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033385995) (lf 3482023) (lf 8560136024794692288562) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 8043744265628499492880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 105012755988492) (lf 15101206673) (lf 15101206673)) (node (lf 141303956283625) (lf 1098953083654602760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 936836693155217544) (lf 95668450738200) (lf 114356457701444) (lf 936836693155217544)) (node (lf 1499191) (lf 1135030259721961496) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 115455096930340) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 7674647256766074994708) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 837765199141748782) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 963875884648546368) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 1004413779524010034) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 1098976173398310948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 1044932977064558640) (lf 4630585349)) (node (lf 352291) (lf 1134986279256260624) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 8265105220901695832128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867109) (lf 6567707497755597504520) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1206980094371930122) (lf 3391869) (lf 97863783383090) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 1008892084880637976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400341) (lf 860278798225293332) (lf 16443400341) (lf 16443400341)) (node (lf 8255135803) (lf 828739301008605196) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946361877) (lf 136347495456792) (lf 114356457766992) (lf 1946361877)) (node (lf 135801968418983) (lf 7895990175650529263644) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668560) (lf 134155384815652) (lf 140752589668560) (lf 140752589668560)) (node (lf 1056889) (lf 9002857866071852417044) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 1135002771930857507) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 1135026964140097626) (lf 16980123837) (lf 16980123837)) (node (lf 16712016101) (lf 122607895248952) (lf 16712016101) (lf 16712016101)) (node (lf 3227943) (lf 1098981670956531748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 103360267518000) (lf 2617434119)) (node (lf 100616656707719) (lf 963862688898400272) (lf 100616656707719) (lf 100616656707719)) (node (lf 13960298636) (lf 8265123247394833252438) (lf 13960298636) (lf 13960298636)) (node (lf 8121147447) (lf 74774038741000) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 79167186206736) (lf 9002947957855609290808) (lf 1140973579)) (node (lf 133603213631667) (lf 927837185984806936) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 1004411578487455764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 76971720081420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 95668787241006) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 1044940128051331110) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 91262686642212) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 1116994973108994106) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788228421268288241696) (lf 9150422825756193669166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1126030764498567338) (lf 122609505796164) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391797) (lf 114355383959588) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3260771) (lf 111056580591664) (lf 9739988966106397196292)) (node (lf 1044936279962468488) (lf 9150404794865009737744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125265038) (lf 1004400582565707784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 828737105475076104) (lf 2039929) (lf 2039929))) (node (node (lf 26939175837705) (lf 927848735286345744) (lf 103360267747388) (lf 26939175837705)) (node (lf 7852154917) (lf 963875879145439256) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825608357357895706) (lf 97862910623780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468896956) (lf 81371108507668) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 84628054252200188107210772) (lf 123156577386531) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94902964506261946789871642) (lf 1008901985317683246) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852630117) (lf 4563918896) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 108856349163556) (lf 3326221) (lf 3326221))) (node (node (lf 1826977) (lf 981897979403911246) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 7449976881) (lf 936857580520210502) (lf 7449976881) (lf 7449976881)) (node (lf 3375425) (lf 91264028901414) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 93464394334250) (lf 1597573)) (node (lf 6509830161) (lf 1135030264486920288) (lf 6509830161) (lf 6509830161)) (node (lf 15638077639) (lf 9150512904345811009594) (lf 15638077639) (lf 15638077639)) (node (lf 7718199347) (lf 127550328922200) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 3309941) (lf 936846584397201458) (lf 11476770955)) (node (lf 1392780) (lf 8265123208911926280208) (lf 1392780) (lf 1392780)) (node (lf 12470404365078690807826) (lf 1004400582834143244) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315284712) (lf 76969035464716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 102265520603160) (lf 115455969345604) (lf 5570453523)) (node (lf 65424633258023) (lf 837761900137103388) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 14965997604) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 9002812830075578630164) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 864786790463569966) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 1135012670488936512) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 122607492595762) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 936849882931986468) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 101159633616944) (lf 2483200005)) (node (lf 1466531) (lf 6862891436130552741904) (lf 1466531) (lf 1466531)) (node (lf 14698537163) (lf 9298140903429819285568) (lf 14698537163) (lf 14698537163)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246859) (lf 3359103) (lf 9002857885863061717048) (lf 10537246859)) (node (lf 4362477615) (lf 100066832859160) (lf 4362477615) (lf 4362477615)) (node (lf 1998996) (lf 81370236190740) (lf 1998996) (lf 1998996)) (node (lf 16980598971) (lf 1098955282677366796) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 92369446002716) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 9297942725255005323292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 860285396503117862) (lf 843877) (lf 843877)) (node (lf 1056833) (lf 1044916484390289428) (lf 1056833) (lf 1056833))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 6863008546213539004462) (lf 532543) (lf 532543)) (node (lf 1117020816129425576) (lf 122607895412792) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195179) (lf 6174572580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 108856349327408) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 1134999474738790416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 9298276023513268551766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798647) (lf 74771354484744) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 1044936275868319800) (lf 11745239183)) (node (lf 1089973376620322978) (lf 1116988373152940056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348761) (lf 1044916484390510612) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658419772) (lf 9002947933666353479692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13745439023113) (lf 100066833752118) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297257) (lf 8265105201110486532124) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 1098983323579875366) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 936839987327189028) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 927848738507571264) (lf 270359) (lf 270359)) (node (lf 141300197728441) (lf 8043645202929371578414) (lf 141300197728441) (lf 141300197728441)) (node (lf 1957999) (lf 14965997636) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 115454627168292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496839159812) (lf 3211625) (lf 127550597431344) (lf 1188963496839159812)) (node (lf 58827831894059) (lf 9150422809263519252496) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 74773166587912) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077753) (lf 936823494653018120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398537) (lf 981891930814890000) (lf 1044938474891575356) (lf 44533509398537)) (node (lf 7852236857) (lf 963883575726948376) (lf 7852236857) (lf 7852236857)) (node (lf 138003407855771) (lf 122607894986788) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 828743699055116308) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 136350717116451) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 864791195288076342) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 122608834625584) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 5905973284) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 1826971) (lf 1826971)) (node (lf 178125514752004) (lf 9298167915131978907694) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315726385) (lf 108858899685446) (lf 7315726385) (lf 7315726385)) (node (lf 3506497) (lf 91266713255974) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 828753596807315494) (lf 90117)) (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 8265006136212335362102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8657707057) (lf 122609103208522) (lf 8657707057) (lf 8657707057))) (node (node (lf 756683911430455428) (lf 3195245) (lf 828760194145517618) (lf 756683911430455428)) (node (lf 11745452171) (lf 8265006115321614434320) (lf 11745452171) (lf 11745452171)) (node (lf 15101206735) (lf 945830694914506760) (lf 15101206735) (lf 15101206735)) (node (lf 113643749955258445950812216) (lf 8560226073697495678984) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 79724190736521) (lf 1134996725959720976) (lf 108858899480644) (lf 79724190736521)) (node (lf 7852236837) (lf 1008923970718318616) (lf 7852236837) (lf 7852236837)) (node (lf 1126021967331803290) (lf 108858027065380) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 974943) (lf 81369766428692) (lf 974943) (lf 974943))) (node (node (lf 3959644179) (lf 138549740724348) (lf 3959644179) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 864793394311331898) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 7248535600) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 828760191729549348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3359055) (lf 909820588183814186) (lf 1335443)) (node (lf 12953329809) (lf 837748699420622864) (lf 12953329809) (lf 12953329809)) (node (lf 13960265864) (lf 9150593969139103825978) (lf 13960265864) (lf 13960265864)) (node (lf 16577880275) (lf 127550597431391) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 3424633) (lf 1098976173398458418) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 92369445945368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 1004411577950584844) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410180968632) (lf 936825693676011532) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 117658683621400) (lf 127550328897604) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1008898685977493532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 127550328922148) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 828743702544842772) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 1008901980485435427) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 1135020367070330958) (lf 12953559227) (lf 12953559227)) (node (lf 1908841) (lf 105015709040696) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 1098979471933243428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 101162317971504) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 9150287701274697891856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772246155) (lf 9150548944137946316878) (lf 15772246155) (lf 15772246155)) (node (lf 16712114405) (lf 74771354386440) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537279629) (lf 3506559) (lf 101160975892536) (lf 10537279629)) (node (lf 3959873587) (lf 119858042454040) (lf 3959873587) (lf 3959873587)) (node (lf 65426781003847) (lf 860288693830090772) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 7674674273965792755724) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 864780749122306076) (lf 1677910023) (lf 1677910023)) (node (lf 8120639543) (lf 8264979100320919928860) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 122606687125542) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 81370035191828) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 1116999922186387510) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 8264961095818015064110) (lf 1564859) (lf 1564859)) (node (lf 8255266859) (lf 108864469516356) (lf 8255266859) (lf 8255266859)) (node (lf 3408175) (lf 108857557303332) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 6174572592) (lf 11208417415)) (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300559) (lf 666607518017028104) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130775) (lf 801715506368626696) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 1044938474622844988) (lf 13892968591)) (node (lf 3825623077) (lf 1135007169977434136) (lf 3825623077) (lf 3825623077)) (node (lf 1549304248486510616) (lf 105014769303588) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 139105067245757) (lf 828743699055018004) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759285257) (lf 105564391079971) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 9298275991627431346204) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990819) (lf 122606955561002) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 909820588183601188) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 1008911880586788928) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 8043708253324154880046) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943823) (lf 127558314950724) (lf 16040943823) (lf 16040943823)) (node (lf 3277113) (lf 127550328897572) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 91266713419814) (lf 155655)) (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 9298122883533751631926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380159482652917808) (lf 114355585384528) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 2885787659) (lf 3285391) (lf 846774591044419634) (lf 2885787659)) (node (lf 102816082649227) (lf 8043708236831480463376) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843409) (lf 74774039224328) (lf 1843409) (lf 1843409)) (node (lf 136905775554793) (lf 1098953083654438920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 936828446616682632) (lf 11275624472) (lf 945870276460675140) (lf 936828446616682632)) (node (lf 11363716799950966112292) (lf 1117012562409111576) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725718605853) (lf 114362027737124) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 6789203541226405904404) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 819750800632234030) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1116994973444538426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 97862910771250) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 97862440861732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3539279) (lf 97861098684464) (lf 872488965)) (node (lf 1335331) (lf 981863889643962384) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8043708263219759530048) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 630578719186059272) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 3187075) (lf 97863783350322) (lf 15944059559947)) (node (lf 131403384971407) (lf 864776894657298456) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 76973062479884) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 1098955282677268492) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 123156241842200) (lf 1099005860212703300) (lf 14161436819)) (node (lf 101717107859607) (lf 6862972507520915324956) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537184) (lf 14966161444) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056893) (lf 846758099980615700) (lf 1056893) (lf 1056893))) (node (node (lf 51129505521677) (lf 1116988373152940067) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091067) (lf 1135024765116842070) (lf 16980091067) (lf 16980091067)) (node (lf 16712016103) (lf 1004417078461595704) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 103360267517988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 936852081955274800) (lf 2617319431)) (node (lf 100617059377319) (lf 837761899331797008) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415693) (lf 9298140911126400680014) (lf 14027415693) (lf 14027415693)) (node (lf 8121147507) (lf 74772696563720) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155205) (lf 105564055560256) (lf 1098979471933341752) (lf 1155205)) (node (lf 63225878437907) (lf 819750793317302296) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 81370236354580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732019293) (lf 891789696731480076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838921751) (lf 1008895937198424092) (lf 5838921751) (lf 5838921751)) (node (lf 4362543129) (lf 8265006121918684200988) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1044916484390486036) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 927843788759089210) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222010417) (lf 7896044228741662457902) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846250187) (lf 111057050353732) (lf 16846250187) (lf 16846250187)) (node (lf 3244337) (lf 111056580591652) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3162467) (lf 108857825738800) (lf 1122313)) (node (lf 101166412513416) (lf 9297942718657935556624) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297862) (lf 122604673695752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781975) (lf 828737102790721544) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854093) (lf 864780748316999696) (lf 936852082760745020) (lf 26939175854093)) (node (lf 4094058517) (lf 1008908577555300376) (lf 4094058517) (lf 4094058517)) (node (lf 67626206978123) (lf 6375735332) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 81369766330388) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 48932092846089) (lf 113262785265742) (lf 48932092846089) (lf 48932092846089)) (node (lf 32439015923739) (lf 927837192024866862) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 101159298072624) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 101158828245028) (lf 3195149) (lf 3195149))) (node (node (lf 1319063) (lf 1135014321366990912) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 8043744282121173909550) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 134153237332036) (lf 16040714415) (lf 16040714415)) (node (lf 3506491) (lf 134148204101668) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 828755793683021866) (lf 1138821)) (node (lf 4362346521) (lf 1117015863829921888) (lf 4362346521) (lf 4362346521)) (node (lf 15503909063) (lf 9298276005921082507318) (lf 15503909063) (lf 15503909063)) (node (lf 7852679219) (lf 1044950569250971730) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 3506545) (lf 846774593728774194) (lf 5033517067)) (node (lf 12684976269) (lf 8265105194513416765456) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 122604942032908) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 666609713886167052) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 107214061027352) (lf 1098992666072973380) (lf 1204243)) (node (lf 31339772796967) (lf 1135043453861691416) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846287716380) (lf 122609640030244) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056439) (lf 801722103438393364) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 837765192699297838) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 981890283158061120) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 936846585403932722) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 846777889042399268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 97863783039024) (lf 1409392645)) (node (lf 417827) (lf 756690508969115664) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 9150548936441364922432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389599349) (lf 666607516205088776) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094170578948) (lf 3416479) (lf 1044932977333436466) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 1116978477548142616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1999058) (lf 747678908379611156) (lf 1999058) (lf 1999058)) (node (lf 16980599027) (lf 846753699786522636) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893637) (lf 136352529055768) (lf 1098992666073202768) (lf 1677893637)) (node (lf 7010591510958326464662) (lf 8043564128240474112028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709957996704) (lf 860280998456541222) (lf 123709957996704) (lf 123709957996704)) (node (lf 8658034785) (lf 936830091722784788) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 1135002774548742190) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1117015864165466208) (lf 139101174472861) (lf 139101174472861)) (node (lf 136904835899561) (lf 122607895281720) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 114354578554916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3178845) (lf 1044938474622779440) (lf 4764917767)) (node (lf 127005875314855) (lf 981877087407915024) (lf 127005875314855) (lf 127005875314855)) (node (lf 1654924) (lf 9150566962934502342742) (lf 1654924) (lf 1654924)) (node (lf 7986896983) (lf 1098953083654012936) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154255887) (lf 89619861536784) (lf 1044936275599753272) (lf 3154255887)) (node (lf 133602945163411) (lf 963865983540641816) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553853078) (lf 936830092729516052) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 1098955282677530636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 95668786454574) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404376) (lf 8265069172313467502620) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1925351) (lf 1044926379995160614) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 828753594659684388) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 1116999922454822970) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788228421268288176160) (lf 9297996778346138517550) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8389501035) (lf 115455096930372) (lf 8389501035) (lf 8389501035)) (node (lf 3424565) (lf 1044949469739221028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188959098322862084) (lf 3309923) (lf 1098992666072973360) (lf 1188959098322862084)) (node (lf 127555698237576) (lf 9297978747454954586128) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 860288693024784392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393833) (lf 9002839845076273135624) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361882121) (lf 963859940119330832) (lf 1044938474623008828) (lf 44531361882121)) (node (lf 7852154901) (lf 1008911876090232856) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825607806998102042) (lf 122607492284452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056891) (lf 1098959680723779604) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252196339615170568) (lf 123156577935456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665770) (lf 1116988376374771758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 12818350128) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 111055640854564) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 8265123225404600696878) (lf 1663171) (lf 1663171)) (node (lf 7449944113) (lf 945864779774967878) (lf 7449944113) (lf 7449944113)) (node (lf 3408193) (lf 936839987327270950) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 7674647268860702900266) (lf 1138823)) (node (lf 6510092321) (lf 702640708586242064) (lf 6510092321) (lf 6510092321)) (node (lf 14027382921) (lf 8265105217603160948794) (lf 14027382921) (lf 14027382921)) (node (lf 16577896691) (lf 7248535640) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 3252619) (lf 97862441009202) (lf 13624254603)) (node (lf 12617859212) (lf 9298140877041540218896) (lf 12617859212) (lf 12617859212)) (node (lf 12470512451469747699730) (lf 1004403881369075724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445854497302812360888) (lf 801717702841630732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 107214866432024) (lf 6174736452) (lf 10134659219)) (node (lf 65424633159703) (lf 864783497901375516) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 12818546724) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 6936804515414115024916) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 878307492130979886) (lf 12550627467) (lf 12550627467)) (node (lf 4362575901) (lf 963883581229940814) (lf 4362575901) (lf 4362575901)) (node (lf 16577781959) (lf 1044940128856637490) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 101160975794212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 891813885987192880) (lf 4630683653)) (node (lf 1315106069256880132) (lf 7084252365015470014480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772278987) (lf 9150593972437638709312) (lf 15772278987) (lf 15772278987)) (node (lf 16712114419) (lf 74770012209160) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246859) (lf 3383707) (lf 891813885987291192) (lf 10537246859)) (node (lf 3288719377) (lf 102265856147480) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 122605479002132) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 6789203536828359393292) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 92369916755996) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 1004400584578973734) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 81371108769812) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 963870386754863158) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 7084369475098456277038) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 1099000916973879352) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 127550328700964) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 111055641018416) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 6715398548333900709904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 9150593986731289870426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 74772696662024) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 92369916657680) (lf 1098979471933669432) (lf 13892722831)) (node (lf 1089971177395601554) (lf 1135002771930857496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 81371108990996) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658288700) (lf 76971988680716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346069) (lf 100066832965686) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184553) (lf 9150548916650155622428) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1044926379994693668) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 963875884313002048) (lf 778273) (lf 778273)) (node (lf 141300197728417) (lf 8265006131814288850990) (lf 141300197728417) (lf 141300197728417)) (node (lf 909415) (lf 6376095812) (lf 909415) (lf 909415)) (node (lf 3408183) (lf 6174736420) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907719) (lf 3228009) (lf 6936804531906789441586) (lf 9731907719)) (node (lf 10994736881380318601250) (lf 9297996761853464100880) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5436465169) (lf 122604673859592) (lf 5436465169) (lf 5436465169)) (node (lf 66528305946681) (lf 74772696825864) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 82208726765350394861289480) (lf 1008895936393117712) (lf 1098981670956924988) (lf 82208726765350394861289480)) (node (lf 3825508373) (lf 981897974504865816) (lf 3825508373) (lf 3825508373)) (node (lf 138003407790235) (lf 105015977410596) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 846758097833033748) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 136350717468792) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 963870387090407478) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 122609103093808) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 6174408740) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 9298276001523035996206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657936465) (lf 122608834936902) (lf 8657936465) (lf 8657936465)) (node (lf 3522881) (lf 1098969576328527910) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 7674692302657953431590) (lf 155653)) (node (lf 8191210140627507527822) (lf 1117010366271782998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 9150449851752004452406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380159482921549904) (lf 111057050501194) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1138699) (lf 3244397) (lf 8560118010396182773810) (lf 1138699)) (node (lf 15772016811) (lf 9150449830861283524624) (lf 15772016811) (lf 15772016811)) (node (lf 14027448465) (lf 74773166784520) (lf 14027448465) (lf 14027448465)) (node (lf 113643491687329514818043960) (lf 936823496532164616) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88520417976457) (lf 1135014318145765392) (lf 1098987168514752580) (lf 88520417976457)) (node (lf 7852236821) (lf 1117010363385823256) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 122608834625572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 81370034864148) (lf 909407) (lf 909407))) (node (node (lf 6107127827) (lf 138549740404803) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 927843789094633530) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 860288695843356722) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 846774590507466788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1098971775351947306) (lf 1597587)) (node (lf 15100813457) (lf 864770297587499024) (lf 15100813457) (lf 15100813457)) (node (lf 15570878600) (lf 9298167921729048674362) (lf 15570878600) (lf 15570878600)) (node (lf 16577880243) (lf 134153237332076) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 3449251) (lf 8560226096787239862322) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 783712100156669976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 1004418175020449804) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 76971719819276) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 117660831105048) (lf 7248511044) (lf 14161207443)) (node (lf 101717107957927) (lf 1116985077034582044) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 127558314950692) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15944730714125) (lf 1008901984982138926) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 981902377785966678) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121032807) (lf 122607895085112) (lf 8121032807) (lf 8121032807)) (node (lf 3227941) (lf 103358656905252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 81373256810629) (lf 3211609) (lf 1098979471933243440) (lf 81373256810629)) (node (lf 10847144907794593103878) (lf 9297861653864642740240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 9298122896727891165262) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549861) (lf 891787497707962376) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187981) (lf 3539327) (lf 101161244327992) (lf 1187981)) (node (lf 7717969971) (lf 123156577386520) (lf 7717969971) (lf 7717969971)) (node (lf 47834326425623) (lf 828743701672427540) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 9002839847275296391180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 878307490923020316) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 9150422815860589019164) (lf 35737953558553) (lf 35737953558553)) (node (lf 942115) (lf 909832139229970470) (lf 942115) (lf 942115)) (node (lf 17249018049) (lf 1044916484390453268) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 1135007172595253302) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 108858027065412) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 108857825738788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 127550328700976) (lf 13355901063)) (node (lf 128105521160359) (lf 8043564121643404345360) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967751) (lf 105012487553032) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130743) (lf 8560090965708674318344) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 103361341325372) (lf 7600842263877932630150)) (node (lf 3825623061) (lf 927843783054671896) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 122606955348004) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 846758097832935444) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48929945329673) (lf 105564391891008) (lf 48929945329673) (lf 48929945329673)) (node (lf 136352328261800) (lf 819750800967778350) (lf 136352328261800) (lf 136352328261800)) (node (lf 8929278100447367282850) (lf 1004411579963850794) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 936842186350477348) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 1008913531800387648) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 8265069182209072152622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 12818677828) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 7248511012) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 1098969576328691750) (lf 155659)) (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 8265123229802647207990) (lf 14430101703) (lf 14430101703)) (node (lf 1990771) (lf 1044949469739343952) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 3375473) (lf 7674692309255023198258) (lf 5033271307)) (node (lf 129205167055019) (lf 9150512881256066826256) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712273) (lf 1098983321566609416) (lf 1712273) (lf 1712273)) (node (lf 136905775554745) (lf 1044909887589253128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 936836693155233932) (lf 11274838040) (lf 114355115524164) (lf 936836693155233932)) (node (lf 11363716799950966112276) (lf 1135026961187029016) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057693) (lf 114355585286180) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 6936777493816350752788) (lf 2105583) (lf 2105583))) (node (node (lf 85232590957988797898440714) (lf 819750794189783086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 1135009371954053178) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 122607492431922) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 1044932977064558628) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 936846584397054000) (lf 1409359877)) (node (lf 303139) (lf 1008885487810838544) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 8265069192104676802624) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224480056519836713138) (lf 666607514057605128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559941) (lf 3219847) (lf 1098976173398622258) (lf 15944059559941)) (node (lf 855780147877691534) (lf 963856087935844376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 105013292859412) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332443) (lf 747674508521160716) (lf 8255332443) (lf 8255332443))) (node (node (lf 1220629) (lf 123158389325848) (lf 134148204101700) (lf 1220629)) (node (lf 135802102669479) (lf 7084333436405832597532) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095471648) (lf 134153237332004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 8560136008302017871892) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 1116988373153112110) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1008926174573494362) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835915945) (lf 1004418177973239864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 1044938474622779428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 945859281344233520) (lf 4764803079)) (node (lf 96218610196615) (lf 864783497096069136) (lf 96218610196615) (lf 96218610196615)) (node (lf 1704138) (lf 9150593980134220103758) (lf 1704138) (lf 1704138)) (node (lf 8121147495) (lf 74772964999176) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286285) (lf 113260637044803) (lf 8560226100085774745656) (lf 1286285)) (node (lf 92487031319406406267060242) (lf 837765192095219736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553951430) (lf 122605479165972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926889492573) (lf 936825693676273676) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 9298023790048298139676) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 122606687289382) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 81371108966420) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 1008908582051905594) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96716463925156082222497824) (lf 8043618181331607306286) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846250155) (lf 122609103093828) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 945870276460675108) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3195235) (lf 1044943972181000240) (lf 13745036271623)) (node (lf 127555698237606) (lf 7084369458605781860368) (lf 127555698237606) (lf 127555698237606)) (node (lf 8191291231262545068174) (lf 860285394489851912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781943) (lf 7674674271766769500168) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898509) (lf 878307490117713936) (lf 8560226102284798001212) (lf 44531361898509)) (node (lf 7852236851) (lf 1116994970222805016) (lf 7852236851) (lf 7852236851)) (node (lf 51133398212635) (lf 14965669924) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754468946108) (lf 81370034765844) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 84626873552489231146975240) (lf 117660831776854) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 963865989043896366) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 101161445556272) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 103358119936036) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 963883580894396494) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 8265105211006091182126) (lf 614467) (lf 614467)) (node (lf 1076488969238724782) (lf 134148203995204) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3522875) (lf 801731996492890150) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 93463052156970) (lf 1204357)) (node (lf 6509830169) (lf 1117015865977405536) (lf 6509830169) (lf 6509830169)) (node (lf 14430036103) (lf 9298023806540972556346) (lf 14430036103) (lf 14430036103)) (node (lf 7986896979) (lf 115455969452114) (lf 7986896979) (lf 7986896979))) (node (node (lf 9597722763) (lf 3539313) (lf 9002857882564526833714) (lf 9597722763)) (node (lf 12617859212) (lf 9150548910053085855760) (lf 12617859212) (lf 12617859212)) (node (lf 63227757748243) (lf 860278797688422412) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641238713) (lf 7674512144379207122956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812111379) (lf 100066497314840) (lf 115454627168324) (lf 1812111379)) (node (lf 31339772796951) (lf 783718704608559132) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826911) (lf 5906096164) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 8560090972305744085012) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 864786790262095907) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 1008911880922333248) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 1004418177570586674) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 101159633616932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 1098976173398310960) (lf 2483134469)) (node (lf 1368227) (lf 6420169578360718196752) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 9298122889031309770816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131109) (lf 7674512142180183867400) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206980094371930116) (lf 3506557) (lf 9003056040948131495986) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 1134992876326060056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1720468) (lf 1004393986301149204) (lf 1720468) (lf 1720468)) (node (lf 16980599019) (lf 76970377740300) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946329093) (lf 138549404860440) (lf 127550597431384) (lf 1946329093)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668512) (lf 1004396186532397094) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034753) (lf 81369766592532) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 1135014320159031342) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 1135030262674980960) (lf 16980091037) (lf 16980091037)) (node (lf 15638241449) (lf 1044940129259290680) (lf 15638241449) (lf 15638241449)) (node (lf 3326247) (lf 115454224400420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 103361341259824) (lf 4765048839)) (node (lf 100617059360903) (lf 1008898685172187152) (lf 100617059360903) (lf 100617059360903)) (node (lf 1704076) (lf 9298140915524447191126) (lf 1704076) (lf 1704076)) (node (lf 7986896951) (lf 801715503818473480) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 79169333690384) (lf 101162318233656) (lf 5301739535)) (node (lf 133603213598867) (lf 981880382318559256) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 8560226075896518934540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 107214062026798) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 9150512887853136592924) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990887) (lf 1044957720237375526) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 91264028819492) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413179532) (lf 1135009371618508858) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96718788228421268019740704) (lf 7600923345159537033262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8389501029) (lf 122609640030276) (lf 8389501029) (lf 8389501029)) (node (lf 3506485) (lf 114356457701412) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188963496369373188) (lf 3342691) (lf 7248478256) (lf 1188963496369373188)) (node (lf 1400875) (lf 7084387473004291375120) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1004403881100640264) (lf 1712209) (lf 1712209)) (node (lf 66528440295513) (lf 846751501300236296) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44533509398541) (lf 963877532305375248) (lf 103361341489212) (lf 44533509398541)) (node (lf 4094107685) (lf 1116998268757737496) (lf 4094107685) (lf 4094107685)) (node (lf 138003407855819) (lf 101159298072612) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 747678905225494548) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107210760) (lf 123156577386563) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 1135002774884286510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 6375899184) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 114354578391076) (lf 3408145) (lf 3408145))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 9150566940944269787182) (lf 1728707) (lf 1728707)) (node (lf 8657936489) (lf 108858027245638) (lf 8657936489) (lf 8657936489)) (node (lf 3440961) (lf 91265639514150) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 828755794488393770) (lf 1204359)) (node (lf 10805813393) (lf 92368640606224) (lf 10805813393) (lf 10805813393)) (node (lf 15637995657) (lf 9150548933142830039098) (lf 15637995657) (lf 15637995657)) (node (lf 16846332147) (lf 14966161496) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 3309943) (lf 97862709444658) (lf 11476787339)) (node (lf 1540236) (lf 9150593946049359642640) (lf 1540236) (lf 1540236)) (node (lf 12470512453668770955282) (lf 105012756250636) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315284664) (lf 828739301008506892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 105564055535640) (lf 127550328864836) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 927833892684677148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 6376095780) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 828743699860488212) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 963865988708352046) (lf 14698111115) (lf 14698111115)) (node (lf 8389140541) (lf 981897979739455566) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 1044932977064927282) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 101161244229668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 936849882931986480) (lf 4630814725)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 9298167925027583557696) (lf 13893197963) (lf 13893197963)) (node (lf 16980549875) (lf 801715503818375176) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155211) (lf 3408255) (lf 909828284765208632) (lf 1155211)) (node (lf 4362477585) (lf 105564391079960) (lf 4362477585) (lf 4362477585)) (node (lf 48934106587207) (lf 860285395295158292) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 801717704049704972) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 92369446264860) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 8264961085922410414108) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 860288695038050342) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 1098959680724041748) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 1008906383028650038) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 7600878309163263246382) (lf 516151) (lf 516151)) (node (lf 8255283307) (lf 105015977476156) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 7248314404) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 114354578554928) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 6862972500923845558288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 9298276025712291807322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113038991888536552793096246) (lf 1098953083654111240) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745222795) (lf 107213659176976) (lf 936852081955340348) (lf 11745222795)) (node (lf 1089973376418857106) (lf 864791188308672536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769369) (lf 122605479493652) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 1098955282677858316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301641) (lf 102265856147491) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897448) (lf 9150566931048665137180) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925315) (lf 1004400584847409194) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 91266713174052) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 963877535526600768) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 9150449847353957941294) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 909391) (lf 14966030404) (lf 909391) (lf 909391)) (node (lf 3424567) (lf 127550328864804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520455) (lf 3309929) (lf 828760192534904882) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 7600923328666862616592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223377) (lf 891787499385962504) (lf 6510223377) (lf 6510223377)) (node (lf 66527500640313) (lf 74772965261320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82209907356971112272592904) (lf 1008913528579162128) (lf 108857557303364) (lf 82209907356971112272592904)) (node (lf 7852204069) (lf 1008919572671741976) (lf 7852204069) (lf 7852204069)) (node (lf 1126021967331868874) (lf 12818350116) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007711) (lf 81368424251412) (lf 1007711) (lf 1007711))) (node (node (lf 1946378251) (lf 136350717116483) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393267) (lf 1008906383364194358) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443580645) (lf 122609640030256) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 127550328537124) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 981902377450422358) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 8043618185729653817398) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657936433) (lf 1099000917913403462) (lf 8657936433) (lf 8657936433)) (node (lf 3547567) (lf 801731997700866086) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 936839987327434790) (lf 286725)) (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8265069186607118663734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380159482921549872) (lf 111057922941002) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1006739467) (lf 3309933) (lf 828760195219259442) (lf 1006739467)) (node (lf 12550758539) (lf 9298023783451228373008) (lf 12550758539) (lf 12550758539)) (node (lf 15101206735) (lf 1044940126038065160) (lf 15101206735) (lf 15101206735)) (node (lf 113643749955258445145505848) (lf 9002947931467330224136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 114908697043081) (lf 89620666875928) (lf 111056580591684) (lf 114908697043081)) (node (lf 7852040213) (lf 1135024762163740696) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057755) (lf 111063492804644) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1044916484390125588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 138551552704636) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 963872586113663034) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 1004403883919212594) (lf 7047274535) (lf 7047274535)) (node (lf 3244315) (lf 97861098684452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 828760191729549360) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 927820693310210064) (lf 15101075617) (lf 15101075617)) (node (lf 15570960520) (lf 9298276008120105762874) (lf 15570960520) (lf 15570960520)) (node (lf 16846315731) (lf 630578717038575624) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 9002947954557074407474) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 819740897712504856) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309248211) (lf 122604942458892) (lf 16309248211) (lf 16309248211)) (node (lf 8389615731) (lf 1044912086343516172) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 119857706909720) (lf 134148203970628) (lf 12013756563)) (node (lf 101717107957911) (lf 1134999475544096796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 12818677796) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 846758098370002964) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 1008901980485607470) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472891) (lf 1008923975550238806) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121032805) (lf 1004411580903374904) (lf 8121032805) (lf 8121032805)) (node (lf 3260709) (lf 936852081955274788) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3277145) (lf 103358656905264) (lf 1105927)) (node (lf 10847144912192639614982) (lf 783718703803252752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 8265123242996786741326) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135043461982863588) (lf 936823494652755976) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246853) (lf 89619861889040) (lf 1044936275599589432) (lf 10537246853)) (node (lf 3959840787) (lf 136350717116440) (lf 3959840787) (lf 3959840787)) (node (lf 65426781003799) (lf 1004403881905946644) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 846753701665669132) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 9297996768450533867548) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 1004413778718703654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 81371108933652) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638229) (lf 864793393975787578) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 122608834625604) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1044943972181000228) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7248314416) (lf 13356032135)) (node (lf 128104447402121) (lf 8264925050528321617936) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 74773166325768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 801715507710803976) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 837759150552727568) (lf 1098981670956597308) (lf 1187857)) (node (lf 7852204083) (lf 963872580610506776) (lf 7852204083) (lf 7852204083)) (node (lf 51133398278219) (lf 4228251684) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946164) (lf 81368424153108) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 48932092846101) (lf 105564391104576) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 837765199477293102) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 93465736896554) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 93464394285092) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 1116998271643877440) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 9150512897748741242926) (lf 1597507) (lf 1597507)) (node (lf 16040911055) (lf 7248535620) (lf 16040911055) (lf 16040911055)) (node (lf 3391803) (lf 127550597431332) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 91266713583654) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 9150593966940080570422) (lf 15503843527) (lf 15503843527)) (node (lf 7986913395) (lf 114356457824336) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885902347) (lf 3457393) (lf 846774592386596914) (lf 2885902347)) (node (lf 129205167022219) (lf 9298086833846011674640) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101206673) (lf 1004384090159480844) (lf 15101206673) (lf 15101206673)) (node (lf 136905775456441) (lf 9003056017858387312648) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 936836693155233928) (lf 13087604760) (lf 1044949469739221060) (lf 936836693155233928)) (node (lf 11363716799950965997588) (lf 1117015860944044056) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1567320846489067610) (lf 122609505796132) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105567) (lf 801722102096216084) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 837765192095219747) (lf 10537361555) (lf 10537361555)) (node (lf 4362575931) (lf 927847087629516864) (lf 4362575931) (lf 4362575931)) (node (lf 16040927463) (lf 1004411580500721714) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 97863783039012) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 97862440861744) (lf 2483101701)) (node (lf 319523) (lf 1116971880478343184) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 8043744292016778559552) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 666607514862911496) (lf 2007157) (lf 2007157))) (node (node (lf 1206973497100812292) (lf 3375485) (lf 1044932977064902706) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 981870486713761816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 122605478903828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332411) (lf 801717702841729036) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946329107) (lf 136350381572120) (lf 1044949469739286608) (lf 1946329107)) (node (lf 100617327796375) (lf 7600842270470639566876) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471083827036192) (lf 134148203995172) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067521) (lf 846758101054357524) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 1117012565630582874) (lf 12953559197) (lf 12953559197)) (node (lf 15638257833) (lf 105015709204536) (lf 15638257833) (lf 15638257833)) (node (lf 3211559) (lf 103361341259812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 103359999082544) (lf 4764852231)) (node (lf 127005338443943) (lf 927833891879370768) (lf 127005338443943) (lf 127005338443943)) (node (lf 13960298636) (lf 9298167932724164952142) (lf 13960298636) (lf 13960298636)) (node (lf 8121147479) (lf 1044909887320260616) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 123156241842243) (lf 936849884811231288) (lf 1171471)) (node (lf 102816619585683) (lf 864786790262095896) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 891794096455729172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 945832893065232396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 95668786282531) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 7896134290838605381660) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 122606687322150) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 9003056024455457079316) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 1008913531397734458) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241712) (lf 8264979110216524578862) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772246187) (lf 114355585286212) (lf 15772246187) (lf 15772246187)) (node (lf 3375413) (lf 114355115524132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 1098987168514752560) (lf 13745036271621)) (node (lf 127554691580040) (lf 8264961079325340647440) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 801715506838388744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854089) (lf 927831143100301328) (lf 936852083834486844) (lf 26939175854089)) (node (lf 3422855189) (lf 1135009369000722456) (lf 3422855189) (lf 3422855189)) (node (lf 104576584825608357357961242) (lf 105015306240036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105000128700) (lf 1044916484390027284) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 84628054144109948558278664) (lf 119859855032410) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 67623924883483) (lf 981880387553411118) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258149) (lf 122607894986800) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 4563796004) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 963883583041880142) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 9150548926545760272430) (lf 680003) (lf 680003)) (node (lf 7449976937) (lf 134155384815684) (lf 7449976937) (lf 7449976937)) (node (lf 3350935) (lf 846767993437683750) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 936842186350526506) (lf 1335429)) (node (lf 4362346513) (lf 1135030262339436640) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 8265069188806141919290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896947) (lf 122609640243282) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3277173) (lf 891810587452407858) (lf 10403029131)) (node (lf 1540266) (lf 9298122862643030704144) (lf 1540266) (lf 1540266)) (node (lf 12470512453668972421186) (lf 1004393985764278284) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956185273) (lf 666609716570521612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 107214597963800) (lf 1044950569250865220) (lf 5570207763)) (node (lf 30239992635415) (lf 819747501627588636) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 6376063012) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 801722104780570644) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 864786796906020910) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1116998271979421760) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 105015306551346) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 891813885987192868) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 846777889042399280) (lf 4630618117)) (node (lf 1400995) (lf 6715317483540607893520) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 8559955857719852957704) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940491) (lf 3539325) (lf 846777889579302968) (lf 9731940491)) (node (lf 35737416622097) (lf 95668786282520) (lf 35737416622097) (lf 35737416622097)) (node (lf 16376283284) (lf 1004396185324437524) (lf 16376283284) (lf 16376283284)) (node (lf 16980599003) (lf 76971988353036) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 138551552344088) (lf 127550597431388) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 9150368772665060474908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564843680) (lf 122606686961702) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056865) (lf 81370035027988) (lf 1056865) (lf 1056865))) (node (node (lf 85837127663781805736280084) (lf 864791194952532022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 1135043456814514296) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712016041) (lf 1044936275599810616) (lf 16712016041) (lf 16712016041)) (node (lf 3162411) (lf 5906137124) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 1098981670956531760) (lf 9597689991)) (node (lf 127005875364007) (lf 1116985076229275664) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 9298167937122211463254) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986798679) (lf 828737101985349640) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301985295) (lf 107212047581200) (lf 1098979471933538360) (lf 5301985295)) (node (lf 837769598262853778) (lf 1008901980485435416) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 122605479362580) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658419804) (lf 936825695555420172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 963870385950048390) (lf 100066832859171) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 8043744272225569259548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 122606687453222) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 891803990382395428) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 927847087293972544) (lf 270363) (lf 270363)) (node (lf 106115557171361) (lf 7896071250339426730030) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441399517284) (lf 6376063044) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522869) (lf 1098992666072973348) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188963496839159814) (lf 3178857) (lf 134148203937840) (lf 1188963496839159814)) (node (lf 32438747488267) (lf 8264979093723850162192) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510223439) (lf 105012487815176) (lf 6510223439) (lf 6510223439)) (node (lf 66528306077785) (lf 846751502642413576) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 26940249612297) (lf 981874338628845584) (lf 103361341521980) (lf 26940249612297)) (node (lf 4094107669) (lf 1135012667535654936) (lf 4094107669) (lf 4094107669)) (node (lf 120410684874907) (lf 105015708942372) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 801722100888240148) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107194376) (lf 123158389915744) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 837769597523804214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 14965833776) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 115454224236580) (lf 3440913) (lf 3440913))) (node (node (lf 1564827) (lf 1117005968225271886) (lf 1564827) (lf 1564827)) (node (lf 178127595151426) (lf 9150593962542034059310) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315726417) (lf 1044943972181205062) (lf 7315726417) (lf 7315726417)) (node (lf 3473729) (lf 1044926379994775590) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 828755795830571050) (lf 1335431)) (node (lf 12953329821) (lf 783705503086870544) (lf 12953329821) (lf 12953329821)) (node (lf 15638077577) (lf 8265123232001670463546) (lf 15638077577) (lf 15638077577)) (node (lf 16443662547) (lf 7248535644) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 3375481) (lf 1044932977064706098) (lf 13624270987)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 76972189843468) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1121531563521933496) (lf 76970377641996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 113260637044760) (lf 7248478276) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 963862689703706652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 14966030372) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 7674674278363839266836) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 1008919577503727694) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 122607492759602) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1044936275599491108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 101160975794224) (lf 9463472261)) (node (lf 30239724199943) (lf 8043483056850111528976) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772377291) (lf 8043744299713359953998) (lf 15772377291) (lf 15772377291)) (node (lf 139104933028069) (lf 828737101985251336) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 3441023) (lf 936849882932084792) (lf 9731940485)) (node (lf 1369129474381430800) (lf 113260972589080) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 65426915254343) (lf 801722103908155412) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250203) (lf 801717706734059532) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 783712100156727324) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 9150404801462079504412) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 1004403883113906214) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 936830092259754004) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 7896026214343152943150) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 122608163520572) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 134148203773988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 115454224400432) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7084333429808762830864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 9298276029010826690656) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 6789203534629336137736) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 103359999148092) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1008906378532012056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956297302) (lf 105014500835364) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 114852565098911132447113276) (lf 81367081975828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48929945346057) (lf 102265857007674) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261814) (lf 9150593952646429409308) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925283) (lf 1004403883382341674) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 93461709930532) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 981890282822516800) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 9298023799943902789678) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 909359) (lf 127556167467076) (lf 909359) (lf 909359)) (node (lf 3506487) (lf 7248478244) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342520453) (lf 3342697) (lf 7674674294856513683506) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 7896071233846752313360) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1513262256791076880) (lf 909801897895477256) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 113643749955258445950943320) (lf 74774039003144) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 82209907429036952849072140) (lf 1116982327450206224) (lf 108857825738820) (lf 82209907429036952849072140)) (node (lf 7852204053) (lf 1117005965339246616) (lf 7852204053) (lf 7852204053)) (node (lf 999919527894007962) (lf 14965833764) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007679) (lf 891794094777827348) (lf 1007679) (lf 1007679))) (node (node (lf 3959660571) (lf 136352529449080) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 1116992774421282870) (lf 138001394393259) (lf 138001394393259)) (node (lf 16376463589) (lf 6376095792) (lf 16376463589) (lf 16376463589)) (node (lf 3326229) (lf 7248150564) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 7315529777) (lf 936859779543466058) (lf 7315529777) (lf 7315529777)) (node (lf 3178821) (lf 7674647266661679644710) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p35046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498e4308783914a1e0a930c7b104be1654212525f9f021b3c7bd525d891a042a92dc2ad01be036404147978f2e079a92cc03b07f9495e2be85b924ab1554323483f90ce20fa3eec8a50fb922663dd8898a4a7087c1f146a380b61a8a928c0670b3e105a927c0df01ba009a926c5170e7614aa782cf0520a206b475b51478336451a925c20d072249260bf81b6a48f083c43481b70f271ff43c95237843648da922c6b9070914be28b852ea4872184451c8a5114549062ca85b8a47f016c91ec041010548ee38587130dcd48e6291866b0826134a91bc5170e7614ac8e383d2a46b0fcc2e78564870f0f0c1c352338b82022c2a3827d10ea1efe3f787bea46348ac916522f803a020a916c05b04bd48ae2ce85990e4948a61408384a44f0aec5ee52258d720e1a911c74107c146262c2804d0b5201d443e876590b61d9212dc2350b2a096a3e0d1890f81488606982a48c2f162c30b83190a8e091c3ae887487130f0c1c4521f87861ae41c4521d8326074290dc7290c661b6a159c3c7056548661e0821f07b9485e2b685a8a42b0abc909c5e90bca1592908c231011609fa907c427084a119420b4e57884e453c21243e58e8e0f92230c44908c21152714ce291cae03cc7584e2981ea03e4714520d9df2395c0b2903ea4171c4c38486a0a2bb1cac36d43fb806e0fea437c231012609fa403c61f09691d362b985c107d208c404580370e991eee42d88068eff20243f7877e8f63167c8ae47798e821bb20a4c47d04321cdc28b85df077e034c1b3885d10c622ec44887950f8222e43bc888f240e0a9407f81010c12182c13a85870096022c01585c10ad209fc3de87bb10b6226c3ab886f0f62003c2a38247029219540f3870702f21a941c452098e8e089c1f152078bbe0efc15d80d30545481606c810ca4070ecc900c74107c547fe39783d0a3fb145c39b847d0a5947ee11183e2a3f30fa41fdc57307f545fe2b8917ea3ef460c3d051f5a3b61cf439251f387e214942918416a3b308948ec45378e8e14da8f8c16b02ca3c7234bc68f0d2e1c923e6c09304f9044645587cc821704440f6810a8a6f147c1138536a3df47bc2bc8575225947be7de85711f7d44ce8f791110aee44ca8f7c5710ae6444a8f6c12b095d0c861de83208ec31d8440051c38772470a8f5c03107f547a61f8806101c6105a8f3c32522b94796013916305a60cda8f1c7f123c322ec3e051df90be4776459878aa3b71ad43598564a3b3036408751d78b8e17b212ec23504b9457611a915ca3ab0f043a2835707c9474e1e083e4a3a315f434a85b8a39f088c08851cd830213c2237c52501c611ba8e5c6bb094e14028e4c5170436470c29691c78ff221964338864a38b0ec437451c384360f528e0c6b103160dd229ac51f0a6946fe29083c30d861c928dec5ab0d311bae32086eaa37718ac09582da83ab0364111810883a7074c0f481d4a35b151c8d685d6a373163402a8408a36f44fc03991b58f461d8645687608d47019c212469f8d461c2c34f51b3910a1e928d8c6cf0bad46be40587fe8eb30fdc40387590f5244fa1fbc3e907ed46b644088ab10d50ff61f483fca34f0fec2eb8803110b226c44247b7a34e1eda3a6c27f0f6e1d343ff83fca35719bc0aa8336a35303c40574817902e469e45587fea34b205c45587a0847700dc118857b0475468e2bb803b07f9468631486c305b9467e337815509a14676059919b902e22ac3b451998d161a443925197828e193c0ba8687232b1e1443388a6a32707b40f582b30e360ce28c8c6b70a01463e28f8536a31b1654132832b00c6097a8c2c6f102791eb62df85d68de3047408d8204800f161c00385a9230a1eb2237c5eb08dd0ac61e382b08ddf1bbc38486f0a29b08e48a647b58a4a11ba3aec75d0f69204e42d8812a3171c1c30588b9231322ec44651879156205a405c74d1015001e00380010b0e09128c2c8ab10ed3d8e2e085bf1ec5460e45587b6a303203440c51798b8245e28bfc6d10bad408e2e085bf204520ce27384bd187d1d563aa8832a2fb161420348798b521d463a88878a2f716a42a08636901b1d4440651799102175a8bbc02b1d3d45d640b88ab110145ce395860a8f5f22b43d742ad878e0ab240fc759103d45c63d788ad0f7145be3988682a2db22ac3d6516b91361eea8b4c5870b51459e431916591221de20a9c14f02a6009a8b1c151029a009a1f1c3c107c5458635b81950a01457e06982b702014576033825ea2b70e9410f83e2a2b31f9445d88ae87a70ee41e95157823e0b6a8aac7110e1a0a0c1585153a2a60d3419f8b7ea2a72e5c1a18b78980b4544602834f06862b72602d151180a0d0457a5151869a0cfc1a58ae0a29f120420b50d98c0217fc86c514d823e188416d514b83da07d40e85149864a0d7a89fc22d047543e684490f9227e3ec41719094a28f1c4438482870711422684482f905c20bd47c85141a2820be417a8f80a28b1c443848193070d44fe17382fd1f09266e89f88ed0576266a87cd0f92113422417683031f0542267d182e92111450e15c82bd14b945067b58303208943e67c9907b05e242e2819d03305c242ce85985ff0bee414a859d0550c0243e2819d1412066180485951418bfe17dc818513f85720af4470513d80be018c102513b85720af453443f987d20fe289cc21b07a1) (ReplayFast.packedGroup 6 0x1d443b552ff844214ca95ac19525694a269448608a567120495952fd8a5e498c0ba52fb819204ec0e652f98852116a95ec6b725794bde39f8530a5eb1eac40452f3a3c21dca978c2850ba14bbe1e8928702e94bb68b18338a5d7035c22e52e98e7e4b9e2458530a5cb1b0c28252e382f606da970c0bf016e009a96fc47d057a4a52948c5dd25214b762458536a5b70f4c95180fea5b31af40cb82d507154b4e2ef82b925a54b5e06c92d585020ac2969d2a925a322543044797a3ba1e5a967c6dd116f1e4c45b52cd83161ac41bb52cb83721e3c07f52c9831613c2963c275053149de93b852ca58b165412e52c38442463a960c3ff0b4601ac21252bf832a140a95ec4a109f94aee2ee845aa573089429952b78302142c35484f0a56b10e428151b3a366175a94cc20f25314ace21c846ea563224c30552af88724ab60cf86c30a054aae107852ca5530834953c73907a54a9606a83d302024a8e3bd87f8a5431cec1e9529f815210a4229529d8c8a1b9a94dc42907fe116294cd1fd252f477c0dc52958e760f4c949d1c70a594a4606a845aa51f223c305528d818a115244ac7fb11294a2e3a587fea5134a0c29752878f0a1fe2942c52d25072194449528190461dca93fc5eb056149f62f082a48f1f45943c7527b8eaa201293cc6a909dd49de36e9275912e217a939d1fd24e3459c0805205891a48121f2c3c107c949be1fe926d8f761e6a3dfc7bf0f394986821901320721d3475852338eb62172918c05700b20812914c139004d48860f38872a42b03fc30491ff8efa22528f5c01b0105479620684d2a39b035408051c982aa19bc8cf84a3067604ac16e51bd9ede15dc7c051b78e5a143429551b18fda21a28d3c12b0c560b728cbc6db0ae21b720a4c3c30291464e118923288c30fcc230517d878a47928bdc3e9234d457e2b5917aa29f08d49304617845e185a89cc3c72429231611a9230918700bc8db48c189b6465a45fc571236122f61dc91c891770efc91048b9878e48a2459c3b923fd22c61f491ea8f9b17143e648ad8a324732455c1ef232522961f5917c913719848de46eb8e7a1baa448c56f227d0f561dc83d485470efc151427b846209ea13fc23104fd09f6118827c886f0fb421b4867842e457a296c5170a59100e1f5840288130fac2044323877a0c8a123c22f048d09161178244848708bc1214249845e0922152c3bf054910ce1f68432863f0ef418f431d877a0c721b9c3bb06e50b3611982cc90b70ee489c43d187720f421e7c3b9079d0f361dc83cc909f0fc48a747fd80760fe224dc3ef093510161f58404880f0fac203440b87d6102a24bc3ef092d127e1f7849e89330fbc24c44f18a3213c222dc51d08b51e563fe87948ff71ff43fd47ed8ffa1fb23f0c7fd0fc11f5e3fe87d68f931ff43e4477d8ffa1df20f3c86703cd1e4643387909053219c41447ef90ce213a3bdc8670ef51e164338784801f1fbc00747ab8fde1eaa3b8c7ef0ee11d9e3f787668eaf216c3ab484990b621223b7c85b0edd20d642d8834911f224444748279122209a3e2c8910f891f4e45287d2907b229441e4897916622c2426c8b310991f9e45987e68fa322cc3e8486d917621b23adc8bb0eb5212e45d884a907322ec41c48239176208a3f2c8bb0fc91f6645d87d89117222c44b48579116215a423c88b108d1f8e44587e2831b226c0c6485591362152416c89b1059206e44d881a8f97226c3e5476d91361db2422c8ad10891e7e455879e8e9722ac3a5482f915620ba383c8c10e0d2276462870690eb22f4383487391861c1a438c8bf0e0d21b645c87068cbb227432e454790e2151a435c86d0a8d1e7e43585468f3b21d42a3479b90e6151a0f3c79d03cd1e663cd81e68f2b1e7c0f347878f32079a3adc79503cd06363c3818c801f1d6c00747578eae003a3a9c753001d1d3e3a7800e8e971d2c007478b841e145c296885f11661e2c0bf81b711621aac36d885d11761f94179837486e30eec1b8437587760dd21bbc3bb06ed13ce28c84f289df146427744c98a361322265c51b0995116628e845888bb147422e443187da10c221ac3ed086910be1f6842e893b0fbc24e452b8a2e14aa926c21b249949161e19244a32314848c852238782488a1f2c22707c948b611a922ca46b08dc91a5225878648928f3c59f23cd47f610c91fca3871cec8e1486f8b8a21ba902c223240947b631591eca3470fa48d1526b844214d28d0c239234147061dd91c0a3730fac8dc51cb8a42472a157c3c7055d0ad61e382b488e7149423944fd8a4213f2224c3f30891455e11c915688db1494236446b8a4a11aa238c52508e10cd61e2833486730f1419c433b878a0cea1c5c3c307150e161e1838487070f0c1c1425f846a097a130c23504c10b5e11c82d685b708e416d44af87ea12ba12cc23504b1135629184d489a7148c26944d18a461342199c3c506650cde1e28336a2ab03748aa515b8786456a16fc23905bd0b6611c82d885bb08e416e4291846e0a4220bc3f1082d133629184cc899f148c26743df87820f7a1f0c3c107c10f761e083dc8a0b148428245018a42140227fc52109fd140e29085028a67147c29945318a3e14c2928c3f124a1480e10f9202a33f148c8cf51bb847246ea8d5c3c52355463611a918ca4d30104917813ca4cf15f4323526582e2)) (q (ReplayFast.packedGroup 6 0x1d269ec08d1a7935662c284029aa3024c2e284349a8302340594d3d8f521dbc05942df825618ac16f4d3981524b1a699c62105b1337e04580b2992b325466f4cb18b82484264ad4691a720bbc17182e905e232c469e8d411ab251d434a8d510ade35140e58c95006a44fc69994658eda1e926a2c3c307825192699c3c3078e068c0e58c9501660214045808d1a6635142e78290a8eb51a469c82e31a7a0f141e0835ea8e71eec1fe54718b0a51be0268408a8db161490b546b8c32046424d546987860f1416c93c10c4232c41838d58a8cf0f141e0835ca8cb19041db5463878a0f1c02d8258a7a7177c9e944c989b61322a30c39d1165517e1dd86ab10d9196e1c9814b0cb60b0c19f8321116651763ec87f0a8b71ce410b82bd25b5516601e8758a8af08dc11a82aea8ab12b426a46258c521892a29c65105860d0c18f54518d561b72868cf1f21a20c1c7cc537b804e493c9bd544f8c7a1914909544d85620acc142824f0ac9512e0f687b4a727168c2fc93930849512606b932e8a8f1d542a34c1587423052a23c8650fde14b40eb84f0a777141c354872d041e4c4c1d093baa79b086406a93cd0a5d030e061821d03a15116025803100ea510e3b083f8a883067c3618500a87f1cf4320869ca77b1cb49de543d8e861a72a1dc74324d550e639f918ea86f4a8c1ea543582fe50ce3558374a86319b419d542f8e5a141c296542d8e8614d2987c21908f24c3aa15c35b284550a628681b88993051c32784c8a84f1f743f45425a4ea1b82a11c74523a54b3e1cc92cea40b030c90254218fc221a2a0fc4dd09b23162a0ec65106921a0294bc20f0302142494b852aa8230d24a0843238692051432883229d2f06c40d98e96a837055426a52fd842a4bf2a0cc5071569505e3549276a82b08540ba54138c9e1a0aa08c1452451049609481250409503e26b8aaca81b128426652298e66085426e92fc839f4bec0e881cf017648a2a05c213073a1cbca04c34b07a1501e1e18193040950160c98388a8070654a00c43f0a052c2e589850716154ffe97d818f004d2a36546847d08f63132546ca9d08ee2a329fec5eb01c611c244cc57707fa226431b53a582964e929fdc1c70de14fe69e090f8a7ef1f9c3f95363a6c60ff29fac081021d487e1d6921ea543086c95052c98d624b229f9c19324494fc619f8a70a7df085c903873923c21fc41ea533790da4cda9f6c0d5041611e498993eba2ce03fa9f4c14b0cb6079c3ef8320a7cf037c12a82b2a7cb4cec07f53e189421342919c51709b2051c919852e81d705fc1dd820b27c206d407580f10f0e4f8e3c1816ca7c31e343c487830eb603bc0b653df8096091a9eec4a909694eb62f593aca7b70ab49ecc1fb06754f5e0988209036d4f5635486dca7a70aec30453d185762cda9e7c7850fbd4e169c281b69cbb0bc472e53cd88b64f2e4138862a43b03341d4921ca79303340c753c78cd20b720c7c18f027207329e2d02f05c63de29e1c2c323814ee60a593b8a783047c16b53bf82aa134a9dec52b277749d436d53b98a360eec32d82c3276f0c843f0889ca76b03540698be6a4ef1cb493b53b38566093412a8360a763493c1594441888212843898500a75f0fd41f984fea75b038c15953ab875e4ea6066829ca74f078c08053a58cb60c82220c4a109fe13442208152a7470ebc1f153a1891614ca9cfc441033a140a9cec01d02794e4621c9390a7371e54415539986aa09ca9cbc19904094e563c881b6a72701ac08053918e121c349c7c50303ea1ed23c7c1010f1e06da9c6c35523a64e2e385870d26e94e2645b81b8a70f02a414e53858f221faa9c1c43908994b3e0bf86ab259e06e29c0c56d07f94dfe214937d815211423c5c50d0f154dee14182b0a6f30eec3f2875b06ea04fc1608336a6ef07d4281486b8ea221aa9b9c24b055e0ab438d9372a63f117422d8585263e10d29bac24b05664dce0fd8338a6e30b6416b812723954dbe250919ea6db182c11e85a304d94dae0c18374a61b0e8c986527f81c649fa9b4c0af26cf1dc4404528b809a4a2c1fe536590120ff2971c27f00961d5c3de412f825e4b8a9b1c5a90ea220029b0c0cd08a94d7e066921ca6bb1b041448388a6b701049188026a6b348c404153578c5e124c25b5355887214cc29881e90e12140a9a9c41108d94a5610d9294a6830a1c9a05351907a21829a7c40d08414d36426885ea6970f4c9a4c1b9268f1e443fc530f81aa03fa97ad2f507f94c36987828107c607a40f6930ca5ab1c5496a534583da0f8a41cc83910ba14ba9a1c25526830b3c013530b82fe4c2a0c8c18f0322009a985c39926154cfe1119200a67b06540e8533ba2ca1e6299cc84d10494cde4468608a43f064c90f52638a5e498c0bb53358e161c4c37653338bae22263b88888a663199c392532f8bc2116a312c6250e494cb62f082a2a657087c90e53298152114a993c5a9264b1d443d153238e1a0aca990c7f910ca14ba98fc81f0f354c76066829aa637173414853198942140438984d0a42b034c2ef9214a62f0a0496a81f5243d4c561cf872f07a54a0694080fea6271434988c72d0a594c3e14087090e1a0e240fa92d482930aec0a4530da5aa1c541c4530b8d560dda984c3d30dba4c1e44b87f2a60b20a443953038e7e49aa980c2210e8e14d23b5c0b30b52) (q (ReplayFast.packedGroup 6 0x6bc66f550382622d6aa80c67f114621c2a72c75529c953fe0988b58880f01542c68406a9fb490c34354fb828e085426c872d24ca14aa40bc81723f153e62b983f6a33b467421a54f7a9be12caa7ac55b095d53ce3638646a9e315cc8bd54ef910e1eec1fd54ed8a421494a75c0a50b9e1122a74c11f29cf188416e54e5900a0fe2a71c8a30d0d534e15e94d2a9c34c1c36c54df8a46148469054dd8aea5162a6dc33b06bd2c363198b0e955f2abca6d8b090a1a2c32a6dc5090a162c42a6cd1d318094cb606b932c8eff4a0c29641378efe04daa6bc4e1108b211440054d58eda1d8aa69c7390bba085c23d94d1a51e0f52a67c73708fa47f4941d2830c1553363b68752a9971ce41e7528fa51e1fdaa64c21b0e761aa4283839d28c2531e98386daa98b46d403c54c388f63102a60c121095d52fe1778c989a430fd48f640739a4201caa5ec56d28b152ee361819f07114c2639786a9261152e611a826ca833490c3414aaf955e50645584d078ada341aa3dd47b152952de02a8244a96b1f9c1ba4e319c620bc41798e2c9c6338c41838e3c893b150c24e54b38e2a13f2a58c379064a0b5aa57c49b00161022a56c6b709f952ae992913ea953023405754a78b0e012c12254a586f20b72a50c5bf0865526e35c86e8a7bf161c9ef54918b0a16a2a47c32505b5506e337941aa917105c02e84269c5700d40178e2aa9070a1c0cd8382a90349ec1fe4c91a93e3242664cc91293e3322a3acce90d0533266488d1b1b120bbc664534ba62a1d6c3f84db5841a4d2a696c1191a5935162bd803d227d34b630c849c9a4f059403a4d218576091267dc57b19ef00f41fe4cef8b82175a674c7fb1151324668d8ce9192233dc6778cfb05da34846964c21984230942848b469a4333f40f783c507820d7c3388695293634842c38c8d991a485a671c53d07f932b639a83d49923346c67e8ce919ee32446938cad0076324467187bb1b69349e1e283c10396349c6a2835e9a4f1c441e2871f07820d741af85b70d31338e44383c307820a4c6938ce30ae6170406683b725eb1b1c2eb4db5a3f2349a674ccef1b6a324465681ef06260f0c1e283c707820b841738cfb1a5a072c1db829319c633a41508bbb069a19045e24f6387fa1d8403a4db585ca33ba6cdc75d1011346e6cd8db519fa0f0c1e283c705ae4f0416c8021195a156c31082911a5a338c7b18d1b0d9e349a7b1cd270b823d8c44385d69c4b45b41224db59b6a15dc2b88de49b6b0f0c1e28db50ae634cc7124d9b8582366c2bd85792915366ea2c8d9aa3470ff493d849a9ec71eec8d14e218096528a6f5c02105ad366e6cd8cc9060e36d6160948a9b370f0c1e293c09b2f012c03a4d858f562242685c03d25ea224264ac7dd0eed321e2e088be83df3254a4781ee84b70234273843483df321c12d81ef0ade342c3ac8d889a17321c12d803d1b11341e33e85a8990f341c6438d729a0f341c12d81ef0ade44fc12d81ef0ade4bd2683c25b005e00f41718c77192a52446d14c8783de17e46f241ef83de325464394911b6a096c1718d9a990f07bc6438e20998702342194c8783de096c643802f0aea330c3d487bb07fa377a661c25b0aea32f6017913e991b21f43dd83f6911302cc44487ac98e746042194c6d8f7a1dbc66f4c6585760af4567425b83de348467485f91a4d07be64a83c5078e096c13281ef18ca33dca538cac98cb07bc64a83c5078e096c132948f18ca330c1778d8498cb0bec65e41ef878a32541e3825b04ca099c0f78c6518da0bf46394c6d98ca07bc17e8c65005e07bc2bc83c5192a0f1c12d82652906368a632c1ef192a0f141e3859504c2011c12d826718da33ec67e8c6519d215dca5483fd10121d9c03994a501f2342c22582931a4e346c7b186cf22f531b66328ce919fa15dca5483fd10121d9c03994a501f252ac68541ef83de32541e283c704b6099467e8da31bd645341718d8883df32541e283c704b6099413381ef1a0e31cc646914d05c631b2683c1ef0af60f1464a83c704b6099ca54859504c2011c1fe88090ece01d4a4794a102d60b8c6cb41ef878a32541e3825b04ce52a42ca8261008e319469681ef294a510c03941ef878a32541e3914d19de1654130801d002207bc67d8d01839604f20f7c3c5192a0f1c12d826718ca51d4680826519ee33a4a5483c30e4608040f783c1079652ac2388d0b021e03e453a8a7d06d2115c67194811a0d52ae2258d071a36349c2df85730daa45eaa54c03d0062319265ec2e3291e32f2a53c2e5291e33baa52cce901e23242a51c03107fa1d8403954a1878a0f1c12d826519ee527e01e857b0eb11efe2e287bf10dd52763b380748f6f1edc1fe5473a8e621f26cdd48f1b35526ea4d856f0ada33f2a4dcddf0af634823c3c7dd0f0d52660a39413292f46540b847c185764f4c3e088baa92b013403a54938ab6191a9b3c3fd26ce337aa48c26328c5520ea41913ea91f0f0c1e283c705b20b5c2aa948d803a0982a45c3c3078a37ac6998d88a91302641485487811602baa42c55304c1520e3d487bb116152061e183c728ff173c052829090d721ac2d4547d8eaa2042a3dc4db09ba2a4a54aca95145e136454e51b5a36a44faa3cc51d01ae079a3a7c80d0e9d51de5108347144920d641a87a8a8eb0f141e394698b3e019c13052c782d6) (ReplayFast.packedGroup 6 0x14baa54c76f295102d605a852ea9c7194434340b590c21944a7140b1816a000c058555da35e22c2aadd2430a5d554606c82aca9330aa42f640738b0e00c4aaa804b0ffe20248b6876700e54d8e2b693628f7f0fb43df544d89b652629bdd45726f54fa6909944ca767146c9f45263842a498a919c2152465037e06f93b2a68708e49a152158576485296dc21725b511862e38460a2fb15848be54638cce554285ac21721694c162b89304a82f141ca0b53cd88f24f323e0c5df0f8150a61079428a5a71ce4969478b872e1e2a462d463118954d61079534a4df08649374d5b8a12356a2a3c4d70a8d556601a913ea4b315b492c4d078b0e341aaabc03707f951e61df9478a7df0af49f752df84324b7aa9ec1512a7938ae01e8e2aa8ab199ca2a5435873250d298ac20d26294c4e1079312a6ab1cfc29a43fb87d20fea3e6c2310f99216e39d885aa2c3120c9aa4d558a42458224ec49d1aa955562b688b0aaa715dc1fe55518ac615840a98027082a134a9dfc66f277d553e2c785910e494e8e10f93a2aa9b1944190554b8752552614094baaa8f14b49e5845caa8b1284aa1c1950a0155060f981eb039954fe2e3844880c30184102553d84a20ce2a9dd53b1e260ba4775553b86020bac7c550b5856e0f348f188ba848b161c12250a7a16a0bbc18390a6a16b3d041788f109e9f3d3c85a83071e293d3e17882ef1e9d441688282f1212d54e631282dcaa6f084c0b855358a1214aa492c923124a1592a99c20d042e084c50d483989ae20e2a98ca0509b2284aa97c21b04262c3a73bce4b1cc60ba473b552d85860c32a45c3b1267d4e5e2f18564a4df0aec069847d27d647f245ec73b117947b606a847b0bba11728d1c70d0e2a1b9a708c73d0d31380e290939687c3087c1f04db38bba533a6adc181194934de10781b6994f086423c942e994b083c0dc4c99868e0d1458748398e66504a2ddc8690ff6470a2a3c733042a20e426441079a6e0faca7785a31aae15b48f686cd197612c4a458107194e346470e8e111b3208b401e861924de16ec2df917b1c05041ea4585a323da32ec25886cd1aae15b469b8107193232946498619023212f401e91a2820f522c2d191ed197612c469b8d570ada12741ff94ef084210946ad8547007a0ff43ff8801105e1d4408384b129de485c33e8dad1b52361ca858db2820f098c083454787d633cc6898d2b1a1208cc25e8619023216fc2a35529897a51aaa45c5a323da32ec3668d57093a4534192952d291615b4a778c93193600f4a94548b9a6e0ffc6ab85a323da32ec24e914d064a12c4a96856d29de356ca458cf91b5a36e46d4803d097a16fc1fe87ff1016461c2048009086a139c6d9548b9a6e0ffc2d18d5723da32ec258849d229a0c946ad952d0e3a1c3c350952f1a263424a4584e71a3d54be33e856d29de00f49b1552d8ada516468c51ed825a47b425a85230a42541630f84aea3db04b401291ed2a0a537c25a5505aa0a544e2fc8d2aaa0b0bbc2fc8d9ea3db04b4291852119da0bbc25a91ed1ad152be310948e9aaf544c6f44d4f8c42191a6a6c79f0b7645ea64bc733252d127664b8d4c84b7139c24e825a992f148464b852307ea47b469d8d430ada168c6a783fd10021d446ab8cbb05de33825acc50b16b1355ea7784b11aae485a6a7c03d19c1325e6a1856d1a6e53bc6a584bd192e20c43aa880d100a10246a3c00107f9325e6a58d37097a350c2b68c971a8e53bc1fb87ff1016461c20494af001210d42738d4e9a6b139c58045478a8e126a64bc5a31a6e0ffc6ad8c971a6a1b326adc44b084134d66a794ed1a6a34dc1ff85a31a8610842b6803b07fa112c4048c970ee254126abcd5b0cee353269bcd570bf234da99dc5230a4a4cea6c2cd8510fd355e29185251aad34de29185251af2494469b552b805e2242a94c67d26c5543e1718d04a9df53bc29c94592a1d549e1788d3aaa4b00bc02591b5a36a01d2a8cc0432a23033409e54ef8a461494a88548b8a46148433e84bd18a5041e083923ea6530c9416c517b8a42149404d844899af522c2104ccd901646e265bc4e71b5132d61a58c8782e24a1c1e846cd990e549499494ed196e349465a85690852335c66680370d9a4d8a643d5252a324ca4a768d2519ca347c67f8c871a6200dc2e0808b0ad245ec1fe874d0ffe20241b3882f0ee253a40598cf30a1634b42588d12a65f05aca2253058d9e18da366c5c1011600dc2b4851f0a2a1484292917b2a4e0ff436686cb0c961ffc40491830ee232c413e8cdf290e17dc1dd850b0a1a034c2f78c47260a4cba643c3e929de321aa93c5c1046215a41f483fd0ffe16943cf5525aa3234aaa91c04b11855486186951f8fa61fa2a8cc0351a4a15bca8f880907fa5462a8fc0351b0a3492a8ccd771a4a54643d487bb006a15bc1fe951d8bf237a2a8dc11f0279546601a8890a64f4c9c89f551788ae101aa8ac2bb1791544e2fc8d768f1f082c3c755118b0e161499dcce124a2341266ed33b020132ee66e8d250bf232ea65ac5230a4a161c2c28cb524a233429cdd39b08b552be2a1853f295d543e29185250b0e16146a192511b8d543692884249aaf355c9288dfaa983148c29094c0a6cb00dc059877126c9542e2738d2caa13047c16e4de3864a4532692cde3293e3492a52c6212949541e3b880b2aa0b)))) (q (q (ReplayFast.packedGroup 6 0x42ab4ac651181159de42d87f52346228cb3b56938ae6528ab48c20d0736596c9a381b4a69308341cd93492cb55a3e1cd838f16895a361cd839d16715a1e39187150e421c34b43568598760ae45fb5641ad0a5902b45c2b91861025e3918721012b025c04a8204a74b0b0c9d25689950e517c53a5687a4560982ad7c20f2b5d5a162c7859904e15a0e2838bd8ad0312d425c861f0c8d59fe259967d824204f2b3dd617096d567e1fa959eacf308dc11c89df2b3a271ab3bc62f0d0945668ac9450aceb15b4a5156738262082439486332bf559c60c081e6acab1aa428581812ca9582e31987332c1559a651c8a370d561944b34566f833e472ab36c1eb066d59ae0a28651042a18ccac380f9232959a6ac28870ab9b1434ae69428accf567c268483f907e1fe2a4bc64f028e525c343566580b2055ab27c2092c9d598e386926aacc3083c0bf95cf23620dc2ac2c1450ca256129edc237046a08e49ed565f90521fe2b2ec475084d596e106839b07a1596610c84790a5d514ea96959328a51f3e0a2952d058657b43e756578aaa156c2f65655836e22de45b921aabf7051432895faaca707ac2684151866e0cd40a8825caca31cb4098850d2b65593e0989496ac731c5438d82d12c720ceab26c7150942506c27e85972c9710e48eb547586a2502c3199474ac9318cc41c5647872a03aab22d2432be1590e0f483e2ac7b1ca4b1e564184c209c2b1fc1f3232158f6107962cac771c5438686ecac7307cc1c55637892613229e7c131058605c49e7954cabb7137410a81450e62561c09886012bb605c2b1ac1fb27c158ce021813cac6308d411c8334ac5f490c34255c382aa570ab16c3a12c5956ce104852b10c2217c3c191dd2b6605c2b16c50d0c66582eb05852aab8748e4ae1562b8b1e16e29c2d435073205fc9c25629881a583a9cbc5e7272d589e1a58c869e8f3c8c2fc8f209e8b3d1c2fc8f44ac4b089ca155623894e550a8ecd44f23451246248808123b1321e1098c86ac431c34973561fac2e506a643c1310736321ab0ec4a309a1586e1fa83f10999586631d8564ac2f08e41fa862b0ac94e361aa938d1157092c45556158e1a1c6c2db86a0ac270d1ca71561185e63e2a37ac237046a5542344c15309a51a1634486f50d09583e25184ccac1b128c8cf48a181ca0812185c2c30ca20c2c45087cf03ba5832450c30b0f9e1f443f288a106ea1bcc340560d8fb25532b05c86110be228c44b86830df2486ab04cbf917f6561c5e356078d52060436d9605916e06da977c14725dd580e0a28b78ac0310a4a2455ff9146225caf0556786a2559aaf0c6332bc157f63ee8320a99b533405955fba92e1a0aafcc65128bd57de19e83550d06194451055f597860b0c5e755f3826256baaf8c4dd0e6614baaf6c7d92bd957be010801d01c957b63f2831d05420dcaaf5c155067557a609883a126261434430885f0f0647740b781dd1a6d56be1d095aeabcf1ccc31994258a1a4c4c1d09424abcb051c07555e3842a14bc42f91dd0262499493181dd01e206d2923d2470a592dee0a2814716f51a6e1ab869aabbb08541088a54ab9b477c2954f4f9e9e5734aee8fe8a14f429c7eb8ee905e63e22ac8c4d91751075e0eb9590abc31b6437c8682a46348c49ff55df826205c2aeec2f3060e3e32a0ac1450e625044a0a86012bb71e1445394e29ccb393c1788e64abb3459407e55d783d21402926c50d073e4932aeac14525f9574e0a2954ca5271cec949885aaba3193c26555cf8e6e14baae6cf4f1ddd572e23b878aab93092c1af55c78de2055aa62c02f2989571614f8260ab874efc20685ecab83049c10255bf88ee5042adec6c910d945c6a5b91710f99102e2c6840aa32b13743998175232a1a0aaddc155067156e6a2c90c89c4b38943d055b7a2ce03f2a5bc58d296d56d60f584d2a34b049cac54e39841a0e7c4594e31909a1fca247c225091e04320ebce311c720bbc73441bda34a10d20ddc1bb03ae06f20ecc039227d05de319931324861a020b9c17703b205caad9c1dd036d56c6160830c9d7f0bc475f55af8a1a4c4c8ef81bcab5b1cb43c555aba4a247a415655a98e6a4bbaad3d5a7069e0d0c51055a794e20d045174a4f949e433e23b8a54a19b436486785f9219956967108f52ab47018c12f52ef84264bbaad0d1a70675567e2528026ab3b067c1c5559b891a109aaccc06704b9565e2458426ab2b3f742fc8fdeab271f443ed55919c62394aa2ec73504265172ac7c2132b1b0f446748686a83318cca0c852e831b18cca0940918c661ca406a851d04221a0c453889f0f0a20a40f3945f10da05c40ba845b022a02443548131026601b40c68752ab170dec16e5587842a137432881450e66561aac4c4a10965561e29788612b0b1e0c3ee88a32a9a05c41798682ab0717e4888512fa25e17e489855818e5218cc341557f81ea3a92abec651028a4882abdc05b00b20ceaabccea301e2391aabbc733042a1374297557590121d9ca4a55739b364962ab8c7b3102646e2ab7d5710bfe55baab8cfe70c023f52990c21b264155be2fc8fd2a8bb0c8ca2e83d0aadb03e4a51556b805a390aab3c2132acd4996932852eaad305c40ee81b4aacf1374990556583f60422926d24d238e216a990c73b2642216aab1c22323a555862c39362aabf0134a5154fda9fa) (ReplayFast.packedGroup 6 0xe8c1d891d3040e0f9439181eb03d2163c2d1871b016a0cdc8d38d4f192e2a5c2ff8fa121b618d4adc4a978e6605dc2978a9710c25b6c5224c97a33e2a5254bc715192e58f454d8a970a0a587c8eb40b581521c349d183df07460ec48e9820707ca1c8c0f585a30e3602d42ff847721aa2a5426e91e5144d02d605a8a1b2b0e28da05ac733016a1374518878b144502d6b1e80b514e51c8eb548a9d148629e455096c10e6e57cc2ff92ce812f5aec7448097068f0d3c63241778e66193c26b94fc812f5aec0348e89068e58842d18c65118213740bb84110b6a163c38d96dd2a7a05548d5961f0bda595c2e48297012e072411440978e461c8404b80e5215d5b7606682bd2dae0aecaed8bba868f5aec5428346adb3596cb3bc2b91469563e91384db0c9e051cb279644868f5884b5d88c12d76319410a8e8909ba0d1c2da80690b1e168c054958f2cee29fc8d5961f0bda29f42e48477052e57c41c6886110be1e0c45191dd2ad21a1451d86332d722a1ab3bca5f09ba193c0a396d8ab1f137439885b50b1e168cac7864f14fe46acb0f85ed0b920a5c1c6885b2cee1fd4b4d96db914618cc342561f8bc61034b0f558f89ba1c5438696db2b1d0d1eb5d8e8918ca0d1cb64d62111810d1e39885a3068e29b4aed80cd14750d1e10a84dd0e2a1c34b648651068e5b6ea3a838d0dda5a6a542d6db150a0d3c51256db86960d3451756d9819a593a364c86d0d9219fab6bc2bb165956d6ada918eadab0aec5ef43478ca20d1cac6440b80aa102aa3bd6c914d94fc69f8947706a20d2453653f1a7e22a12b69c2bb17752ba635486ab15d15b463969546ad9f0ec43bc40b5ab0e02d2b44d68902ee1042b44c7330a2e29fc32786872b1e5a2444f56c5ad8a2cd2b66c2b911d55b2615c8a5aaad308240989568ad8b2f0cb398bf8ad630aec5fb51c58e2a1c348e24069819a01a2b4dc2b914d557b631995ec80d358840344c8794be28d439c8131190e0774b48564f85721cc451d964f0d0d591652f8a3514c61ce4b504a95a8f62a54b1c84d71451572e51a95db14b5489e2088a7f94fe298a460d69b2d91104615d922682ef1ccc10a88c10c9e03e4b22868680d301a420896c506aa168cb5d96392d52135c39985b52b960aec399833d154a2b4c565847d2d6219440bb83b115b5572e46b8a1b11a628a4b58962907460ec45138a232b9628c2b62d6bb18c95a6e15e969aa44f0af45eb4a7f857229fa744d6c52276489a208c06904ca09a419e85a32d7610441aa96392d523a24a71c733016a086429788611146538c15d8aca816b1ccc50d8a21041e02d2b54cad9057628ba632cc65144a0ae450f569b85762f6a208d6bb133616d4034826504d20cf4b1c96a929b61ccc744852f10d21fec2088297071a0f4451282bb159d58e656b82bb145901a638d80692c3609a4b5d87230e425a6c1aa96b107ae58e2b4dc71b2c365a6ab65d6cb057a0aec5ed84dd17b95b2eb6284dd2d93299c15c8a82ad8b44ec54256298e3658a49cb56b18e1a0a5c1f180990e3607a40f583d709a20a5c8dd96b0ad371c8c39082292c7302f406596390846103420a969b004e03940a9812509a158e638d848108325a6c344406984d25aec034947b0576468e8558bf709b22fba855c4dd09b62fb2034d0ab04ca01a414b83b12d8a032c2da84812cae191cb3f84b8a263048425940698b6a1c3439187210e2a553c11b85c905260264b5785ed07c607a40f581ed2d6201a4065848108460fc48988564a15716d4b5d899b08220a5cb1c83b7017a032cb5d899b04ca5b141af871b09025a6c8d1916321565b1e8d394e9096958e613296392d8b403c744c5ff1d1158e6b5d85b513360994208835f2c7208a4b6280cb052e0eac323871b09025a6c8b190ab059e04f425c56c58e2a025c0cd8327071510461af870d0e461c8438a954f0e3608dc2e480992d5e159416896b103e642aa034c41100d15b0e8e994dd83d60ce2898c2d5004d403e886913129ba3f3a744ce8901f2403ab60ca9d1542143452156bf95320aec5f956bd85864e12b5dc0811d09562e16783b6a15f0814857958aabdb04c435587ceab831aacaf6889ea15f1c8c39081232b813d2e7a58fe305de42bab5cc7150e1a0ed437656b7a34e12dab5ac33704c60ceab53d5670c0259da89bc5ff226d465610a9194ad3715642af85ecad171cd41e84ae789ae2c1c573878b15595a16b42968b2d4e135c57882b915a55a2e26e84db2d155a16b4296a909b25a6a877c597082d43b687785f921d95a5e1798f8e9d0b1234b4b4e839d0618042fc8e849d073a0c2ff8e8cad67188416d558d8e6a5632ae6c17f2b995ac638a8293070e5aba710c5731c41403e7ef911f0af6403a869d0d50bf2434a854d5951e8a0bbc854558f8e6a563aaafc5732abd44d625284d0a25f44bc30085ff2269403e7448fdf2a46403aa6dc21b041e08545555121a2420bc484d50ab84ca536a854d0a90bf242aab57c5c905215ab610e80c102115aae39b95b2aacb07acab256a995ea0ae456c56a7ad4e2bca61ccb4d0a1230e2b53c2b915ad45f6a9e917c8d13586c3444b47871e0e6c1ce8b46ad4b04c49c256a395e608245a556a1828e321ab4fc6212cf55a7611b8298ad372fbc15c8c32ad175a2c5f656998bda172414c520fa41e165c2125697818a)) (q (ReplayFast.packedGroup 6 0x5aec1388a7f152631945428e8905722d247a3846580d21c349df85310b2e1194b4c4f47a44e136cb224c87875658ea5a4ce8911825b2cb534a93871a58ea53fd6bb18ca3a2413881e3150a18cc05a87310e3629c409883a12caa513453f815515264f845404a9394e20e8405a81312caa0ae4b268a6494e359dc51d4875a28629d23c6cf4714760e6453a4271ad7651dc1c6827107460ec443a878d14e21cc486a8a9294e329c415d8b29178e29ec96e8bc294f70d3c26e9650947304c40a28349147129c61a482bb14e22ce4b3592dd166929c615d834914e2576c098863325ba0d245e795f52a5a564cae94a71828a0d245e9813114730b0c0bf96472ba61bf4a5a87da8f1b5aa43c682bb028a0d045e88b3717f60b0c09894352c8e1fa438195fc90eb1764ad38a711472288450d8a2314621cc41de865105861aaca1a87e90fce1f7443a81e52a9928e653895a7147228dc64392dd14dd28e653895a70e1a28e426e92e7153e29dc52095ed14cd28e60a28a710ca2569c53d8a35148a28e4ac082c32b8129eeb398209028a4f3c53d4a71ad5229c45218a791542082409882c3270a4b74b604271a8ee0e34b5d8e8918ca4b3cad48b49075609c426e84db118242bc2084271842205141a482712dae04c40b887810fb2574c1619514969356a4b5d8c651d124b3ca3b838d0e1a51d426e8b48a8eb0844a3a82712da956a6b5d8c65259e3a241a495b12d9142be386871b0a6214d40f584d30832105420d90aea2b3456498554758e5219441a494752ce65b5aac6c1eb0a6909c632883492b1a168c0a283492b525174035823d04e156c663292cf2b96137432881452b0e1804b27547780d20a72967d2cf28ed2d361ca8397169909c61af8270ab1f03540698be4a9c70e84b2a4c25874230928ebc18126914716139832b04dd42be1af96409e8f0e4c1cf8a3880d3033403490af0e2a5b3a05ac213041228ea034d6bb016a42bc0348a93a5ba58e2034d0af152658840344a95890614da034c0cb017a0844b5d80b5152a1c6c03482bb134a42ac4d48b3517f2054c09883a127c25954b5f4069816a032c05e96bb152a0d3c034870d0e360aec4d296c513522cd41aa916302620f7c8be8337074654247a34a93ad7602d454a96211525436610490d382625af2549c71b2c7223ec47e8a41153e1cc41048131074259541a78633289a5afc54980bd019612840a984d0a15f1c34b5d80b516934b9c4604a959d122a5496e96b0952b4b7454e4a878a0e2d223e7cbdf072e2f22391cf1b20f60bbc7c94683843614ba31ac36710dd078eb4d8a86816b02d403480a92d761c3438d872327461a0c1ef91d3071a0e8c1d8820703d609cc8eb833700d6469c31a90db069e11f426e87330a5e48a443181e32bb118d62938c970c6a434a341c7cf08fa1c8c3e7833d06aa2a5405a96bb0d06135c38d82bb122624448e28ad28d071c349d194e304321ccc297886111461c349d182bb0bf22a9456595e70ca22b6c8578682952b1c349d180b50e2a11f415d958709ba08643998527165258b4b6796088f9f1c8c19e870d274602d429396bb0e2a1c6c3e78a1b11a6436423b8a27017a032cac78a95081a1a22ac7c20f0e6658b4b678a30a1b31c8cb5d80b50f9e234c46b85270e36436454a91c5817a032c3448153082a599a86cc70d2746286c107833d0e6658b42978a3110c2228cafb90af8c5e47123e7c355067a1c349d195cb077e1f3c38693a30e2a176423b96cf042a13743998517190e28f451b8a450ca25614b3488710d524abc51f4c87842a1374399962d2bb629ca3e7c21509ba0d5419e870d27461ccc05487152be2218442f878323ba561c51b962d2ad229cc1c687788e4702d4b5d8c650e4603341a7821509ba0af4b6b94fd0f9d1c8e06687232d76319410a80b509ba1ccc03480a9150a321c15c8a3b2c5a2a1c86c90aea3af09cc136805b2d0d1c8e066833d016a5aec63280a90e46475c15e96d729fb11f426e87330e2a1c3454b95e2a59f0af4b6951d7ad7602a405a8723067a319426e835f190e42bc15c860108ee563c53e85e32b8542be10a84dd0e661c5438695f110c2217c434878323ba1fecb6c8a3b2ad22a5e1c686ec8e470cf4632821509ba1c8c15e87cf8e665b5cb1696d48e470cf4632821509ba1ccc64382b9147658b454340b5ad765aa406680b50e4602a438a96cf042a1f3a391c0cd2d7602d403480a90e2a5b3c52182150a4e2a8439183a12be60e8c85940b5ad763a2204bd5b70a5901a605a870d00d2025c8e981e9040e0f7c1d8838d07ca4e8c2c796bb152e58e4b58871505762cd45fc81312caa5afcb258502952f02d43868069012e474c10383df07620e8c1c693a3152e436c1a790aea1b71ccc86ac2bb08fa2a94566878b15b542be2d184dd0e660aec23e95cf2bc62184b6d8b38952f02d43868069012e474c10383df07624e8c05496bb2d521f3e15d847d166e57cc5fd478d85762f1205ac70d00d2025c8e981eb040e0f7c1d883a3071a0f949d180a92d761c6c2da8723016a569c19b91a7192e18d41a796388c6b1ccc1a78a1b1462573451140b581521c349d183e507be0e8c1d891d3040e1c8c1c680b52c72299c5208a77153e04c4398817f0c661aac0da944d0f9e1e345498a6f0fa656c48d540b581521c349d183df071a) (q (ReplayFast.packedGroup 6 0x147428d804700ba10146fc527b81ce159c23f482d87fa49ec28c851b0c22125a23fc51d0a2e11fc41683f68a1f146428b850eadcf026c01356e58132009ab71c5ff1ae9143e367850eadc349ec24b56df8a3a14642df842e9ab3147428d8d589bdb211c27041178a32146c08b849890a7461c4294d2f9a5e37b2b6ec121004d5b6e4059470adb3013420256d58a3a145c67d882d08fd34bea4f8d2eada7460c047827f03061d2a9a8c74107bd10d62df84348997573c9a884caad9714341cf92dead931cdc296529384364a4ab62c3c50cca1c92a25d44b0a655b063868470a27b44f413056bdad7a0c1c1788f0ead7f19ac26956bd9dce0bcc7c346278c4a0b62311c6270c461c92b58c59504bd20b64168802ad57187430d8724ad531ae41c556a78d82173c1c456a5827204ec92756a3867e0b0c42d927da7ee0dca6d8c0d724f936be6d88daf04095a86330865f0ac95a6e2ee847b0c1150de10b9436ad33193c26d8686ad2b198c34c56898cc65a0e20691e503f611c2a1bd437020159ae15e9476aba3051c26d95d0acd31d14ab156638b56598ab33c7372c9d598e2d891daacab1cf4373564f843211f429751c386a2470ab26c6391c2101e633184d280ef01e40008076ac97121c298459b8b361c920b8c17108a5591eb2382bd0572291ab23cb6905762932b22d457004e493c02d82b2ac832e5c15e8a56ac7308d415a562d842e2252b11c3f308a5541625c95050969587e10b83d2a8cb519466f477791461dda110c2212741587623d945aac1f0ed437754c7873a1cbca63940aab4305549df919f2b325682b04c0a905355816859904aabfb190470855fba65a512441487c6820f041c69252d18e86463a1e7c73925a20f3a3bfc737041e1dfa0d9c1af03663bea61bcb1b17320e645c14b4b969630f42858c36abef2ed42858b22abeb00b41fe45998b921662adbc57b2b6d02d610880b4abe3199cb0e55d38692574aaf6c6672c1d4bae2f092eaabcb00c4aa955e38aea5562aedc6bb2c4556ee33795baab33167cacc5455829e5152a01c6bf28054fce1d693f2a72717dc9c9539b8a3a4e6a220d3af0881576624093829caf4f3c72b520fa79e483aa7ed4fd2b9d5736399852aab97572ca98892eab97572c49584db1401572e26e84d71249570e5d98ba709b62b12943c40d277d05d60ba9287079957060f98500ab23143c42ac8551005333666687fea93300ec01e8ee8821303640844c09828a051c6044c31986230ea942c737250a1822560d499158e135c560549989ba56422ccc599293122569538895282556e674c8edf035e3dea7abc04b009a3d5aadbc5730ada3f9aad9c56f0aea15ec89451bda37a15e42bd9068ab631ffc8c38434ab531cdc3bf55939dd6058c7cd555b9e6a058c8615521807238caa8ac4f708994cce2e0808b266602baa5ac57323dd17b62e485eca4eb49d4a5a54fd8e6e4a0a947c739251e4aa2a6dc3492bf552d6a6d96a29cdb086c109892a99333264736835115bd34de0c085091a6d51de39c83d4986330c426d8af2a8eb193cb4a5419a0c2527c7bc4bfd830205fc5fe54138e721822944c73725114f8e10d873b0a5e471c95046078e72181c9e8c895254d4f3e1f88424a77b0fc42115275a9b6084c1068ab0a36304ac25b50db8502064c1d48388a15f1aac0bf90aea1ab1aa40c0850b09dd42beb0286dc891f03142474f47824218b2761d31323624c2a736cc99181d325e73980f11d89321e399941896931ccc26b955b10712a4e7cd82ef21011f861dd865106860b0c44e87e10fda2a06aa681dd06e929fe15e96d494e31fac07a87911949151e31985472815277693a921a8f1713544ee454799d21a12232cce92b01104676180f11cd90a5611b829481230d3c26d864f028e0242138c06b27c5081e02a824682e351fc14c406982e25ae40b896632d761c340b893a318ca01a474488c109ba1ccc108870d27461c5415e82bb08fa5b54af8886110be228c44b834f0c665604a0986850df210442fc86d72a8a5a0a034c1712d7201a40b896bb0e1a4e8c7448a85040e1c349d181e318ca1c542ec821509ba0a741c683a92c16141c13895452a86489cb4484930c02151a138ca8105722992103d26b118105c6b5d87150e1a1c6c138817106aa0f7c8e983e5071a0e8c1d8820703d207ac19b82c1234e11943c596a921b658e23c5c78b27a20aec59a8b39069e1374b0585070a022cca3c5c78b05760d3c0988a7117f22f3c3199521286929c61a7873109ba11f4af1478bad620aec39b847d17a21e2c5fd4465992e1194b548a1b144628c4b1c86330d5614349de446588ca290c5228a41069e582c2838501147d11962328731069e04c4538850114fe2a7cb2a8a9894ff59442848a9a94e356cc54f938514ed119653c8aa12d825a920b8d6bb18ca05c41388a71057a0aecb6b8a7f2d7631940988e89069e58ec1c683ab08ca2f24913851b2bc929fe744834f29fa2302538d6bb02e209c46328e89069e084415e873105765b54b6b8633074204c4a26965508224dbc5ec487589b65a820b8d6bb04e2319405a8a7f150a29c40988a9316923d1c52f8c8710ea05fc1dd8e890e1a1194913851b09b6051c0b887810eb614c406b848714f93d1e74487310e2a1c3446096cb2d561424540964d0dce489c317944c9693) (ReplayFast.packedGroup 6 0x7ac29885050e161c2428184670956134c22a8427082a27f2416c4750a6611fa3c2c47508fe14cc23a847f03d2141428d847508fe4bfc138851d169e12ac04285150afa11d423f8421084e01742a8854f0a621c2428189fd08a9145623a847f25fe09c428e851b0a2a14cc0f5878524722d3a3c2d23908cf11d423f92f70a6e09c4042862f0dfa14740ed86f70a3630a46228af9073e359c1a884668e071c0ca70451588ea11fc04285150c3a187caeb85328a2b11d423f82710a3a146c28a8785094227b23c2c47508fe14541fa853303d237d4a0085648a2b14cc0f485058a021c24298447f84e2021428e851b0a2e310423f8785082630bc28e85190a2e311c28d8c4115fa1414af881f32395141628b851d13e627d42b2851b1882146462384a1233e301c2d18df50c5e1bdc4168505189a507444f87d92ba614540cf82c3182d14564fa89f316ad141625085150cc61a549f08c6103e646642e38504833b0674b784c2f8a36145c28e82711882146462384a10f0a10544fa89f308ea109c617819d0332009c02084b4985f146c28b851d04e2310428c8c47094211fc4fa89f30f0a104c5abcdf50a0127f601f96e6905b0cf41a48345105a313461688a98cc61d14350478584e2147428c8517188e11d4210842300d6146c62093bf180e168c042862f03b6079437b8afd105a22a43318c4d283a229c3c2816d094204b425a48a98a3a145c28d8c410a325034623482d86925bba3a3c0cd0e0b11d422a447f810a15f423f80850afa20b2236d3890db509c6138846d08ea4e42233c70329c25a2a138c46d08ea22a413884670e8e111c621446788ea11b428c85170a36119a138c46d0a32146c28b847504e2119e2238c5084e322a428d846d0a32119c3a38c2f0e060214138857d08fd09c628d851913fa27fc23682710e1a11d49d096d525ca512a381c0850c5e1c0c0ed86f70bee17fc38248a988da119c28c851b0a2e31443a18c5288cf11b423a844684e311b493d87470e7e1d0c2338d810a3614646298c2f18aa021431787030dee2c0462182710b461a0445487fb281509c628d851918aa076c0f2847525fe2d5ca058427026209c43fa4d8188da021430f870d0e1611d46c0527b88ce021430f846d0e1a1c2c28c851b0a2e11d46288d81881a3602233c0850c3e11b4386870908ea10e423584670f69360693d847088db4e3c206938f2bda36049c7846d0a32145cb419395141a283c23a939708e207ec21d96bf0ac95a0e04284750afa10829cac475089911b69c7847508721034236538f9b02145c28d851918a211d49c14d8188ea14c2621c5190a3630bc1a88b0088ff11fc7114a918c3a187caa14a89833e1b0c1c3482d8bfe17dc6c0470587aa33a43404607881a4e52100c3f325c9021623a80850a6208040428a9108ea1c2c9f081eb0a65111e386870b2d0508060428a910a3a146c10084470e864584621444788ea14c4042420188ea021429b882d1a5e1c1428e81e103b61bdc28d820118524bdc97f8533188a2be45a7822506a20e7c54483d1057a1fe430387910d9e06dc222c12d0971080604291611521021625996eb1522021428a851b0a2e11d41fa84450846128450084a9094e4e5c2358471088e13dc0f6820126b612e2222c3f52dd62a44042851b0a2e11d4206840f140237d425393970aca11149c756f18332009ab77cb9f0b6e3132b76c5170a3a146cac48c40add7147428b851b1882562454856e9887e1132b71c43f09f9119e0fa84670a094e5626784cd03f61c6c23853778e864b9a548ca91096535fe9a383d09523146428d847526ee4e5454892f718a92a4623a93770a6e146c28c9395185e20b4697870503b64bfc5ab839f1afe1b3c2998607044a0af45484d7f8a364e5428c937708ea14dc6178533044a2a4415e8d7ea72b11d49bb96e3081a147428c939525ee312a9cac51d08ea34bc41693772dc6103428c93a115f6089454592ff16a214dc615870503c2076c1cf92e70e8612e4624812d06a20af4b4586070ff21b3c9ca56e3a74207ac269870b25cd5b5628e85190a3607ac0f69239187e103c2f38470a6ef145c28c8a0d0a3a311c28d8c5107ea021423a8cdb2c5211c40fd96bf23ca1c6c333846b25cb10ec2b2527b83f61352236c46b08da1c549bb4e15833e4b926fac6bb0d7e1592087c267021d360e3d595e28b2316443338564905b17dc4164d758bf235d2416cd2f0ad6379c4168e1a8007147428c80029acf147428d851718863104675c7430a61336e28e85190a36145c628840d188d214e14f9468908b5b7c429850e88ff18046c14085810a5b8c6f340859a5e159c042882d08fd000e407880b10361ffc218800307f920b628d85170cee0fdc42284de88ff17dc70d40859a5e021423f882c990b170413d482d8ace22c46458c67007a47e223fc80510ae11fc645850f190911fe40288570ace20b4287847f01f235fa416cd292daa03e46c140859a5e021441685ff1b0132e602e8420905b02142b3851d0a3620b4023805d07ee1ffc402880b10ae10142878df4905b49ec41680410b6a020a416c085105a17fc675482d810a17fc1838cb8810b159c694803d105a33ec3ff8809230e1eac4058e152dd202141838cda810b15442a7851d0a3201040908027010a10c4703809b014a32ac11d8d66add3))))) (q (q (q (ReplayFast.packedGroup 6 0x191a0e7cb47169a2d02087ccef0d8e0eda086c3b107c503663fc882908f6177406a92f901aa11ec3fc877b26fa03fa061c1cf0186043408780d9145e0af457a8ac724064c349c68c5507622acc5768ae105b20f8c1ca82c3212607b42fc82b304ca424206cc10d039e030c06c82b3063a4cfc57a8ac704964b5c5708aed053a0d7c60282d901825a3c161907a863b073ca4580c301b20acc0e78ac704962b841c682b104ea2bd439c92d7076a2bb46028ab30586596c0bf8223a7ee0dc2087c1cf0186043a086c1cf01860434087c7410e7e2bd415e8223145d04360e786b301860f1c0868a2f057a2bd41d883e3063a1ba2086c3c70186073c35980d905660ac413a848d021e1ba456384910e4a0c7c57a92d705262bb408682251a3d12460f893f4821f08f42a696ab092207c40879240863f0e3406180d9056209d415981cf2406558c1d38ab315da05fc18f4491820e5aaa1b9c52326610c7e19e823d0c920cb457082c306e2509c18f431d83e25aaa0e7c1cf15ea0c7415e8a2e863b073c57a84910186088e06c82b3056209d456392d71a3e2bb20e7c491039e28bc18e8b13161e030c06c82b104ea088c96b8aed072e0dcc559850d26264c2c0bf84750fd604343c880a919490dce1d780c105390c760e78a2f063a4814559431d90ba1f9406181cf145e0364158827516264c2c9868aec839f2c4c2488b0f0e5a08649868aed0d56073c42e885f0fca477444b831d156614341cc817f286a06dc17986da863b4c3457686ab01860ebc90c833d072e2b1c9c68ae105860c720e7c1cf158e4e3457041cf96261244587930d15da19740618933125e0e5c16183731566087c90c80df23fa2c2c0ca81ce8cbb0e341d78ab305860dce286931302fe29c4a1a431d90c221743ee87e506ea0dcc0ee8275063a08f4157465989425102248c491145e0af496e8af48923124456344a98eae1972061c0c32c422c3a247c0d9091d030e2f58aff0e2a1764293873708ee12a46b08b13126219642868b0b1566065495f80c3085228bc06a845b1056208c3be888d261e182405486d503a22c1410f8af49263358458984a90bd62bfc23b85270e1a0e345828af507464e8c57695ad156519662f58aff08ee1cdc38686590a5a218c43491650ff6359c4988af49acf358458984a90e2a4a9c98a83931566436c57649319ac22c4c25485eb15fe11dc38693a323f62acc5178d892c124c3a32cc20f04362acc9298af4895336042f58aff08ee359c55984a9145e0af457a930d0cb112a62548ac68cb356b457644a98bd62bfc23b8d6715663624aa8931310d21fec42f889723ba217410787370a3a176414f893104962b8432c8aed261a12a457a46598fca1434355817f26160e64a2f9451232e50a432a86592325362613a82811d862bb26b3c5eb15fe11dc39b85270e2a1c349d190db15ea2bb4a978d6707261aac2968ac72526217442f8869067a1f9444b87fb22ba12a4173937304ea0dca6b9c17f06e1359e15e8a2f01b22b1c58787151ace55441268d731b0335845894d73926624bc363850d16162acc9cf8195019a08749ff4b05961e17ac57f84770e2a176439d85172a5e0ee49509295112a1fe43f888651052573c6b08b13161614343658ab310da4afcaa28429160a116625f84589acf09d458785eb15fe11dc39083c7126624bc15e8a2f05020a0c6b08aed16262c2c7618ab3032a0334b56821d24613586499892f23b1347e587823d04962b84161838f2a5e1cec8a896a307a21be43fa87dd063d12a61e48c0528c106660cc84a909fd346e02096dc99fb0ef40a287948c6318c42ea86d6993b1cbc0c0850b1b6931de06a961c98c314b49a684f098ab0ec49a84c5385e63e02625c04b2ce93126188836083c30e5c0f04c4586ae19943504c438576177c617c7372cce11f494145b38b5a16cc2b24c2bab8e0812614d6bd21460bbc79e4b578af615bc8634b518aa6152c2dc4b4f8aae153c2dc4af9846e58e2545d19f0f612a06332833684f735cc0f78b4f15f231dc0258d1b1b1237945458d610b822a0467e8575005e44fc3d0918322da09ec1618242969f35cc6f285f91bbd2be66b98a8b15020f0c1e38b4f04d22be45b34b4f99fa346c6c482e31b452be65458d1b1b1235cc54083c5078e0b0c5b24a8b99fa35cc57c8c9d169e03c463b8b511bca07bcaf187a10bf245b46ef94b715152d466b982bb169f2be464e83c7078651fc6e48de519fa578c01a94a90f512be667e829315f236f257dc021002604f257ccd1b05d23622545c41d1b852a060f782a11ac106ce1098217145906c60d98e9303623aca4f6c341259d20b668f949f1bb91fa69b488b08f0b46bc45247038e5e0d3445987f52bfe1fca37eca210586288a37bc56f2a564c94a4844f99c4a44fa0f2c4f9096907861a182c30ca21aac39486330dee227c45786810db207943f4837503c21bf20f2c6330d561ca416183430dee22bc36c8651113e1a043ee954d03ca1bf62f787e08def1f643f28a808a2b599c8e3966a8a0b034c9f2447f83d6474a233c663099909c6321961883b70f1c2f48724810b119c28e82710a3211d423f85371856021431786fd03b61bdc29992ff0a62089457d8b510e861cfc5458c4918960af41a8839f0e060f52233c47508fe021428a854f0aa215f43c2882d03d2) (ReplayFast.packedGroup 6 0x3a94a888eea87cf0f9c7b38fb7080200dc1498ea488030f9c7b382931ef20fcc7e58ea5011a3edc1fc88090ee202bca258605083e56521f3c3f11f860fd47ec83f31f963edc2b0802507ce08c404985c511ba1ef4437836705ba3e2c1b48fa911c204641fc87ff230e20bc3a58433080251aa470cfb7004a006401b803b1d4a340477548dd9f6e1eec1fb85731fbd0f2e1c683cb128a235e3a283de8cff46bc1fe460591ba50641f884250b6e4ef42458961090212342d1847511ae266c30288fd057626a2302c6051886599c4d78861114619fc324864f2c36267a33fc6870cfe0cf462a86331369181628b88f1120223842ee83bf11ca25b4430885d10c6228c44786050d0e1b2419e8c5512092396324864f2c3623d246bc3f107ea124415e890111fa086cae788611146584c472941b11ea27e446b48dd87e210942d193bd08ea122c246848112ee23744b587370432573c62185dd10c625544478491057a182a103c58d040d29c604985c52b6127e61a88176928b27e4b10894493f3068c652449189220fcc246844c93df0e948a2498794e224c24bfc4dd09b227e47e889ee8f2f05141de879727ad25be5a08f8091f31c6c15748e9828e136497e44d58e8a4e8a248c49109aa23a43a293a3194923a6b0c88f10bba1474480873111f22d3c9c688e511d20ef4328886d25ba217447e847712db55dc46b48f99202586447888dd271a239496e93cf12da23f2474c561004a0fcc1fa86a509fa23e435886a911d2241416d89e092db01acadf88d689ab1244652920309a9258639887371429135610f84d52856456226ad3af2c320fc41fa83af27464c3490487270e161d144b5898712de25844bb897f0a3a03542ee8ca70d520eec0c5821910ba2194439875b0c9e04fc26a896ca2b315842a783f50c8e12ca8a5c21f28450ece10f83b324450ad68a582b49c2b0ec43774ca5804a00641fa8e14952f0d24ac349eb873245624f2c77b020127863a083a72c8648924eccedf11db527c77e449187e6124438a9621128a23b438689d92c3a27924ecc3f507e613f44f08181041658644ec847b0e6e1424296885f23ba588c0549339194a2a5c4f553398e6e1424105961913b211ec0c0852d10be47741d09428a62f1d2c3af8074a5774aec99c88ac9fa3198cb0d449189221e2e245878a9c2b04f425a49c9a93e3f423c5c3f30899124647689e52c4225141f98e1508a60fcc1fa80a9092252b44f044918e6e0864b0c89d90bba11ec06a851d07e20fd40c085091ac24a64aa3885d10ca0e3499a931713920eec35888730eb61244261813f0f1538564f28945043258644ec847b07e60fd44f5850d2626217c8ee9623015219744e48e1513c20e846ad5621819a588ab0ec48b089958662f583f107e6038c2395609819a114a9d7c195275d57fe15e9412abd7122c22755c7a61e4bcc9965145a28a494aae1c35707bd47561ab8665066e07ac8ea527d8d5649f2adbc5ff1d8543ee15e8b949e5f3cbc7d7830721f556cead98303126156cead98ef305da3b82ad9c2eb060a3e42ac1d47f08a555fe58c8b2703c22c5aab1c20f0a12491a93bc50d041e49daaa2c0a308910dfe2e6837f05212c2eb5e8b0aaa5f254415c896496f30d2c1a08b78a9c30d74a73833aa953295415d8b70a49b493451948a1812a228253dc3a114f5524e55b82bb143937266e483e2a8a3431ca4f8f9e9e930af446d4f139e923bac1788f12a89755fc7e751598e5a14348ac541d85520a628ebc50923ad50062a59492a7ef19c41b053f58d725b3a0b9c13102e54e7e636812b233d4e46299853103da1c34158538f894a12d29c4c28326fb02f414c52c38e864b0a9b4c285052d4d3650e82bd15794cfe0a78d80a6631c6c38686a0a64b56ccadb8fbd0ad23eea97cc3af24314b961d194e8a5af55bcad994592127424c30095829fbb3f7433c8fe0a0f7430c83d8f9aa50711f4ad64c458e8a311293dcb7f06822b1a89ac14f226948c60a79205894a36028fdc43b082d45d621d85d0a1db0d045e250b3a16643b2560cac12b8545465b982bb14ad443e38a82aea0071d04a4d4d0ba0061804801910f0ada106c2fc8d0b1fa944a62b683f6a21f400c887841b0c024442150c23700ba0fc401f96e4848b0a842e08245001209f2887c5f9200542560e59632a0071074801841b20f6424e88785ff225141eead99458a06b0fec01b936893db27b4632501f81862b62801c41b083a55ba78cc4170aa61122786c6650675389601b80f5290d379677782eb1f192bfe2ad8afe9bbf07ec1594ddd87e2104cb0685649b9307b41594dc3a0060a8480f44ad87e2104c0a784d1095a15926decf9f0cee3e8a6dac70b2ca5026614e8099052d368e8d391aa9b1355049f04d818cc613426b3c1810921358610785090a59089611293a09a3f09c4b4a4c6d8cde57aa5a0d03505de3c22585cc291f7d2c166368cb095ff0a1489c4ae182d6525224ac04b258d0fbe02683ef10161d2c24a947095172a2c9284a7185e20c0c1838f0c926324c41778301212924c679882e91e31201e06a820d07721474b3594d30ff259c43fb888f0ff220a43bd82bd0e72085cb4d85dd01aa15a422d80ff0b7e02ac2eb917508691e1e0a287872ba519760bf83990371124610785092d924d34277431f94b20af45cc431d900e)) (q (ReplayFast.packedGroup 6 0x216c1e887f7111e1fc43f287f50fa60a5446f899102fe1b1c1f8969106ea0c2418683710d4a1bec2e18579006a022c24f827d134a1ef48c1876f1102521c677847d2bfd237e11c8237075649121f8c295047208d4161898b07e2269439f849f0e26563419d43f1847208d4636899d07e6265c1cd820d0e72216c1e887f50f060fc4488449f852a0c8439f86e6852b0c841f989971366127c4a0839f137e1fe43f887910fca237c4d0891313220edca1a8295025a0bcc49848df87e6265c0c0850b12a90a561f98997073e08340bf81b501520a5224fc49f10b70fcc4cb834b1221127e42d87f910ca26cc1f98997093e26441c983210e72254446f8221134a4b7cb2785071342244426c958913392546b5d895090b726cc1f98997093e26441c9885b04422692190c9a9136618bc1f989970ac608e42a882350c8e0e7419089a50e8650ec4a089bf0fe21fcc3f2889711e2268448989910a6a50d416181eb1e1a262a478c50b11e10c861f9899713660e742a885630c8e18bc11c8023046a26d44a0849f13221aac4df87f50fe61e0c3e987dd112e457428389a1019a24441a58321131631b44378665133a0d64a7083f1025a5502190c3f3132e24441a58145058654b49d28321025a26743248d88937f0fcc4cb940b1221127e11c82370752127a4dac3f3132e26cc28696cb11be26d44c88913134206044aac955122126d606281a307e60d9c1db8294935326bc4a0897f075626440bf83f3132e26a439c8911133e0fcc4cb820d026206d48ee87f3281126be1da897e93530fcc4cb8239046e0e34922838f1321267e054969c87e70fcc4d983b112ff08dc14b43f387e625044b6c3af128b08dc98e43f3922208244b6898b07e626444a290d292db25b411c823508ff0cd4199870b08fd25b61aa8950928b143496e89a487e708e411b83f312821b844a24931847224c47d84945847208dc1f983a3248a0e0c0f481f503f225144d989410742244c4d0850b1e5525161e080172309244e0cf89128dc304c448846df8dc21bcc36f493789ba582a499c59504ce48b2496c0190c821c4cb318e10925317743ed43f189b20fc2492c5870ade16a2490c57b0ada3df209bc03b026d246e38d870d0d31245e33085a0826f04dc1fe41b183623c12489c239046e1b0c1c5490f841a082c47548fd91c623ac48188e70cb623ca472c47b057a2e3a470c16302ce396a3edc73929a10f2e00c863b0c864fa200cc01907951f4623e92148f170d6c62a444f8e76113a341c0d508f249c4b2c45e190ce4bcc45d45bb877206049a545618cca0ce22aec75b0f1206d22abc3a507c1153e0188f6289230d44109966a88e704c469b444f8b761a0a1fac21524c908762b692590b0a49b2084c7332a69030610e80c102110fce1d2849e87e3051ca9b43b3843249c20c2c399249105e60c29278804b05e46304019804a00641fa84b5025a04f42278fd122b2113c7e883f107ea506c2b0802505b612cc9f9862f07e60cf41d98c0487e7153c1f883f5089e133c0f5961b0e1614d438d83f303f611cc490871309fa04fc3248fd12836155c49989c31422274c10a818b05860c843ef87db28f21f444d7952d071e12422abc54f07e20fd422784cf03d6586c38585350e360fcc0fd84731242147438984fd027e1924a0d84dd0e66245c494891b077a1ac4161954d0fb61f743e888712a5a17841c789128a9f0fc41fa844f099e07acb0d870b0a6a04fc7e8941b004a00644968a15137e0d2425984b50c5e04b48a6854f143204f49f989cf058655343ed87d12a5a0e3c90189448a9f0fd42278fd1096615842a794f2821b1d04086444f889e155c3c58a028aaf32942ab897f260645622abc99f07e60fd425984b528761904096892d1432051c109940b06961fd43c1816d00d611349e7848d0902168c47e94d31241113e1f883f50a4e12cc317855709b225b46528641275e24dc47285070e5a13544a2821b073a23c445a890f10ca16dc227852c8aaf0fd4259862f0ac2153c2ae8557124a13745038ca50c824ebc50589ff0a0e23844cfc4d5128925fe49684db142925b626b896c924327d44bf892093373daca4f903892ef1cf4320949a92db1364499496b853a0a641d1829092c31ce415c860a922712444894955873e4f5c9a3940a920b21748f092069203199434e48f5841a06040db48f18d521cbc36d48e59252136450748e18ac2153c2ae8557124a27fc50586a9298d237601e857b2902542a437c665066918168b68206893f064c1c1444f88ea10821f3c51b0a32127a1e5c3e7079632941da85610a9e0fcc1fa886f0c8e50ec25a812d0396071c2278fd1071a18145058a19126e0ebc0a38215128a1cec65a460588ea4ebc7e8838d0c0a01ac1f983f511c2508c4a288dd0696527c4949107222a139c88d48e1871a0cf446e83af12892376397932114064bbc496486f87ea12ca368d49f0867430c171909a87cf0f2c1f3949f21bd10068d084fc87cf0f9c1e582e90602527c00c909b2a363cd21f3c3cb07e610041f3949f220d10061fa949f22290f9e1e5860500d60fcc9d783e709ce0bd418080cd089e11d42458a0f0e6e498c49443e7a93e446a1e5c3e708023ea41f98fcb1f6e15842a78f791fbe16fca7886c70da23f8432395950d2a0f2c7cd44019f6e009400c80370076) (q (ReplayFast.packedGroup 6 0x157c2ac95ca996b0ea409e4175842605d24dbc54d136d26961a489a491e30e7c47849618bbe2582653c38d2b6532761cf8c9c8dcf1adc37345158436145243ac73510e926862b189a0994b1d14ae14c818aee555a0d9c21b03652d3e10b966a969b197cb264af9810a334a573c0851b9d28e60428c80943302147064a15810a382a508c0851a91283e0428d92941702146864a07810a383a501c0851bfd27fe0428e0893f302146f849f580320a7c003924e93a71ccc57349cf877a55f24e3c7292bc1270e1cc90ae937f083c92340978432025a4ddc395147126de2aa969e936b142cb0349b3868656124d4c20f2bd10c2e1a1830a934b1374a0a487586a221d24d0c66922f926761a19672932f0e84b284991841257ca4c5c72d28491efe11887be92d30ef49d94951871e2d321a2c34528b9252693f95aa928b158c2a886950c8d250600382bb2d9a001a06dc0db0f6924c60038a13188623fa48fc023002e04f247ec13111a522b695091e30549216e23e92328c2f142445645d98c2e14342ec46179292141c4a545d98a1628321b7c50b27ad0db635286a90d5659e2071c37501c60dda190c239046a0d6443743158b6e52e2186ce6d13c6085448e42b5a7d614b20bbc239046a05da13ec35b11ad09e610f933c82ef0d5c43740e384f2185a003c30d000e08e411b823504fa0ab40fa94570e2a0e2c4e6871b27b626f40f680e313c60ad44b983b12856285c0f08a1281c70dbc186827d01c6001c4f986f511f6267c63b400784fa08d411b9551000e05da15ac235046e515c156870d268905de13e831502ee25941c6832112be0e4c1c88983056a24ea18ac177062a001c4b2436b855a1c340f691d2800f09f40bb800708ea08d411b9457055a1c340f6930d27460f8c1b5895e86d33bc41728f8e862b1cec0bb800708ea09f411a8237055a033c7a4836d04fa515c38d93db046e08d415681fb03ea033c0038715062a238a0bbc1770e6e09f40038475046a08dc15680cf06d20af41b7836d933e4b6a1b4c23904fa515c38a8237046a0ab40fa838b0e364f6c0fd80cf02ee0f2400388e306d20c5611c82370716239c23a836d12060c5424fc8d9019a5a721b6c239046e0e2c4738941052d0c6642a83f682ef1cdc13e800708ea515c38d93db02ee26dc4a8891d000e11d413e94570e364f6c4db833d046e08d415681fb061a0d7c2db826f00d6106caea8079126105de13e94570e364f6c11b8235055a07b4386800708ea474ca15833d02ee127c4714177846e08d413e82ad03da515c386942b07c608e438a81f507161c6c9ed821902ee246448a892f03c2247a0bbc237046a09f415681ed28ae1c348e9833d2856001c11c871503ea0e2c38d93db03f61cdc23a817704de01ac20d84d30632561c914814713750c660038475061a2704a9895d482ef001c23a830d0b461064269817713822744a988a052b9e50849d24177ab0e05dc4dd400784fa001c37a885a800f0db413e8007047208d411b86f528ae0ab446d871b0bb21c3438a80cf03ea07b40fd93db0716238c18c91d328560cf424fc8d32b0e23fa18cc73711d6086c47388e30a2e0da418c8941120623f419f92930a0e127a18ac6ab04360ef428b817f2626143442e92930fca1d6c18a83749283086c1de83b511b20cfc161817f25264ecc28488f3093f4f8447b4319877a08e411a8237211a408418c900486d30e344a2849e800f0da41b6827d047208d411b9457055a1c3438a81f503da0e2c003895f12ca0f8c9d1836b876224ecad68982800f09f41b6836906d6515c38d93db046e08d415681fb03da1c342ec8007136e1cdc8e9942b067a24544e0957709ba21749e6882323da0ffc4a0883912ab134c4dd4839aaee218445184dd1072051c17983f4928308e411a8237203645c47ff400784fa0db41b4823928ae1c5411b8235055a07d41c5871b27b625044e38951067a0b0c7ff8f89123a0d7cac385b7214a15bc2c385a9000e52aa4a8c23504d652e4035891d282216dc4f34941a8ae08dc11a82ad03da1c341f1942b0e1a158c11c80230aa2005c9d183b1027a191c853491f876224d21b5d4570e364f6c11b8235055a07b438680e313ae25a44dc91d328560cf448f958713ed0da61b682190a2e09f40718235046e254415e836925422504a2b82ad0e36176406793db06d626e21b4c951057a0da215ac235046e5ae406682b486d308e411b902d06d2405a4a8c27d06da08640718239057a0dbc94a92a11282272c48989f10a12141c4a393f313f5250615e80d886df08dc1c6829686db0c3413e80e313e625cc2ee851d047208d411b86f528ae0ab447d885b0e361c3438a80cf03ea07b49ed838b137a27341de836b13c60f8ca15838d1256284c10887310fc20b0c80d836f0f0d0dae1de8239046a08dc15e8739042e40b480b8ff306330dac18bc36d062e0c64910493193c6247426c89da92230354a1b485b861a09f4071885b07e30fc447d485b861a09f407186e188fa11ec4f945c39f123e641728ee8893f23ac473839111b10fce96f929507e311dc47743718a1a4a52190c239046e0e0c1c281f50e2a2be2071c0e30bd62be2186c27d28ae08d411b82ad03da1c3429a42958bba11dca09427d86420a5413e960f128109f6370827c86130314b4e427d87e6265c1cd820d0e72) (ReplayFast.packedGroup 6 0xfcc26081e70352144ca83885887e7034c15d85df07e622348f09207054a35448c091b887e70aec2ef93d30c1610d48c0947086db09dc4bf890306da0ec4475436d84ee240c4778135000e177c4bf838d05720fcc950821b112a1fe43f887f7105247844479449265a25842b489af11b21424163cd51230e45e213bc1350e6e145c00385df12fe0e341df827711de0b1c15c83f327c64a8410d88950a0e1b2c3fc87f111ee21b4414864925d60ffc25f940d11e50b1e475896d11b20b1cad688e684ef04d41b682190e6e001c25487d101a60aec2ef860911261dec080802b111a478441492850a1a25fc1c69417251209dc24f44a98952001c286899f24dd162ead6895e8953001c15d85df01a61cdc24f84a92562001c15d80d30bbe086425487c7054a481c2e985d50e6e145c11a85a30c2a20ac3be810101fe01ac025858b04de232230ac0070576034c2ef84a90f8e0a9490385d30baa1cdc28b83bf04564a448f683ed0126015430a858b261e49bc3b985070d9621b498f86550ca63f4230ac0070f8e481c948809307da0aec06985df054a161c2e985d50e6e145c1df822b2042141c3658d51263e21cc40c864b10f1162e3f5897f071a001c1df822b00562c1466f86ab0ed221ccb6980e28953174c10c88650ef620a4a17810101fe00ac948808d2339127e4bf8947075e275a113c5d50576177c10c80d30e6e145c1df87f90fe221943bd91e12cce14b408080ff240e0a94365802b0116161c113886c86db001c15d85df026a034c39b851712fe0e341df96cb2c5a516c1f993e3254222b42ea86cb0ff21fc43fb886d0ef64784447858b10ce481c4b0802b0116089e33a876a826b001c4bf838d044e034c1b681350952278a09ac36d000e089c069813512fe0e3411084a912850db609a92dd12fe0ebc4a54227893e04d600385df06da04d447788fb11ce147430a89030e56089c4a087bc844f1cac00385df044e1efc44f882511c6078447f942b11b5209611c823518da05dc47988d311fe208626d864f069e56023dfc239046a1f94a2f94350586238c636817711e6193c47f47bd82fe001c06b851d12fe0e3411c8235121e23ac1e987f90fe251e48f0945f027e0a94324831b0676238a30ac17f118e068c00385df12fe0e3411c822b0d8e0ec44a0890f11d6247c947873925a60f4c47e85690ff21fc43c8882923c206d4a2492eb265a17142c29333235a00d41648ee0826b25fc09a83b1000e0aec0d184c713c6247c30a848b1e011856098891c898f001c069897f071a12a209ac36d098e04d496e89f2826b001c15d8135142e260c2ecc1a30ac6008c2a880172c4a04f449a86470e0d04d600382bb0bb218543a988cf02691d4e0d185630046154400b83e52c4a0d5409e86470e0e24540f0892e8e0f08e409886e19e123bdc1788ede8c2b068c2b180230aa2005c4e69625027a246432389d1026218cc78445d9a5ba25ca2c4c13d1681131e1b681a3076e25fa254c99f28b50db64bf838d000e0db426382bb04160e8c46f8a1713d227ec39c84a8898f25fc1d5890286db1cac4898367000e177c4bf838d077e0e8c4a0890f06da23bc47b88eb0a3a035c0c086a90a164c241e992bb0baa1fe43f887ef10524784436927925d64cb42c484c686db1cac48981a312fe0e341b685d90a16277c4f884a9ac3e122c06c436d800e034c395891306ce177c4bf838d0dc2232c4eb89df06da14740c092bb085a12a48f6861527ae247230ac72b000e177c4bf838d077e1e243c891e1109621b445a920724f216248cb84c78c2a1efa254c181000e034c4bf838d077e08ac412882b104e477442688970f921e54383812f037249e490d82a500a2162c18d80ad0c2a131c25446e1800e034c39585df12fe0e34115962d28b6587c2e980ab015a1fe43f887910ef620a48f0812f10ce481c152804b24221ef43ab83eb23da2332163c91311ee14240c0897f071a0e8c46f88eb12061cec94993bb05fe558a09ac99f026909dea2492eb265a36c46a8882110321d9c406949509b246e209ac17f0416147400380d312fe0e341df822b01fe4f943b9877523c21f9441191dd265a36c4a1a94490cba06d413b8051058e142c09a8753103635421f8c6e107e101860328060a1a716c42d58564a19f1cdc95546d98e5618cc1a686d9260e532a857cd93039942967d882f31f09426e250963f27c142360c0820f18c1408623e821924e5406e23d90cea02f13349df866705b5401629a81eb27c13ffe08080ff009a00ac046807529aa02ca7f9c3b503a53f46ab882069f1f165411a8c529a4f17342b2402d805a349a2cdc5970b3511961a6846528c1006600c93b095ff006457f4d1f8032347a68dc0191a3516ce00c85b284e3006413849fd803227f26fac0191be9164600c8590833b00640ce4f63803259127a4c0192d49064600c81909e570064b314f0d80325a82782c01925d939b600c93409cb70064b144e1180324e5a707c01923b1383600c944e9c1700649bd4e0980324fa26ffc01927fd37c600c92129b9f00649a14d9380324d6a6c4c01925c1352600c91389a6f00648fa4d0d8032476a680c01922c5054e00c8152804f0064013456580321592669c397278520ce290933b1a3234246878d1308ae20ca629c01923321734138455f98a63da22acc5630aa2)))) (q (q (ReplayFast.packedGroup 6 0x8e40118237002e03ec163823f06da3e047b482f31dbe04f40e5827701e6127a163c0fb00a212a426084eb067a007c09a806b000e034c11c8731058e10b4a1b848713b615644f18839205d0b1e3988563004611f425f82c713c512fe4bf838d048228042b18023058f458425784b28483136c97740fb80a212a426084eb067a131c00380d3026a25fc1c683bf047208d411b891d1246177c3988217079a146c32787f110da03ec137806b286e11d425f9161124e1aa4358893512320b1ca1c40fb80a203ec134823f00960902275c3f3069a0d3c48e44c7898212a400f805106ca242c1a783f2898312a418b800701a6014409a83bf12fe08e411a83b1075e0e8c39884c10c6627144ea894d152a31b40bf8a171412216c49a44c18472008c00b813d12dd12a615d8006862f001c15d801f062e0d0c1a0892e862f007c188805107e60d8418b897f026a127c1d784a8897f11f449544a9862e01440118017027a12a423a847d0a6e252a254c97f0e0e11f41d883a3125617643a98918893f1204216c239205a41cc1788f74862f0c4400f8051128230141af83f284ef08e474c8eaf05e23ae2120c05101f608e412094451edd090601780750ece202467d8177a0d20bc481540fb847208d418b401f803e05dc4a0822a803f05dc23e801f26ee278a00fc47d000e177c09a81771282005c00f8051085a09dc1088235010616dc136833d064201ac069897f071a1ce4b0f90b50fea1fe43c1877b01f6127c3388007047250ec4de8145048205b409680331e9e4d8c585449f8046005c09e870726ee252a13bc91d08fa24ac3a1926b25d24584483893504ee249a216c235047e10ac48585b704dd10ae4bf8239004608dc00b806f06da3e047af8f6905e63b7c09e81cb03463a648de93671edd0db61b683f1a93e41a21b6c06f05e20c1c2bc90111dee04f40e581a31d5e519489f423f84720db20bbc97f07620c340bb805112fe001c4ac890b05760d041f983d7047e11d496883f087e708e418ad0451ed60bc48134051800e014415d894112fe158c2a888db0762191c186c35b062908fe4c188db026a08fc2638964847f25fc54a83af074625cc2c5893a80a30144115c1350267120408acf75293e4172047c21901fd021639b860a80a311d42b1855100a233ac97b864680a30fc4042897f071a001c1df822b046a177c21594b904de0cf4035805106420d6c186817501a611f4467892b137a278c0a287392c3e4fbc85a87f50ff208fc3c1877b03ce05b407d808f022a04c409994cc82eb11d409a897f071a23ec46988e311d605140ba84d9269e23ca028c3f1046a10ac137806b0c5e158c2a8864700a223ec47f83f311a617dc26e907480a3001c2ef808508ea04d44bf838d077e034c23e88cf142624ac3988211089a115499284390152237c50680fb139a1dcc358818b23c21f94436875b054a0144071442b800e177c04284750c5e04d44bf838d0ac608e40118551046a168c2db864707e611f45098731089a115421c80a911be28344e686b103161f841d883b5137a278c4a58c6d069a5a44096950487e7001c2ef808508ea04d44bf838d077e08e411a88fb11fe1cdc226843911ee237c47386b10fc2238c63688f30c9e135ca8043f191b611f44b9436d9c76397472a43179fda3d441788ffa858f07a4b544277933e327209ac13508ea0fc413b88ef058e4ba448142c7800e177c3958537128214dc11c823725fe4b9c9d088d90e1207a43de838b11cd09de00385df010a11d415d847b25d227ec39582770a6e275a13bc97f071a587c3f892e913f609dc67589f684ef08e411a823725ce4e84385870903d207ac19d838b137257e44e5413592fe0e3400383bf0bbe04d428b873704ee0db415d80d304320c6c163962d28b64a8445687f90fe21fdc3bd91e1111e219c90389610056012c2e085690b0e175c44088871106460c8b687650ede1d4465893df00ea337c2d4817f062e1e1a18dc21901a60aec39b85170bbe20ac41187c90efa223490382a5020203fc9e9860b009600ac2e085690bae2204443918322da1d943b78cb127be01d466f817f19f90b1e13b836d093e04d410c800705761cdc28b85df252247b4163831b250a4a2427584ed09510c6e00384c1085610b41f680d3057608ac18d91fd204249bc6d9885d005601342b485851096175c8d688810d5a5b4c1f784ee8637001c26082190576142427584ed06364c3c1f9916510c6573a18dc3ed0432001c06982bb0e6e145c2ef897f071a0efc18d8c432b9e1a0c2b4885d005601348f087e510da2c1407182a486370ffc39b8517000e177c1df8239046a1824305918b1126223432484bf28f2478409f831b054918262b485850f5a2204443888310161dbc3a88cdf0b52000426b8408898310b410c80d305761cdc2ef92072b8e1f1c8f088650ef622346b0810127a6182c0158569111112a61ff80070576177c1df8239046a1f0430493371126192425f9479027e0c6e18d833b12a90fce10c800701a60aec39b85170bbe0efc98793e50ee613048f0886d054a0c6c7e842c786da09dc24f9291026a001c15d87370bbe0fcc3e38893240e4f4c3058569058d127e24f897e87e7001c4bf83f3093f27ec1d889d687e7086406982bb0ef603fc080802b0e6e219429696670a2e0efc94891ed011a) (q (ReplayFast.packedGroup 6 0x188425e833906ce16542b28cf919f61ffc405882f0f7e107c63a804d0812150424b84e71b5253b42258d5f19361d346dc47bf82b607e410181ff03e236bc28f85230a42108c6d5805b008214a40138c51088632da3decd210efb4534259475382b636946d3841d18ea10646d5859323e6011c0ad8db90ae655b46b7458982b6148c29085252a0a00742c48da70e2f164c20b458982b6369466387fd10121d9c01d8589083e36ac6b785ff1b7116260ad81f9040607fc0f88daf0b12525463a4707897a15e4a3e946a8d5b0a7414c8289076d1a0e0ad820303fe07c40fc8daf1a324534276c2e31b31127e1a08c02845f15f424f415b82b608f4276822e8c2b010409e422f8c2a12cca6f822e893f153424f461599fe185424f8d191a6215dc1fb8805111618343568d250cee1a0a356c15b093e1534698857707ee2014445860d04ca49043388683a60a34aa30ac15b047a13b6083857d0d2a1276132924087e753d422443ed807e0916062808282b70fb4692849d02b619c42768615124a21dc43e918322da1eec67d83f30d9a32846f48d77048a0a4c6b143f3924a21f43dd8cfb025a12d417783f28c2b056c33883ed1a4a53bc30a44ed82b619c41f68d2529de1274276861599fe18262b68c8c89db34942b7892510fa21ec3dd888519f636fc6f486d50f5a33bc30a415b87da1c84101815b056613b42eb949f0e1e07c41f1851f0a465a146bb44ed9a4a544c676422b8a0e2c820adc6ad019a0fb4115860909da1a0c65d8d250c5e0cf428f852302b609bc56085d682b753bc28f852300d6175c0ad8d5700764d8c33a919509b653fa356c45329da0a62276c6831976349424e93250a46148425a950529be044c2768d568d07349424e851f0a4612c42eb9325158209bc20d8d5707ee1ffc40586830bf235f42bc8d788d07385c2bc8dfa89db0fdc09b87ff035e460c8b684ed0526527c6728d2b048a33b2304c60907da34946e8856d28b2343a304c475089a11d41f685230a42149422a84270842026c02e8f1887db1c740ff83ed096a537c19d822b0d2a15f438b831d0ab35b3c1af43ed8c1208ac258869507da33846958cff1a263464341857307ee1ffc401880b110a15e468286ad22f64bd4a0043ed87da527c2ac4579897a46e22acc22b0962350c6ea8dd900aa163425e8409102a20443ae875528d636348a68311040d0fb62bc8593083a10648f98047293e374463d855907d9184600e95188c1308ac25886090c221d4c38385788ea7527c65047078e0e1d4c25e876ba93e37523a9d49f1bb11c1ea4f8de91a8646e46c188148c2333846958d0519fe324c6898d1907f612f46664609883211522bcd49f1b8d0fb667f8de918f615d4461422f845e0bc41f6422fa93e3632115c22b0af208bc6fe844588321df4356422f845e15e4222822b05e212cca6f8d8f1982106435694c10ed611522bcc22f0c120fac259849f0926537c30685790b1a549a2bcc5790c2233dc1788d8c8c2b3734a768d628c2315e411687ff0f3e0bc430885bf0b821854a768d5c8c1308bc1f6d49f1bdd08be222822b1a6233846958caf0ae2182411786830ea6342438383ed0f361eec1fb8cfe8ea734c469586cf0c1215c43a98d0508321df622a849f0ed7156c8bd47538d0608bc1f5858d23591c1e2c68d050d5b106422646838b7e170468494ed19c9185629185211b22348470046118a4614846cf8d211c2d182630686112982344a115c6090a4614841158ced05e235a4215cd21096508ae69286090856185467f8d2b0d9e08ac68c46159a4a527ca8e46099a4a10ac69894591bdd17665228a3f0a0e29022ebcdd9293e34622c5c5af0ac916260b2816718e9156607c8d768a8f086c26b864f08c913be6ca84bd1b1d13b664994bf191d13ae68484e71a25131e1a7944c89830bc467c44bf90ae144a1fac14707e912a610a834f1691127e25c94c1096510b65da8633176510ae2b5856f1a610fcea6f8d8c879b20a43ef436f8c8248ea1b6c34f0a8d0c8601f9358862f56649df430d84220c8c64a80fe858f047c84a427794e233ea120d017029e133a11fc57d0d2a353a115c67707ee089e402880111161d448af41758fee223c39585df08fa5b2c9e982270c1504d674e8ec505e23aea07dc3071e1503ce3b48cde80a306041b7401f803e236c07d801f01e623fc3988235026a0144475817504de01ac1af833d12fe0e3411c823518da23cc12088d282eb007c09a80fb067a25fc1c680f311fe014447594cb0fea228c3988239046a168c1af8c6d11e65a64469405192fe0d5447180510762240a028c0510472008c00b81e10c66239c7c089ef0b1104d607d801f01e623fc4bf894106aa238c1d883a31206078447340fb803e03cc47f8051000e08d411b88d3069e0fcc6e1894109ba0f9447d40f3803e014411c823511a603cc43788e306820fcc4a0830d11b503ce00f88db067a0d6c2db801f128225fc1c688eb29961fd43c188d304260c844718145046a09bc035816d02622364a1d81750455007e11a8239003e0c5c07989c118da03ec4bd835507ca52e42ac85a3126103ee00f80f3046a08e418b89c118da28144978147042212a4028897f071a279c1a583cd0fea1e0c215844502d903ce254801f00a208e411a84c109d603cc636835e81e712a4028813512fe) (ReplayFast.packedGroup 6 0x240e1ee83df11ff07b499148fd847a07bc1028d010e1d1ba639e86e88323097c0c88d0104091ff65cb84d717211b4e3698512826f0594afa81371012002c3b3802c8ec305943fe876100ed23ee4678ee891ef42e41838f1a85ab0b542b248f39e1a155a477c7411b91089e33b82272bc923ae6ee925091cf33ec87248e385fe3ec2466c11f004d11b60c086a908d9157e466855e91bf0bec17f8f8091bb156c16c48db833a140246ccdf509f9234e0d08204919f0bec17f8fd6919b0c1c5a048cb82a6133a464c84709bd13b613884ec837b16fc0de48c7a3961122462c62505b522b62e5844891433de478182ef205d227e8d392ad1a41225618083031e112226789830705de42b2443c88705f60b8c78848879e3e0bbc83f48839ed60bdc76f488185de0bec840419b8336065c013487b805646a243cd577238e470a433c987214a3b9242dc5910d11216691a845090731284b714837854e0812419c379234d20b622f9250904f018c02f8204904b11dc5164815825618aca47456b8ad645a23f0c0410ea51f7e05082048d37199434d47d1840a06443a947c98cc61a823e0c3c123aa1bc43128d268f7f106c26947bd8f7a1efc0b581651dc51efe71f81671c591ef6ac98e4a88f311e406a821922ca223c9c9808480c32e742838ba280ab0154030476b80aa4d62190c05506411d7602a8f8e8b3701542cd475980aa42ba313c0550c4d1d4e02a91848e9b0154450472580aa30aa0edc05503b51c8602a9538812b015404a462380aa188a38ec0552d551c3e02a913c8de30154b6246cd80aa553a312c0550c491a5e02a93fa8d070154a03412580aa049233cc0551b25181602a922a8baf0154462458980aa1a5a2abc0551a6d149602a91988a470154378452180aa1c92102c0550409147e0bf86ab08d913be10683911afe492a276cf0d0d3913ae02a81bf2309130602a85c918a5126e0068005015d11161cf9292888746bc1fb442b88fa2e7a1fcc1812ac50c4e21185930b710a3e2a685b8851b0ebc1b2428b86224fda12dd573040d08ee0178d96845f28b451484d7145d08b6008939c83ff288419f8a2483f30a341c4415b8082546a083c5b71a9d0156416815b047607e402a8d25020e15bc01c87591b49041e11d815b0e3a07fc02a822f020e08f419c8d2503f215bc11694ef19761b34258914d193636946d68d8707d233dc46e86190ffe35346d4423b82b61c740ff8055045e041c11e83391a4a07e4a77823b19764534276867d05c6363401e936284770bec0fc422f845e07e4291852105fa0b8c2158da0845f07e40ad8dbb29ee0bc46c341f999fe0154692856d07ee056c67c88010ea2015469281f91a0e34620fcc15b19f220043a880551a4a53bc0838d310cf2485a0f8d187105e096a02ac15b03fe148c38e852500aa07c4117823b24a210740fc8339008e0a2c189828f07f2110c01e844505c631c2222d2c70d05110e6ec8c7b02d600bc03a43f98ece202467d82e31b190c4e222823a851f346467f933b265e31a2145c5230a421ef211dc1f100aa08eca878d8e847707c46e3822f00aa148c2908d21096653a46828cfb05ea20246e087ab06f23594163823b194508be0f880550a461484a8284b5003a537c0fc8cd105ca363a0fcc5230a4a1c5a0f8c1f103f2537c02a822f19820bec679422f83e2015417282e3195d080e0b580312aea47e20f8c1f929be12c438e815b0e1e1a740ff833700aa056c38781f129b107e62eb84430ed608bc25a84b300aa0c4c0ad83f9046a16540ff871d09360cdc310856529d2047c1ff84bd0516108c24681f929da112c14c41f983f2010c22941f983fe056c38e8337023e1c3c2918521027a155c0fc8dcf244e31ac6bd816b1a6907e610181f9051e02ec053428b8b2a08d4390820300b6099c020802704ba0a2c1584443845e12d425980550626056c1fc82350b2a07fc38e849b066e18842b294e9023e148c2928d13097a130402d841f0082009c22188328983147c291852118d205ac5818b010a0e14242758b07155a53b490f449b896a12cc02a831307f24534499849b1a2633fc6798c692a5200c4a72449b89360b8c6ca449b8936363463d952902d60134017949d106d126e01e8cfb0ffe202441787672a522b8463843f982b607fc38e83391a9633846a1914d19f634ec3ff882f2a510c4e25984b507fe056c0ff871d047a0ce48a683f92372126c2bc84ef1baa0c4c10387b30f760fdc2b98e16893712d4259815b0e3a07fc11e8339229a37646cc831309360fdc30287fe8937126c6ec43f9896612d440587ff07f237641fb849b8ae638721fcc80b0ffe20443aa815b0e3a07fc11e8339229a0ffc26084ef1b1a36541fb83f90a7a001424d44c1902a1d74189820680ab056c10181ff03e207e46d787530e9a361c2608d3f00aa1c1c6d6405582b6130469f87530b12369425894c11b76156c2bb83f70ffe2024405877100aa36aca8b8da929da45ec6af8c9b1c4a35ba02ac15b1b4a16242588dbb0aee0fdc3ff916d0ea6130469f8055083e31d4a5b94a3057635ba260c15b0e9a361c0ff871d066e1d4c2c48da503f2080c0f88daf126631d401883f90ffe20bca948dad096213046dd474d8ea60ffc2c4815b1b4a07e410181ff03e236bc11785230e3a148411c8d21023e12cc6d6914d29d2))) (q (ReplayFast.packedGroup 6 0x411a6ecd493026228cc15d8b149bab051c5624dd18ada51b401b94729b9b0a6414e83ab28fd371ea4f8f1c9b870b947b444ed8b5613b26e0d49f19ed36fe2d5827096071d045814dbb874651fa2e5cd49293e4d8c7be45c78b8e172a6dcc3af04f10b4e169833a9b6322b4a9f86f0806700cc01d80371d2536be889949f1fad237e46f8edf05fa3c226c2c3051f0124966c28924942f285c1a5834f172d36b614083b6941b28347b64dab824218526d4d49f20c1369e08f91b0904b20945134d2b8e8a199469549a5934a45426d2ccbb05b9368e3838f769b4317342e4890e9b3f32eca734d99906612da440c8811e05365e4db855e9b2b3bd41778fec936b519c48746e1826226d22afc55f0dc107f60fe8372929b0f144a64d938e36358a0d6cedb035a3d0a6c8d16d0491363e7618b829b1b081415385609a9300f46a448598aa6152c42c4ce59a1633926c3d0431d6240fc81c9041207600dc2b983fd0b0a1ffc4058409091612ec5604d7f8cda19bc8fd891e9afb410c81e85f7208135ee65c80829af31c4c3848698880f46bc2034d7796a21122147c555051d35beb308b8c9ad31bd4a974d65ac8e37c46b1ccff1a7e3d8cb234a4f9646293c5924d5f88fa11ec60b49a5a92652a44d28d5d94920aec5b24d57964a2ecc5db8ec31715293e58e8b172b7e2a8a215ca4f203610aa6a6ce1108e1352e6f882b280673ad40198efc9a9300dc74c4485a7ce382a06dc48501b5350e48f8c989a7f00549174d3bab32167c4a44d379a6e0c041748f149a6f42441778f2c9a6b3c1c7be82ef206134c64178d2c9a570d5cb6143f589b20fd2693c509211905d615e817487971bd41e545bb841a16ea18dc47d06350066a2b801895ff152c57f49b78ab626da692c6f51c11348637a8d48964318a45904d19841e46da41cc6bf1071274e23d929086130c2400f46f58dea007a403c07f00fa020400f802683df08f40f747e989ba274a3cbc2090f2d1e1e23d88068bc300c43f445bb8a3216ea2a2c3bd0f0d0fbe2a283ee846308c4b6942b7856e1782318c7310c61344e33795a09a1f08e47364d099df23dac183904488af3dc47a884571ee5341618083031e4933fe00991ea85ab065c16a4cf98c26464a22bc4571ebd33de77e8f6f05de40aa679c2ef211533b6560941899cb020c00d8689158133867818f79060e41da42cc55b10b1337e8348f6f060e3bf2467c8cf21a133468138ef905de3daa4c1c209130533360bf93d6998f0cdcb188d0093f727ec11a833299830a641488cbb85320de414e4cb79f32527c85f4c99ac623c1256fc3ab234e12d2504cb0f15d6282458849079932241a24fc49f06960cfc56f4caf87560a4216ac97f05aa0e22651cac10d121344650c4152b3d326e0938204992b342c2104c9398f62d7a647cb7d176a2ecc0f08b88991b0d6c1db4c7b96c22cf40f08b4298eb54ec7948fa905de423a3ebc7d7105531ce5fc8bc317ee07845e74c718e5218cc3404c6b976a0e845914c15ad5e006cb4342d585120b541c3495192a23052634d46904dd314e0a984d08143028414844ad804612b261ec4b5024a541261bcb47186d30ae861949f1f350dce1b985208abf04b42af4c0384261c0e1ce870296833c34afe4b2186fa0b62463c8c70ac92c161be872096071adc290460587fe57422c8c7130b2107be0f78604814f550409d80a689ff31b4acc941a862f0c5c636419d833a13fa053c1f3014e3402580d5d11721055e0ab820493cf279c5ca49ef97562b2426c8bb4829f053c4f74af78aca24d63358934955b3dd478082fb207905de0bb8f6e952b0f0c1024a8795462b2455e8c9d158529c62918125096d291677896971fd528fe20a802688af1714049845718e6545a50bcabd069a2b1a509cac9069e2eda506cefb060e415a504c1e115bd23ee01d8ede919f23ec46782fd1e8128161088a408ec303e43b04a01869229224fdc91f066d27de48f833a93e30d0460749b993720d3c87649b993722b624e6c9cd04d527be25284ce93d3518c256945493cf2af426c8b9093c71b0435e90d293bf46ec25b46cd8d9a47424edcad721562fda4ebcb890d562ed2343c7310d0d27562bb857b296a3faa493c38b0d7a249a4e8c57d0e3a191a0ddd1df037527362ca870e939712cc09096328d3b0aa413544d38e361c3434e41fd8e3e07f426945918ba216424e2c6bd071526be38989ae93833c3434c49bd8a1a2a1a4dcc343159526be2e8891e933f1b0cace498794920d0450e41578036055a4c1c13129c524de10a893692e7368c8cf469b8e8a1a6a4b7d48d05b525b60b28e70929b247c290405f878e0abc158805f1299259602f825e85e73e8c7c182f31dc5244e7d089131e45257e39e86f092b31434a7d4955854e0cea4a6c60504bd252e107820b14a9251e1968520848346ec120449f893e2bca49dc93b18790dce1b9866b0ac9250e3288343190d250685082ef1e75222678988892c223f8249dcaf709b230d249ac4130b41241e601890718750326064804492630854512492f853e001c7a4492ba5b20e2c493c6c10ac9248e1e3859b23d1247e33686690ac908bea3d822e923b0a7c00385e90bca09c448d45cb8b96148248cc6450ac924560a99205004d244e1779086921f1a34349852082af00840ab490b81e23a92483c34915e5) (q (ReplayFast.packedGroup 6 0x17402c807900ae34fc67f80a9199208141ae86650676227c0e443819ee23d446d18f688393072414b838129ce06846bc84fc83930dec8d28b4d076d070e0e481c304090916019803f00b60912124c71b135d076e01980c503b507f62a4925483b7076c1b08033007e01ac041805b00ae09241f281fd078a0a4c15689a4878b240c4d241fd806600fc041824903b60d8497c822d00b234fc13b84750902112c0fe83dd07be07a438587090a061efca8241fd86c2315497c83e5006602a4035899b0746284c6478a4f132207f2124c033007e007c0ed8361142e0924866848b1ac61c6c672907a8493285c0ed83611335076e01980c50492342c019803f0106076c1e280cd045a2efc22593bf152a227c25a4a95806600fc041822d1a7e55ec38583e303d22a52476c70b07bd0f1612481db006600fc041805700b634fc67f8d0b078a0a4c1d783a3055a08b45bf83d9177e120424593bf11da2b048544bbf992a09225bfc47f278e3262476c2dd2cae1c820edc36503b5092601980c5078a00cc01f801f19fe34fc0418d0100b6245c124833319321c2c38d83df07461c8213bc033007e35ea124c033007e020c69f891704920334116829704ee07a4476844b152b01749df9505096a140c44f87132af523b61248033007e020c066822d152a37744768f7d0bee3dfa476c30111d92a56780904b06023dd2522cd851dbd09de019803f010634fc67f83c506420f8c385870d2af63d8c1c082dd0ab60282124c917006600fc041805700ba007c67f8d011a7e0a4c1d7824909ca32e4225848b277e2b0480c8f7920e209dc8304987a93e30a248bc3651223285c4cd41238246326a452c03f037e07143b541db806600fc041805b00b2364c19c403388aa123401981db1a7e1854388c3af0539144e38f87110d4100ce28980331ad2076c02084551a7e107cb238d630c2a1c6c386891d24d633941b28a1720f5175e2eb8ac4906f2ae419f8abc8f9304c44df45d783fa2a8a12bcda104e107961d781d283b7115424681db08aa107c69f803303ca1a7c90593310c76095c1f28c450e8a0b6c3e491d30bae07b415988372152261ca549493057613641a08bbe84af079422a841f03b61a7c9988d3f003e00cc6859647269a0a646cf828504e2095c5bc8837922617e47908f9f05de42120f2c1db08aa107c69f8033097207941f288371582367c854483787ca115420f8d3f19fe00cc685847500d64efcaf682db18aa4be414e82992802191c1d1827512d61524647922d275a355c52781fd09ba42a20fecabb2b5a2b220f2c4b903b6115420f801f0066591c9a68a172c820a7414c907b05020a1426e81e51a164efc0fe848b191d07f632286e31c1a1b940fe45cb839e0e8418f41e589162b020edcd3f09721154452841f0066342c4888c4528ce33fc00f85cb2cca190431d86930d1a0a6414e8da107ae0e8c138896b03b62474362891703ca20da4dac9b513de2914a5449b5936a2eaa522c4d913162a8a4dacba713162c7a488c01f2c8e0d7448e89b504ae09c42e6829884af095c48b45cb8d261a3422a946719fe00cc68584810b95237e2b7932691a70a646d6829c914b12e469f8d9f08aa00cc1b083651a164efc96e8ac1083e42a2450c3b1053920465858f4f293e17e452247858bf2447a019c4550066123467f46e19fe240ac383905e8d071ffc41781a48b1b1adc45684528a27123422a4407a55a469a019c455091a00ca027d6b30c42049c0918a9505b100ce00f8d3f009e0f040198041247e1854041821f00b2015c33c8683038248641f1870b0e8a0d8419d94e7234e12ca019c04f08aa107c2038d3f0a265acc2c68745264a00cc67b8d3507fa20043a888a10dc2482c66885d71a0e36547a846e188aa013c69f84070a265acc019841f264a33dc1fe88010ea234d42c687450ce20f0400f868d08a6171c13886d38b02485a2e5d40d08a6171c224458d86c21b846688d350cfa49ea2b3c34116fd144e20384b72376157a057c301015d12fe46f8d08880f506422a804f25ba107c20d93bf188a2b02124c3c107ae0e8c46941a59ee23ddca948f68809f115420d841f1a7e11d402781a5008248fc041848108a609241ae93310d3e245c321863b246a0a62124c45300ae016402383110cca1584abd833d04921a4c25894e7288236c2124d5fd08a610a403c86152876068c020801f00d6246c6bc84b30d323d8c48b862b095e469c39384e5087e1a0c2b281c70ace501413a84bf080e57ec12483f720c2418c83386d51276244453542498ffe20148b688570a2609242e5858d20d9144e7fc8ff50daa144a2e5c587049112fe82a904720a63acc8248fef0b960fec2c295fb1b221ffa203c4bf20ca41b47fb840707ed12fe36983f720b2418c83388a50daa12fc40846d38ffe20144058857114a41bc369906a8b97415c82390531d6641243c28c80834b013c22a841f1a7e172c34f82991b3e19c4321863b08a606942c092349103370c76f46e191023de22e5c04f06ba0f1469f82990972367c6d08455083e013c338801f04e216040d2c5cb19ed02be177902880a702d4370404f88aa106c20f847500d60d9450b8d6d1ad640e4758903b2086361c1fd80370012011c02780531012020c3b880411df202cc057820b034a33726f4cefd05f640e26eecf6d293e) (ReplayFast.packedGroup 6 0xeda648c8c11d1213746324afda26212e2550d11b293e3f6a13dcc9104f529e6abf8b2494e73a040788ed2879b0f348f64a4394862a84ad68a78946f3d047a18a97146e29ec539490b9b46527c4858e4a94272bf45098e5c9c9b27d41564c258552382a4dac9b516c60e5c5a24b4396860e546124c5f9cfa527c7264c5b98b6317a7a7c9b310c114be107852e9e932edc5d9850d164931a61aa8c689e8f4054a4f8f5e9e872a7c53781e114ed3d065108a2f144607845184ad389ae13745694f2da3d20aca341d49f0d053c9672c949f1c753c8e26d922693831d0c4e04f21817a032c0134eeb9dd6527c79a4f1f806200ec71645e18012178278ec237049e0aa44794d0984de0d64a3440c78276342205cc0b9018e009a78dc2eb015e3da278ac38f16313aae0788eaa9e27527c0bb4f11a93e41621f8c3f11f013c2e74c949f1d693c26a418e549e0b0d94781c24b04dd366e6cd93de91f350044fb835e85a723e41694f018d46098277cc26f06c93bd62cf84249ddf57241374ee9923a0aba76ec2af1a420ab438d871513ea047c7a34edb93ea0ac2762d46908493ace7bd949f20c50b4e69082ad03f60b4c4fa4b4787423aca4a8c3ff23d924ee1cb838f1275073e0e78b4712a129f623b847d14f93afe8a68eb9a37612d2759c397163123ae47587b08c5718ac2594c2d88f630b257ecf33293e3ba2412c82508f62bf2589cb130a1a2aca758c5df10e53abe5648ac30a0e2b12749ce01293e39a251ec477147939c638f84d086070c041818f3c9cdb161c27c4e699f4a422c17890e69cbb4374a4f8fa69cab340419d4e25907e574270ecfab293e438270bd1a12a85382638587130e360dca700c2e906062d86a4f90a28a0b0efc2824b4396c20e5c5a14b53896e46ec0824a41948211ec5a9471f8e261c6c38f83729bfb2f741a78ace9bf74c545c74def8e760fe26eccff1040e41623efc09d0fbd1c8608f87209b8751fc14d4db196fa0d045624dad972a0e745da4da39cf603c47684d958606432a6c9ca4d14aa493452c4d91949a28cc1cf8a589b0f527c7d04c3b9876361c5794c3b869e0d2c61d4d87869a2c3a6c2cb83072e2e626bdc20b145935b610c820f1435316e2858c5a9ad700c401e8e3e845714341154b07960e2c4426b8b12923318f448c4d6990de20da6b2cf8705ce3efa6b1cd6305fa0b9c71e4d639cd20b8c7294d4ba0fa3e5417890ca9a6b271414983869a570a242b2446388c60392693c0cb0089342609c8e0a99bb2ecc1a68b949973007466e48e1a41a32e44704d079f26527c85b4cff89021142556c71708452a568a08a95155a415a470d03f11c23c0a208ce29082240f219cc91f0671339650e8a5706a22932456c09b1159337600d81a1104d332648f8334997305ac0b38e2e994f15f42dc4c9ba1a630a62e485cd0a492efe9df80789193201433b88c896f3317c26d8c569573084ca3b4567a3da035494043438ace2b1c1a18ab88acf0d3c2b3483796f220da5bfc4812d1101e63d895a300f12a662858a988b3b467c3d884cd099e1674ad14b4d8bbe4a22578c2e71ed123de47b8f92955b0bf47b64a95a28240da1f0c74507c12a3e16d91bb267d29c6a2091bb1511293e38d93d894270c041758f88936b0e541d08c2688d7384423549af976611f452b42018d261c7410049a58ef64732495d58f286d2296142891e90cf219c54f847b189d219e23b847d151d1dae8908fb68c473af41788ed28c2344b417890a089833b7475f8ea888af1a6431190d2878b444c190c2f121310bb689382f1213909de2ef85dd165d0806362890e83b71aa469341c983920c0c17490a283933efc1768f86820b329c43341039a6e3eb205bc5eb21dd01ee57884d715e901662078200806700cc0628059006600fc308808280b3016401980a9199101660198059018a007a02cc03300b202dc08281030a4601ea05bc059006600fc1e2808280b300cc06281db0066072420f841d007e34fc041805900b6015c19080b70d221a542b096b304ee14dc9d183df0526496c22b863b0afa35342154457910e376477442779a7e00cc01f808300b601640e486950ac25acc02b857d2c8e35949a682ad04ee18e45bc82930e4603342e54321806600fc041805b00b234fc0e481db083e107405b85ab0d2a1584b598aad0d161a4413884c10b8e370422b40b7806600fc69f81c903b615f405b841f083a2d44147885b0642191c97b80cd04525414289c6b72d9d0c860e48033083e00fc69f876b2a0a545425a4277806600fc140925a816f02dc67f41db806600fc0ed810501060f1425c424588fa20920edc033007e076c538807b0ed613ac25c407b80f636220edc1f502060c820e4c1c9018a00ca0cbc19712550726019803f0106076c0e48745274608b4019803f010607240ed874527460174210847525ba0914695805900f2015c69f84b92d6618bc00f86710c82190c31d8d4b04ee42a44da8dd90a261efe2fc8eee8a27527c281c5f91e7109de69a932519ee0fdc400875128da527c7b841c9806600fc04181db0392144c13b83c5914a08b213bc1db03924cc4019803f1ac60334041805d00b2144c03c80571a7e10842458229040a1a7ca828641033e30dc1db8ddc839300cc01f8083019a08b401982770896033424581db048a08a4019803f0106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc4b24a998a1a2a62839c72d07e936d61ee8db507bd412650489f1869e27c2476c35511da331a2a7c5730a9d40062f290729f23486426a83609ea711f454b4a3b9fea28ea13dc0a904f51abea42829085971abc165936a817f395419d80bf2ac9312e155829896af2d5c71f8f9f1f2a312c7a94b5796ae527c7359523200139ce08e90489cbf39cc1788e5e9c130204acd4035806a249265ad4e705f12d2e08f8cb5278126f64de8b4a92031d141ab890091734b5445c44cd9c121332710c30121d12d8614982b0948b2d847c84a0d81e238823b6c67d0c1102ce045916b0eda221465880b3073233ba44aca0d112a291283bc6ab073249da83ac453090253aa22fc42508be109a6e1c0cd1b86114a839c6b525e137f66fe834d06962b627f9c099100d35566f896ae876b583c1da80cd05363fcc2588d552c1253ac838c48108a941beabb84dd2c5d3b6607f808f15051a263448a3f9db228fa374c97f0dd13eae39a868086070c0c7d5485590aa0ff2836c26d006534f601a8d3d2ab103b60ef80ed03713fa65578b5d09ba0d2459e4dbd9b7a19f433d8fe8a0d746eca2093709e8741ac243840d088e3d0c238506b890e1034386871b2b69418639b873117652ab65568426a0bb010c020925c9e5758c419a86210ac91ba679586e884ff170413f4d699ad2285a82bc4d32c55258615c93d112c1415614c8099050e0eda36ec72f0db923be1d888eea0a716c468f504d858654b4a8f9434a097412c5918bb5174e12847d4504ba09614342848bab09422ec2825cb1f164e128411550058852274a7fdcec314b13ca613480329d8f098c0194e978942401429a87132bad363e01791b480af015c07249479636363c5cc4599865a16620d7d3ad0bd6251a0d6c1af1d2e06b20d7cf291d8e06bc8784fab9f563e927a6c601226d3d2ea758382848f161c1234a43a93e290a748c6f90d013a3e2ba91b32bc5399e85996049bcb31b4a1884168bdb16ac2f6858895ef2bdc5924687a4861a1a6e6d063224617e48924d379b9a114a679c6b90dd13036046843493ab3d342fc8f4a939b2734139488793aa47ba41ac23500ce009a2ccc5990a411e163c2911c8b87190437744f799e63e921f9c8351a590dbe44385c282530dbca1f41039a6e379408140a38252028c27b83f2967b304459e850b181939967338e5105e23a4262bce651d1d237665d88dd19812d6662b8b5918a13d367f28f4d05de42c261cc5ef2b7924c60d98930950706cc61c821115053ea6285850d17593db67fd95dd158935ee1048d7a9df72d9c15d8a4a9def0a2414b4c39836624c457949bd937a30e2282c2110a0924864908f6f0ade419276cc021094a314a120d3bf04813a8e2db84269cd30ba477b4c2d84964eb20e4c1c91cd129f653e847d1859055e37c81569d2b3a8c76c83071d2924c610c8930815f3bec0578f6c918b3ea44625049838204f2491c9230565410e171902aa08354cc555503f9336220667b949f110130060618341167e303c60095ad18253a2e86582f120f9398e7458e6305e2392a620c5170a361474620503d8d2a495a743ce871db203c483941ef83de098216ac02105aa0a4281dc5af049e09b207ec21101f92ace03f826a8daf09b420f826a82af1ca436b40a19562503c559409d8522028404e815696c71cc43958b6289db3c3427686a0a06316dc34f502f9f3a527c862502d85c642da6cac2f51b2913ae17c950921f107de0fb84ea926f0d3c49b5003a7f20be20f2c0cd03c934d635e8d34960b1c2458241978046065a070c0e126a53fe63358ff896070e9499543c187822c0a57fc3a720051bd637a8afe919b020474242398472233223cc5dd08f1038e37c80e28d931ca43644191846a0642053c1fb014d27a62a689e88f831d143e0502984164b2a2c8c71b0b2111b6285846c91fb08d447e44eb83d213aa36cc39d0db108761f5821c960b1c54582502785fa42da57bcbaf0a122eca251c4a315ed316e403842296bb316c5af8b630a0e2d72798c2f92a3643e2520d30d22a128f6520847d147a290262ec13b0272009a62dcc5b0a1a142462e4d6d93720aecad34d0597662df41a48ac494eb09941318426907f08546b644c9907e132247bcdf10561238e15d8a74860b3e8ca4f90ca85f30c1479882f911c63b9217cc2f905ee3bca182c8f71a0a3e8c1828ee28e3f1c2c38f501b8842109c02e923ca0332d1c5c68395164d0c4e18984269e630bec17a82fd1e61405e2128427090e105a1a3c3471d11404609182d69ff757746b64ff9882613321e7c6fb079d3fde15492c49feb0af4b6b47b59c221ed2612c24d18493fbe1268e0a9fdb382c1304fe1a0923fbc826870720513f4609088ca91ff14c447f85329f7f0dec1db49c59a420ab40fa89c49f630e8c16a4f5f823604e47af4f119e223dc27d5cf27060e439a791ce891e4631921e2c3c51f653ea61e182d69f4f01fc4038f93850639327c7c9db057608ba7c4c21f24390b661d182d89ef74194a4f8f7c9ec73ce4177909e9ebf0d7ca8d96b49e8707b48c74081810200ca7a0cb7505762962740ca491496078452c41e394fe078a71acd2125b23932569c0f11c692a76a4f862294873a041788e60946f28dc5218a9c93b7276c8d18ad315b126d64da87e916853c261688f0894fb29f45414e7d8276) (ReplayFast.packedGroup 6 0x356442a8de0822f001408b83e70a7a332a33fd3df196514f618c8ae7187e362a002c51d0a32146c33f8499092e001429e467f8a3a146c4188755101a201420184050a72351a29ec00b0a7a19fc20244cd98a2146428b851d13e6114c21c84cd21e212d2266c4cd08a527ce8388c46899b11542408455063212c4620848b233e147428c8517180e311c4f994411072305c62784cd0a2e147422a8319096231042458519188e510460b883913e6467c603841304e224646264a159d2e1c2c50a4c419882314624584549883146428d8517188210e46284c4f8632147428b86430c8a313662681e1189d120e241831899030c6461fd4e9229a120e28e85190a36145c2589441233e31442418c3e942b1c2485748c9a336350242ad03d083e31e2422cde11aea379a30ccd59207a32221f3c61902320f9a40bd0df24b1143eb6f8dca8633143c6a283188a1f2854640850f1a5d0c6650a8c811a5e0c64287cc9f1bce376c422844b1b950c662878a150632387c68e803d102e381218cc3191a2e34bc01e88551c350c6650a8d2f0632322c694803d1192107c71143199a5e15dc18c450f9a5e15dc6408cab19520c6618c850e9a8b35140188a151a5e441c40b88551c0b112c70248558aee21526a2cd2f2bca20243d58d451a51441e6978577190232ac654885590aa143a876c0310076318a874c51d0a36145c2708843108e202c40290e8902f205cb6f4a159a5e281c50a8ae70a1e215c4028cfb1415320669790ed140e28543678c8115cd43c62508c408817147428d840aa1db147428c851709161204b768c46a1d3351c20248c98a36145c4644c818a32145cac88c80a1bf46bc6ac48c99192554a81ec51d0a365b62162c2c50d4e4eda366c8371502285a2f0d03d0dca1b32208d0d10822266c35c8e6b0bc2527c86485ff217d17867ca8fa10ae61784b4950d1883242ee4cd86b91cd603c485d8f951f2e557c7d050bba93e432485d90cb8aea41fa735ce6b293e38fa5a7cb4f2cbe47b2861c20b08d942e62d9920a9a73143469c50b7867a4be2777c63302623bca255c0270956236a666c39519992c862ba91b3227d0bce99a85a10dd903ee17980fb1de60bbc52240fb85e203ea2aec3251641058e777827282bb05740b1855ca16b051c5d347df82621eda0b8c1710fbd13360b884cc835f05c40d7459982e216624e6c171139917b60b885ec84af05c412b501182e2404204ec17101391c860b88720840305c41004cb982e232e2614c1711851048e0b881229b4305c46d041c382e2070a2e3c1710b8d115e0b88456987b05c461e437382e20dca4e8c17113a1243e0b8890e91e705c4479482782e2209a0c8c17103211f460b887d08fc305c43f0405582e201523aec1710eb9166e0b8859a8eb305c43ac462782e2189a3a9c1710ea51d360b8874c8e4b05c4392409582e2025238ec1710e391c3e0b8870e9c0705c4701462582e2189234bc1710d2d04960b881248cf305c433c458982e216222abc1710aad14960b885248a4705c4291452182e21482102c171040942ce0409268a1630af423e93e2a15f4f8425095c0a0f305c4154875c993705c411b8c9a8cbb1434107931323be1972783c2e31dff0bec7874e2f85fa3bca37bcedf1dfe3c1c71790790ded42b60b887df05211b360b886cd0dc640f27c9c0131f2539b62b78e6ca1570d44b454d3990be477442e87e51a7219727f7c3952ad13e4e0108f9280333fbc00c48cf919e34cc1b744458a1a1112843c66327c106ee16091d481eb04c428683a1210e346407a81baa14b0d5462a50a3828e1cec26c96269e4f00541678cc69a7334e498543838706073a2f3c5e704e11ed602c87b49dcb51a48cf92508f6f3b9479346bd8ae61edc3e642d592fe159414886bd05a93b96a4f8ee4a13b51c4a4a84db29210bde17a82e105ee3b8271ac2811c693f7615e93149de3142c35487f3112e486a758c04308a9036e06d8439296506361a7818c8f7f3bc43df8ede91730efc758438385020e0c0fa88b89b7b36f47ee8f9aa0f315d42b79078a0830aec069808e9e133c2490743c7843e0d721e1c5751e7902d684280b5208109ee33b803482e309ec1e183c702e1424638f8c529a77167469d508f87d24a2a0b0c16102b24882007c0ab00da003a83ad07508a93c7624093fc9e37177c1524e918de63a42376cd0d0dd9227e120889e9e134cfc8cf82da8ac7156c2b141bd8aea06f26aac2371aa935ee018849483ef07d40fb4c1586b200ca541c2a9182924c6541852712612c161078d7a8e331c6458248f784be155411a854911ee096247ccd4f11f1014e1d080529d8325fc7844c6998d209ca475c23511d536361e38f1c9a13342413949e9878e36322b1c56313d11f0611b87c09b730e3478d46eb819a36e235cce9d293e3b0206dc43901b50eb635c83ad0dd542363209654a10f26a407889909d033a0452b458b8b6a162a842c209041608345124f059e0a0d7a840c237288251fc0ce4f3f95f608e2747c10123fe0212710c6430b621a7a69ecf3f1c423f3a657c29d195e0a622e8d20b266217420dec08d2bc606f42df8d3d0a163a3a83fc04d11851bde026802f1b1e44fc46186f704221e84398944d2db53cf60b58d8e9de73bcca4f8f3ca0f70b8c522474f809a1d3ca3841cd83ea07b40e6496583f6)) (q (ReplayFast.packedGroup 6 0x474c1f283dd0e1a0a4c158870f02aa3e3c54940b181f6425487c4087a31a021c2ca806304be0cbc96281fb141e03ea043c59500662864031825f065e053418892c5231a07ec09f8a111ed638fc87c90951d3a50741588275001b3e840788fa31f06184c8448cf51f2a0fec3ff8809100604443b888850162126c43d82cd010e00340d588bf0b7a27ca50cc59500c6097c197918d1422527c7454a1180c64b140fd8a0f8b2a15f42dc90790c76282e16282b0940f07040e38204807700f478f4039807600e4ab548eba52a258456b41b185fa41ea0d6c1b12d0a06b2251cac111d6128a366c2dd0d9901ee03d82bd045d280e15e8c9c93ff033414c403f807e0a724fcca55146629645258d391a3127ce0bf81e70fd60dda4e7ccb904bd25b610c8e8e86e30e7c1b849239b8e3b8a47dc0f9298918fe34684030c7218fc6f84037806e00c401e8e269173156c09084a70342231c229489d8086148c41a489984120d3caef4605907a1812439c5490a96414a263ca33164a2a8c58f8b2716c618cc10884c690e3047ca58486d8432082c55844aba4a2019c25548579c6e38cca5e8e2c90ab3f7ca4f911e908b0a7414c83a92b05210e65d83b68fc308a43f0483182ce25b240ec02f2a4117662ec8a991536142454f481b9d563e02312c6251b49205e17d8e2e901f10fc46c480da33e20cc8d547aba8321eac7528e4b1f6e3f7c7e180f12abd1eaea4f8e7b223e368c86590fc8f333fd4b3b4797871a1d6c3cad6470edb0a0414b475b8eb62c6c1ca8b828eb70e6c78a47559c22015a364c13107361eda33fd1491df118662e485208af70084167829086630ca4198826a8adb41d414c45458b0a1db22a1c3ab29d22b7a235c43b08d514f61ac826a8a7700bc5904539a93e3dfa28ed1672ccd0b1614f80071be107be136827300b607ba03dcc3100f6136426e8c328007000c162415d8006057228dc0031171058600181608a0b000c2824519800630e228bc0032441144600186c88a1f000c3cb44e18006151226fc00319f9133600189ce8933000ca2f449780064f92075c00301d5120e001937888f3000c438446380061e620f3c00303cd10de001875a8863000c3ca442f80062272205c00310e51016001886c88071b94371852087cf274c94f8c76852b223c14a895108f10c6618c88fb1edd0c6601e80391df902be0578db91cd23b7a08bc239198d044e9288922813f027c413826e813f058c8e28205013e118a041c60d11310206413825e801b435c7ce82f12105002e41c871e800b3b542fc8ed680070014001949f1a2d00166eb8003800a000c00584191415002e00280811a4500160018081001a0014644841914710016002800b02ca100a040c00d000a002c0418165297a319a006c00d0102282a041c005001600ec28d851729ae4e02006c00d00160204a5e8a188103106c001400d883a000e001800d18fa27e40058d03083e52f46fb400d80060014005803b0a36145c0b284e1108e20141fe85731bf1002e0018dc515ce106c63c8117000a059428d85171bda2072002c0051996001418c84b115ce374c08b881d0eaa0f9c6408d8a800b0c6400284b115f2122c0018ccf19b60014878848115f10016001800515f2333c20d80050006333c57c800b08323362005c00518c643b466a8081001605ac662400b8632146428d95550ffe45b4417849907ce044c65f96b306220c9433f40058006020c2bd8405000a33ec3ff882f001a039c205842f0a32146c24c800b1185102e00184cd0a32146c4ff89f909320f9c0898a0f257258cc70b8cda801b020c67d87ff105e461c18c80050afa133402180030a3a146428d801f081627fc4fc8499092e0f9c2c9800d0226150c3068a0f03ee425421b856529d25a9c501440b800a020c001851b0a2e33ec3ff8805230e20bc423885709be19c4205842f883237ca205c51d0a32146c24c8497001a044c2a1860d086e133418c85190a2e58cc93381a30d8e14447024005810600147098a1919f61ffc41783e719023672202c005000610142058df708362862205c4050006102c20e89f88817107c202c0050006322451c841918f9100e28d851729ae33ea040c51b0a2e02042704083941600140018d230832340a040c5190a36210c423882f100a338c24b400580060014a5e8d030836282a002c3190a32146c0028a391906319c67d87ff105e12641f38113010231ba002c56d00620ff43ff882f000a0c6428c851b1416344424c83e7022633c4040d4e909065aca002c56d00620ff440487ab2a55000e04080050c32202c3ff808300062864aaa8a388007020400280030c31001604080050632100c2028e1309623362202c403000a0c6420289ff09622be2202cd590007020c266844b0005100e04180810806205c70c44038106020440b8d230106205c040857b19f643a43ff8167101636dc2058ec71aa5020e42280818102020c08b8819101a14f2041c4cd0102112c041800390161ffc201880f1036147428c80030a7610ba201d4f91c0d020e26680810896147428c851b207a10142018009000214e41fe87ff230e10c420f8c7e8103133428e851b15ce281c2b9850f007e02041fb87ff1016102c2028a11008e099c041450f95ce28e42b9955d2079045e266844b0a1e379a002c11710622034002853d95ce) (q (ReplayFast.packedGroup 6 0x8ba1a1cd57069e175a19bc0110026010c02080e70406005412c83cd0672117c14c8ff7066e5594027934d142e0d2c3ae834314990cde0088013008601040738203002a09641e683390832039c22f83370cd2010c14c82810406010400a86cd2175117e008820300860a647fb8281053a039c00a9509065e1894147873d0e8a234c0e081c713d10ce602182990502080c0738041002e0054868845f29ce54242a6833920ae377a22fc47f1ad10f3612e896b19820cccab2964684b30a642ad82851b4a09744378b508407039c0208043002e0054009826b04e6092c2db85b500d2080c14c82590ab621646d2841923561eac2468f8e84b30a7414c837f12d6253465787488407039c1f2804104e616d42db826b0496010c00982990822080c2e795ea840733044fd9565068d039e020804301ce080c25e825907ca09cc602841084b3080c25e92dd06bd080e02184bd04060a6402080e70b2e09bc14e887120ba096414e835f04de0e8c1d88711079a11d453a43cd946e0f3407886130bf2315a1e6c4c1153a17e4753432394e6527c40d8e5284b3010c25e820306be1c4414c804101ce165c137801100260a741d186af076209d41c6823d20ba0cf4096862f08a6115423a85e7084a0ffc22f8a3704b2282419183cd16be166c60743cd98f626ec6038c1123da4c2c3f6882a8647308c5ff8c17079a0c8a12cc83f04b21c943b084dd15de1c3c5724761984e1c3c60c4725968a137455442598e4a1d8426e8b3f04b22d523b0c0c3154e078455a4725ab5a1c94061945315c51c9626e80eb028a304a2f3c45508ea242c51b45978086080c073829920ba09942cb82810dea0a741c684bd067a010400b812d06be1c441d884550832162c23a87ab2bda08bc2f387e90186136462c8c1d25062d6a2f3ca091812179c306cb5f01d6308a2f3cc0918f6136c2dec0eb1835165e02182990b2e173c22945978406010c25e801312d60d7a25ec0e70b6e010c14c804101ce12f46848424897b039c020826f0406010c14082a707b60f2c14e857f0bce32321edc0170026004462e4259aa5a1f5c8f6420381ce0104021801104d609cc2ca826104b2080c08581d5180a4342101c2590082039c13980430822569c073804104e6010c208825904062284602420381ce010413985b5002209ac2ca826100860a641538d2505025074208829d04b2005416b804100860d0c4e884b1097a39f41ed813b0c1a01040218029002a004c0088455083257b4392820309ca068225ed49f05c639840788ebc8407080c07886131c9639247218e4523f212f4b7042039d523a947138ea104063a7a1a1c1b11ac603c440d82e71d35096607380410b79039e0208043002e005409680e704b24be41f28c55053a0a641c683a304ea0b5c1a187452cd2474c0f585970bae1d843e28a330dc605542588d808f8b09d43b88145104a1f1452a80eb171120965c680eb14b11f1613a8ec32b5e292c0788e6a8ee32df45c08ec316ed1d862eb8db106822e045bb8ec3162d165e23a8e2110b213b21a1cc5507ca4be41a1859708ea38a48e78e808b2f0d0c64785d71aae29e426e8a97132e2e0212cc043053a039c388836104b20a641ec83a31142417402080170022453c213842508ea165cb4a889b109d165e13a838d067a04b412b92dd0b2e24d42eb8b7b0dc61b945258ffb14a91b960758b8d170e2e2426c80f48dc72c8c58f9073164d166e0a280ea84b3039c021829d07460a64009825906fe5abc2c4836084b30044b5880e700860a741d182990e22005c0098285275a0d8434a85ab21a616c4088c8b90965039e1ae804100860044088964704b2039c085883721a22d5a088c0410086044441b90ba8223010c14c828505020a7400b87b1022239f437286e30b362462088c01500860a6414082d7106e221c0218041022205546a5949f2b491d5602180411cd61ae607886b88e43010c14c82811cfa0a722f3c2851b190df63a28ca523aa1bc41be8720870b0a241c24037806e38ac8bb8e428bc7246c2f185e68e4718ec70885248e1f03542ee850d2da118a6432942e8c273944a4f8e7e8b7b16dc13943758d560b0c1cb837489371aac45b818488c743cc87a85f9209d10060f696c084bf097caf243898f6e1c8c17d82e51f090b360cc840084bf20243b38d7a848b366caaa423588c61f1415141f98ac220da0d5c1492ccd049e00f8df10ea9048e0918f95126638fc7b589231f36049c20c8761196d049e3de8f951c7e248c01c8f9728865252091c01d2d62527c2db8afd0afa16541308923046a0bbc83e8621024e162c6a78d331a1a150c0fc40b1848a2092043c2670065013e0f5808704ce07ec0588123231a07cc19789cd05ae0b6c31482810712104484a81fb03d60cbc02789de8163021c13380b1231a10420aac111192e03c475d82f11d39044672f8e3e8163463408880fb023602c2088d18d022200542ca81eb03f607cc01088fd02aa474c1ee870d16c1055604385b703e6044400a859503d607ec01088fd231a046c0d593c902a906ae2be81fb1a4a156c2ca8235123104460438063231a07ec0f581f3046a16dc6c480b92c66248c668811102aa16dc2be93550c7a34946488a9282ab499c69a81cf076e1c8a088d18d010e08d403180b92c6633444918d890b6e07ec0f581f30b2a) (ReplayFast.packedGroup 6 0x33ac50e81e90e1200a414a87f50ff220f43f792b714a62854280963714a10fce2148a4d1466083452c842b14aa10e42868a53149a28cc52c8d910d524adc428884b0ff622bc95385ff0db90f6e5d18dfb16390a8e45d92e305450f36451847886c7454c1b18c2a83f307e450b43918e2613f2124c2491ca90e160108fd0815f02bc11f889486ff0a5c0e58298868710f467f4339aa8a3d2a028c3a100a10cde2a88872866b11f4820432b8cce158a191c6c107090c5e2a18d4e807b00f440e42b980423c9a14ac213215507de02181f684af00547af40538346014a11bc3af1f2108961f5874e840717d428c41b183623a2a0eace2109d906b63348ec081db08dc12b40db85ce0bfc77040c19de6291417280fa805300a45d992dd172e030415c8b732c8200a42478bb2818300a45d9825d08ea00a45d992ff00522ecc97b80ec8053030459280db176e00a45c59283040500a606080db01da0e8c4bc897d0182149c06d8f49035a2dcc466802914ad06b606d80c1261a03b206dc527119a26bc1128b9701b6075406083ab035a552457b8b2507364a520d6c22501b623340ea8527135e295c1d580c1164a25f44bc8b73029204548fe8af7255a51043778659089612c40d64225a7ea036a0eaca412c81036e5c580c1164a149c83080db172e522c4d796cf0d6e0e545d781d507f1036e0608b2507220a5452b8ac70792149c830820f12f6285c1b281d5214613bc4918ba915ee08b425086b701b6236c5d0800d08ee1774112429588fa0af495087f90fee20a408a8481057a0a545d043158c521faa112cb970fb6168c70440c1862a2e5c0608747076a2edc293897b044a4a549f18507175e0654563803306ca2b04470801308810c563a383b5176e0ebc4668a57043209645b980cd0dd62ebc14d942f04ea2412060c0c1119a454412cd3a30e1a4be406f80c703c903065cb964105722dcc01980c0844b2e5c1ce8bb681db09645db8b2501da089412c40edac8203b412ec48b022903b65cb93150ff21e44563839f041a089452b847b17423d0c8b08ba9175e051c28580ed0b7509665928b97176e2eccb658203919a295a0eacac702622c920d7c22d00263cfa0aac3af0bad042e317872b0b4614643248698814708c40f34029829247f200bc5c90b9a1622009c0430082005c009815500520a6421281af021616ac2d884b320ea114c83895890b9e028c463410b8846109414c84b320ea114c2459589094e173c2c58ac08053055402084b1008600340148017002a0a646cf810b20e906be02080430f55054631d8c9a82170a6421284e50342173c6df84250afa0a7408585e12482495c4cd83b11ad1042e212842328320544a4f810b20b240ac82f90d10e0e09947f841519ede3dfc2b98150834315f446c94ad0b5607f20aac04308aa010c0aa84b1002a367c14c800d0052106483a84e512423dec0a88f6f2056417c1f9889082ab010c14c8155001a0104014801700223ac42299071109e122c20c85cf105a43bc2a485810966506413784a31ef619c49b188df1edd055602184b3094215b20a8c3fd293e1ffc7b48d311eed044618a81b115e23e02085d49f2085039e52582bd1705003600b80130022317400640bf86560a9c102400d82a2010c14c829d001a039c08883590cca0d5c02080170026234c421837f062e591c0858489017e17b4a8641518222005c09ac92d2119044600680e70082010c00b8013026a05441aa8f03049630b42d785b50dea0a642b2828107b6234c48c811082a300341b2800d0086039c09a804102a21c6c196866f0cda3cb42118425091605520a8c00d00860a741eb8711026a0a6414080e7002a004c0a887150e3207540d781a109f6114a0eac1fb12a906be159832b040905460068043053a039c1ec8135053206bc290859908aa122c23a800d20ba010c38880e7114204d414c8281067a010400a8013002204b40aa81511b3e31b4907415588324efc56087aa82a30a6413a829d071a15fc2eb8f6d1aae3554b068ac1098e27e419186e50c66051c5d54135801a010c009829d05320dfc0a8813520ba591c4b583d90c3104d60208e85001a010c14e801305320dfc0a880690a421c9c42280e706aa005409a8041025a02d40aa8ef904a6010c14c80e70082004472b936f20e905561aa8c651d120cf42d1826518da489c791949682a3010c006829901ce010419686690cda054413785b5246a114a0a8c04320ba0a6414e96471b76114a09acda50ab63302006c043026a003422a41358086039c02080150aaa19b46d283350b2a3bd2006c47500860a6413a829d0406039c0208015002600440aa800d294a36941bc855b079a04d497c8c5507ca1a6c0ea8f6d068658347358ac10d7227e209ac155001a0044021804101ce080c09a8299053a285c4069017158230aa09ac043002a0a6414e94a50d3d00360aa80430532080c0738017001a19940a8828504e21a7a006c2590406285c0aa82590082080c3aa8043053209d40738311002e00447358b5704ba0a1439089190afe352c09a89fb293e04fc006425981ce46ac23a8043053209d414e820325f231541f283a323aa2b041a18c2a82ab11d4021829904ea0a7410180e7008200540098011101a09641e6828106723fdc22f833706fa4be462a81d507ca329c1a18c2b02aa)))) (q (q (ReplayFast.packedGroup 6 0x159414882d50c422784b19831c8493053405781ad00460a745509419089615f434a861704ca16bc20c88cd047e0d5423a897f067a18bc2d19369261a159430f861d03421de42ec8aaf16ba0c74837812d0c3108fe23a809912fe0cf4317927506be4efc06594191a0218149b485650c4227da0d6c8cd029a16bc1348023015e185c2be8297035a48d422641ada832403c4bf861f0c3a188431e8e7718ea03e4116800d1542236c2ec414d8d2a0d9434a805524ad03169d68416815f1a54057836504ca0d7c01180c512fe0a7477b80cb035a162a062c695015e0d94132835f004625fc2be8099053a032c68088f9266a5b1c19d40af80461a5402a9267015e0264af684190656032c22a40af8d2a0154011925704ca499c30e823f25ba185c04c80c5070e07a40fa83e30e1a0acc46680b71f1e02ba062c69500464b7402a9257052e0d54132826924ce187430f940103fa08fc30b833d0c5e0a4446693ad045e053438683e303d2031420c8417045a02bc50985ff01f2184a062c8cd018905360fe862f05663cb40fa80c5884611d44da850104923f8202ac02312fe185c34a857d0e8258ec99a877927ea1bb41e096c70b5e164c2ca836106764efc0f581fb029a30f457d963320e21632011c8cd0d2a008c1d8857d03fa185c1eb85a3128a0f644e885b904d2099402a81fb2d0202de009875280ab0ec496e83550c8e186c30f940107460f5c18b838d067a18bc26880c5002a007402a8293215a312c2f580b70fa2380c55687ab08ea09246e08380849316f412487e901861364a814249941204c46494055818a007401080150762191c30d861f09a24b741aa861d03fa0e8c1eb838d067a18bc14c80a92d0204b40fb875311b6033c02a842308ea120407282490b7a215455085fd16ba2abc837851929b62cf22dec5bd107e1fa40618b5d09b25b245ad8c591a7230722dec22f1412302428c860d18121cc463d944d0b7918665ae8b3d0e6231eca2689bb1835092619e94191d6608bc5ae8aaf042203fc3f4873128ea1ddc34040c587ae03141248f21053109261498171004e004c02240c5876208b4b4040238d2a15f418b861706be3ca41b2826518da18641498023017a0314065801f049239542258629123e0074b74950480470d7c18b829315f6004c84a822d0046395412486299afe112c21146198d2a0d942d782651e520d7c2be83170c2e5a7414c861915f6004c72a84530c3648d230cd69d0d2a15f430c8d371a4e1bd47c9891f1ca91866b4e80450c8e415430d8e548c2f15f434a83b50c8e187c25a8695076a15f43238a91019a41d41bf460591823a245a492268bdb569c23e90488bd304c463d45e7951a28f40588131069e248a2f0ccc9180900e601c8ee68b9b591c08a45c99c660bbc73045bb8b760ed425980132cf916ee2dd96b7018116ee1d586ee8b370ea498e41b593c6482a074c0e903690f861ad83e0856b086415a45978b6e0d6c45445638de61bec305440388060eda183d5791d2a0c1c5694551946629542868a588a570e843ef4519960a20fc50245178ad216a2234c47b239903ee65080fa80ab0154234841689fb087c9af44fb8e6a0d349a444f3916a13be3c887ef1ab64dfc95b44ed8bca134c2f482708993084c7128cac800b3a0c0788004898f197c31642558022006c12a8c98897b1e6451d44a38bba1cdc9e6448fa6ea22949b944898d3a4dca168c55b05a20a4223cc6bb0d7e42e2238c3a32d6d117e7f5949f225910b61568a4f055d0f6e503822c87ab0c443d843a7874e25da14ac2150a56477c666414f8f6a353207dc14f18b5036e9d39228818303ec06082fd01b5001e14f80071c1a100a13cc34f005106e6066827881c311d414a853708564e0c0708bad08fa294a070c475052a14dc2159361003e0f54591894b0302038409a96cf076211349fa86ef266a00a483086a50d662e2432283bb00b2353478e80cf03f62dc48f285df174e193c6ea851681c311d49b082950a6e0f54591894b14aa10ac00f8bb50e564d8429b8b2327062ed47d4818118d60f6c228846f01c202a405e80cb16e206e42368027077e034c3c4862f085a10dc480923118122b121edc18108524adc428879327ae2b121eac475052a14dc215936108fa28cc28483d514b20f6c2288429256e21443c983a108e628721edd361146614241ea8a590a6e252c39b80bd019602a43548181003e0e842369297285218cc3c480291096185c50e842909b2038448a8a5087ab0ec49fa8a4b072a387214ac47526c2007c1ea8a33149a0a5439c92f708aa04d42158a55015200a49c1834d23ae294a1eac47507aa10a422643d588fa11d49b0801f07b610ac5ca8b230e72085c15e9383175a060422683f3176a115409a8cdd015200a41ea96910fea1fe409688a30fde12d425c84930c5e18f432284f31d22016421cc5a308410fce7ee8e31256d0f6e23d847526c2007c9d092e725ee33ac22a844d03d207b438587090e1a00a405480bd01960f6c1f9843907fe28fc22f84712ba22eac58f8a03172111c641d8841109a1fec2488b1b256e2e6222fd34d150d10e62388d7708410fce5618b93173a12447a184710fea18145d243db88ea33ac014847b22c2285428088e5157e0f6c5cd849309910a5623a93611466293452c8d91272a10a41f993a125ce) (ReplayFast.packedGroup 6 0x1c66466913a84532334114470f919a297237dc8cd11a91bce46688d0804f0c2401346e9919a2942372c8cd148d1b764668a488db3233451946d1919a2932366c8cd14ed1b064668a4a8d7f233451145658612159235ec8cd14c91aee4668a348d73233452d46af919a29aa34ec8cd14bd1a6e4668a668d2b23345304681919a289a334c8cd146118e64668a548c6f233450e462d919a298a314c8cd143d18664668a688c2f2334516460d919a28a2302c8cd144117f64668a2e8bd7233452c45e1919a29b22dec8cd143516e64668a24878f2334529422b919a28aa0b4c169176208ac5d6438187022a5219dc3bb06750da648983c706d1164e29290e5297a3eba2c6ce41293e39d206dd57710c6459406d4571889a22b422a45578ade15a47d7454193ba4c4229fc0670ed114ce0b5854e8a4b3eb4a4f90e28a0332d417544f9a93e0042274cd0b022912560ca9087088207ac97d4235877e08d21c4c0ad0baa462217bd2a323990bae1c482f712460c041758f828817160430443ef986a0cfc60543eb91ba0a641438dea87ab05040a18756879f0a0488790da878b56dc4f543c387620a5a1a9c2c3067e0e3c93e9460867705fc0f34321aaee217c44b886111460d3c26e83970c66271c2fc906e81d704c41ca80ea85bb194420542d18a4a329a102c205140e3efc19d41cf876e073c3db4269959e04c45964243875633ca0ecc6d9073a0f3a0bcc4dd185505a627295f70456142459341078af63692038cb07283e2de2033c5bf0b0a0fac2b4879f009a0fac8c3874b07de05e421a400980e2002443d402d9bea236a00fc2d11a560b72008c50109d2443408a81071a1639e4016829f0b2600446538fb3222644cc017913f00521e8433d916d217e007c803804b1892090a00fc50109d2443408385930022329c8898fb3005219ec85f91e706410046016801102d24eb2008c6710a0213a4016928d003e004438b8067002605a47c986f50656434a0b4c5010ce23ecc08384e902d242fc01191e7078905a608a84e9020e342c73c91110aea00bc89f87a70fc61ea43b2910d02d605a424a82bd200e0f541a94067897613a48869111022a342c73c8f3302ca3ecc2ba81d90f5221242714011808e1404274910d222204546858e790022444c01190bf07863eca008c11509d2041c6858e7900ce00b4008801d1c9a14042d88e35008e444431785711f66230c0788ecd0526033486e82d50dd230da11dc0130471041e13484e90a0200b420e8e79022a041c85f802322663ecc65e87a90eca099437a8f93200e4a3400f858b047644341958165001a3cca134c02d053e140408390bf04ca401c01191331f660454274841d1cf200bc02584f90a7e32f43d28885222644442c98949118603c4766829322fe4372016c115251a00b41349647020f3ecc083850084d33ecc01682fd05f60bd417191131e6643749729098805b44347d98115217e140401191330a6609a473c8265200e444c94685b72a4600b46488e8925d218cc53f402da17e140429982691cf23ecc08a8023226632f43d4876504ca401c025802d1e66548c0788ecd019a004c2db87a1105e4a3429b8f8f2a32546c25d84a5213251ac8854533a17e1404011913322263ecc274928d022a342cacc8e79200e00bc65e804b0f4e222c299910d02ca548c0788ecd019a591c29b82bb295213e458a84dd0a8256bc31b45339f6604542808023226613a46858e792b3254948034501a1260452274c423006613a485f84211f66041e17a82fd05c6437488990990afa150c08344e9884609a42104169a98a05ac886415d82d20572262c9d3279647f2261d0cd1af9100629884010a65129e2fc8114893b14c4299870b2cd912361ce8ac888c3034c15d9020885f3a9c75485f91d310b5e16f933f05ad105e8a188e317910da61b48fa0878f0bec1718f1687830a044cf42d591ae031616a80c506ae2d4a062c8d705aa2bf4a8c868f06ae0d6c062874508a6171c1e083c703720744240954487831d1446b868f05aa2bf4a8c84530b8e12cc4bf8afb08ae434c253846085ab008c46b40c591ae0d5c1ad87450066494c14e8297013208b4b1980172d6248c42d585b10846031416a4381897e0b1c088436b862e4d446a7431d86d60aba148c29115560cfc553429186960d0459d41898312107c20c87aa8313033401181891b5230ac148949f05f63cd2148c00d293e546c21941899ef2107c0c484191c963f0c7db8fdf009a00c42b9844b29463f2c15d86bd02a23d9a0c4c02318560a4420f8419004615f4920831d0c8e353c30f93c50da2392c68a8fc31fbe3edc7c58fd9006201342b994a3046604641fe80f701de423c3ff882f28d634b426184c5031210c47ed84e90be217f4217431d98aa5064602824b1bfa0aec2468a848523008c36b8023142e315492b4065940e019462e42499a9e50042f0423f951a02c41a484dd180e11ec53741ad8a6214cc38594dc8343177c069847d12d9053e32381cf0c3a0e1a0a6c639058a155a057c481029d01567d58ce91959008e02a848b00aa15f434a8023093a48244bf85330a6207ac39f88f880ab15f434a8617004602bc14e814d04ca16bc0d68419119a08fc04c829712fe032c2258aa100aa159442d82910c3e187412481a10ef2146455740558d2a0154a00429192fe)) (q (ReplayFast.packedGroup 6 0x59473785f9106101960408641063e083431d8643058a0aa4006819101ce0e5c68383b7125e031c00d8064855300cc031842480bf4cc4350805f050a1eaa106c063241507e62e583b7044507d623a93fd0855064686d8281045a3b6c0cd811f0715020634f806380c61bd4040874523a607b4159858f04e2134a040c0630dea02042c7827109a602063ef808100c60abc1598275050207ec2b081f90eb6039c1e9820d01d60af4b01414da0220aac313408181020ed418f8063079e1bd426982af056609d40fa81ed03f627a441b8c2b0b621fb43d5943d11b2039c0a695f113cd05361a982bd0db902060a8806309da0aba031c4cf00c61d148e981eb03da020483c82a9052605340c8801d0c4a03020c8c06301020aa42ca96b10b621f020a6c37d07b65ac2040c0630e8a474c0f684ed0561018e0319079053203342be85950d16053426783b7036a13b4168406380c60a64040800d017a064400e84d31db506462ca82ad2d6208ec21a408180c60a642dd80bd0b2a133c03189ff01820a641db837b010207b426982b08103030404080cb1b9d018e14287ed099e0a4c15382a9050a0a0c2ca854d0ff6234c031967b0181018e0068a07038e018c0c844cf85aa1e5404c829720f213ac17c90f92006197c0068255047110d63328964886343ec31c43d38db20af458d43d1876a2dd2111c5250bf216342ab8faf197a1ea43dd88e71f5d083636c86d10dba05fc39c820d07a20b0c11142ad855a0ac447b871b022d013606683d3009a02167f285f91fc5013620c8aa11fca3ee47e2804d0a9e14cc0b28f9d010a3bb21e9d49f1b9a449420c8575154243fc0268d8f1e7a05948628f37010b008c4e5406180d60f4c94a93e30ff21fdc3bd8829111e01842ee8431010a15442d180cd08a64a6c212406180c22c7455f84dd09b200a41848b9a88634c3c94f89d286df023428388c908690bde17b86d916462c7458d873725490bde1b78b990bd62e8c17b92a886df0dbc3688b8f172a0354286902086df4aa41b887f9173e269431c42418502271206ec41d006612e4011836f0afa03742db836a81bb12e4011836f006609042db802306de04542be8d4f062e4bdc03d8d3c812b047ca8c404f8eba16d42db84310eba4dcc2da85b701ba241c615807b099e134412682670246013c20880b904520254065802689a33e4c6908ab30655133e2da80131dba0934133804f08220dfc11480952262009a06ec75d26e616d42db8907185601ec26881fb01ba248c267861f1a42099c735816515e60af430b44cf924630ac93f84cf083210747358165016232da268cd25055a0ac42ad861f009e1c3444540dd8eba4dcc8a68013025a16dc4838c2b00f649fc2d785b503ea07ec06e89f510ce0cac1c281210b16348420c841d09a208f42088591052e0dfc054843f071a32dc46387251092180c058834517fa5a42218c2650532032c169835e85e70efc06984308043004c7058021022d00f61538d24807758ec1794039807600f401c491385d23c3a131c2631f4d23363b084bd03c63bbc3aa44959ae2527c6734309861212522e6c8cd0b990536184814c80cb0c24032402d861200b200fc309003d07fe46681fe847f233411f424986120922344c3090d11179e46685e6882f233420b407b919a01ea2f6c8cd0bd913b618484ec8a33233428c41b5861206d207dc30901f515464668550826b0c2409a4479861211e21c2c3090709038646680e0891f0c2424740e7919a039a235c30908d5178e18485e28e470c24391490b919a57ba093c8cd024d176646685d88fc323343f0463f861218fa3cbc8cd0f2d1e564668794901f0c2440740b9861202e2255c3090955027e466809e85e70c24179400b8612002a057c309015d02d646680b48b170c242c548fd919a4212376c3090dd923e618489f691e70c24848419b8612066a472c8cd1ab912f646684bc863f233418f48e3919a3b6246ec3091ca9236e46689ec80af233402b48d9919a24c246ac8cd1df523464668c9091970c2462e48c7919a29f20eac30903a90676184819c91870c2446d48c1919a406a45fc8cd1ad922e64668f22916f23347b64347919a0d1a0f1c8cd03c522b64668a36915323347c748a5919a524a44dc8cd1e81225646694a881632334058488b861239c243dc30916811c7e184871e90e70c244e045cb919a172a438c8cd1b2520fe466883e80b30c2402c486f86122462433c309124d216e4668d9090b323346724851919a219a029c8cd00a5213618488ca88af0c2422b4849919a28f22c8c3090b21210e4668d3e90830c246a1483b8612314a415c309194520964669150814f0c24053437386120dca117c8cd045d20764668a0090370c2448f442b919a10aa406c30911b11fee18488f28fdb0c24869475986121d623a6c8cd0e991f8e46696408fbf23349a647d78612347a3e8c3091a3516ce18485b284e30c2413847c5861227f20d9c8cd03651ed61848df48dfb233437e47ab86123c323d3c8cd2c8d1e6646692ce8f1b23343c64793919a51ea3bcc8cd15091dde46693f08ed323349134761919a31923aec8cd11811d5e1848e5a8eab2334744474f8612383a39fc8cd2bb91cd646695a68e4f0c246ff444186121102392c8cd151919e618486788e430c2468041538612054a072c8cd01c9) (q (ReplayFast.packedGroup 6 0xdee1a588bc8293052429641c38386114a1a9c71f0959068615d81a086730d44264432995120ce200ac01507090abe2a582ae8557152c155432780421f8a034c06900bd0c961cf8ef0860f104413940038caa000a007c06f001d0b761cc849a85a30e6428f42cd871a0e0a159c81b1e550abe2ad846a855b15f439142ab8aa6203a0a6c299029a0faa154c24b0a790a3e1de82dc811f11f428e808e8507357c366425583c618cc3aa42059d963ab475e87071d9d07fe23e83b32ccd07e6a61879283eb3a647be8f6f1ba23dc20c8c1691d6506360ff834b0682178205fc09904750246a4f8f38809b0074427400580be00840268281000a0a4c80c809124ae399c292844b0bf2064487b409181220034a8d409180be01341409019000a0a4c0108f2f0bf2063429240058122017c0268281004202fc0029257051e542407080dd060e3a1a002c04d017e017c00281f50bfe180407c8d0b1d19001602680bf012200cc0024091809a017c1408021012206368d39257051e542425b4091809a02fc0198090817f017c14082750c721b642f583c50d810246026847500be0a040fc9019031a06bc04885d7004200a41a7892302622c9c59183211631024605f805f009a0a040d7827508ea4064160802100520cf41eb83d9029a0c9419483270bae4eb41028d27004e20ac12a8283273e0242141cb892c7a2c62048c02100520eec190897112ea2e7c5d385dd012109565938d6f1769081600e89b71b490636292858d0bf203c4764404d853206342258191009a021420f8c5e810b3734a4f8084832305a420382cc831b017c93f842b004200440c69257031f527cab7418d80be49fc2158011004200a4899818d293e3f547b283f7100622143198cee831b10ac6d741738bf2149205fd38900bf017c3d39209112a229405f8747031d02fe02f87a7241222540108825114a137405f82bb20c206340b9833d0db204c407083f50dd23d14010817306c20034106951b09fd063602f87a724120084412818d02e6008c2d1833d017e0d8444a9061114a22dc15d84dd0db2265c09885eb292e2bfc68986e8831b017c9d44173817e0aec02f802100521e9c1e4920925f205cc44a86d914f622920b9c5eb18aa1b4205fc021005202fc5b887a70dca11f4452834f09ba55dc430885f0f0647740c78b15031a03d40b9889b01e227847f788d4831f0084014805f076a226c19084fd11a9063605f8b710dca017c01080290f4e229426e8b15035e03d4098889b0f6e0e549fa88d4817f017c90487a6816f18cc45388b51d22486a031c7290c9e136c1e6818c80bf018c3d383af00bd0206825919e80cb0824105863680c7008401487a70762226c4528a7b25ba2252010c0210f4e1d144528063026208240328c5507be0f9444d83a3112a1cac46a850d138617fcad6406580421e9c452806302620cf41ab88e500ca18bc040838d07620e8c44d904d11a90206040806500422294031852b0c82226a040c065004600843d388a500c604c426a800d096208b4040829d052e190490480a92102226c44a95af02d23d32032c0210f4e22941ab88e500c61354032800d027a546c08e808105aa482444a85c31af2226c1c3850d21b22352040c0210f4e1354006813d246222941ab88e5028a0cf4031820907ae0e8c05b88d5019e0b0c075817f12d21ba2032c0210f4e22941ab88e5028a0cf403184d500ca0ec41d1889b11aa03ac86c92dd0aa1019601088a500c604c429587b711360e5412188d480c700843d384d500bf2c5415d86d88043020402f802100c6019448d84b9001a033414e835d038e063c242406580420204031805f00ca0a0c1da868f03220034066829d06ba39cc0e38721125e02fc102419180be12e2032c37f0971017e031808100be0ea43ca405f81020084349802300c60ed418f833d019a0a64a1d8033084e120423a87df06ba114c83a80650862017c39583f509b204b4b6390a880cb467c8d384f50b3231b2031c0810042018c03288d30c7e0a72031c0810f2e02040108065032218fc14983b7004218fc34686930046018c321863b123a3ba4505890f237e07b42ae853502d227520c8c02100ca008c29280e78bf2164a032c4b900c70834010803301ce109403180650b3e03b469d40658102008401980e700c61e5c346891d055e0a04201822280c71094040891b03220194545873d00c60aba0c8c91b1af2109404093ad24fe1ec4140895f03f1039e0108023018b0034b3f408180420d5c0408023018a039c38a85e5032212dc0068b4b098e1fb20c8c4d503220836006967c832300840408113804612e2073c74500420d5c04080230d1e162406283d7261a13542d585b10f6a273c37a84570042020401184b2810300841ab8745261a00cc21287b10dea4eb4032868d01022474290871d056623bcb1a86c4810324740198425084e11d4010874506ae1ec49d680650d1a1bd498684d5067a148438e82b3055e372447786a50d8a033c0f68275071a0a4ca1688b70bae2dec22984f5096a04b43718771077a27cc5c68b8712b22e22032c6991af2246c331811280c70a040fc405f97220af43744021841a0204031864300421d14622805e8043020431d8643058a00cc03187df00ca20dc332825500421ef417d8eeb02d6215a032c7df0066018c61580651246) (ReplayFast.packedGroup 6 0x7d2032c72b09021734959846f172610a40ed4057964611f436c403b86e218e45cf84810b9a4acc2378bad08520fca001c00300360a6401d828720ea4f74403403b88a60a6483a947f27ba3e9a001c0231e223dec1e1801b0bee04542f785f5264a0cf422584b5092a227c4ec8cf72252527c3ff88031ed23d447b9880b22da22141198207237216fc3d6814b0006087200dc023003601cc02184b12a360194763818f00ae00eca0c8f111ef61b84341912880af12c400d822d00e6010c0328023031e1084225819d091612040198ec715f6190c320863b06b61f8402b81270dea38d4100403b8962006c116807300860194011818f0842112c0ce848b08ea546400a8ec7006604b4317833d037a0d5401d8085155e17645ae81190a320aec398944d261a2cc44ed8b5901ea2fc208cc119155d00ee322803a837b006c039804300ca008c0c7842109161204a8c801500663b1ca8d8afb0fc2095c1af807b00ae19b437a842d10de0a4c1668462831f008c0328ec7006601cca8c841b037a063c96e8ceb0a621c2c12b418f831e113402781c1225d063e0c7801083834eb4206840f087609c445441bd80ca106c011809f87863dec2fb811480cb01cc00d8043045a12c4011809f00ca3acc213844b037a067413781792b2e05a20dec59f047a5064a8c8afb045a010c05484750896213c0ce933f233e20eca34835f0e264b7498696cf155e2d742ec84dd167a2d0c1868ddd019e0f5c44e4065813e01cca8c811b0036010ca8d822d00460194137805f00424eb46f2836080cb0194258801b045a01cc0218023084e112c0ce8475013e546457d862f0b3e213c99f919f107651a41af871325ba4c34b67808502330cf45ae811920de13742fc88548233176459e8c7b137630844c18c1e80cb12c400d822d00e6010c01184270896067404f951915f618bc032826f0b3e213c99f919f10760d7c38992dd2d9e2abc0424065815205e45648aa300ca2b0c39583a108d900ee1d88741007501ce22a80731d8e00dc0e08de300464c94258801b040a0f0c7598f7b1e1606f47bb8f6f1ed24e0408c87ff03e220bc7b9824528d506f6a4f913f0f4220bc82f902b037a51ac82d8245897620b2102c453105a003457d813d02a6047498c856c80e70704011932508aa106c01b8073293e44fc3d0916d105e0814992913f0f4245b4a4f826f1ef639647f883bd1249081613784b100be0a6414f828120ea53a42728205213e34b488b42058bf2184ca53900a80e710bc10282450c263ef47f380731eb909162fc8fbb1eb62834727420584de00dc7bd8e3b1ea23dbc122828b2ac10706258801b0046027c7638041006601f40ad81c1040a0b4ca4f8fc70bf23f22169d1030bf24402102c2d3293e0c4c10295e30f421e142fc880b222e15e48044205840a3b42189d11f22324284383900a85a70c4c99283f7053241d4840829f05a50c4e7aa8fb51f6e1c1c7c342d38ffe45b4a5b8f5d0bf23d6a0e0c3c328323c443708d490d0647e204fc023084902767bd8f0b0b52182443f8d831edd006e09d8139019a0a741d4871106fe367c0e081c7013e1a3404e835d00360b4c465409d9b4203b4258835906263fe404e4313925e0f2a04fc0cd053a071c0e0837f0e2204e4011835f051a115422980a50eb2027a169c0a508a50ac62fb83c284471914003832d05a505e611183b1026a0d9450b82b100520c4c3ef817908610c4e11183b1026a285c01983651cd60a4c36383128563088c1d88293026a285c01983651cd61b1c189805f0e9e0ac40f6935486270f0c8098f6b0b8214ea111c0cb00664ba499a963b0dde191404c868906c60a5c1da85c306261094240925107a6017c14088ef0eb6088a1b1c5c3004649049a88c9915820d8a1e9c5c319d90cce3908332879f08a43a943cd80820334a8d8f12878714e483343bd85164f7a16cc35505b1006e00d882711b90cae06a80d3276a563c43c8ad08507112c956423f88ea179c751842a809f08fc027965c847f0cac2588ec70082013c23a88c108424e5422a807d013654640fb8239023608fc6f28283263248c4af885710ab2191a141c47508aa033442481f70152026c027842111820cf40968cd71e3215548c8944110a2191c64683a104fa3874463850d0e5e5a440bf828286570104027847509622304210939508aa01f404d87c50236047411f832b19ae3c642aa9191118611e4323432b88ea013c9ca8455118201f43e2806b016248c4392834f0766063c4cd423f8a92152c66b93190891013e0588023085616dc392804f03f30d3c615404f896211d422a842b0b6e1c949ca809b1d6202c426d84dd009e21340fc404f8162008c258847508aa10ac2db872509ba4e5404d8eb10afa107413592511dca467c19588f3050a08fc93383c3009e266a1d9ce6b077a0eca1e2c0bd20a90ef61de841f00210ef681c85ff21910ece81c90c70bf243221cfc6410d3d09fe2d686610d4108c6015806d299903ce2ef80d3077e0864ae781ff169a310c047885d10d201b403791e1240e22ec2e0808b059608c413f80f28597137c21b93df07aa1eca13fc0d302fe05ec15140b38b82022c0158075262e1d7c3b191830f3e02cc165827e85530d64125906d05510e2e3a1964a870b30bcae787010d0d0e0e38087da86fb02c442486c9118d))))) (q (q (q (ReplayFast.packedGroup 6 0x258c4b384d92cce03cc42f8b6923ba0a040fa859b163507d655e802900a211cc0fa8b9885173c7424085cc84571c0432b94fd0a2e4a22112c9052ccd08261058209012508160a082248363352c0d88d64833f0bec3db41738ba209c2074c57f0ac9035e23e93ba8127024c30b937702e5024e14585bd01ae16e41cd873901d2024c115819f0cd2081423a84ef0ff222d498a85ff27a908161cd844527760bfc6f7419f826a05ce06b85b90e7203a414585bd012608ac0c085fd0ef20e6c27d965b01520c9433492e90c2e1c1494940d781ae03a6049822b051616f4284850b0c2e4ba433440d781ae0e8c9fa866901d2482430b40e98516149c06b930d0c52177c1df83a3012608ac2de80e908ea02c408585fd0d520e84279921a82170e8c16a827d0e8a109c21085e3188a2304421840f118a12e4191827081d3024c11586a9051620fc39b85bd1ac2359c42e8493080a03a42fe82050e8a56a4942810b277503a6328864f0c0a467c30640d7a5ba185c35f828b0b7a035c3348399012608ac35895ad08ea13bc3f588b52382457490d86fd0c5e24042fe40d7851616f41d886ef072a43dc62a9051004605ca049c09305b60a2c1798669012611d41548a150c1a14dc67585b9016a1d843bc85fd0c66193c1588054812703a430b92dd051616f41798669074203a430b82a90c52177c27286f30df616e405a8761262a4b4c4b087f90fe217542e9882923c21f948b0868101ae4cb4a24842901264ab498f86bf059250d2074c28b0b7a0bcc33483a105520c4cad686bf033e0e8c9ae86c3070e1434b3792ad21d641ac22580e886270a2c2de85b90ec20dc2179d2e90c2e1adc154908d2d9e16e43b082f30ef2113c117830da13620e4ac4866b10dd0bce97482dbabb202c2154c2a90cd24ba495980b1055219a497486170d6e0a2c2de908d2d9e16e43bc839b264208bc00382b485530b6c154861722c2122c31b82f311fe1154126805b15590bce1548a150c2d0b6e23a82a90c2e0a2c2de853726ee16e416d8e39067a21643bb88ab2716463a16dc7f10fca0aa430b8475051616f416d86bf261609d49c842db85024e42154c52705524acc05842a9851616f4154837105b616e2154c2db055216e216dc28b0b7a4c34ad686be85530a2c2de83c9088a1f7c3bc818d0b6e0aa2145c22105e60a2c1da8669061a16e446c82db2a961afc18987df0b6e0aa4302865b06121832189c28b05b6088418682f3076a19a42dc839d0c2e552c35f92b30d021774058873725424f8c3fc87f11052126418496090c1a10a422c42db85160ed4334830d0b720e7411086170c521d8495087f910525764b04868101625802145c2db04560bcc11086170a0e03343a3907509aa088430b85b9073a4a54949876105161f7a186c4d505e70bcc18686eb04550c3611083b50cd2185c39b86a90a0e0c3445a960926c210a423a9446861b088430b83b50cd2141c35485fd05e6087c319915d072e487435f42f38bfa0ed433486330442185c2dc87790a8e5324306822b032b065498c81eb25f6110216dc3b50cd10b4e23a92c2859b0d3428a42cb81aa177439c82bd042e0ee43fc87f10fee1dec414888f08d21174b4d806d0b0a17542e9886b0b521a9c43b84051016194c20442b5a66a426a145c33d26e60632130c6ef0c8a1bb212cc2bb0bbe1f1c449936d1175080e1df96671886218442e8203114645ba12bc4d504b1001e0039588848b191431e8d2484670ec490081ed2d9e1bbc35986451a49037e386915501be232c0f240d18ba6081c39b879d0f361d9c40f823327da0ad406894a0846747f4431916510ba208c10c80ad198647b4a4a8468843b0ea43b642078b4a176c3bf420584fa0082005c0d50e6e131494f82b4800f001c322800a8403063c73541f5871a170a0f8cb7f088e0cdc3ab41db817a0d0a0e2c3b10b8507062ef82bb0a1a533a04ec09f07620ebc1d183e5013a25cc836824b115244ba04ec18f0bda4b5c0c781150786106c20f81c1264a0714a0c8f111ef6161433e809c838b112c759941903323fa20e0c6d7083e01f403f88070c2a030c0fe8261184a4df20dfcc01117d013e23a869f0c7638846758421009e016602c844c837b11343e28454818712fc34f818f037a36f4aca87bf02ce030c2fe82bb15b106f640b818e833b17e422f418f80d60ecca4f818f037a107c0ce8f9e837b3e640c785ff1ed506762fc8f6a831f01ac6c383b2829719c41a78a08824f004484990650177180415840a5814a210202ec34f22dd016e27c84e900b60374210405b80223f542b98fcf00ba0ff43ff880b00b602ec7e9405b80b610740198fc104ce12c47ac85791f9901760938fd3083a017401941278b46049c210405d8062391c03e94991faa15cc05e87d100ba3f32093c03109d2391a05dc4a71fa9016e0938fd7002215dc05d8fcd00b60fb47ea805d083a3f4c2fc8f7480bb3f3c7e0842104ce052c7ac405b802202ec7e68fcf1fae15dc02d805d1eb23f040a5c4430af102ee0908dab038a06fc05d8678824f037464a8114820f005c5a840e9820e0a62059c2db22ae048a045c79102fe03a419d404988fa1cdc6b08863111e459442e87e523c221a40c0850904320efc2ef80d305e63c6c903833508c24f4ca6780490b0e022c0568569059602ca08cc0a9293e) (ReplayFast.packedGroup 6 0x354234930f23da274c0158fff06de24da06bc6c7165a3fd423e968d022a042c2408b2e81a317bc20240b7831602dcb658bdd08fa2664286820723fa21743f2885f112e0bfc5e4899504320e8453d86332bce150406b85d50d4e034426292af17a90bfe286872d0d560e6432e8ec320ee50d436d863119f1062e05b850d23fa4a0c42f91dd03162f441d18ad900a214ac5fa81af1511062e1d0850d14f6062c1d19050816f0e84286872d0a4e11f48fe928310c2217442f88651146477444b80b70626262c36d85f10bf21be437f82ff1152144217fc52705fd0c4e293863305ff22a407a8ad8816f02dc3198bd10cb22fd40288ad8816f262c9dd85f9016e2fd453d8ad4816f02dc32c8bd0816f0e8428680b726de26e206bc0d717b10bce1da8b36855b143428386bb0dd61af211fc1b509b207c431642158a1a141c55286eb15a906d623b847d0d2906465fc83a11669062e04992831599044610c82150125042e9508c770ff202a4414900508a503769c186bc8017142c005406181ba001403092dd16e103760308b710792038424585cc80c3017c06e80050dca11f4030802910f22ada06ec6e5043211f44a7895300be037458a80610052042c5ba86330a1a56b453d95e707424eec5b385d50a822dbc35392af01a213145b5410b956e037458a87370dca11f42898b6f1ac2217c8ee8509199a4fd45b340dd956e087c372847d00c200a4abb8861114609e454b8b6507a20184014964916da4874689406180c203741d78ab70372042a06ec061038a2dd406e8ab680c3017c29380050dca086439b847d026a2dd41b88b1503be0e7401980610221042e372847d00be2dbc0858005026a2dd40a8c50706f5042e5b786e50422042c5b3815103161ac439b86e508fa141c63084292b5a582458a410b874e2dd47c480dd8dca11f4108805f162a0dc42869313000a217443195ad104645945b380dd16d612040854151826a2dd2088c05f1e4902be2ee9172800f16dc01985b70042044447085b70042044425f869125ce16dc0108111097e190434885b1000e001497c83df0746508c0f6863b015e08fc2eb40078222024c10b83c90b6e008425f86410d161a442d585a302a209c431d82970532171c1c680cd076e06d41568007047e23ac08a8283155d04462db81910042044431582f28323054434586910b5609c42e386910b6e0dfc97384b10c8200842d585b1101a0642179c5b700421fb4179838105310bce61482892a120442170c489091d0b6e40d88dc85ab0a7ca3f42d38ec2078c3ae88db132e12f204ad509012a32ea164d01d293e3d82162c6af073a1a7215ac9d3173d0ac6100858d05ea0b8471e42a99f4a0b847c3426185c63982118c093057a2b720a7cd4f029d01561c1805484371d041d8826083ff0b2ca6941b3942e0d940638475000a06cca3087f910ca00a44cd95770861031e3ef891680f30a2c29380050e76086c01982310b3a128425281ff09ba00a403c8425082a566448e80c70192382a03cc59500f22efc9438419085604520ffc52707860ed40d1863715923abc561847d0baa033475b90630d5207fa118c23105170c9c26e87de846308c4add8837133508c60ca80cd06ba472483a859a844b14fc6a041ffa6ca02240468c6083eb033459641df89024d820c3c40d051503766d991ed258211a2032c41f01b9002e35490d526ae4572003c5b10fda0b149784005800a2e541108b1b000e2e4c0058005172a4ba45cc89831579001e0028b950916001c3689161171e11ec4e48005172a1b448b08b8f08f6122c0084007800a2e549748b990016122c55e80071636142c5c980e1142a2e4426d900e800f00141108b94800b149c002800700ca2e64286850716362e4c1648d8480cb001c002838d00ca0ed458d40078da247f4430883d08fa002c0038429098a2e3c55e81870515001e00396091635001e00281a3000e1d6a0c3c3ff081a2c02003c005071a001c14b4005800a4ea40028297000e2e0c13a86d108fa2c6c4a3817f00ca4e1c94c4065801619c43688509172605e4aec8453171e10a425182b50ff9001e13a800b0da20a045b4822509ba2af2002c6d108fa0864293800b12c6259c00383a907562c6c5cc86332bce143453d93bb0baa15045c986a700ca2e3c26280d100be00141e040078da2002c00380cd2c1241c42148b8f157a1374251400797061b4423e800b0ce22c6c1db928302f2114c8388429171e03542ee84c50946116c28487fd06362e4c0038b68801700a40fa943b03ea03340fa8b9500520aa41588b99064e1b44229907108522e3c00584a30a0e279c1848b928307077c0c18187011e08c40ff42a98da211f41698b9483eb1b440fa8b8305622e6458d928305522e52158c135005107d601481f505622e6439e86410dcd0ac60fa82a905620b265ca86c30da24ad495f9441171e10a425184a113cd0ac636882a9172a11f439581f509ca0c9c58d93130a1a2174431882322ca223c0328b8f098a5a6c6d991ed261e30342ea88190ea25242154d377005107d65c9802903ea4ddc5ca41f583ea2e3c2ee86d101aa11ec55e8211064e1cdc1548b1b0a1236cc81092c12a8d0aa636881f5171e11ec1938029075a2e64283800a83eb00a40fa838b172907d601481f5172207c624081f083eb1b4423e8abd064e)) (q (ReplayFast.packedGroup 6 0x2f6428392cd23824b2413a82c10852029c54040e9a806576c2d9826d04a609c407440db81ae037406d8bbb11b604ca09fc0d701ba018419e835901b62eec099c309274a2f5a097c0d701ba03ec4cc89952cce21743f281a300c204bc1ac8bbb159e060c1ba412f819a035c06e80fb13322654b33885d0fca08640d186ab00c22b3c0c1837528660ddc5dd82c104ea1994a9e8483150203540f981eb014e2f5421e872681f711f41c982bd27c50346046806108fa03ec10c80d701ba0c241cb812f01b64b7c28380d126c104be1ac897281f703ec06b80dd0ed22f5c1c9810b03be2f8207dc0d701ba13643b08acf0726042c0ef8ad081af037407d812e811b023406b412f827e018456d815102662b6456b83e506aa04ba0a8c09325ba135456b9283154904fe9748ad7038a04ca097c1e1159503ee06e80fb025e04fc0a88bfb17f21abc108806126022ce41f2817f06aa2f1c16184e101aa14dc2438be882a303ec097813f01ba01849748bf7214a0ec45e183b5052e0b0c59a82752ba60e54a138d72827f018496e878b17f104be097813380d2017406b412f838a01842cb85b706b603ec5f884d9188a30ac1a08bc682131abc5f884d92ccd03ee96e86c701f6015408489db025e25cc639412f80c20d54639410980aa4b745fb86c700c231cc1aa81f881f701841ad874504fe16dc6228f0104d9037606e8bd101f602345e7810904422caa084c70f041603745e880fb011a2f3c5e98731159a0d3c0988633130651345e68a15179503ee06e92e900ba2f3a06ed377026a2f4c3878bcf08fa03745e484172d960e7485892951656141c5e683091796136456640dd80c20d6c06e914b165503765e780dd0e1e11f410c872b1326263c0d1850d219e218442f878323ba2b349eb812f026226440ee80fb06822ee48ea81af02122f2c26c816f01ea003c1e1880907f63bf2084c59700c103ee387847d00c20fd42cb8bca81bb01841c683a107c22caa06dcbbb17922f6418a8cd281af01545fd405d80c201746fe90a51371017606b80db00ba03743998069159e1374abb8a9710c221745dd878310460ed4596826911320fd409f8bd70cde47945ea8951277d0376179873701ae2f7456c80db02620fd45f7810d03d648e410d40d781ae0ed459b83c90eaa2b6439d80db00ba04c41cd83f902162fd4aec8be681af0ed402e80db01ba0f243b092e9154a37f41cd82cd117a035c4ed850902161c2c389871b0cd6199c56a8ad1253a0dcc8ba92352579037626e83510a29036e23e805c81af4ba4990929313b6426c06b8509166e137455240d797ea137456a40d1857a12040858be2811b01540348bdf03c6017423e887915b501a602a806915b6017402a806908fa1ccc10c806109ba55dc430808d06aa26cc5e3408d89ba07e2034c73300ba0ec414b83b504ea01a4552847d0a262b546b0885d0fca02349fa8acc811b0e54966406980c20ed4852805d00d23d4c59440698a26137403090a50e66086409880691782142414a93f5177101a626e873329b618bc70a405d80aa018430c86af0e6201a402e83b50d76083c0468861214a1ae44d98092811b1cc408480b70a5d01a630c87310d3a0d3403486bb0736596c3fc886501a2135c046862c81a34c8408480b788ea03740da408d80c2023423a81b508aa181c0ed80cb01f50236abb809280d301541da86ae80bb1374049405580aa186402e869d012613741ce8c0306da17dcab3405d81261cb4156805d14f61aea02ec06102224be4049835509ba1ae47a795cc80ab018410c808d00aa11f402e821f25f20ebc1aa8bc503722fd4a17885d0fca334c90e8bd080bb149c02e89db00aa2b645ee875508fa02340ca815117e9017602a8ad917ba0d2c28a405580d2017410c847d00aa26644ca8acf09ba55dc430885d1146208c6fe89431042036c1c28c8717762f5c2d385a50e02192c94485d30f36204ca3791ed250e2f5202ac06900ba37f4319847d04321cb41dc8cad0a2a22f40ec80550fe21b2c33a80d080d30174046821908fa18cc03484dd2aee0d3c2548a9720de321c42e80db0b4e1694380864b10464a242e9806125f204541aa898d13121e6c2408813177a51bc8f64069843e018497c83551596078490e8acc80bb023423e82bd01ae218442e885f1146225c05b85f90be604cc0c587610d8e149c3a4806904aa0c840ab805d082e141c32491bf17b1062e04680d710ba218445180b70be604cc10c847d128617e442f889700c24be41d7835503722b2c5e0850702ad04ce396852700c2137433a88d109322b344ed83a522b6451c3858689001a01fc06440d788fa149c8fe96672aee085446840b7811a149c03080b709ba234497c833d06aa31c43288aca816f023436380b704aa02dc6fe8684816f18cc85b8684811b02dc59b808d040e218442f88a3112e04cc2fc80d7154a13740abc63302ae017206bc08d026617cc2d180d7040e217441188650e5a01842838b332bb22cbc4e9842908a64ab40cc80bd1656201c3559399051e2ca2099c47d0c662a941a7906e811b24fc1038863111e04cc8b2885d1096208c23e821903160f0c08a86d5154a12045978469261e47b44e9806f011a0892099c47d0e5a182c09982768317062c103c47d2aee2a920c5c47d04322174431882322ca0f0c08a8481165e) (q (ReplayFast.packedGroup 6 0x24c96e8ac508fa00941d18154804b014496e80271592024c562847d0e6e0444029821f0dd60334b048b0303a22b0c7578ae908520092029cac901262b1423e8737022224344848aa30bae14340a44051a5ba009c0288053053a009c96e805100a6114c6dd829880a7024c06580bd019a014c1d1886d0152024c15d80d300aa03fc08a8773089647847598f1b155e08f436b835506b62824589808f0fd212841c8868880ab0f0c049847508fa02c405d85fb16222ac457593831ef62abc2db8b0d05a1014e06680a901260aec069827d052e09d490387c70f861dec3f3833516222c3c558872b0c6608241d0930b01fe430c57580b1255e2c22028c3b1052e4fd428996cf0d6a522483a4027804e4b74013937700a22f74013805517ae28545ec869d159e084402992e917be538c1108b2c80ab009c02892e917be1a749bb848b04422f745968acf09b62a84807850b08f62f64aec8bd480a70144013822104d1009e01380db00a2015409a8bdf004e1a7423e8053014e0ea45968737071a09a41fc8bd900c22b3c4cc89950cb22f5c23e931310c6223c42f88970e6e14344df817b03ba2644338821909b225644d480f5067a003c818887f0c5e08ac36f915d09961754a48856280ab014c1d180d680a7009c030805300aa09f40138053053a014456780510d3a11f4054899103e9014e028805317be009c2e1805c80a7018413e802700d204ba013c05117b6035c046921d00a22f6c06b83a300c202341f1870b021a2fe40298355178609f40978297050e2b5c59a852b133a08b400989db226a009a046c05117b6035c9fa805117b6087c59a806101ae0e8c13e812f15ae014c1aa8bc317f2260c4ce8bf30cb2276a029c06100a22f6c06b8ad7074609f4097834f052e0a1c97c935107ba0f7c59a819117f207a438490370a560e1c006822d0471014605b83c901b601443ae8053044212f2029c051079202dc07480db0eba4ba40f1871928161fd4451882104aa0af439c80530191014605b80e90696084c55c87f50ff2228c3bd882900a2023497480d10d762cdc59c882116623d0c597847b23da473496094d281a30884046c051016e03a41a58ab90ff21dec06d8213166a03ec06887f910521fd406c8109011903ee34d846901f5042605b80db0d36276c9438109277d023605b808d016e03a406d812f0d36268c4d388a30696084c410846506da1c0c325864d0b4e174c3cd881328e22d3c07dc1df17c9036605b80e901b604bc34d83c911461f4c1a582130e720d7c5e18201076a19444d9834500de01b45fc8c7102ca39b4319830e81a30e74046405180a202dc07480db0d3604c41a58ab90ff220a439c80d117e60604b4880a908a641c421489d317c9034605b805101a203a406d812f10ea268c34d834b15721fe4414877b04261ce41e495d901f60cac5f2892b1252238c3c380d923d9034605b80e901b604bc43a8bed0d8e260c5f986590942467c6394051816e03a41a58ab90ff21e4497480d10c3226ac4d68bfb00a22fd48b08be708f607fa068d2e901d20e6c1a58ab90ff220a43bd821310ea034435789b117e23d0c5f4847b18ee1e1c8f691cd29a6036605580ad04090346074887513060324074834b15721fd445182130e72122c06c80d081d302dc1e480e9016a2a946fe80930ec22b6406d8cad15ae1fcc974889715b618cc4788ad50916458406c8ad0825f036c5fb40fb8d3611ecaec8be4811b0ed40468bf881d302dc06d822115ad036e02e808c819318b450a86bc816f032403085b7016e0af410b80fb0b8619c439c937717f2269c4d1839d0a4a4a9c3fc87f30fee03a43c8877b0fde20a444b888f166a03745f995d917ca11ecb4d91cd23da0b2c1c48c76819302dc07d85c3014e032406d819326ba077cb0480cd06520a6c835907481b711f415e968d0216036c2408e5c81b72cbcb658be88193036c07d85c3014e01842db866506b254f435082b9031e451c0138d072d1a04ec06440db816e03ec2e180a700c216dc19e834b2c2a482c06d86652a7a1bc415c8adb2d96451c55288cb0172074a06dc34b067e2b2a05bd3770d3603ec2e186af0792024ca0582c5016e036c35d410987fe47b45f240fb826a03ec05383a9025e1abc08486ba825f0e3409a80fb014e0ea415e847d021604542408be9165e04261c680fb2d9602dca058092816f5b2c3fc87f310ca1e443f788972626037405b40fb871a04d439c83c926ee2fe43ae869b2c3e1fe43f987910fde20a444b80e9166a03745f995d907ce2f92074c7f7111e0f249bb89a3134e1a6c3ae867103be4d8456b8be508ea0b2c05740dd8a1623d4096800a81a30af40688be315a228541a88be106725a641ff843881a30af48b08ad51e8610045f583ff0671029e06b80dd014e2f7c1c780a701ae078c5ef92a10ff2219456d81090d5e023408581f117d1029e04680a701ae037407480d125062cb2068d6cb01f603442838b33154a018426c8b310cc6503485788390b6e104c38487d681d3035c06e80610d3a1e3435d850d2b5a11d404985b7047e44bc91b40a781ba023406b80a70d3a0e4c04980db82220d2ca0587f910ca077c0da9321285e136435e83090c5903461c992de814f11f410c808d01ae037403080d12cce218442e87dd0fca212c07d80cd0f9e04bc09f80db01d2) (ReplayFast.packedGroup 6 0x18cc5a384a9126e020458f4055804e017c02a40618e8a0d5c33280070d410146030802100a2003c395800b0076001402984d500ae2c5c58c811506821aac1618481163a17749dc8b1f05ae018e815949f1ed10186028800b000a01741b092f914f10146024805300760014986802700be0184014805109ba0d846154061800a4c3401383a30092003c395800b00a600ec39f805d00c21b6449c893d00ae0524538816880c313540024049801600ec0028b2309aa0014005803b16460ebc007805d00a600a40248f8900c24be406f925280c3275c01385df17120eec0318d13174d012601d8005001608dc591402ba61a009a007c02b000a002c02e8b271f12003a015c05d00162c9c1d78004801f01740058b27000a095c6e1400b80ba002c0078b8d072a0174005800f171a05fc1dd803b0bd62ed423e87370346014c3e485eb176a11f439b873f02d257645d180d524662eac82595891072467c7fc8b8104e2137c01488692aed003e02e800b007617ac5da8981130a001498683a3004e017c0d5804913de19645d8400b8346014c01d873f000a017400586390aa2038498995ad10be1b048ee930d0746009c02f85df250a0e844c893d7011240d4870400b80a600ec002800b004200a453d805f261a00840148b8904f2260c07580691759002e070872b0346014c01d873f000a01740158067004e01bc0078061175a31ac39f89750d5201e406985df077e25c43959029015602b4005808b0f12223445781b70c164f4c8ae919702c2160c2e986730c1e21aa045c0d30bbe0efc8f0884b086e481c27881410b8a0a8a005c73f02021e3c3b98775025a212c44b800a80f3034c2ef83bf0e560e6403c81010ee61dd48f087e5093210dc44b82a50286022a030c0d3077e25d439f80611712275c03c81010ee601a421b40798732034c2ef83bf0e5601b403c87c70fd622d428d82a50117465c07140798f22079c0ac818480c3034c2ef873f074652ec13a80690469003e069803b12e225d4029873f000a06040bd817d02fe2eb45c483a3297601843e391e10ef6223407f810127a602b40d3806d001e1d2c40487a107f6578c7d2406f81a6177c0d1873f02d257645cf806900de05fc0d48b8901fe0e8c3b994bb23c20182037c0d3077e4e6c94f850480d305140a3807916f9019e029800500761cfc015872b0346017498683c3022a2e244eb8481077605fc1cc8b9f0bba035403381690d9e01a401484cd16fa01bc229842901164e6a03cd36f174d01be06a8115006600ec029873f00ba02a42258567092e06647928ddd07e20ffc0ac815d212a495c37b40698076001408a8481173e4c345c4817f0776068c029813100d2114c0cc963313b101a63a285dd0e7e10a421f939b03aa05141ab8b7c80cf4c345c4839902fe1cfc03380290262143c9c281bb16f9019e9868b890e7e04c416e402ba6261434ad6885d10c6208c425916500d2009c98683c3022a25742ea8481170a4fb46d984c523da11a401580ab00ce161443b8a7b0b5101a69898863111e459442e91e10a1a1cac2ef81c108c20cd4069920727a60a942b4858719621ee43d7875127be16a41a4865109ba080a01dd2dd000b00ec9bb806900de01742f58053000a00a41a8803b042600cc03c885b0db222cc3fc87f30f221fbc44b848b01ba58749738423078e115447f809b0e12458406584aa80d300ec02f806880f3088401d406f8076001415e806981c2097201dc053000a084c02e806900f201bc5da863916464c543fc87f70ef620a444780e1007647b423492c1015d022e9b790b480df00141a58005042651dc3fa87f90fa62194045847d0a2a47f443c84d902d2412c01484b305565104aec862f0c7609c43ad84b505ee0edc3f68581025a01bc18788df0a49022e00282130e721544070852c80f301a4002805d00420af4218828b10b221c2034c05d00d2008418f81b326c101a602e80691b5a01a402e8053011a11d4045808f09b201e449d8b86811f0014053805281170014029808d08ea01a41c6805d0116001404780a78696113a047c0050426087414b802704ea018406993ef0f8e05ac4f2408d822a01a4002805d08fa022e1ce85ea80d31d1c002805304264a9c3fc882901164f8cb0481df085201a2045c00500a6084c95387f9105204542409609085201a426c80790dd2042c5cd4069856a18e2030c2750502481c013405180a600a41a484dd103a01444ad895701e5017602992e90e7e0184002834b076a04d401483650402017431c843116461244098839b03f205e43fc8ac102be0c34045907524c101760308053000a0d2c61584dd025200a202ac6d9127a24e402b80f280a7024c0298ac508fa0154012805d15464c3455d95ad159201861d882970a2605e483a405d80aa00941da8ac9261a2aec355805d0052024c0298ac508fa04443758eaf072e150202ec05509aa0154012809300a62b1423e930d038a175a02ac00500aa0e3406385c3091901563ef80050126014c562847d27c6017409a8ac1030e015202ec053158a1f7c049847d000a4a549508ac91d5e05d401392b300ab042c55f4053a6ee4b74029802925d22b2450b863306ca4ba4822848b24ae130a029d2dd0fbd014623e8d04804b4b74013805100be2b14012890d1212024c2898ac300920ed4551402580a2)))) (q (q (ReplayFast.packedGroup 6 0x7ba071c29f10890386782802681bf058c01340dd853e4c6a06dc0090f7d006600c802681b338d401340d79f26009a06ac29f0979034614f88da819330b401340c7853e234205fd03b004d02ee14f88b881730a7c1a340b7853e078a058c29f115102be7748026815b00240d240ab923a009a053c903004d026e00487bc812b0f2c01340918dea009a047c0091ead023614f879881170a7c3b44089853e1d82040c29f0eb901e69c6802680e70024185406f80125652034d373004d019e14f80e480c300247c6405d80123e5202bc00919e90136127802680870a9c013403b850a009a01ac0091edd00be0048fa080530024187401d80123d42008c0091ee5003e125802680130024002400b853e3b12004c00b0012527c00782e92059003e007908b05ea41f2004c029001609cc00e803500120a4ca4f8009001e00a4017801104c239aa017c00f21920b8c8504011808600bc01d8575227e1e848c3804d05c640742ff80110896431485e8d5109ce12c4860404d805e15d489f87a90eca003c83e816b15c223ec84b84190021002602682e3293e00a4715800f0076010c73090a11d7a578c00487a8809b00a420840098ede1d9483e8ebd02d603c40044043801e40ac17190388077003c21940358016527c02b800f1dfe41f200ec00f293e06c2005c00f001600d400e80231d25007600781030a4a006c00e4035806a006c021803b0099010e0078029148500ee01a801b110e00bc89f87a90f7622c402180350036002c01d800f02ee221c176806120fe441420c805c80c300bc89f87a123060a4c07c80110896408c59082bb0d9e44243e69024809b527c0078610808700d400d800f0052290c01a801b00ce11540058043110e003ca4f804d01e241fc20c9104809b003c3114043a93e00ee007909f05e244aa01ac00f006a002c007949f1ec500d601189868017003c01a800b003652f40e44035806a013400d803b0792168c00780291c56019c44884250f4a31a43e5829f057e17e426080f11cc900d600780350016006c749400b801e002a01ac0290b4609bc007804d0036018452180bd00860a4c06685a3003615fc2b7800f005200bca9587a10f521e8c40587650f761d4401a9555213a441421386a32b2e12042cf884f106a112c1148153023a065c1a9874d20020eda030c04d0036003c0148a43009a168c00d8067001a00a42128e2b11221ea43dd826f001e0184a348d09108a08348cf955511721daa033c00f1e2501360268029007222443d487bb001e555467b85f91281018614c82a7184a1a5c29188d325d208a2026d49f0099015e17182ef1245013600780290b9100d600780291cc622c4890401d9c02003e002800f009a008c01a801d00523c0c3b68d32809b007402b804c801f001400e8061006a00a4135824d0496019c8a696b3001e048a033c0bf05f10186014805f84e6001201ac01d006a015e08f9519053900d601a801d00ae008c0264057803a527c02b83011dfa140c79d40578a4a37742fc90e4806b00d400e93a8806b001400e802904e600d446b805105f22a540068f3080a315f41b54035803a00a4139826b0b2a0144310896f066254f405f949f0069014600e949f1b2a409c873401d803a01448dd877c80a3001400e805100a7006c315809480a3007402881c700520cc4135953d065e08ec0b8837e80a306bc00ec005097201440118621005209bc2ae9329003a0e8c33f401d804600a413794af003a20543108f09121d014625c86210a8600a40288004806b00a401a87611bd1014602b8272806b00d47358e7b02ce38ca01ad1f12ab500a601a805100a6017c00d949f0051017e02880351d25014e01a80510017527c0054051806a01ac0288053023e006ca748201293e0bd482390e50bf21494003841f0afa0dac0de807d0f29014e01a800f00a201ac100802300a61494180809080a7014c0288035001e01ac100805f0bf2527c79d405f804600d418080e680a7527c01a8efd0602411a028c051023e0144a8c80350539014601a804da93e0c0a01ad49f009a0144029805f00363ca4763876b0c2200d401dcafd212900d601a803b05e217e4895403b948a19dc84f403580760bc4769912b006a403202fc01b1e25014ea4f804d00d608041718053214217e484f841f00bb17fc0084053a93e40aa028c051009a261c0118053293e25042fc8f6280a701346e04051809a527c029404d80a2047c84a804d00e60a6441984b2809b014408f9095009a01ac1008d9f05fa527c0ce912b083e1152028c00500a202f4403812b0969015e003926680a3015c65d96c6809b01ac026949f2832014483482fd04023b1c79483cd1fe23dec13d8eb480a30134a4f811f078653a4a528367202a014484a8eb480a315d4aac91f719610136a4f83c30aea0c6489f87a90f76015402880230c421e848b6804d000a3b1c16c835f0622049c20d8dd8809b008c83286210aea44fc3d187510ce23054a4888df0bee5acc54790590b02013408a4051a93e014202bccbb2d6d015618c83fd19bd014e0358f070765014603583b305f63bf2024c07d02b6047c05c403ba13e3af401a8ffc805301ac1d982f505c6422a007c2f5033d002e005830109ed002e48987b6800b00149d5804900a60174002803b0016003c02880610052137402b8055261a) (q (ReplayFast.packedGroup 6 0x1d407c808f0832429a001c03913b23c9402a801d19c2202402581652939000600193ab0001000e00080030e8a3114005869f24160024a1580e500210026019802a8007000c01580410002006c0c78afb2166546c09e8dab023a0f9462a9325002a0a741ef88ed1b6a002438483f7070e40cc3ff805b007e20bc20d80ad28310056001801b000200ac8598c5507ca010409e826d031e0e8c04e847508360054021803f0076003a021cf7b283200d42a28f10807f01bc0df87e9029500ae02f801b80060066009813d0242006c25940038006000400c802b006600fc3a28c452416039201fc0190002000c019807f00fa09b462a802b018607f4a0095c5007e034c14b403f80060064000803304da01f40158c55018607f4ae2818f004a0d3c1f283a312e600fc01dc0b100dd00ae00180190186063c000802b006601e469980eb06d2036c2fc82e500c10066001805e802307b404a400b86b60012001c00103ca00140088001017a00ec002800106aa3ae400c8005002202f4403800125ba01fc03e835b06aa002c001804500860e8c0cd8c75070e02c4389913480870004002835b003200441aa800b000602f440393dd25ba010a022d3dd00024b740158043810a2d7455780db215213742f4403b82460ec4b6793f501ba0a5a00cc00504de0044212859f0d46032c05e8e57271e20d2008c45500021c44008800b0532228414e83a307ae0014a15801900064b741aa8475115a00ec15d810880774f7483a40039d8e027c20d800280330004008800b11420a741eb829907460014a1581fd06aa09bc02286a315063fb4ae28043024a12d2008c29d07b20f5c1d1814d06aa0012005c8110abd000600880130002002c34f84b101921a8c905839f025a230c00c80a9019a04bc0d7813d000a046c918937704e62a041e7849f00d6013c0c68291019e56bc39b809707de2abc85189bc8033004400580c90d46004c000869f0962482c461856c8017004400d80c500020014008803b003615fc1ac833d002604b414c80190112038c0468145016a04f406a92310116002c035816d0f021f649d280fb04860a2405b887312b20202005c00b04dd00ee000800506b20044338803b003100f61168afb00ce0f3a01dcf7b006a3c2c6a481192ac2214c00e4019803615fc48d8013003204e414c80f3007621ea008c00100b219040268021002202ac097827300fe02f40668807007a022406880b701aa199466382cf076e14aa01ec0ab00020134010801100b218ec71080c9017e00f496b844b02e502ae02c80010c7600447108641009a0084064812f053200f4068825304e248d4b0486ac80b30004008869e809b00043388011007f0f0c9928f7b006a0c640028273270220043a885f7292203fa008c0010022109c21080331d8e305403f809f007e1a3432086430c76115402d804d052603b41508059081e4d841be404d800202bc0668089078a4ddc34480e7025500fe0088001084e027c60a80f480230004008802108ea0cf407e868d0c8618ec093804d052e0264076810d00d600fc7638ff30836016434485a101560224040808b0e6e23a2026c63b0c8619043468359019a0a4c1e283b726ee032c24084b51d7e1a241418229095e30f40cb80f1009a0362093c0010d1a008423a833d053203b4628810d00d63b1c20d85a101560224040873711d2022c23384a120e9043677a826e81fb00841ac80f5896e46ec4084011800219c49928f7b006a0c641fe87ff1002460c3a884b90c8203d400882970da603b2008c0cd0526112c1db8f470c6a004207ac0351ef600043388299081603b2075c881025d039e04084d901150386044803c81a70bac68780e70a01000600080e101720f0c00080e1067a032411e8a1704e63deca0c806b0cfa1de406985df0bea17dc08a8259056e106c3bd8af5006a046407e40e180020cf406480df942e003c60240c984da0012000c001025d031e062829c8003031c00d8001018b2bf4a8c400186ca031c00080c501c604e406f40c580360312063c00101c2026414e836506be03340638ec71fe64f749cf80bb01d60324224961d00f601ba070c001024e0a4c06680cb017a12e41b2835f018e3b1c403939f01760434ac580f4818f0384acb80c6824f000414c813306ca0d7c6288127075255040e681c320ea0b549ee80df8212037a093c299018e03cc01d8127001e2b7c32281fb11f1031e04480c702620352099cd99102102ee04480d5017604c60988eea81d3031c03d803b094a23ca000c99b06be0c441e18f7b01d2006ca0c83f10cee04cc763801d0ad621dc43e916d0f76091c0009553006904ce00d83f11ef6506479280350252089a074c3c31ef60d7c18889d901d23b1c00e80350bee096c07fc11508363c42074c3651ef6037c137823d28323c944ec83c30ad2059401a85f7026e23f407f80a901d1016614b848b2c3a4f74210805929d504be4cd802f0bf2514207fc09301a603fc3b991e11e35009614f802482570a7c169400980120aa2013c2e1004d04a6004925e824f091401341238466009a088c00911050436111802682170904013403d807a009a084c263004d040e14f88cc82030c74013401f853e007a07dc29f082d03d6216802681e7234c01340f1853e242a075d369004d03a600495b881cf0a7c2bd40e5853e) (ReplayFast.packedGroup 5 0xc1c817802901de03dc2ea85d307d235ac4588293155e0b243ea87ff02be01b4051401193363fa4759400f800200340028003000e002462a857d0c8e014497c83e501360bac0498025074601e4504847d119e10640c495ed0fd201c4050928315d9003600680090026000c97c967e801b000c00482f908e20302004c0010006001c004841f083a063c006857d001e010450b85af04ce301412482b3035a0ed404882af0079003e00080030012063c20f800700ca285c1338779180a11f40d68c3a801b000c004818f0002001c25c8041142e16d41338c05001a02f40248332801b000420f800308a20a642e780a48013003400980090002000c0038099018e0014135800f180a09444d08117266a499a007c00100120034063857d053a07dc04c8013052e000c0038d07133630ac0669633029e4ba4074400d80120a5c000800305f215f4002826b001a04446ee400d85d6026c31080e08013003c0008003000e002405c800501be09aa004c009001e0034739800300020804017805d0ae622c44018885000a16bc2da830703960a4c16382c910ce043a007c0090002000c003800f0afa12c418b94190786266c79280351d6615cc45887ff105e02b420c81150a52301424e8c3a801f002400080030026266c792803507e25064018867b2bca097c0b58809100a00743b3884705ce138c03184bb023e525403a8f11008e1c5c0ed88348013003c1c680010006001c2d180090c5e15f418b809b06d21f7c044826b004e037c80f82310402017418380730ae622c414987ff0592460c64240098002003c0018007002209ac060809b001202241bc806901be26dc0594011800603040078001000e285c19383050c662b7c18f400f8002000c003800f0b6a004418b903e8023000c25f400f8002000c00389108013030404d8089096e003c16f40038002008c00180c70011000e00480130002008c00183af2cfd002e80f87e91411002608980008007000479480030012000414e802301890026000800300460024066837f006e002c33885b70042005c1e1803507e21fb40948082801700040668013051a0d7c13285b500a6038c06b809105b5002600c800380064ea400440038012000401188870752002c13285b700060d7c8e48221096e01ec8d388888017002406682990002008c14681070042365c3f64009800200140048099052e008c2da85af0b6e0994082835f096e369cb0b801f012100260008023000a221c2da85af0b6e0994001835f001212dc56f961702060242004c001110e000c0eb888918da002403d80bb02ca4ba408581ce801300e444381d716160ff4404876700ee))) (q (ReplayFast.packedGroup 3 0x34000857d0006001c0048c550c8e187c30d861d00a200142d792f907ca09ac007801315f608b408b813d107600b4ae28fb1002e08bc0088015056203e400589b502d6341a00bc001001a15f400285af0006001c0048c550c8e187400792f9002604f47d88afb0c3608b408b83e5185606242f6900e802b0004006857d000a16bc001800700123154323861d04d6003c97c8013027a3ec41168afb0c36045cae2861f005a20ec1f28011002a17b40df834f001500560018001000e003400483e518aa4be4002800f15f615f4323861b002608b408b85af0c3e00b4008883b045e01c41c6812d0c5e080402b802f00ba) (q (ReplayFast.packedGroup 1 0x1c004800500d6107c0c78537010e0034028847f0016003c012400b8002000c0048005010e107c00580a6801f1cd40d089f0801704041498454800b) (ReplayFast.packedGroup 0 0x85a30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35046 : (runProg 6 (evenMask 217) (s35046,get4 s35046 0) p35046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h26 h56 h76 h82 h86 h88 h90 h100 h102 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7333 u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4678,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,Z5596,Z1783,Z1783⟩,⟨(R u56 Z2878 56),Z6608,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u100 Z186 100),Z3810,(R Z7573 u108 108),(R u100 Z186 100)⟩,⟨(R u86 Z1051 86),Z4854,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6003,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3093,(R Z6847 u98 98),Z3093,Z3093⟩⟩,⟨⟨Z378,Z4044,(R Z7738 u98 98),Z378⟩,⟨(R u26 Z1305 26),(R Z5042 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2344 u110 110),(R Z6198 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3241 63),(R Z7088 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4249 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z5246 u20 20),Z1490,Z1490⟩,⟨Z2594,(R Z6391 u88 88),Z2594,Z2594⟩,⟨Z3432,(R (R Z7214 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7437,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4738 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5701,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u113 Z2947 113),(R Z6702 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R (R Z7595 u98 98) u118 118),(R u65 Z237 65)⟩,⟨Z1130,Z4903,Z1130,Z1130⟩,⟨(R u106 Z2110 106),(R Z6064 u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3122 u108 108),(R Z6908 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4092 u76 76),(R (R Z7762 u98 98) u108 108),(R u65 Z441 65)⟩,⟨Z1364,(R Z5068 u20 20),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7115,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,Z4350,Z669,Z669⟩,⟨(R u26 Z1519 26),(R Z5290 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2645,Z6448,Z2645,Z2645⟩,⟨Z3488,(R (R Z7236 u82 82) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R Z7509 u88 88),(R u65 Z63 65)⟩,⟨Z935,Z4764,Z935,Z935⟩,⟨(R u102 Z1906 102),Z5824,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u106 Z3003 106),(R Z6753 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u86 Z287 86),Z3884,(R Z7646 u98 98),(R u86 Z287 86)⟩,⟨Z1235,(R (R Z4931 u20 20) u76 76),Z1235,Z1235⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R u127 Z3165 127),(R Z6972 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4130,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1397 26),Z5127,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2515 49),Z6250,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7157,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z703,Z4462,Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5438,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z6500,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R Z7258 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R (R (R Z7526 u88 88) u98 98) u108 108),(R u65 Z127 65)⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨Z2006,Z5907,Z2006,Z2006⟩,⟨(R u127 Z3049 127),(R Z6808 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3992,(R (R Z7693 u98 98) u110 110),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),(R Z4989 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6172 u82 82),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3203,(R Z7040 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z576,(R Z4208 u20 20),Z576,Z576⟩,⟨(R (R Z1444 u76 76) u90 90),Z5189,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R Z6310 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7190 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),Z4536,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1655,Z5482,Z1655,Z1655⟩,⟨(R u63 Z2826 63),(R Z6559 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R (R Z7286 u82 82) u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7359 u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4690,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),Z5639,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2883 56),Z6631,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u1 Z199 1),Z3817,Z7577,(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),Z4877,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u100 Z2063 100),Z6019,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3097,(R (R Z6876 u108 108) u118 118),Z3097,Z3097⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4053 u20 20) u76 76),(R Z7747 u98 98),(R Z400 u88 88)⟩,⟨(R u26 Z1309 26),(R Z5047 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2352,(R Z6204 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7094 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4317,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1497,(R Z5254 u20 20),Z1497,Z1497⟩,⟨(R u49 Z2608 49),(R Z6410 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,(R Z7220 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z7490 u88 88),Z35⟩,⟨(R Z810 u76 76),(R Z4745 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z6719,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z3864,(R Z7624 u108 108),Z247⟩,⟨Z1168,(R Z4909 u76 76),Z1168,Z1168⟩,⟨(R u106 Z2116 106),(R Z6087 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3127 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4104 u76 76),(R (R Z7766 u98 98) u118 118),(R u65 Z450 65)⟩,⟨Z1371,Z5089,Z1371,Z1371⟩,⟨Z2465,(R (R Z6227 u82 82) u118 118),Z2465,Z2465⟩,⟨(R u63 Z3265 63),(R Z7123 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z680,Z4356,Z680,Z680⟩,⟨(R u86 Z1534 86),(R Z5301 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6464,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3495,(R (R Z7243 u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,(R Z7513 u88 88),(R u1 Z90 1)⟩,⟨Z943,(R Z4771 u20 20),Z943,Z943⟩,⟨Z1923,Z5830,Z1923,Z1923⟩,⟨Z3018,(R Z6758 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z291 102),(R Z3907 u20 20),(R (R Z7650 u98 98) u118 118),(R u102 Z291 102)⟩,⟨(R u26 Z1242 26),(R (R Z4936 u20 20) u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2212,(R Z6130 u98 98),Z2212,Z2212⟩,⟨Z3182,(R Z6990 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z524 15),Z4170,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1404,Z5143,Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z6267,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u120 120),(R Z7166 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z711,Z4472,Z711,Z711⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u113 Z2739 113),(R Z6538 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R (R Z7263 u82 82) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R (R Z7530 u88 88) u98 98),Z139⟩,⟨Z1016,Z4811,Z1016,Z1016⟩,⟨Z2022,(R Z5964 u82 82),Z2022,Z2022⟩,⟨(R u127 Z3057 127),Z6817,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,Z4004,(R Z7713 u108 108),Z354⟩,⟨(R u26 Z1293 26),(R Z4997 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2301,(R (R Z6178 u82 82) u88 88),Z2301,Z2301⟩,⟨(R Z3225 u118 118),(R Z7046 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z582,(R Z4222 u20 20),Z582,Z582⟩,⟨Z1452,(R Z5211 u20 20),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6352 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R (R Z7202 u82 82) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),Z4550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5487,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),(R (R Z6564 u98 98) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3593,(R Z7291 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R Z7398 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4704,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1798 100),Z5649,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2920 49),(R Z6656 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3830,Z7585,(R u1 Z212 1)⟩,⟨Z1075,Z4889,Z1075,Z1075⟩,⟨(R u100 Z2074 100),(R Z6034 u82 82),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3108,(R Z6883 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z405 u88 88),(R Z4062 u76 76),(R (R Z7752 u98 98) u118 118),(R Z405 u88 88)⟩,⟨Z1341,(R Z5053 u76 76),Z1341,Z1341⟩,⟨(R Z2371 u42 42),(R Z6211 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3252 127),Z7100,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4322,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z5262 u20 20),Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6420,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R Z7226 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R Z7498 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z5739,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2976,Z6735,Z2976,Z2976⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3874,(R (R Z7628 u110 110) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4917 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2172 106),Z6106,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3140 63),(R Z6947 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4115 u76 76),(R (R Z7825 u108 108) u118 118),(R u26 Z471 26)⟩,⟨Z1382,Z5096,Z1382,Z1382⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6232 u82 82),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7127,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z690,Z4365,Z690,Z690⟩,⟨(R u86 Z1541 86),(R Z5306 u20 20),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u100 Z2687 100),(R Z6476 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3501,(R Z7247 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R (R Z7518 u88 88) u110 110),(R u1 Z102 1)⟩,⟨Z951,(R Z4778 u20 20),Z951,Z951⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5853,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u63 Z3025 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3973 u76 76),Z7672,(R u15 Z302 15)⟩,⟨Z1274,(R Z4958 u76 76),Z1274,Z1274⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R (R Z6996 u98 98) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z4194 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z6282,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7174 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),Z4506,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1629,Z5452,Z1629,Z1629⟩,⟨(R Z2750 u118 118),(R Z6544 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3564,(R (R Z7274 u82 82) u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3771,(R (R Z7541 u88 88) u108 108),(R Z162 u20 20)⟩,⟨(R Z1021 u88 88),Z4836,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2028,Z5980,Z2028,Z2028⟩,⟨Z3071,(R Z6827 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z365,Z4020,(R (R Z7723 u108 108) u110 110),Z365⟩,⟨(R u26 Z1297 26),(R Z5006 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2319,(R Z6183 u82 82),Z2319,Z2319⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7051 u82 82) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z588,(R Z4237 u20 20),Z588,Z588⟩,⟨Z1468,(R Z5218 u20 20),Z1468,Z1468⟩,⟨(R u49 Z2546 49),(R (R Z6361 u88 88) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7206 u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z746 79),Z4630,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2863 56),Z6575,(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3614,(R (R Z7310 u88 88) u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R Z7406 u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4720,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1850 100),Z5685,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2932 49),(R Z6679 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R Z7590 u98 98),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4894,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2105 u42 42),Z6052,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3118 u108 108),(R (R Z6903 u82 82) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4074 u76 76),(R (R Z7757 u98 98) u118 118),(R u1 Z426 1)⟩,⟨Z1356,(R Z5061 u20 20),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6216 u82 82) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7106,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4327,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R Z5267 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z6432 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7231 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R Z7502 u88 88) u98 98),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4756,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),Z5746,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z281 86),Z3880,Z7642,(R u86 Z281 86)⟩,⟨(R u56 Z1191 56),(R (R Z4924 u20 20) u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R Z6115 u88 88),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),(R Z6958 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4121 u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1392,Z5101,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6242,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7134 u98 98),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5431,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2695 u120 120),(R Z6488 u118 118),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3519,(R (R (R Z7253 u82 82) u98 98) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R (R Z7522 u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z964,(R Z4783 u20 20),Z964,Z964⟩,⟨Z1998,Z5862,Z1998,Z1998⟩,⟨(R u63 Z3036 63),(R (R Z6796 u88 88) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R Z7685 u118 118),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R Z4964 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2249,Z6159,Z2249,Z2249⟩,⟨Z3199,Z7021,Z3199,Z3199⟩⟩,⟨⟨Z567,(R Z4202 u20 20),Z567,Z567⟩,⟨Z1429,Z5179,Z1429,Z1429⟩,⟨(R u113 Z2533 113),Z6290,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7181 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4524,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨Z2806,(R (R Z6552 u98 98) u108 108),Z2806,Z2806⟩,⟨Z3572,(R (R Z7278 u82 82) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3794,(R (R Z7564 u88 88) u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z1038,Z4847,Z1038,Z1038⟩,⟨Z2039,(R Z5991 u98 98),Z2039,Z2039⟩,⟨Z3086,(R Z6841 u98 98),Z3086,Z3086⟩⟩,⟨⟨Z372,Z4032,(R Z7730 u118 118),Z372⟩,⟨(R u26 Z1301 26),(R Z5030 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2340,(R Z6188 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R Z7083 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4245 u20 20),Z618,Z618⟩,⟨Z1478,(R Z5236 u20 20),Z1478,Z1478⟩,⟨(R u49 Z2550 49),(R Z6368 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R (R (R Z7210 u82 82) u88 88) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),Z4644,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5505,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u56 Z2872 56),(R Z6595 u118 118),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3618,(R (R Z7318 u88 88) u118 118),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7338 u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),Z5604,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2879 56),(R Z6612 u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z188 u76 76),Z3811,(R Z7574 u110 110),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),Z4855,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2058 102),Z6007,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3094,Z6866,Z3094,Z3094⟩⟩,⟨⟨Z380,Z4046,(R (R Z7739 u98 98) u118 118),Z380⟩,⟨(R u26 Z1306 26),(R Z5043 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2345 u110 110),(R Z6199 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3242 63),(R (R Z7090 u88 88) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4250 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1494,(R Z5247 u20 20),Z1494,Z1494⟩,⟨(R u49 Z2596 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,(R Z7215 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7445 u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),(R Z4739 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5703,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2952 113),(R Z6703 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,(R Z7596 u98 98),(R u65 Z238 65)⟩,⟨Z1153,(R (R Z4904 u20 20) u76 76),Z1153,Z1153⟩,⟨(R u106 Z2112 106),Z6068,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3123 u108 108),(R Z6910 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R (R Z7763 u98 98) u110 110),(R u65 Z446 65)⟩,⟨Z1366,(R Z5069 u20 20),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7116 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,Z4353,Z671,Z671⟩,⟨(R u86 Z1528 86),(R Z5291 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2647,(R Z6454 u98 98),Z2647,Z2647⟩,⟨Z3489,(R Z7237 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R (R Z7510 u88 88) u118 118),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4766,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1907 102),Z5826,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u106 Z3005 106),(R (R Z6754 u82 82) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u102 Z288 102),Z3885,(R (R Z7647 u98 98) u108 108),(R u102 Z288 102)⟩,⟨(R u26 Z1236 26),(R (R Z4932 u20 20) u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2203,Z6122,Z2203,Z2203⟩,⟨(R u127 Z3166 127),Z6975,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4146,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1398 26),Z5134,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2518 49),(R Z6256 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),(R (R Z7163 u108 108) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5439,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2718 49),(R Z6534 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3538,(R (R Z7260 u82 82) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R (R (R Z7527 u88 88) u98 98) u110 110),(R u65 Z128 65)⟩,⟨Z1004,Z4807,Z1004,Z1004⟩,⟨Z2007,Z5959,Z2007,Z2007⟩,⟨(R u127 Z3050 127),(R Z6813 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R Z7694 u98 98),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),(R Z4990 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6174 u82 82),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3210,(R Z7041 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z579,(R Z4209 u20 20),Z579,Z579⟩,⟨(R Z1445 u76 76),Z5192,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2538 113),(R Z6312 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,(R Z7194 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z735 15),Z4538,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),Z5483,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2846 127),(R Z6560 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3585,(R (R Z7287 u82 82) u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R Z7360 u98 98) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z5642,Z1791,Z1791⟩,⟨(R u56 Z2884 56),(R Z6639 u110 110),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R Z7578 u98 98),(R u1 Z200 1)⟩,⟨Z1063,Z4878,Z1063,Z1063⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6023 u118 118),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3099,(R Z6877 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4054 u20 20) u76 76),(R Z7748 u98 98),(R Z402 u88 88)⟩,⟨(R u26 Z1310 26),(R Z5049 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2358,(R Z6206 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7095,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4318,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5256 u20 20),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R Z6411 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,(R (R Z7222 u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R Z7491 u88 88) u98 98),(R u1 Z36 1)⟩,⟨Z811,(R Z4746 u76 76),Z811,Z811⟩,⟨Z1885,Z5727,Z1885,Z1885⟩,⟨(R u113 Z2958 113),(R Z6721 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,Z3866,(R (R Z7625 u108 108) u118 118),Z249⟩,⟨Z1171,(R Z4910 u76 76),Z1171,Z1171⟩,⟨Z2122,(R Z6095 u118 118),Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z6916 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4106 u76 76),(R Z7767 u98 98),(R u65 Z452 65)⟩,⟨Z1375,Z5090,Z1375,Z1375⟩,⟨Z2477,(R (R Z6228 u82 82) u118 118),Z2477,Z2477⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7124 u110 110),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z686,Z4361,Z686,Z686⟩,⟨(R u86 Z1535 86),(R Z5302 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u100 Z2681 100),Z6468,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3496,(R (R Z7244 u82 82) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7515 u88 88),(R u1 Z91 1)⟩,⟨Z948,(R Z4772 u20 20),Z948,Z948⟩,⟨(R u102 Z1954 102),Z5831,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z3019 63),(R (R Z6759 u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3931,(R Z7651 u98 98),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1254,(R Z4953 u76 76),Z1254,Z1254⟩,⟨Z2214,(R Z6131 u98 98),Z2214,Z2214⟩,⟨Z3185,(R Z6992 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z531 15),Z4174,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1406 26),Z5144,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7167 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z714,Z4482,Z714,Z714⟩,⟨Z1617,Z5448,Z1617,Z1617⟩,⟨(R u113 Z2743 113),(R Z6539 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3547,(R (R Z7267 u82 82) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R (R Z7535 u88 88) u110 110),Z141⟩,⟨(R (R Z1017 u82 82) u88 88),Z4812,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2024,(R Z5976 u88 88),Z2024,Z2024⟩,⟨(R u127 Z3061 127),(R Z6819 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z356,Z4006,(R Z7714 u110 110),Z356⟩,⟨(R u26 Z1294 26),(R Z4998 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2303,(R (R Z6179 u82 82) u88 88),Z2303,Z2303⟩,⟨(R Z3226 u110 110),(R (R Z7048 u82 82) u108 108),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z585,(R Z4224 u20 20),Z585,Z585⟩,⟨Z1464,(R Z5214 u20 20),Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z6353 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,(R (R Z7203 u82 82) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z743 79),Z4552,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),(R Z6566 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3595,(R (R Z7292 u82 82) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7399 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4714,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1799 100),Z5652,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2921 49),Z6663,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R Z7586 u118 118),(R u1 Z213 1)⟩,⟨(R u86 Z1110 86),Z4890,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R Z6036 u82 82),Z2083,Z2083⟩,⟨Z3110,(R Z6887 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z406,(R Z4064 u76 76),(R Z7753 u98 98),Z406⟩,⟨Z1343,(R Z5056 u76 76),Z1343,Z1343⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6212 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),(R Z7102 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4323,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R Z5263 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6423,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R Z7227 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R (R Z7499 u88 88) u118 118),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4751 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z5741,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u26 Z2978 26),(R Z6738 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3875,(R Z7630 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4919 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),Z6107,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R Z6948 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4116 u76 76),(R Z7832 u118 118),(R u26 Z473 26)⟩,⟨Z1388,Z5097,Z1388,Z1388⟩,⟨(R (R Z2502 u108 108) u110 110),Z6234,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3270 63),(R Z7130 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,Z4366,Z691,Z691⟩,⟨Z1542,(R Z5308 u20 20),Z1542,Z1542⟩,⟨Z2688,(R Z6480 u110 110),Z2688,Z2688⟩,⟨Z3505,(R (R Z7250 u82 82) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3742,(R Z7519 u88 88),(R u1 Z103 1)⟩,⟨Z952,(R Z4779 u20 20),Z952,Z952⟩,⟨(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),Z5855,(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118)⟩,⟨(R u63 Z3030 63),(R Z6763 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3974 u76 76),(R Z7679 u108 108),(R u15 Z308 15)⟩,⟨Z1277,(R Z4960 u76 76),Z1277,Z1277⟩,⟨(R Z2240 u108 108),Z6143,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,(R Z7000 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R Z4195 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1419 u20 20),Z5168,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2530 113),Z6283,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7176 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z722 u110 110),Z4508,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1630,Z5453,Z1630,Z1630⟩,⟨(R u56 Z2755 56),(R Z6547 u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3566,(R Z7275 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3773,(R Z7551 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4837,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨Z3073,Z6828,Z3073,Z3073⟩⟩,⟨⟨Z366,Z4026,(R Z7724 u108 108),Z366⟩,⟨(R u26 Z1298 26),(R Z5008 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2321,(R Z6184 u82 82),Z2321,Z2321⟩,⟨(R u63 Z3232 63),(R Z7052 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z589,(R Z4238 u20 20),Z589,Z589⟩,⟨Z1469,(R Z5220 u20 20),Z1469,Z1469⟩,⟨(R u49 Z2547 49),(R (R Z6362 u88 88) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R (R Z7207 u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),Z4634,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5499,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2866 56),Z6579,(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3615,(R Z7313 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7416,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4733 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1851 100),Z5694,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2940 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R Z7592 u98 98) u108 108),(R u65 Z227 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4897,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2107 u42 42),Z6056,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3119,(R Z6904 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u76 76),(R (R (R Z7759 u98 98) u108 108) u110 110),(R u65 Z434 65)⟩,⟨Z1361,(R Z5062 u20 20),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6218 u82 82) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7107,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4328,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1512 26),(R Z5286 u20 20),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2634 113),Z6438,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R (R Z7233 u82 82) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R Z7503 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4757,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1900 102),Z5748,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u106 Z2994 106),(R (R Z6750 u82 82) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u102 Z282 102),Z3881,(R Z7643 u98 98),(R u102 Z282 102)⟩,⟨(R u56 Z1192 56),(R (R Z4925 u20 20) u76 76),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2189,(R Z6116 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6959,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4122 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1393,Z5116,Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6244,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R (R Z7135 u98 98) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,Z4446,Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5432,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6492,Z2700,Z2700⟩,⟨Z3521,(R (R Z7254 u82 82) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R (R Z7523 u88 88) u98 98),(R u65 Z117 65)⟩,⟨Z965,Z4800,Z965,Z965⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨(R u63 Z3037 63),(R (R Z6801 u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3982 u20 20),(R Z7687 u118 118),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z4965 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,(R Z6163 u118 118),Z2252,Z2252⟩,⟨Z3200,(R (R Z7027 u108 108) u110 110),Z3200,Z3200⟩⟩,⟨⟨Z569,(R Z4203 u20 20),Z569,Z569⟩,⟨Z1438,Z5181,Z1438,Z1438⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7185 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),Z4530,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1648,Z5460,Z1648,Z1648⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6555 u98 98) u110 110),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3574,(R (R (R Z7283 u82 82) u108 108) u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3795,Z7567,(R u100 Z174 100)⟩,⟨(R Z1045 u22 22),Z4848,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u56 Z2040 56),(R Z5992 u98 98),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3087,(R (R Z6843 u98 98) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z374,Z4034,(R Z7732 u118 118),Z374⟩,⟨(R u26 Z1302 26),(R Z5031 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2341,(R Z6190 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R Z7084 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4246 u20 20),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,(R Z5241 u20 20),Z1479,Z1479⟩,⟨(R u49 Z2551 49),(R Z6372 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),Z4646,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5508,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2873 56),(R Z6596 u118 118),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3619,(R Z7319 u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7346,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4686,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z5606,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2880 56),(R Z6615 u110 110),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z194,Z3813,Z7575,Z194⟩,⟨(R u86 Z1053 86),Z4857,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z2060 102),(R Z6015 u110 110),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3095,(R Z6867 u118 118),Z3095,Z3095⟩⟩,⟨⟨Z390,Z4048,(R Z7740 u98 98),Z390⟩,⟨(R u26 Z1307 26),(R Z5045 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,(R Z6200 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R (R Z7091 u88 88) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4251 u20 20),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1495,(R Z5250 u20 20),Z1495,Z1495⟩,⟨(R u49 Z2597 49),Z6402,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R Z7216 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7452 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z4740 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5704,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u113 Z2953 113),(R Z6710 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,Z7615,(R u65 Z239 65)⟩,⟨Z1154,(R Z4906 u76 76),Z1154,Z1154⟩,⟨(R u106 Z2113 106),Z6080,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3124,(R (R Z6912 u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R (R (R Z7764 u98 98) u110 110) u118 118),(R u65 Z447 65)⟩,⟨Z1369,(R Z5071 u20 20),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6224 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z676,Z4354,Z676,Z676⟩,⟨Z1529,(R Z5298 u20 20),Z1529,Z1529⟩,⟨(R u56 Z2652 56),(R Z6456 u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3491,(R (R Z7238 u82 82) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3726,(R Z7511 u88 88),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z940 u20 20),Z4767,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z5827,Z1911,Z1911⟩,⟨(R u106 Z3008 106),(R Z6755 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3886,(R (R Z7648 u98 98) u110 110),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1239 26),(R (R Z4933 u20 20) u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2204,Z6123,Z2204,Z2204⟩,⟨Z3175,Z6981,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4148,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,Z5136,Z1400,Z1400⟩,⟨(R u49 Z2522 49),Z6262,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3297 127),(R Z7164 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,Z4466,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5441,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6535 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R (R Z7261 u82 82) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R (R Z7528 u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z1005,Z4808,Z1005,Z1005⟩,⟨Z2009,(R Z5962 u82 82),Z2009,Z2009⟩,⟨(R u127 Z3051 127),Z6815,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,Z4000,(R (R Z7695 u98 98) u118 118),Z349⟩,⟨(R u26 Z1291 26),(R Z4994 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,(R Z6176 u82 82),Z2295,Z2295⟩,⟨Z3216,(R Z7042 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z580,(R Z4210 u20 20),Z580,Z580⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5209 u20 20),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),Z6316,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7195 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),Z4540,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),Z5484,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2847 127),(R (R Z6562 u98 98) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7361 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z5643,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2912,Z6643,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z3826,Z7581,(R u1 Z201 1)⟩,⟨Z1064,Z4881,Z1064,Z1064⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6026,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3101,(R Z6881 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4055 u20 20) u76 76),(R (R Z7749 u98 98) u108 108),(R Z403 u88 88)⟩,⟨(R u26 Z1311 26),(R Z5050 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2364,(R Z6207 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z7096,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z643,Z4319,Z643,Z643⟩,⟨Z1500,(R Z5257 u20 20),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R Z6412 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7224 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7494 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z5728,Z1886,Z1886⟩,⟨Z2961,(R Z6731 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z258,Z3868,(R Z7626 u108 108),Z258⟩,⟨(R Z1176 u88 88),(R Z4915 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,(R Z6102 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3136 63),(R Z6922 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z459,(R Z4108 u76 76),(R (R Z7768 u98 98) u118 118),Z459⟩,⟨Z1376,Z5091,Z1376,Z1376⟩,⟨Z2478,(R Z6230 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3267 63),Z7125,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,Z4363,Z688,Z688⟩,⟨Z1536,(R Z5303 u20 20),Z1536,Z1536⟩,⟨Z2682,Z6472,Z2682,Z2682⟩,⟨Z3498,(R Z7245 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7516 u88 88),(R u1 Z92 1)⟩,⟨Z949,(R Z4773 u20 20),Z949,Z949⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),Z5833,(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118)⟩,⟨(R u63 Z3023 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3943,Z7670,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1261,(R Z4954 u76 76),Z1261,Z1261⟩,⟨(R Z2236 u108 108),(R Z6132 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3191,(R Z6994 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z550 79),Z4186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1407 26),Z5147,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),(R Z6276 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z7168 u110 110) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),Z4498,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1627,Z5449,Z1627,Z1627⟩,⟨(R u113 Z2744 113),(R Z6540 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,(R Z7272 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3767,(R Z7536 u88 88),Z146⟩,⟨(R (R Z1018 u82 82) u88 88),Z4827,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2025,Z5978,Z2025,Z2025⟩,⟨(R u127 Z3062 127),Z6822,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z357,Z4008,Z7715,Z357⟩,⟨(R u26 Z1295 26),(R Z5000 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2304,(R (R Z6180 u82 82) u88 88),Z2304,Z2304⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7049 u82 82) u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z586,(R Z4232 u20 20),Z586,Z586⟩,⟨Z1465,(R Z5216 u20 20),Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R Z6355 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R (R Z7204 u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4626,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2855 u120 120),(R Z6567 u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3596,(R Z7307 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R Z7401 u88 88) u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4716,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1800 100),Z5662,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2926 49),(R Z6667 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,Z7587,(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4892,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2099,Z6038,Z2099,Z2099⟩,⟨Z3112,Z6894,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z411 1),(R Z4070 u76 76),(R (R Z7754 u98 98) u108 108),(R u1 Z411 1)⟩,⟨Z1344,(R Z5058 u20 20),Z1344,Z1344⟩,⟨Z2401,(R (R Z6213 u82 82) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z7104,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4325,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),(R Z5264 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2624 113),Z6428,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R Z7228 u82 82) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R Z7500 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4753,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),Z5742,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2980 26),Z6741,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3878,Z7631,(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,(R Z4920 u76 76),Z1181,Z1181⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),Z6108,(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),(R (R Z6949 u88 88) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4118 u76 76),(R (R Z7846 u108 108) u118 118),(R u26 Z476 26)⟩,⟨Z1389,Z5098,Z1389,Z1389⟩,⟨(R (R Z2503 u108 108) u110 110),Z6236,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z7132 u98 98) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,Z4368,Z692,Z692⟩,⟨(R u86 Z1546 86),(R Z5309 u20 20),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u100 Z2689 100),Z6482,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3506,(R (R Z7251 u82 82) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R (R Z7520 u88 88) u118 118),(R u1 Z104 1)⟩,⟨Z960,(R Z4780 u20 20),Z960,Z960⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),Z5856,(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118)⟩,⟨(R u63 Z3031 63),(R Z6793 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3975 u76 76),(R (R Z7680 u108 108) u118 118),(R u15 Z309 15)⟩,⟨Z1280,(R Z4961 u76 76),Z1280,Z1280⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨Z3197,Z7019,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R Z4196 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,Z5170,Z1425,Z1425⟩,⟨(R u113 Z2531 113),Z6284,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R Z7178 u82 82) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u110 110),Z4510,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1631,Z5456,Z1631,Z1631⟩,⟨(R u56 Z2764 56),(R Z6548 u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3569,(R (R Z7276 u82 82) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3774,(R (R (R Z7559 u88 88) u108 108) u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨Z1023,Z4838,Z1023,Z1023⟩,⟨Z2030,Z5984,Z2030,Z2030⟩,⟨Z3079,(R Z6829 u98 98),Z3079,Z3079⟩⟩,⟨⟨Z369,Z4028,(R (R Z7725 u108 108) u118 118),Z369⟩,⟨(R u26 Z1299 26),(R Z5010 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2338,(R Z6185 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7054 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z590,(R Z4239 u20 20),Z590,Z590⟩,⟨Z1470,(R Z5221 u20 20),Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R (R Z6363 u88 88) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,(R (R Z7208 u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2870 56),(R Z6587 u110 110),(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3616,(R (R Z7316 u88 88) u110 110),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R Z7424 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z4734 u20 20) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1854 100),Z5696,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2943 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3856,(R (R Z7593 u98 98) u110 110),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4899,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2108 u42 42),(R Z6062 u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3120 u108 108),(R Z6905 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4078 u76 76),(R (R Z7760 u98 98) u108 108),(R u65 Z437 65)⟩,⟨Z1362,(R Z5065 u20 20),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6219 u82 82) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7108 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4346,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1513 26),(R Z5287 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2635 113),Z6439,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R (R Z7234 u82 82) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7505 u88 88),(R u1 Z45 1)⟩,⟨Z917,Z4760,Z917,Z917⟩,⟨(R u102 Z1901 102),Z5749,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u106 Z2997 106),(R Z6751 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3882,(R Z7644 u98 98),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u56 Z1202 56),(R (R Z4926 u20 20) u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2191,Z6118,Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z6961 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4123 u20 20),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,Z5123,Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6246,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z7136 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,Z4454,Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5435,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2705 49),(R Z6494 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R (R Z7524 u88 88) u98 98),(R u65 Z118 65)⟩,⟨Z966,Z4801,Z966,Z966⟩,⟨Z2002,Z5868,Z2002,Z2002⟩,⟨Z3042,(R Z6805 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z340 79),(R Z3984 u20 20),(R Z7690 u98 98),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z4980 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2261,(R Z6164 u118 118),Z2261,Z2261⟩,⟨Z3201,(R Z7036 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z573,(R Z4205 u20 20),Z573,Z573⟩,⟨(R (R Z1441 u76 76) u90 90),Z5185,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2535 113),Z6300,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R (R Z7186 u82 82) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),Z4532,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),Z5462,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6556 u98 98) u110 110),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3575,(R (R Z7284 u82 82) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3799,(R Z7568 u98 98),(R u100 Z177 100)⟩,⟨(R Z1046 u22 22),Z4851,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u56 Z2050 56),Z5995,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3091,(R (R Z6844 u98 98) u110 110),Z3091,Z3091⟩⟩,⟨⟨Z375,Z4036,(R (R Z7736 u98 98) u108 108),Z375⟩,⟨(R u26 Z1303 26),(R Z5032 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2342 u110 110),(R (R Z6194 u82 82) u98 98),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3239 63),(R (R Z7085 u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4247 u20 20),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1480,(R Z5243 u20 20),Z1480,Z1480⟩,⟨(R u113 Z2569 113),(R Z6380 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z7212 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),Z4674,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5593,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u56 Z2874 56),Z6600,(R u56 Z2874 56),(R u56 Z2874 56)⟩,⟨Z3620,(R Z7322 u98 98),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R Z7355 u98 98),(R u1 Z6 1)⟩,⟨Z758,Z4688,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5628,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2881 56),(R Z6623 u118 118),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R Z7576 u118 118),(R u1 Z195 1)⟩,⟨(R u86 Z1057 86),Z4858,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u100 Z2061 100),Z6018,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3096,Z6868,Z3096,Z3096⟩⟩,⟨⟨Z392,(R Z4050 u76 76),(R (R Z7743 u98 98) u108 108),Z392⟩,⟨(R u26 Z1308 26),(R Z5046 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2351,(R Z6202 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7092 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4252 u20 20),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1496,(R Z5252 u20 20),Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6404,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3445,(R (R Z7217 u82 82) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7489 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z794 79),(R Z4743 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z5707,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u113 Z2955 113),(R Z6714 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z3863,Z7617,Z244⟩,⟨Z1167,(R Z4908 u76 76),Z1167,Z1167⟩,⟨(R u106 Z2115 106),(R Z6084 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3125 63),(R Z6914 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4102 u76 76),(R (R Z7765 u98 98) u110 110),(R u65 Z449 65)⟩,⟨Z1370,(R Z5072 u20 20),Z1370,Z1370⟩,⟨Z2454,(R (R Z6226 u82 82) u118 118),Z2454,Z2454⟩,⟨Z3264,(R Z7118 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z679,Z4355,Z679,Z679⟩,⟨Z1530,(R Z5299 u20 20),Z1530,Z1530⟩,⟨(R u56 Z2658 56),Z6460,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3493,(R Z7241 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R (R Z7512 u88 88) u98 98),Z88⟩,⟨(R Z941 u20 20),(R Z4769 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,Z5828,Z1912,Z1912⟩,⟨(R Z3013 u90 90),(R Z6757 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u86 Z290 86),Z3895,(R Z7649 u98 98),(R u86 Z290 86)⟩,⟨(R u26 Z1241 26),(R (R Z4935 u20 20) u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2205,Z6124,Z2205,Z2205⟩,⟨Z3177,(R Z6987 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3300 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z709,Z4470,Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6536 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7262 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u65 Z130 65)⟩,⟨Z1006,Z4809,Z1006,Z1006⟩,⟨Z2016,(R Z5963 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3056 127),(R Z6816 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4002,(R Z7696 u98 98),Z353⟩,⟨(R u26 Z1292 26),(R Z4996 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2300,(R (R Z6177 u82 82) u88 88),Z2300,Z2300⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7043 u82 82) u98 98),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z581,(R Z4211 u20 20),Z581,Z581⟩,⟨Z1447,(R Z5210 u20 20),Z1447,Z1447⟩,⟨Z2541,(R Z6343 u118 118),Z2541,Z2541⟩,⟨Z3359,(R (R Z7197 u82 82) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),Z4546,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R u127 Z2849 127),(R (R Z6563 u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3591,(R (R Z7290 u82 82) u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7390 u108 108) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1797 100),Z5648,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2914 49),(R Z6647 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R Z7583 u108 108),(R u1 Z211 1)⟩,⟨Z1069,Z4882,Z1069,Z1069⟩,⟨(R u102 Z2071 102),Z6032,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3106,Z6882,Z3106,Z3106⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4056 u20 20) u76 76),(R Z7751 u98 98),(R Z404 u88 88)⟩,⟨(R u26 Z1314 26),(R Z5052 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6208 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R Z7097 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4321,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1501 26),(R Z5260 u20 20),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2621 113),Z6416,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R (R Z7225 u82 82) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R (R Z7496 u88 88) u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z5738,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,(R Z6734 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3873,(R Z7627 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z4916 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,(R Z6104 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3137 63),(R Z6946 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4114 u76 76),(R Z7824 u108 108),(R u26 Z465 26)⟩,⟨Z1381,Z5094,Z1381,Z1381⟩,⟨Z2479,(R Z6231 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3268 63),(R Z7126 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,Z4364,Z689,Z689⟩,⟨(R u86 Z1540 86),(R Z5305 u20 20),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u100 Z2683 100),(R Z6474 u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3500,(R (R Z7246 u82 82) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R (R Z7517 u88 88) u108 108),(R u1 Z101 1)⟩,⟨Z950,(R Z4776 u20 20),Z950,Z950⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z5834,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u63 Z3024 63),(R Z6761 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z3959,(R Z7671 u118 118),Z300⟩,⟨Z1273,(R Z4955 u76 76),Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z6135,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,(R Z6995 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R Z4193 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1410 26),Z5166,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),(R Z6280 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z7171,Z3319,Z3319⟩⟩,⟨⟨(R Z720 u110 110),Z4500,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1628,Z5450,Z1628,Z1628⟩,⟨(R u113 Z2745 113),(R Z6543 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3563,(R (R Z7273 u82 82) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z152,Z3769,(R Z7538 u88 88),Z152⟩,⟨(R (R Z1019 u82 82) u88 88),Z4834,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2027,Z5979,Z2027,Z2027⟩,⟨(R u127 Z3063 127),Z6826,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z359,Z4018,(R Z7716 u118 118),Z359⟩,⟨(R u26 Z1296 26),(R Z5001 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2318,(R Z6182 u82 82),Z2318,Z2318⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7050 u82 82),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z587,(R Z4236 u20 20),Z587,Z587⟩,⟨Z1467,(R Z5217 u20 20),Z1467,Z1467⟩,⟨(R u49 Z2545 49),(R Z6356 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R (R (R Z7205 u82 82) u88 88) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),Z4628,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5497,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2860 56),(R Z6568 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3613,(R Z7309 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7404 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4718,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5683,Z1817,Z1817⟩,⟨(R u49 Z2927 49),(R Z6668 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R Z7588 u98 98),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4893,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2104 u42 42),Z6040,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3115,(R Z6896 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),(R Z4072 u76 76),(R Z7756 u98 98),(R u1 Z415 1)⟩,⟨Z1355,(R Z5060 u20 20),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6215 u82 82) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7105 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4326,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),(R Z5266 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2632 113),(R Z6430 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R Z7229 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R Z7501 u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4755,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z5743,Z1897,Z1897⟩,⟨(R Z2986 u42 42),Z6745,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z276 86),Z3879,(R Z7633 u98 98),(R u86 Z276 86)⟩,⟨Z1190,(R (R Z4922 u20 20) u76 76),Z1190,Z1190⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6112,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z6955 u88 88) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4120 u76 76),(R (R Z7849 u110 110) u118 118),(R Z481 u42 42)⟩,⟨Z1390,Z5100,Z1390,Z1390⟩,⟨(R Z2505 u108 108),(R Z6240 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z7133 u98 98) u110 110),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z694,Z4426,Z694,Z694⟩,⟨(R Z1549 u90 90),(R Z5312 u20 20),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u100 Z2693 100),Z6483,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3517,(R (R (R Z7252 u82 82) u98 98) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R Z7521 u88 88),(R u65 Z115 65)⟩,⟨Z961,(R Z4782 u20 20),Z961,Z961⟩,⟨Z1978,Z5859,Z1978,Z1978⟩,⟨(R u63 Z3035 63),(R Z6794 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3976 u76 76),(R Z7684 u110 110),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z4962 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,(R Z6156 u110 110),Z2248,Z2248⟩,⟨Z3198,(R Z7020 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R Z562 u76 76),(R Z4201 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1427,Z5178,Z1427,Z1427⟩,⟨(R u113 Z2532 113),(R Z6288 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7179 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4522,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1644,Z5458,Z1644,Z1644⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6551 u98 98) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3570,(R Z7277 u82 82),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3793,(R (R Z7560 u88 88) u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨Z1037,Z4845,Z1037,Z1037⟩,⟨(R u56 Z2038 56),(R Z5990 u98 98),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3085,(R Z6834 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z370,Z4030,(R (R Z7728 u110 110) u118 118),Z370⟩,⟨(R u26 Z1300 26),(R Z5011 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2339,(R Z6186 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z7082 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z591,(R Z4240 u20 20),Z591,Z591⟩,⟨Z1471,(R Z5235 u20 20),Z1471,Z1471⟩,⟨(R u49 Z2549 49),(R (R Z6364 u88 88) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R (R Z7209 u82 82) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z749 79),Z4642,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5504,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u56 Z2871 56),Z6591,(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3617,(R Z7317 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R Z7429 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R Z4736 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1863 100),Z5698,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2946 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R Z7594 u98 98),(R u65 Z233 65)⟩,⟨Z1129,Z4900,Z1129,Z1129⟩,⟨Z2109,(R Z6063 u98 98),Z2109,Z2109⟩,⟨(R Z3121 u108 108),(R (R Z6907 u82 82) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4090 u76 76),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u65 Z440 65)⟩,⟨Z1363,(R Z5067 u20 20),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6220 u82 82) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),Z7111,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R Z5288 u20 20),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6444 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7235 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R (R Z7507 u88 88) u108 108),(R u65 Z62 65)⟩,⟨Z934,Z4763,Z934,Z934⟩,⟨(R u102 Z1905 102),Z5823,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3002,(R Z6752 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u86 Z285 86),Z3883,(R Z7645 u98 98),(R u86 Z285 86)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4929 u20 20) u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2197,Z6119,Z2197,Z2197⟩,⟨(R u127 Z3164 127),(R Z6969 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,⟨(R u26 Z1395 26),Z5125,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2514 49),Z6248,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z7153 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,Z4456,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5437,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6496 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R Z7256 u82 82) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R Z7525 u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z967,Z4802,Z967,Z967⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨(R u127 Z3045 127),Z6806,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3990,(R (R Z7692 u98 98) u108 108),(R u79 Z343 79)⟩,⟨Z1287,(R Z4987 u76 76),Z1287,Z1287⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6170 u82 82),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3202,(R (R Z7039 u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z574,(R Z4206 u20 20),Z574,Z574⟩,⟨(R (R Z1443 u76 76) u90 90),Z5188,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2536 113),Z6304,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R Z7188 u82 82) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),Z4534,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),Z5463,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6558 u98 98),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3578,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3800,Z7571,(R u100 Z183 100)⟩,⟨(R Z1048 u22 22),Z4853,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5999,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3092,(R (R Z6846 u98 98) u118 118),Z3092,Z3092⟩⟩,⟨⟨Z377,Z4042,(R (R Z7737 u98 98) u110 110),Z377⟩,⟨(R u26 Z1304 26),(R Z5034 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2343 u110 110),(R (R Z6196 u82 82) u98 98),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3240 63),(R Z7086 u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4248 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z5245 u20 20),Z1482,Z1482⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6387 u88 88) u110 110),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3420,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z5594,Z1765,Z1765⟩,⟨(R u56 Z2875 56),Z6603,(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3632,Z7325,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35046 ok35046)
