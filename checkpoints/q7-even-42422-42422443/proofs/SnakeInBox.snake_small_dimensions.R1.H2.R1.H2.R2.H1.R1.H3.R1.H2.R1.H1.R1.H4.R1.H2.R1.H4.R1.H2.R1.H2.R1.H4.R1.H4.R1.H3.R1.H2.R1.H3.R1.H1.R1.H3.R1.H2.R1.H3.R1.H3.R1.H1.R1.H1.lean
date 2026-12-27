import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848737836482614) (lf 1098986073566904388) (lf 57349)) (node (lf 32439150206995) (lf 1080973873811882036) (lf 32439150206995) (lf 32439150206995)) (node (lf 123159866687688) (lf 122608834625572) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056383) (lf 990907375869984850) (lf 2056383) (lf 2056383))) (node (node (lf 9887580933094851559428) (lf 1135020366734786638) (lf 9002956972751445442630) (lf 9887580933094851559428)) (node (lf 1532085) (lf 927853686846767176) (lf 1532085) (lf 1532085)) (node (lf 141302345474209) (lf 115461540216914) (lf 141302345474209) (lf 141302345474209)) (node (lf 3522863) (lf 81366679322644) (lf 3522863) (lf 3522863))) (node (node (lf 14429642887) (lf 7896134284241535614992) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 1008923972329013334) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 122610043732050) (lf 132506789404873) (lf 132506789404873)) (node (lf 3318163) (lf 8560280123490093989908) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 112162266054696) (lf 6509830173) (lf 6509830173)) (node (lf 131405532684431) (lf 105014500835340) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461493) (lf 120955406614564) (lf 139104664461493) (lf 139104664461493)) (node (lf 900805692213452828) (lf 101166210482214) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 1335431) (lf 131954483085370) (lf 1044950574619754578) (lf 1335431)) (node (lf 64324987412517) (lf 918839889314185270) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855771) (lf 14966161444) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248952513) (lf 801722100888010764) (lf 17248952513) (lf 17248952513))) (node (node (lf 13892706439) (lf 1135026965952036954) (lf 1098993765584617552) (lf 13892706439)) (node (lf 516155) (lf 1080983770758856776) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 122610043617348) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 801722100888190996) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 8264925057125391384604) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 12819300447) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 134155385634932) (lf 16846250187) (lf 16846250187)) (node (lf 3195245) (lf 101167015542820) (lf 3195245) (lf 3195245))) (node (node (lf 417827) (lf 131954817695784) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 122610311200780) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 115457848393770) (lf 16577781943) (lf 16577781943)) (node (lf 100066497314856) (lf 1044932977064558634) (lf 100066497314856) (lf 100066497314856)))) (node (node (node (lf 13221568645) (lf 112163609403464) (lf 891820485607211076) (lf 13221568645)) (node (lf 65424633258023) (lf 963882482926272570) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861148) (lf 1098983323579875366) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3440913) (lf 12348375052) (lf 3440913) (lf 3440913))) (node (node (lf 12013707411) (lf 1080949682139791376) (lf 1098999269853921372) (lf 12013707411)) (node (lf 565315) (lf 117661435363414) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 122610043633734) (lf 7047258181) (lf 7047258181)) (node (lf 3260747) (lf 118759605043220) (lf 3260747) (lf 3260747))) (node (node (lf 121506840682645) (lf 918844285615931420) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175256455500754599946) (lf 105014501638182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 108860778528780) (lf 16040943791) (lf 16040943791)) (node (lf 3391869) (lf 945863679390810148) (lf 3391869) (lf 3391869))) (node (node (lf 127005875298439) (lf 16107110440) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241804309) (lf 882810540257738772) (lf 6241804309) (lf 6241804309)) (node (lf 16846315739) (lf 115461070061650) (lf 16846315739) (lf 16846315739)) (node (lf 837765199141748782) (lf 120952453726250) (lf 837765199141748782) (lf 837765199141748782)))) (node (node (node (lf 79174032212100) (lf 123158993305635) (lf 990910678431400004) (lf 79174032212100)) (node (lf 106115288719541) (lf 112163071918144) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 882803389875388466) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 111056043720716) (lf 3440927) (lf 3440927))) (node (node (lf 99516339626117) (lf 8265006115321614434320) (lf 99516339626117) (lf 99516339626117)) (node (lf 918844288368394372) (lf 9298122896727891165262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 122609103372362) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 909808493958610964) (lf 3424597) (lf 3424597))) (node (node (lf 1564833) (lf 1080977170736201756) (lf 1564833) (lf 1564833)) (node (lf 121509793849541) (lf 14967046280) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 81372987916308) (lf 16577880275) (lf 16577880275)) (node (lf 112163273441296) (lf 118761349333028) (lf 112163273441296) (lf 112163273441296))) (node (node (lf 11142328850567594852366) (lf 1080987067548958766) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 105013293449236) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975708) (lf 945864782526431302) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 112162266964020) (lf 1098979476094484530) (lf 112162266964020) (lf 112162266964020))))) (node (node (node (node (lf 90119) (lf 131954483052598) (lf 1098987173078532166) (lf 90119)) (node (lf 102816619602099) (lf 1135019268364009524) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694859) (lf 6375997476) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 120960775684188) (lf 1958079) (lf 1958079))) (node (node (lf 1206980094371930116) (lf 1008923977362178134) (lf 9003002008747719229510) (lf 1206980094371930116)) (node (lf 16980074653) (lf 131955087179848) (lf 16980074653) (lf 16980074653)) (node (lf 9445746397716005191840) (lf 127556168122472) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326259) (lf 81369229459476) (lf 3326259) (lf 3326259))) (node (node (lf 153933775552532) (lf 9298140877041540218896) (lf 153933775552532) (lf 153933775552532)) (node (lf 8486430125394151096454) (lf 1080987070501748826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 115455969452114) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473761) (lf 101166210138148) (lf 3473761) (lf 3473761))) (node (node (lf 4362346513) (lf 1135006070465789992) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998018190) (lf 107758515421196) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 134706416615604) (lf 91268592255014) (lf 134706416615604) (lf 134706416615604)) (node (lf 927848736091652124) (lf 101166210711590) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 1597579) (lf 900825489529700416) (lf 14497022060) (lf 1597579)) (node (lf 12416622771) (lf 1008918478931623990) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029609626) (lf 105014500868134) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 118757188075532) (lf 3187075) (lf 3187075))) (node (node (lf 1224996691971784716) (lf 1135030262339436640) (lf 1044956066809086032) (lf 1224996691971784716)) (node (lf 1564859) (lf 9298167929425630068808) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 107764958199876) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 1044916484390076436) (lf 3227973) (lf 3227973))) (node (node (lf 14698373275) (lf 8264952078723155656732) (lf 14698373275) (lf 14698373275)) (node (lf 128107668906181) (lf 120959097626716) (lf 128107668906181) (lf 128107668906181)) (node (lf 200119438647402) (lf 1098999263142862940) (lf 200119438647402) (lf 200119438647402)) (node (lf 3285391) (lf 97863783039012) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927599102173218) (lf 123158993305640) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 50033618214931) (lf 134148203995148) (lf 50033618214931) (lf 50033618214931)) (node (lf 1693423836756623476) (lf 134149546344490) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 109964249595944) (lf 111063023042602) (lf 109964249595944) (lf 109964249595944)))) (node (node (node (lf 4765048839) (lf 981894683016511560) (lf 972888583340376132) (lf 4765048839)) (node (lf 101717107957927) (lf 131953878564922) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766861) (lf 14966784042) (lf 139103053766861) (lf 139103053766861)) (node (lf 3424531) (lf 108863999754252) (lf 3424531) (lf 3424531))) (node (node (lf 12013756563) (lf 112159850037264) (lf 9003056064037875679324) (lf 12013756563)) (node (lf 1614019) (lf 119860458618970) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 108858899685446) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 1098979474081218580) (lf 3539279) (lf 3539279))) (node (node (lf 270359) (lf 900805695434719260) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 107761267105860) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 120955406614540) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539325) (lf 1098986069003108388) (lf 3539325) (lf 3539325))) (node (node (lf 1035927981061849222) (lf 918839888777314350) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852499013) (lf 1004411578487455764) (lf 7852499013) (lf 7852499013)) (node (lf 2072701) (lf 12349145196) (lf 2072701) (lf 2072701)) (node (lf 963865988708352046) (lf 118761349333034) (lf 963865988708352046) (lf 963865988708352046)))) (node (node (node (lf 109960827576454) (lf 16107798723) (lf 8560280149878373056580) (lf 109960827576454)) (node (lf 12886417590) (lf 927847084408291392) (lf 12886417590) (lf 12886417590)) (node (lf 778319) (lf 118759201955890) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 115454224498700) (lf 3195173) (lf 3195173))) (node (node (lf 98966046916740) (lf 918844284810625040) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630279) (lf 9298140911126400680014) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 122609640030288) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 118757188567060) (lf 3424599) (lf 3424599))) (node (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 14765629642) (lf 127556167729256) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 1044916486538067988) (lf 16309182643) (lf 16309182643)) (node (lf 1134996725959720976) (lf 14496399396) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 131403384938639) (lf 7084387492795500675124) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007711) (lf 1098987169857306694) (lf 1007711) (lf 1007711)) (node (lf 981883685752750132) (lf 9002920932959310135346) (lf 981883685752750132) (lf 981883685752750132))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793393975787578) (lf 115461069619280) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 963869284357554228) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 14497079332) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 1044956068956667996) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301985295) (lf 1135024764781297750) (lf 8117513259410799607882) (lf 5301985295)) (node (lf 1581213) (lf 8043708267617806041160) (lf 1581213) (lf 1581213)) (node (lf 876645) (lf 891820484734795844) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 1098959680723779604) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 112160655343644) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 1135039062123446362) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 120960775348316) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 1098969576328445988) (lf 3162467) (lf 3162467))) (node (node (lf 15100813469) (lf 102262634922024) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 6375997452) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147507) (lf 990883186614173734) (lf 8121147507) (lf 8121147507)) (node (lf 1008895937198424092) (lf 9002893904764476096550) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 1089541) (lf 963875884313002048) (lf 127555697737832) (lf 1089541)) (node (lf 16443154611) (lf 1080983769550897206) (lf 16443154611) (lf 16443154611)) (node (lf 53332555816989) (lf 882810541465698342) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 107756703219724) (lf 3293443) (lf 3293443))) (node (node (lf 87970662170760) (lf 138554572562556) (lf 134148204101712) (lf 87970662170760)) (node (lf 175926223028256) (lf 981897982155374670) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925283) (lf 1098986069003329604) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 7305712375291212873748) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 918836589034422300) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044953874296258756) (lf 9127583756) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927759) (lf 134153237332076) (lf 7449927759) (lf 7449927759)) (node (lf 3408249) (lf 12348686372) (lf 3408249) (lf 3408249))) (node (node (lf 1368103) (lf 981897974504865832) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 122605478903828) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056315) (lf 945853787410153522) (lf 2056315) (lf 2056315)) (node (lf 119857706909736) (lf 127555697705002) (lf 119857706909736) (lf 119857706909736)))) (node (node (node (lf 13355786375) (lf 109964249989192) (lf 118760409792580) (lf 13355786375)) (node (lf 135802102669463) (lf 1080973874617188416) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890863261) (lf 14497079338) (lf 123709890863261) (lf 123709890863261)) (node (lf 3490073) (lf 127555697704972) (lf 3490073) (lf 3490073))) (node (node (lf 1220629) (lf 918829991159250960) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1135030265090900064) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 111057050402890) (lf 16443580645) (lf 16443580645)) (node (lf 3260753) (lf 7748515297854340235284) (lf 3260753) (lf 3260753))) (node (node (lf 516123) (lf 981896879422521372) (lf 516123) (lf 516123)) (node (lf 120410282221707) (lf 111063493312586) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990771) (lf 81372987555860) (lf 1990771) (lf 1990771)) (node (lf 3506559) (lf 1044946171204288548) (lf 3506559) (lf 3506559))) (node (node (lf 162734700568614) (lf 7600959373956556062766) (lf 162734700568614) (lf 162734700568614)) (node (lf 1531287651155066948) (lf 122605479264276) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 14020102025499227619420) (lf 107761266982980) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 131954482987054) (lf 1044956066809085994) (lf 131954482987054) (lf 131954482987054)))) (node (node (node (lf 1812045835) (lf 963883583041880142) (lf 1098986069003436100) (lf 1812045835)) (node (lf 11585104751532957909018) (lf 8265123235300205346880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 97863783407666) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 7248412684) (lf 3162407) (lf 3162407))) (node (node (lf 188435) (lf 9298059812248247402512) (lf 188435) (lf 188435)) (node (lf 98530627489893313900199942) (lf 131955220742222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 122610311200848) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 972892978165727252) (lf 3391835) (lf 3391835))) (node (node (lf 1826967) (lf 981870488727535644) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 14966390892) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566579) (lf 9127149604) (lf 8389566579) (lf 8389566579)) (node (lf 783715955829489692) (lf 134148204101668) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 1974447) (lf 7600923348458071916596) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 122607492284452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 1098989368880562250) (lf 2105595) (lf 2105595)) (node (lf 131953475477556) (lf 1098976173398786098) (lf 131953475477556) (lf 131953475477556))))) (node (node (node (node (lf 1335429) (lf 963877535123947578) (lf 12348915792) (lf 1335429)) (node (lf 8929061900174174208146) (lf 1008905280631341108) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 122610311200804) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657838145) (lf 1099005861554978920) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892722831) (lf 131956026400858) (lf 1098997069891141706) (lf 13892722831)) (node (lf 16980025501) (lf 9298086864632337252424) (lf 16980025501) (lf 16980025501)) (node (lf 942115) (lf 945863686705791044) (lf 942115) (lf 942115)) (node (lf 3375425) (lf 7748380189865518874644) (lf 3375425) (lf 3375425))) (node (node (lf 10537361555) (lf 85769960357916) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687620) (lf 138554572243064) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742763) (lf 14497079404) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 5369053220) (lf 3342691) (lf 3342691))) (node (node (lf 1008911880453062800) (lf 1008911876090232872) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1513254010252492816) (lf 14496292876) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798647) (lf 12349145130) (lf 7986798647) (lf 7986798647)) (node (lf 89620667629596) (lf 9002956955159259398182) (lf 89620667629596) (lf 89620667629596)))) (node (node (node (lf 2483200005) (lf 131954483134528) (lf 7748524331441874059332) (lf 2483200005)) (node (lf 134702591025301) (lf 8265006138411358617658) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 122610043371558) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 101166210138124) (lf 3195149) (lf 3195149))) (node (node (lf 5570453523) (lf 702640709391581200) (lf 1098997070428012626) (lf 5570453523)) (node (lf 1581241) (lf 1135020369486250062) (lf 1581241) (lf 1581241)) (node (lf 8929278100447367282850) (lf 122608834707526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539273) (lf 891813891221798932) (lf 3539273) (lf 3539273))) (node (node (lf 10537361557) (lf 7600923335263932383260) (lf 10537361557) (lf 10537361557)) (node (lf 1044953874296242312) (lf 122605479723028) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194343) (lf 9127100428) (lf 16175194343) (lf 16175194343)) (node (lf 3539321) (lf 127555697704996) (lf 3539321) (lf 3539321))) (node (node (lf 88859811120685952419553314) (lf 119854821228584) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1089990970752647314) (lf 122605478952980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 107764488667204) (lf 16980599027) (lf 16980599027)) (node (lf 138549404860456) (lf 990900775847247914) (lf 138549404860456) (lf 138549404860456)))) (node (node (node (lf 13355901063) (lf 113263389466702) (lf 972892981386952772) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 963882483328925760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197264028) (lf 127550328922154) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440925) (lf 118760409694220) (lf 3440925) (lf 3440925))) (node (node (lf 172037) (lf 918834389205827600) (lf 172037) (lf 172037)) (node (lf 112713432342661) (lf 8043744299713359953998) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 122610043666506) (lf 1892455) (lf 1892455)) (node (lf 3227987) (lf 9002893894868871446548) (lf 3227987) (lf 3227987))) (node (node (lf 86441664369572614215221262) (lf 1135019266753396764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 14966390864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 101165002981396) (lf 16577896691) (lf 16577896691)) (node (lf 878287698908119056) (lf 120952453726244) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 10994736881380117200906) (lf 1135019267961356334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672278) (lf 122610043224084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599005) (lf 1044942874817134660) (lf 16980599005) (lf 16980599005)) (node (lf 819754099167117364) (lf 101167015788594) (lf 819754099167117364) (lf 819754099167117364)))) (node (node (node (lf 13624270987) (lf 131955220398115) (lf 118760544010310) (lf 13624270987)) (node (lf 16845856923) (lf 1008911877701107776) (lf 16845856923) (lf 16845856923)) (node (lf 106390194929471084095471648) (lf 122608835559494) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326251) (lf 127557845188620) (lf 3326251) (lf 3326251))) (node (node (lf 5838659603) (lf 1008918476381487120) (lf 5838659603) (lf 5838659603)) (node (lf 127007486189767) (lf 1080983771698380886) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 134148203872319) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178845) (lf 990910675210174484) (lf 3178845) (lf 3178845))) (node (node (lf 1318945) (lf 131951865298972) (lf 1318945) (lf 1318945)) (node (lf 100949364644899552838074382) (lf 105013292728332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131061) (lf 108860778528804) (lf 8121131061) (lf 8121131061)) (node (lf 819744752848519196) (lf 828760199111524390) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 16174817425) (lf 1080969475765305396) (lf 16174817425) (lf 16174817425)) (node (lf 123159866687688) (lf 107758515421220) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105535) (lf 127552476479568) (lf 2105535) (lf 2105535)) (node (lf 878304194132918326) (lf 118760410644548) (lf 878304194132918326) (lf 878304194132918326)))))) (node (node (node (node (node (lf 90117) (lf 981891933365026870) (lf 108863999836230) (lf 90117)) (node (lf 63225878454323) (lf 900818889574252596) (lf 63225878454323) (lf 63225878454323)) (node (lf 15034163400) (lf 111057050353700) (lf 15034163400) (lf 15034163400)) (node (lf 2023663) (lf 1044950571398529106) (lf 2023663) (lf 2023663))) (node (node (lf 1206973497100812292) (lf 1135020368882270286) (lf 1044953874094161990) (lf 1206973497100812292)) (node (lf 12550840477) (lf 963882483865796680) (lf 12550840477) (lf 12550840477)) (node (lf 141302345441441) (lf 14497079480) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162419) (lf 101165002162196) (lf 3162419) (lf 3162419))) (node (node (lf 14429905047) (lf 8043708236831480463376) (lf 14429905047) (lf 14429905047)) (node (lf 118211393151111) (lf 9298167937122211463254) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 990907373118521426) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375457) (lf 9003001981259928535060) (lf 3375457) (lf 3375457))) (node (node (lf 270353) (lf 963869282075574312) (lf 270353) (lf 270353)) (node (lf 1071978770998051014) (lf 122606686879756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754148) (lf 127552476479524) (lf 138554908754148) (lf 138554908754148)) (node (lf 900827138327379996) (lf 118759605190694) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 1597575) (lf 102265521111098) (lf 1098993770148298834) (lf 1597575)) (node (lf 64324987412501) (lf 918844287360761910) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 134153237332004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 101165002031116) (lf 17248821441) (lf 17248821441))) (node (node (lf 13892968591) (lf 131956429054048) (lf 127557845188688) (lf 13892968591)) (node (lf 516151) (lf 981894677983346760) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 990899676537126980) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 101165002211348) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 1080959578549895196) (lf 14698111123) (lf 14698111123)) (node (lf 128107668906183) (lf 107764958093380) (lf 128107668906183) (lf 128107668906183)) (node (lf 137454927306954) (lf 1044956066809110620) (lf 137454927306954) (lf 137454927306954)) (node (lf 3244397) (lf 882803388063301668) (lf 3244397) (lf 3244397))) (node (node (lf 1368227) (lf 113263388508200) (lf 1368227) (lf 1368227)) (node (lf 7718264915) (lf 127550328922124) (lf 7718264915) (lf 7718264915)) (node (lf 16577650871) (lf 14496628778) (lf 16577650871) (lf 16577650871)) (node (lf 102265520603176) (lf 1098976173398310954) (lf 102265520603176) (lf 102265520603176)))) (node (node (node (lf 13221666949) (lf 927851485340483656) (lf 9002902928456405270596) (lf 13221666949)) (node (lf 65424633159703) (lf 112162669264954) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890977997) (lf 1099000915765919782) (lf 123709890977997) (lf 123709890977997)) (node (lf 3457297) (lf 14495858700) (lf 3457297) (lf 3457297))) (node (node (lf 14161191059) (lf 702640714760290320) (lf 127557845221480) (lf 14161191059)) (node (lf 581699) (lf 1135024767532761174) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 990900776048754758) (lf 7047258149) (lf 7047258149)) (node (lf 3293515) (lf 990893083024130068) (lf 3293515) (lf 3293515))) (node (node (lf 14832378013) (lf 7600959364060951412764) (lf 14832378013) (lf 14832378013)) (node (lf 12175328513094792527882) (lf 122606687682598) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 9127460876) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 118760409694244) (lf 3416479) (lf 3416479))) (node (node (lf 819750800901554310) (lf 138554572242984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852417093) (lf 882786897200971796) (lf 7852417093) (lf 7852417093)) (node (lf 16846250203) (lf 14497022088) (lf 16846250203) (lf 16846250203)) (node (lf 864786796906020910) (lf 127550328799274) (lf 864786796906020910) (lf 864786796906020910)))) (node (node (node (lf 900799099506311300) (lf 123158993854560) (lf 1044953873959944260) (lf 900799099506311300)) (node (lf 105565532897460) (lf 1135019269169315904) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 1004410480989077554) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 945866977925742604) (lf 3490079) (lf 3490079))) (node (node (lf 810733704834072708) (lf 1080969473349386256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412634141899923931268) (lf 8265123242996786741326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1098989367538212938) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 7748542319452104507412) (lf 3539285) (lf 3539285))) (node (node (lf 1826977) (lf 927827293198991388) (lf 1826977) (lf 1826977)) (node (lf 120960038027460) (lf 120959097962588) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 945837294735736852) (lf 16577880243) (lf 16577880243)) (node (lf 981891930814890000) (lf 1098993765584617508) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 11142328850567594819598) (lf 9298167915131978907694) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 81371108990996) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 118760544469062) (lf 1056887) (lf 1056887)) (node (lf 112163273736244) (lf 972885283597484082) (lf 112163273736244) (lf 112163273736244))))) (node (node (node (node (lf 155655) (lf 100066497855542) (lf 111063023091786) (lf 155655)) (node (lf 100617462112403) (lf 8265069185507607035956) (lf 100617462112403) (lf 100617462112403)) (node (lf 104575551798932480008470554) (lf 14965932068) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445859000902036996286) (lf 127557845450856) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1171471) (lf 131955757965398) (lf 945866977925791818) (lf 1171471)) (node (lf 1581237) (lf 112163608789064) (lf 1581237) (lf 1581237)) (node (lf 1153045214564941984) (lf 12819300460) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424565) (lf 945837291111481364) (lf 3424565) (lf 3424565))) (node (node (lf 18790662164) (lf 131951059992592) (lf 18790662164) (lf 18790662164)) (node (lf 8486466154191170060422) (lf 1008926171352268890) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 122609640243282) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490145) (lf 91264834125860) (lf 3490145) (lf 3490145))) (node (node (lf 6509830161) (lf 131953609588776) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 108858027065356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 101166210940966) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 963859940924637212) (lf 1098979475289178150) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 1335443) (lf 112163072270400) (lf 134154915610740) (lf 1335443)) (node (lf 101716973740181) (lf 1080977172481032246) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 1004400584578973734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 1098959680723648524) (lf 3219847) (lf 3219847))) (node (node (lf 1225023081257508878) (lf 1135030264486920288) (lf 120953527566416) (lf 1225023081257508878)) (node (lf 1564855) (lf 131954818089032) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 107759388057668) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 1098959680723828756) (lf 3293509) (lf 3293509))) (node (node (lf 8043618171440365453450) (lf 1080962877084827676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119310502109321) (lf 127556167467103) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441399517284) (lf 1099000919389798492) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3482023) (lf 107764488110116) (lf 3482023) (lf 3482023))) (node (node (lf 10773348921001831055364) (lf 16107798568) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 134155384815628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693419988264583272) (lf 101167016247346) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 13691543592) (lf 12348686378) (lf 13691543592) (lf 13691543592)))) (node (node (node (lf 9597689991) (lf 1008916278633300040) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 135802102669491) (lf 918844288031850560) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733389981) (lf 107764957872170) (lf 121510733389981) (lf 121510733389981)) (node (lf 3375385) (lf 111063023042572) (lf 3375385) (lf 3375385))) (node (node (lf 14161240211) (lf 1008885487810969616) (lf 1099005860212736104) (lf 14161240211)) (node (lf 1630403) (lf 1135026966556016730) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 122608834936902) (lf 7852564549) (lf 7852564549)) (node (lf 3178833) (lf 7305793440084505690132) (lf 3178833) (lf 3178833))) (node (node (lf 778273) (lf 9298059818845317169180) (lf 778273) (lf 778273)) (node (lf 129206509478091) (lf 122608700948548) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 127552476479500) (lf 16175194345) (lf 16175194345)) (node (lf 3359103) (lf 118760543928356) (lf 3359103) (lf 3359103))) (node (node (lf 8486322024707295297670) (lf 8265006131814288850990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689621) (lf 909808494965243924) (lf 6241689621) (lf 6241689621)) (node (lf 70926889558125) (lf 134152767733876) (lf 70926889558125) (lf 70926889558125)) (node (lf 981880387217866798) (lf 120960775323690) (lf 981880387217866798) (lf 981880387217866798)))) (node (node (node (lf 109960827576452) (lf 13691543672) (lf 9003002007648207601732) (lf 109960827576452)) (node (lf 12886417588) (lf 9298086860234290741312) (lf 12886417588) (lf 12886417588)) (node (lf 1843423) (lf 122610043469874) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 14496169996) (lf 3227941) (lf 3227941))) (node (node (lf 810733704834072708) (lf 7896107262643771342864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 47834058006599) (lf 1080987069696442446) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 14496292944) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 990873288056635412) (lf 3490135) (lf 3490135))) (node (node (lf 1826971) (lf 1080981568782778396) (lf 1826971) (lf 1826971)) (node (lf 120960038027460) (lf 127552476479583) (lf 120960038027460) (lf 120960038027460)) (node (lf 9224480056519836713138) (lf 81372988145684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 89620666974236) (lf 134154915053604) (lf 89620666974236) (lf 89620666974236))) (node (node (lf 1071961176664227982) (lf 1080966177230372916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 105014500835364) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 111059801866314) (lf 974959) (lf 974959)) (node (lf 1008905283517022260) (lf 945853783786258482) (lf 1008905283517022260) (lf 1008905283517022260))))) (node (node (node (node (lf 1106053) (lf 900827140340645946) (lf 14497022032) (lf 1106053)) (node (lf 6863008549520194945170) (lf 8265123228703135580212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 14496292900) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 120955406745692) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956875) (lf 1135024766928781398) (lf 9002956974950468698186) (lf 9731956875)) (node (lf 2072769) (lf 8265069196502723313736) (lf 2072769) (lf 2072769)) (node (lf 876647) (lf 1004411581708681284) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 747678904822841364) (lf 3391803) (lf 3391803))) (node (node (lf 3959660571) (lf 927827290380107804) (lf 3959660571) (lf 3959660571)) (node (lf 57729259987013) (lf 1135026961187274842) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 122610312216668) (lf 7449976939) (lf 7449976939)) (node (lf 3228003) (lf 97859890659364) (lf 3228003) (lf 3228003))) (node (node (lf 12953329809) (lf 900825483422728232) (lf 12953329809) (lf 12953329809)) (node (lf 53331750363153) (lf 115455096930316) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 91268592795686) (lf 8121147495) (lf 8121147495)) (node (lf 1008913529384468508) (lf 118758396526630) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 1409392645) (lf 981890282822516800) (lf 1099005864776204392) (lf 1409392645)) (node (lf 134702322573461) (lf 981884782378696758) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369947) (lf 1004410480183771174) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 5369004044) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 138554572824700) (lf 990910679370924114) (lf 1204243)) (node (lf 175930450911294) (lf 1008919579919646798) (lf 175930450911294) (lf 175930450911294)) (node (lf 1990851) (lf 1099000917779185732) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 801722102901522452) (lf 3227975) (lf 3227975))) (node (node (lf 51129237020685) (lf 1080966175619760156) (lf 51129237020685) (lf 51129237020685)) (node (lf 972888033719779464) (lf 14966390796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449927727) (lf 134148204101727) (lf 7449927727) (lf 7449927727)) (node (lf 3424633) (lf 115461069619236) (lf 3424633) (lf 3424633))) (node (node (lf 30239724216359) (lf 131955757334568) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970954113218) (lf 860278798225293332) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 118759202291762) (lf 8389615707) (lf 8389615707)) (node (lf 123156241842216) (lf 12348915754) (lf 123156241842216) (lf 123156241842216)))) (node (node (node (lf 11208351879) (lf 1135017068199903304) (lf 1044942872669454404) (lf 11208351879)) (node (lf 100617327796375) (lf 900825486644019264) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 14496292906) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522841) (lf 12348915724) (lf 3522841) (lf 3522841))) (node (node (lf 172051) (lf 7084360451406527102992) (lf 172051) (lf 172051)) (node (lf 4899512325) (lf 16107798648) (lf 4899512325) (lf 4899512325)) (node (lf 15638241477) (lf 945866978798223434) (lf 15638241477) (lf 15638241477)) (node (lf 3293521) (lf 972885281584218132) (lf 3293521) (lf 3293521))) (node (node (lf 778267) (lf 1008918477186793500) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 111059801989194) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 747678911131074580) (lf 7852679251) (lf 7852679251)) (node (lf 3539327) (lf 1098989367538040868) (lf 3539327) (lf 3539327))) (node (node (lf 162734700568612) (lf 1080973873409228846) (lf 162734700568612) (lf 162734700568612)) (node (lf 1531287651155066900) (lf 945837291984273428) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 14020102025499227553884) (lf 945863683014803524) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 95668451344430) (lf 1099005860212703274) (lf 95668451344430) (lf 95668451344430)))) (node (node (node (lf 2885787659) (lf 981897979403911246) (lf 7748542346939895201862) (lf 2885787659)) (node (lf 11585104751532957843482) (lf 1080983770221985856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 122607492759602) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 134148203872268) (lf 3309863) (lf 3309863))) (node (node (lf 188423) (lf 927853683088670736) (lf 188423) (lf 188423)) (node (lf 98531217785703672605851654) (lf 1135039061318139982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 127550328922192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 8117513229723985657876) (lf 3440987) (lf 3440987))) (node (node (lf 1564815) (lf 9298140883638609985564) (lf 1564815) (lf 1564815)) (node (lf 61028331806795) (lf 134153237495924) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389599349) (lf 97865662087204) (lf 8389599349) (lf 8389599349)) (node (lf 878297595318222876) (lf 801731996492840998) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 1581201) (lf 7896071253637961613364) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061472918) (lf 12819300388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 115457848393808) (lf 2105591) (lf 2105591)) (node (lf 1135006073083625524) (lf 891820490707484740) (lf 1135006073083625524) (lf 1135006073083625524))))) (node (node (node (node (lf 1597573) (lf 981891933633462330) (lf 134152767570000) (lf 1597573)) (node (lf 8929061901273685835922) (lf 131953475911732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 127550328922148) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 134149546344556) (lf 17249050865) (lf 17249050865))) (node (node (lf 11745222795) (lf 131956026663002) (lf 9003002010946742485066) (lf 11745222795)) (node (lf 2072733) (lf 8265105225299742343240) (lf 2072733) (lf 2072733)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 972868788909555732) (lf 3408193) (lf 3408193))) (node (node (lf 10537361547) (lf 1134992876326158364) (lf 10537361547) (lf 10537361547)) (node (lf 1477237857751474244) (lf 105013293342740) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7449960523) (lf 14496399455) (lf 7449960523) (lf 7449960523)) (node (lf 3211625) (lf 115454224187428) (lf 3211625) (lf 3211625))) (node (node (lf 303139) (lf 131954280759336) (lf 303139) (lf 303139)) (node (lf 1513262256791076880) (lf 14967046156) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880279) (lf 107761266884650) (lf 16577880279) (lf 16577880279)) (node (lf 1134996726765027356) (lf 118758396756006) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 4630683653) (lf 105564055994432) (lf 972886384317087812) (lf 4630683653)) (node (lf 16443154581) (lf 918844287629197370) (lf 16443154581) (lf 16443154581)) (node (lf 6510321693) (lf 1044940128051331110) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 91264834125836) (lf 3244301) (lf 3244301))) (node (node (lf 82814444134824463330082835) (lf 7084252365015470014480) (lf 9003002015344788996178) (lf 82814444134824463330082835)) (node (lf 17248559289) (lf 981902380201885782) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 945864779774967878) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 909828289731313684) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230805) (lf 8265006121918684200988) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 12818907172) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 91268592222220) (lf 16175194319) (lf 16175194319)) (node (lf 3187075) (lf 12348915748) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 131956428505128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 1004400583371014164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 108864000294982) (lf 16980599019) (lf 16980599019)) (node (lf 138546787147816) (lf 111056043720746) (lf 138546787147816) (lf 138546787147816)))) (node (node (node (lf 13356032135) (lf 117661435977814) (lf 8117513256112264724548) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 981896881838440512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 134153237332010) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490077) (lf 108857020432396) (lf 3490077) (lf 3490077))) (node (node (lf 434197) (lf 918836588229115920) (lf 434197) (lf 434197)) (node (lf 125907571875973) (lf 8265105228598277226574) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 1004423676739420234) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 7748524305053594992660) (lf 3277139) (lf 3277139))) (node (node (lf 1319067) (lf 7896134290838605381660) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 115457848500306) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 882786899952435220) (lf 16846332147) (lf 16846332147)) (node (lf 89619861667856) (lf 127550328799268) (lf 89619861667856) (lf 89619861667856))) (node (node (lf 1433647) (lf 1080981569990737966) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 990873288258060308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719069) (lf 107761267212356) (lf 141304224719069) (lf 141304224719069)) (node (lf 878304193998700596) (lf 118759605289010) (lf 878304193998700596) (lf 878304193998700596)))) (node (node (node (lf 13624369291) (lf 131955221094478) (lf 108858899562566) (lf 13624369291)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450596896) (lf 122609103994954) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3359023) (lf 14496399372) (lf 3359023) (lf 3359023))) (node (node (lf 12282159251) (lf 131955086721040) (lf 12282159251) (lf 12282159251)) (node (lf 113812943986823) (lf 981902374564741206) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 134148203995216) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277149) (lf 1044953870738718740) (lf 3277149) (lf 3277149))) (node (node (lf 270365) (lf 1135039057962696732) (lf 270365) (lf 270365)) (node (lf 131405532717255) (lf 81370235961356) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329300533) (lf 9127460900) (lf 68727329300533) (lf 68727329300533)) (node (lf 878301993364799516) (lf 801732000385220646) (lf 878301993364799516) (lf 878301993364799516))) (node (node (lf 131954281660560) (lf 864790092555223092) (lf 131954281660560) (lf 131954281660560)) (node (lf 123159866687688) (lf 122608700391460) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 9127690320) (lf 2056439) (lf 2056439)) (node (lf 864791194952532022) (lf 990899682509815876) (lf 864791194952532022) (lf 864791194952532022)))))) (node (node (node (node (node (lf 155653) (lf 1008913531129298998) (lf 118760544862278) (lf 155653)) (node (lf 92487031301390908245950482) (lf 131955087015988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 122609103093796) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 115457848606802) (lf 2023615) (lf 2023615))) (node (node (lf 1206980094371930122) (lf 981902379597906006) (lf 118760544239686) (lf 1206980094371930122)) (node (lf 1532061) (lf 981896882375311432) (lf 1532061) (lf 1532061)) (node (lf 1153045214564942040) (lf 14967046328) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277107) (lf 882786895388770324) (lf 3277107) (lf 3277107))) (node (node (lf 153933775552532) (lf 8265105194513416765456) (lf 153933775552532) (lf 153933775552532)) (node (lf 8486466157489772093634) (lf 131955757613142) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080992019110461640) (lf 1004423677276291154) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408225) (lf 9003056024455457079316) (lf 3408225) (lf 3408225))) (node (node (lf 532513) (lf 1008905279020367912) (lf 532513) (lf 532513)) (node (lf 999912930287337614) (lf 12819300364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041812513980596) (lf 9127690276) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 112163273539612) (lf 990893084232089638) (lf 112163273539612) (lf 112163273539612)))) (node (node (node (lf 1204363) (lf 1135009371618508858) (lf 120960776077404) (lf 1204363)) (node (lf 64324987297813) (lf 1080973873946099766) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 134148203995172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1157563658807279808) (lf 882786895388639244) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 7600842263877932630150) (lf 131956429316192) (lf 14496399440) (lf 7600842263877932630150)) (node (lf 516143) (lf 9298140907827865796680) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1004423676336767044) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 81369229508628) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 7084360458003596869660) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125705) (lf 115461539487826) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441399517284) (lf 120953527591004) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309933) (lf 891810587452260388) (lf 3309933) (lf 3309933))) (node (node (lf 1466531) (lf 117661435084840) (lf 1466531) (lf 1466531)) (node (lf 7718199315) (lf 7248535564) (lf 7718199315) (lf 7718199315)) (node (lf 1112522164304265398) (lf 120955406614570) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 105564055535656) (lf 107764488110122) (lf 105564055535656) (lf 105564055535656)))) (node (node (node (lf 107762072748165) (lf 927851487487967304) (lf 909834882237677636) (lf 107762072748165)) (node (lf 11437512784544503578646) (lf 981886981401952314) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139103322218715) (lf 12348547114) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490065) (lf 97861903990796) (lf 3490065) (lf 3490065))) (node (node (lf 12013723795) (lf 9297861653864642740240) (lf 1099005866923688040) (lf 12013723795)) (node (lf 614467) (lf 1008926176989413466) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1004423676470984774) (lf 7852630117) (lf 7852630117)) (node (lf 3342667) (lf 1044936278552674324) (lf 3342667) (lf 3342667))) (node (node (lf 14832345237) (lf 8043681221830785957916) (lf 14832345237) (lf 14832345237)) (node (lf 12175328519691862294538) (lf 12818907178) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 115457848393740) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 1044942872669356068) (lf 3441021) (lf 3441021))) (node (node (lf 1035927981531652258) (lf 138546787581992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5570600981) (lf 1004410478975811604) (lf 5570600981) (lf 5570600981)) (node (lf 16846119099) (lf 120958628200540) (lf 16846119099) (lf 16846119099)) (node (lf 112161864310830) (lf 7248412714) (lf 112161864310830) (lf 112161864310830)))) (node (node (node (lf 900799099506311300) (lf 123158994116704) (lf 118760410021956) (lf 900799099506311300)) (node (lf 105565532897460) (lf 8265069192104676802624) (lf 105565532897460) (lf 105565532897460)) (node (lf 778331) (lf 1004411580500721714) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 118760812396556) (lf 3522847) (lf 3522847))) (node (node (lf 85771907383428) (lf 864770301345923088) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 1080983771161509966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 1099000918181838922) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 9002920916466635718676) (lf 3359063) (lf 3359063))) (node (node (lf 1269911) (lf 9298086840443081441308) (lf 1269911) (lf 1269911)) (node (lf 120960038027460) (lf 120955406639196) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 118757189025812) (lf 16846315731) (lf 16846315731)) (node (lf 131952335257616) (lf 120960775323684) (lf 131952335257616) (lf 131952335257616))) (node (node (lf 11745419407) (lf 131953073258542) (lf 11745419407) (lf 11745419407)) (node (lf 119311441649815) (lf 122605479493652) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056863) (lf 1044943974328762438) (lf 1056863) (lf 1056863)) (node (lf 927840490224205876) (lf 9002893911361545863218) (lf 927840490224205876) (lf 927840490224205876))))) (node (node (node (node (lf 286739) (lf 1135007172595253302) (lf 118760813297738) (lf 286739)) (node (lf 133602945179827) (lf 927840487338524724) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 115455096930340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 14496628844) (lf 2105473) (lf 2105473))) (node (node (lf 3154255887) (lf 131955758227542) (lf 1098989367538090058) (lf 3154255887)) (node (lf 12953493661) (lf 1135019269706186824) (lf 12953493661) (lf 12953493661)) (node (lf 1153045214564909216) (lf 14966784108) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359031) (lf 118757188206612) (lf 3359031) (lf 3359031))) (node (node (lf 18790744086) (lf 1134986279257047056) (lf 18790744086) (lf 18790744086)) (node (lf 8486466157489704943750) (lf 9298167939321234718810) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582792) (lf 1098993765584724050) (lf 131957033582792) (lf 131957033582792)) (node (lf 3514795) (lf 118758396182564) (lf 3514795) (lf 3514795))) (node (node (lf 6510092321) (lf 112162668757032) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412361) (lf 122608834625548) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908639412) (lf 91268592566310) (lf 138554908639412) (lf 138554908639412)) (node (lf 963877533110681628) (lf 7748515307749944885286) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 1597587) (lf 112163273834560) (lf 1044956072177893468) (lf 1597587)) (node (lf 134702591025331) (lf 1080981570527608886) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 105015709843494) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 91262015537164) (lf 3260675) (lf 3260675))) (node (node (lf 9731956873) (lf 16107462776) (lf 1098999263142838352) (lf 9731956873)) (node (lf 1564847) (lf 1135039060915486792) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 122608700719172) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 828760197903564820) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 810733702887145500) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 134153237332063) (lf 128106595131529) (lf 128106595131529)) (node (lf 200119438647396) (lf 127550597431391) (lf 200119438647396) (lf 200119438647396)) (node (lf 3252619) (lf 108863999754276) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 13691191336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 133605361377491) (lf 105013292859412) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623464) (lf 882803392626851890) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 113260637044776) (lf 115461069619242) (lf 113260637044776) (lf 113260637044776)))) (node (node (node (lf 10134560903) (lf 131954818441288) (lf 9002920942854914785348) (lf 10134560903)) (node (lf 101717107859607) (lf 7600959383852160712768) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 107758515421226) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408153) (lf 12348686348) (lf 3408153) (lf 3408153))) (node (node (lf 14161436819) (lf 131951059337232) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 131956429389920) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1098987168514957382) (lf 7852564517) (lf 7852564517)) (node (lf 3211601) (lf 7453367392674450538516) (lf 3211601) (lf 3211601))) (node (node (lf 221207) (lf 927853683893977116) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 108860778733638) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952553) (lf 9127690252) (lf 17248952553) (lf 17248952553)) (node (lf 3383707) (lf 1098987168514752548) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241189) (lf 864786794020339758) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852498965) (lf 1004413777510744084) (lf 7852498965) (lf 7852498965)) (node (lf 68727329366109) (lf 891820487486259268) (lf 68727329366109) (lf 68727329366109)) (node (lf 1008901984982138926) (lf 14496399402) (lf 1008901984982138926) (lf 1008901984982138926)))) (node (node (node (lf 1138699) (lf 13691805816) (lf 1044942872938086468) (lf 1138699)) (node (lf 1531963) (lf 8043744292016778559552) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1004423675128807474) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 120952453726220) (lf 3309861) (lf 3309861))) (node (node (lf 98966516703364) (lf 8043681215233716191248) (lf 98966516703364) (lf 98966516703364)) (node (lf 56630687948871) (lf 1008919574282502222) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 14967046224) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 81371108868116) (lf 3539287) (lf 3539287))) (node (node (lf 1237135) (lf 8265123215508996046876) (lf 1237135) (lf 1237135)) (node (lf 14765629636) (lf 12818907244) (lf 14765629636) (lf 14765629636)) (node (lf 2007157) (lf 1098959682066612244) (lf 2007157) (lf 2007157)) (node (lf 85766403588124) (lf 127550597431332) (lf 85766403588124) (lf 85766403588124))) (node (node (lf 1581231) (lf 7379562419573154644020) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061571270) (lf 12818137124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974943) (lf 118760812904522) (lf 974943) (lf 974943)) (node (lf 131953475354659) (lf 97863783284786) (lf 131953475354659) (lf 131953475354659))))) (node (node (node (node (lf 1138821) (lf 112163273785402) (lf 120958627840080) (lf 1138821)) (node (lf 8929061901273753084066) (lf 981883682867068980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 14967046180) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034785) (lf 1098999264485212252) (lf 8658034785) (lf 8658034785))) (node (node (lf 9731956871) (lf 1008926174237950042) (lf 1044953874362597450) (lf 9731956871)) (node (lf 1482909) (lf 1080977173688991816) (lf 1482909) (lf 1482909)) (node (lf 942183) (lf 1004413780731969604) (lf 942183) (lf 942183)) (node (lf 3506491) (lf 828753600833699860) (lf 3506491) (lf 3506491))) (node (node (lf 6107144219) (lf 1008892084880736284) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874311) (lf 131956428701792) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 127557845188703) (lf 8255283307) (lf 8255283307)) (node (lf 3260771) (lf 12348375076) (lf 3260771) (lf 3260771))) (node (node (lf 15100813457) (lf 112163071459368) (lf 15100813457) (lf 15100813457)) (node (lf 1513262256791076936) (lf 122609640030220) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121147479) (lf 1098969577671262246) (lf 8121147479) (lf 8121147479)) (node (lf 131952335355932) (lf 990883183661285414) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 2483134469) (lf 1008911880586788928) (lf 134152767570028) (lf 2483134469)) (node (lf 12416622741) (lf 1080987068085829686) (lf 12416622741) (lf 12416622741)) (node (lf 6241869853) (lf 1004411579695415334) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 14495809548) (lf 3326211) (lf 3326211))) (node (node (lf 3422724115) (lf 138549404860536) (lf 1044953874899468370) (lf 3422724115)) (node (lf 1441222253865320480) (lf 131955221430350) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990819) (lf 909835982755938374) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 801722104780570644) (lf 3293511) (lf 3293511))) (node (node (lf 10478164982626875818004) (lf 7379562406379015110684) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1044945627757707400) (lf 105013293678612) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 134155384815724) (lf 7449731119) (lf 7449731119)) (node (lf 3449251) (lf 14497021988) (lf 3449251) (lf 3449251))) (node (node (lf 56628003282983) (lf 1008926169741606952) (lf 56628003282983) (lf 56628003282983)) (node (lf 981902380672499858) (lf 1004393986301149204) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615675) (lf 97865662562354) (lf 8389615675) (lf 8389615675)) (node (lf 16107462696) (lf 134152767569962) (lf 16107462696) (lf 16107462696)))) (node (node (node (lf 13355835527) (lf 113263389204558) (lf 107759387934788) (lf 13355835527)) (node (lf 135801968418983) (lf 9298059838636526469184) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053652125) (lf 14967046186) (lf 139103053652125) (lf 139103053652125)) (node (lf 3375389) (lf 134152767569932) (lf 3375389) (lf 3375389))) (node (node (lf 3557007381) (lf 1080962876279521296) (lf 3557007381) (lf 3557007381)) (node (lf 11953940559313576148996) (lf 138554572898428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1004418179181199434) (lf 16443547845) (lf 16443547845)) (node (lf 3342673) (lf 8117450179329202356244) (lf 3342673) (lf 3342673))) (node (node (lf 188431) (lf 131955086819356) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 122609103601738) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 81372987605012) (lf 7852679219) (lf 7852679219)) (node (lf 138551552344099) (lf 115454224498724) (lf 138551552344099) (lf 138551552344099))) (node (node (lf 32438747488267) (lf 927853685101936686) (lf 32438747488267) (lf 32438747488267)) (node (lf 1531287650483863572) (lf 1004418175557320724) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 139105067245789) (lf 118760410251332) (lf 139105067245789) (lf 139105067245789)) (node (lf 1135002774548742190) (lf 882806693980307506) (lf 1135002774548742190) (lf 1135002774548742190)))) (node (node (node (lf 5033271307) (lf 981897981551394894) (lf 9002920943954426413126) (lf 5033271307)) (node (lf 12550824091) (lf 9298140903429819285568) (lf 12550824091) (lf 12550824091)) (node (lf 12987084341976450695248) (lf 1099000916571226162) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424553) (lf 118761349333004) (lf 3424553) (lf 3424553))) (node (node (lf 450583) (lf 963882480107700240) (lf 450583) (lf 450583)) (node (lf 98531217821732469624815622) (lf 1135020364117508174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7248535632) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 8560235087493820203028) (lf 3490139) (lf 3490139))) (node (node (lf 1826959) (lf 1080987066340999196) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 134149546344543) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 12349145124) (lf 68727597867061) (lf 68727597867061)) (node (lf 810737553593761820) (lf 101166210170918) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 1974465) (lf 8043645206227906461748) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 14966784036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 14496628816) (lf 2105583) (lf 2105583)) (node (lf 1135014320561684532) (lf 107764488208452) (lf 1135014320561684532) (lf 1135014320561684532))))) (node (node (node (node (lf 1138823) (lf 1008913531397734458) (lf 118761350168658) (lf 1138823)) (node (lf 1482805) (lf 1135039059573309492) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 12818677796) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050849) (lf 81366276538380) (lf 17249050849) (lf 17249050849))) (node (node (lf 13892706443) (lf 119854821228579) (lf 990907372917112912) (lf 13892706443)) (node (lf 1135012671697354908) (lf 1080981571735568456) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892581) (lf 1004418178778546244) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 747678909252026388) (lf 3440961) (lf 3440961))) (node (node (lf 12550643867) (lf 7379481341585722294300) (lf 12550643867) (lf 12550643867)) (node (lf 119310502125765) (lf 12818571306) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 14967046252) (lf 7181262891) (lf 7181262891)) (node (lf 3309929) (lf 14495858724) (lf 3309929) (lf 3309929))) (node (node (lf 319523) (lf 105561169854504) (lf 319523) (lf 319523)) (node (lf 1513262256791027728) (lf 120959097602060) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880247) (lf 111059801817130) (lf 16577880247) (lf 16577880247)) (node (lf 1135014318951071772) (lf 1098969576329019430) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 4630814725) (lf 1135012670153392192) (lf 8117459212916736180292) (lf 4630814725)) (node (lf 1098979476296319124) (lf 1080973874214535226) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 105014501408806) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293453) (lf 118758396182540) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 7379400270195359711248) (lf 9003056058540317540434) (lf 10134659219)) (node (lf 12953526433) (lf 1008923977966157910) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 1004418178912763974) (lf 7315726437) (lf 7315726437)) (node (lf 3195211) (lf 101165002522644) (lf 3195211) (lf 3195211))) (node (node (lf 14832345243) (lf 1080969474154692636) (lf 14832345243) (lf 14832345243)) (node (lf 58829979639883) (lf 9127583780) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 12349145100) (lf 16175194287) (lf 16175194287)) (node (lf 3219847) (lf 134152767569956) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 123153356161064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241804357) (lf 105015709696020) (lf 6241804357) (lf 6241804357)) (node (lf 16980599003) (lf 111063023550538) (lf 16980599003) (lf 16980599003)) (node (lf 810743601377476654) (lf 118760812396586) (lf 810743601377476654) (lf 810743601377476654)))) (node (node (node (lf 110510650499207) (lf 119860458971226) (lf 8560235113882099269700) (lf 110510650499207)) (node (lf 9076653869361651826838) (lf 1008918479602712640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763637916) (lf 134148203995178) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522845) (lf 118760543928332) (lf 3522845) (lf 3522845))) (node (node (lf 3557007381) (lf 7379562399781945344016) (lf 3557007381) (lf 3557007381)) (node (lf 125907840311429) (lf 1080981572138221646) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 1044946171204460618) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 972886381095862292) (lf 3375445) (lf 3375445))) (node (node (lf 1319063) (lf 8043708243428550230044) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 122609640472658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 891794099207192596) (lf 16443662547) (lf 16443662547)) (node (lf 783715955024183312) (lf 7248412708) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 61026049810471) (lf 8265123225404600696878) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 1004423673115541524) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050869) (lf 1098986070345678916) (lf 17249050869) (lf 17249050869)) (node (lf 900818892459933748) (lf 1044936280565940274) (lf 900818892459933748) (lf 900818892459933748)))) (node (node (node (lf 111061010333835) (lf 131955221356622) (lf 1098987168514834502) (lf 111061010333835)) (node (lf 1581243) (lf 131954281218112) (lf 1581243) (lf 1581243)) (node (lf 141302345474265) (lf 12819300432) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440943) (lf 134154915053580) (lf 3440943) (lf 3440943))) (node (node (lf 14429642899) (lf 112159850692624) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 9298140915524447191126) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004648) (lf 134155384815696) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293533) (lf 118757188796436) (lf 3293533) (lf 3293533))) (node (node (lf 2214830097) (lf 112161863352360) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 122605478772748) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 115457848393764) (lf 8389566517) (lf 8389566517)) (node (lf 878304192388087836) (lf 882806693175001126) (lf 878304192388087836) (lf 878304192388087836))) (node (node (lf 1466419) (lf 9298023803242437673012) (lf 1466419) (lf 1466419)) (node (lf 15034163414) (lf 108864469516324) (lf 15034163414) (lf 15034163414)) (node (lf 2056431) (lf 134149546344528) (lf 2056431) (lf 2056431)) (node (lf 900827140072210486) (lf 1044942878038360132) (lf 900827140072210486) (lf 900827140072210486)))))) (node (node (node (node (node (lf 548869) (lf 131953610481718) (lf 1044943977549987910) (lf 548869)) (node (lf 92487031319405306755432466) (lf 112162266611764) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 12818448420) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1098993766927073362) (lf 1958111) (lf 1958111))) (node (node (lf 1206980094170578948) (lf 1008923975214694486) (lf 1098997069622706246) (lf 1206980094170578948)) (node (lf 2072763) (lf 1008918480139583560) (lf 2072763) (lf 2072763)) (node (lf 1013431976714764448) (lf 122610311954524) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309875) (lf 891794094777729044) (lf 3309875) (lf 3309875))) (node (node (lf 153933775552532) (lf 8265123208911926280208) (lf 153933775552532) (lf 153933775552532)) (node (lf 7896134315035445444742) (lf 1135039061855010902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957033582820) (lf 1044950569250971730) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440993) (lf 1098959680724369428) (lf 3440993) (lf 3440993))) (node (node (lf 794657) (lf 131953475354664) (lf 794657) (lf 794657)) (node (lf 1071978770998050958) (lf 107764957872140) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754100) (lf 134149546344484) (lf 138554908754100) (lf 138554908754100)) (node (lf 927831143905607708) (lf 1044936279760633894) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 1335435) (lf 1135014320964337722) (lf 127557845844072) (lf 1335435)) (node (lf 1387172460461703188) (lf 927853685638807606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675162) (lf 134155384815652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 81369229328396) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 123156242038880) (lf 134154915053648) (lf 1187857)) (node (lf 1581247) (lf 1080987069293789256) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 118757188255764) (lf 3195205) (lf 3195205))) (node (node (lf 14698111115) (lf 7379508363183486566428) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147913) (lf 14497079391) (lf 128106595147913) (lf 128106595147913)) (node (lf 200118431989860) (lf 122610311331932) (lf 200118431989860) (lf 200118431989860)) (node (lf 3342701) (lf 97861903990820) (lf 3342701) (lf 3342701))) (node (node (lf 10773132748219717271556) (lf 119860458373160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 63228026216531) (lf 134153237331980) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 127552476479530) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 105557613084712) (lf 108863999754282) (lf 105557613084712) (lf 105557613084712)))) (node (node (node (lf 1105927) (lf 963880284506996808) (lf 7748542345840383574084) (lf 1105927)) (node (lf 11437512784544503480342) (lf 1080987068354265146) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709890977949) (lf 12819300394) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522833) (lf 107764488110092) (lf 3522833) (lf 3522833))) (node (node (lf 14161207443) (lf 864770297587630096) (lf 134154915053676) (lf 14161207443)) (node (lf 680003) (lf 131956026736730) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1044943972181205062) (lf 7315693637) (lf 7315693637)) (node (lf 3490127) (lf 101165002752020) (lf 3490127) (lf 3490127))) (node (node (lf 990879889489084564) (lf 1080973872201269276) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385788735498) (lf 12819300488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 14496628748) (lf 16040714415) (lf 16040714415)) (node (lf 3506557) (lf 107759387836452) (lf 3506557) (lf 3506557))) (node (node (lf 1035923583015338118) (lf 918836590242381870) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852417045) (lf 891794096455729172) (lf 7852417045) (lf 7852417045)) (node (lf 9298289549712696230074) (lf 127555697967208) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 112163273687086) (lf 134148203872298) (lf 112163273687086) (lf 112163273687086)))) (node (node (node (lf 109960357789828) (lf 16107798691) (lf 1098997069488488516) (lf 109960357789828)) (node (lf 105565532897460) (lf 1080977173152120896) (lf 105565532897460) (lf 105565532897460)) (node (lf 778327) (lf 97862910869554) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 1098989367538040844) (lf 3178789) (lf 3178789))) (node (node (lf 98966516703378) (lf 9298023783451228373008) (lf 98966516703378) (lf 98966516703378)) (node (lf 1026932878448541828) (lf 981897976518230094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 115455096930384) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 945837291111841812) (lf 3408215) (lf 3408215))) (node (node (lf 1269903) (lf 8043744272225569259548) (lf 1269903) (lf 1269903)) (node (lf 13758972100) (lf 122610311561308) (lf 13758972100) (lf 13758972100)) (node (lf 16846315699) (lf 990873291009523732) (lf 16846315699) (lf 16846315699)) (node (lf 89619862323216) (lf 127557845188644) (lf 89619862323216) (lf 89619862323216))) (node (node (lf 16040452263) (lf 7896026217641687826484) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164807) (lf 1098959680724262932) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 108860778840134) (lf 1007735) (lf 1007735)) (node (lf 963869287243235380) (lf 9002902918560800620594) (lf 963869287243235380) (lf 963869287243235380))))) (node (node (node (node (lf 548883) (lf 1135014320695902262) (lf 1044946176573243466) (lf 548883)) (node (lf 133603213615283) (lf 1080981570393391156) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 122609640030244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 134154915217524) (lf 8658067577) (lf 8658067577))) (node (node (lf 5301739535) (lf 117658683899990) (lf 972892981789605962) (lf 5301739535)) (node (lf 16980123829) (lf 7896134315027861192776) (lf 16980123829) (lf 16980123829)) (node (lf 843877) (lf 134153237889140) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 81371108507668) (lf 3424567) (lf 3424567))) (node (node (lf 18790744084) (lf 810733698323644444) (lf 18790744084) (lf 18790744084)) (node (lf 1646665) (lf 131956026048602) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 1099000918718709842) (lf 131957033566408) (lf 131957033566408)) (node (lf 3539297) (lf 91266713174052) (lf 3539297) (lf 3539297))) (node (node (lf 10805813393) (lf 131953878057000) (lf 10805813393) (lf 10805813393)) (node (lf 44535523123217) (lf 111057050353676) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023543) (lf 118758396985382) (lf 2023543) (lf 2023543)) (node (lf 981891931620196380) (lf 972885282792177702) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 7158066364012550996100) (lf 927847087293972544) (lf 1098999267706437724) (lf 7158066364012550996100)) (node (lf 12148170901) (lf 8265123229802647207990) (lf 12148170901) (lf 12148170901)) (node (lf 6510321755) (lf 122607895887910) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 12348325900) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 16107724920) (lf 127550597431376) (lf 10805715081)) (node (lf 1581121) (lf 1135017065582624840) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1098986074036666436) (lf 1990891) (lf 1990891)) (node (lf 3162439) (lf 7231925398996240449556) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 918834390011133980) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107668906121) (lf 12818907148) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 1099005860212703327) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 111063023042596) (lf 3375481) (lf 3375481))) (node (node (lf 10773348927598900822020) (lf 138552156323880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410953375891) (lf 81370236092436) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756607080) (lf 97865662332978) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 117658683621416) (lf 14497021994) (lf 117658683621416) (lf 117658683621416)))) (node (node (node (lf 11208302727) (lf 131954817695811) (lf 945863679390908484) (lf 11208302727)) (node (lf 135802102669479) (lf 8043681241621995257920) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218701) (lf 122608834625578) (lf 139103322218701) (lf 139103322218701)) (node (lf 3424537) (lf 14497021964) (lf 3424537) (lf 3424537))) (node (node (lf 7748434236364146507923) (lf 1134986279256391696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 123158993502304) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1099000917913403462) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 882786896194338836) (lf 3244369) (lf 3244369))) (node (node (lf 221199) (lf 963882480913006620) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 122608835166278) (lf 129207314784459) (lf 129207314784459)) (node (lf 140753663541480) (lf 134149546344460) (lf 140753663541480) (lf 140753663541480)) (node (lf 3441023) (lf 118760812396580) (lf 3441023) (lf 3441023))) (node (node (lf 162730472685604) (lf 9298023799943902789678) (lf 162730472685604) (lf 162730472685604)) (node (lf 7852302357) (lf 81370236452884) (lf 7852302357) (lf 7852302357)) (node (lf 14020102025499227619436) (lf 909834885995774020) (lf 14020102025499227619436) (lf 14020102025499227619436)) (node (lf 131953073610798) (lf 134154915053610) (lf 131953073610798) (lf 131953073610798)))) (node (node (node (lf 1006739467) (lf 138552156905596) (lf 9003056050843736145988) (lf 1006739467)) (node (lf 32439015923739) (lf 1080981571198697536) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1044932977064927282) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 127550328799244) (lf 3326245) (lf 3326245))) (node (node (lf 1237015) (lf 1080973871395962896) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848834) (lf 9298167932724164952142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 120952655151184) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 1098959680724140052) (lf 3359067) (lf 3359067))) (node (node (lf 1564823) (lf 1080983767806066716) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 9127690335) (lf 1695823) (lf 1695823)) (node (lf 8121131123) (lf 91268592222244) (lf 8121131123) (lf 8121131123)) (node (lf 107212853018652) (lf 1099005860212703268) (lf 107212853018652) (lf 107212853018652))) (node (node (lf 1433745) (lf 918839889179967540) (lf 1433745) (lf 1433745)) (node (lf 8191327264458147414166) (lf 14965620772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138689183988937637950) (lf 111059802095690) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 131953476263988) (lf 1098976173398556722) (lf 131953476263988) (lf 131953476263988))))) (node (node (node (node (lf 1204357) (lf 927848738104918074) (lf 127555697705040) (lf 1204357)) (node (lf 8929043885775664726162) (lf 1080987067951611956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 120952655151140) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034753) (lf 127552476512360) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745239183) (lf 1008926176385433690) (lf 118760812675146) (lf 11745239183)) (node (lf 2072757) (lf 927851482454802504) (lf 2072757) (lf 2072757)) (node (lf 942187) (lf 107758515519556) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 131951864643612) (lf 6107389979) (lf 6107389979)) (node (lf 57729796874309) (lf 1135039062526099552) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 127558315868264) (lf 7315742795) (lf 7315742795)) (node (lf 3309923) (lf 107756703268900) (lf 3309923) (lf 3309923))) (node (node (lf 15101075617) (lf 927847081589604392) (lf 15101075617) (lf 15101075617)) (node (lf 12396644407632502259728) (lf 14497079308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 97865662087210) (lf 8121147447) (lf 8121147447)) (node (lf 131954482839580) (lf 91266713518118) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 4630618117) (lf 131954281570368) (lf 891820483728162884) (lf 4630618117)) (node (lf 16443187381) (lf 918839889582620730) (lf 16443187381) (lf 16443187381)) (node (lf 68725718605853) (lf 118760074952742) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178765) (lf 801731996492808204) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 138551552344184) (lf 118761349546066) (lf 5570207763)) (node (lf 1441222253865320480) (lf 113263388852302) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1597603) (lf 108858027147334) (lf 1597603) (lf 1597603)) (node (lf 3424585) (lf 882806691967041556) (lf 3424585) (lf 3424585))) (node (node (lf 10478164982626875817996) (lf 918839887569354780) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1044953874296258696) (lf 81372988039188) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194347) (lf 81372987424780) (lf 16175194347) (lf 16175194347)) (node (lf 3506553) (lf 120958627840036) (lf 3506553) (lf 3506553))) (node (node (lf 30239724199943) (lf 131956025802792) (lf 30239724199943) (lf 30239724199943)) (node (lf 1089988771729391762) (lf 105013292908564) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 1098976174741028914) (lf 8255135803) (lf 8255135803)) (node (lf 10939727912) (lf 118760409694250) (lf 10939727912) (lf 10939727912)))) (node (node (node (lf 11208417415) (lf 113263388508227) (lf 1098986069003206724) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 927853686309896256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520908) (lf 122610311200810) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3391773) (lf 107757508788236) (lf 3391773) (lf 3391773))) (node (node (lf 237589) (lf 810727105817378832) (lf 237589) (lf 237589)) (node (lf 125907840344261) (lf 138552156323960) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155989721284) (lf 118760812568650) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162451) (lf 8560172037099036901396) (lf 3162451) (lf 3162451))) (node (node (lf 778263) (lf 112160655999004) (lf 778263) (lf 778263)) (node (lf 8634058124478226456770) (lf 9127583824) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 801722106659618836) (lf 7718199347) (lf 7718199347)) (node (lf 734172510832263184) (lf 14496170020) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 10994736874783047434250) (lf 1008918478394753070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 118757188689940) (lf 1761367) (lf 1761367)) (node (lf 16980599029) (lf 990899679288590404) (lf 16980599029) (lf 16980599029)) (node (lf 1135014320159031342) (lf 891813893235064882) (lf 1135014320159031342) (lf 1135014320159031342)))) (node (node (node (lf 5033517067) (lf 1008919579315667022) (lf 945864778902536262) (lf 5033517067)) (node (lf 16845856947) (lf 1080987068756918336) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450695200) (lf 107764958822468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162411) (lf 120960775323660) (lf 3162411) (lf 3162411))) (node (node (lf 712727) (lf 981896878617214992) (lf 712727) (lf 712727)) (node (lf 118211393167559) (lf 8265123247394833252438) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273269289) (lf 14966161488) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539291) (lf 9002956945263654748180) (lf 3539291) (lf 3539291))) (node (node (lf 8191210140627507527822) (lf 9298167905236374257692) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 134155384979572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131109) (lf 107761266884644) (lf 8121131109) (lf 8121131109)) (node (lf 878300893853155356) (lf 1098969576328478758) (lf 878300893853155356) (lf 878300893853155356))) (node (node (lf 1974417) (lf 8265006135112823734324) (lf 1974417) (lf 1974417)) (node (lf 123709622509769) (lf 107764957872164) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105567) (lf 120955406614608) (lf 2105567) (lf 2105567)) (node (lf 837769597188259894) (lf 945863686236028996) (lf 837769597188259894) (lf 837769597188259894))))) (node (node (node (node (lf 1204359) (lf 131953878917178) (lf 990907379091210322) (lf 1204359)) (node (lf 29140480991253) (lf 1135006070466347060) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 7248535588) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248952545) (lf 747678904554258444) (lf 17248952545) (lf 17248952545))) (node (node (lf 11745222791) (lf 119854821228611) (lf 115455969345616) (lf 11745222791)) (node (lf 532543) (lf 8265123239698251857992) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 118760409915460) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 9002758786880050085908) (lf 3506497) (lf 3506497))) (node (node (lf 14698127515) (lf 918829991964557340) (lf 14698127515) (lf 14698127515)) (node (lf 128106595147973) (lf 105015306608690) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 134154915053663) (lf 16040943819) (lf 16040943819)) (node (lf 3178861) (lf 134148203560996) (lf 3178861) (lf 3178861))) (node (node (lf 352291) (lf 112163608395816) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 120952655151116) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 9127460906) (lf 16577781975) (lf 16577781975)) (node (lf 98966985670696) (lf 97861903990826) (lf 98966985670696) (lf 98966985670696)))) (node (node (node (lf 10000343173) (lf 112163609141320) (lf 8560181070686570725444) (lf 10000343173)) (node (lf 1499191) (lf 927853685907243066) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 122606687453222) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 1098969576328445964) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 918820095554453520) (lf 120960775454812) (lf 10403094675)) (node (lf 1597507) (lf 131955758301270) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 118760544133190) (lf 7852597349) (lf 7852597349)) (node (lf 3244363) (lf 945857086750343188) (lf 3244363) (lf 3244363))) (node (node (lf 10805813397) (lf 9298023790048298139676) (lf 10805813397) (lf 10805813397)) (node (lf 12175328519692063694914) (lf 14966390820) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 107761266884620) (lf 16040943823) (lf 16040943823)) (node (lf 3375485) (lf 107757508788260) (lf 3375485) (lf 3375485))) (node (node (lf 127005875364007) (lf 1135030259721961512) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852499027) (lf 122607895740436) (lf 7852499027) (lf 7852499027)) (node (lf 16980598971) (lf 12349145168) (lf 16980598971) (lf 16980598971)) (node (lf 819750800632234030) (lf 14496170026) (lf 819750800632234030) (lf 819750800632234030)))) (node (node (node (lf 110510650499205) (lf 119860459233370) (lf 9002956971651933814852) (lf 110510650499205)) (node (lf 9076653868811560468630) (lf 131955087114304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232406172) (lf 882810542271004722) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3359007) (lf 1098987168514752524) (lf 3359007) (lf 3359007))) (node (node (lf 99516339626131) (lf 918839886764048400) (lf 99516339626131) (lf 99516339626131)) (node (lf 1026932878649893058) (lf 963883578008715342) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 111057922941002) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 9002902902068126203924) (lf 3391829) (lf 3391829))) (node (node (lf 1319055) (lf 8265069172313467502620) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 14496628831) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 909808497716707348) (lf 16443662515) (lf 16443662515)) (node (lf 864780748316999696) (lf 134148203872292) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 11142328850567594852390) (lf 981880384332185646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415315) (lf 1044916484390510612) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549853) (lf 108860778610758) (lf 16980549853) (lf 16980549853)) (node (lf 900827139937992756) (lf 101167016017970) (lf 900827139937992756) (lf 900827139937992756)))) (node (node (node (lf 15944059559947) (lf 113260637388878) (lf 972892981521170502) (lf 15944059559947)) (node (lf 16980123835) (lf 1135039060378615872) (lf 16980123835) (lf 16980123835)) (node (lf 123709890961569) (lf 12348809296) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506479) (lf 747678904554389524) (lf 3506479) (lf 3506479))) (node (node (lf 12282159239) (lf 1135019265948090384) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 1080987070233313366) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 118761349439570) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342685) (lf 1098997066267262996) (lf 3342685) (lf 3342685))) (node (node (lf 4362346525) (lf 864790088797028392) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717199) (lf 6375637004) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 14496628772) (lf 139104664576181) (lf 139104664576181)) (node (lf 864780749122306076) (lf 891813892429758502) (lf 864780749122306076) (lf 864780749122306076))) (node (node (lf 32439284441139) (lf 918844287226544180) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564376776) (lf 108858027065380) (lf 14564376776) (lf 14564376776)) (node (lf 2056415) (lf 118761349775442) (lf 2056415) (lf 2056415)) (node (lf 112163273752630) (lf 107764488437828) (lf 112163273752630) (lf 112163273752630)))))))
set_option maxRecDepth 524288 in
private def p30276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c8585149898a131c82b5147819a0eea122c2a30489433614f90cca28b0b2c02a80a30619071e0d1805b03ce071a33dc74d0cf5450e0b081730161450638285bb8e86195a2dcc5bb0b7212e289dc1a3038d16360d1858ca27314841ad8357004e170425c513589a2141a886c4710146443280ec69f0e171c34385471b8ad2033410b46db8ab2162235dc49b0e3614aa33bc4c3035919c626f804905e900a6014902709a63fe426890290d76393a014c0291b8518a630d85e089331c8c33542e18b7a17820d7c6e50e9a192a0d5c5cd0a5500a6014902b094a128c250849d190606ac00e802500da06bc24a84970932154c2aa901d1fb61b6c7fc8f3520523ebc72780352272199c31486710cee0764170826d1f06086c0e6823f037a0124802832106160fa41f3825ca25f1abc35246db85a200a427a84d6835f40a479a81ab005213d425d819b09ae06bc16285170db60c8480284db224f149c812c49b0e371c7c39d87108db7145c89341af89ea00a426b902b097640347278035035e3e0c17086770c52199c89c913f04423f6a170c1ab1f5e14640cd806d003a129424e81d703b6071a0d7c1ab1c9e00d47d7851909ea00a426b819b003a005425d84a3093a13740e690d50cce18a4388849b058640141908309069a0b820d5c029205612ec25284a3093e06ac79a819b225e3fe40209029005e1b6c7608039228206bc7c184dd0e36199c3148711079a409489d82c50a2e126a0d7c029205606ac25284a31e6a44d48978ff90db63b0401c9029033612ec24f849d038e3ebc0ed8519035e199c314867703ae0f3403b9025227740341b0913aa283154c2aa901d019a3f6a89dd13b06b91b6e7d78f35033600a481581ab094a128c89a912f1ff2010401780c11fb6155405984bb20521b6c0d486670c521a0c102823f0186407438882c7093a146424d84dd03923e0a0d4c19b03511b6e79a81ab094a12746418c85039a3e0c0e381e50db544fe0cd8035035d44f628b8526a26b1294251822504423b047ed803f018200ba897c029205644bc01f83cf1d8144be0d5802920561294251802f079e3b041e180c3203918ae28c8526835706ac79a80351c9d06ae31581ab1e6944ae35487238e5a1c8a0d5c04f1f06067425d81aa8e37067425d8f35035707340d5462b9e6a0144802804f1f06073425d862b062a404a315c6690c561c6c02890050c67136c27f4029a26a18cc0148f3509aa3fe401e819b205212ec25284a3093a320c64281af21aa08740e68f831b86013c0e38faf03ca1b6c760821f1fb644ac01780cd078a4072895c519058212ec25284a1002e0864727826d00e6076416a912b0ced1b6e25284a3007e00bc88780af00c118ce26a912f1ff100a679a84d51ff200f416084bb0c660b5418780288c673cd4814806d003a13547fc803d033612ec252849d0d4a1aac31486330cee19b486a81cd1f06071c0ed86db1f5d44d633686330d563cd426a8ff9007a0b0425d82d509aa3fe42689134a2770f341e390250822407289cc4d3204e066c25d84a50946128424e8c83190a449486a81af1d82073410e80430182370c7c18219042e013c12981c704ea00bc04d8177027e038a35dcf35006a40ac0cd84bb094a128416884d70d7644e489281af1fb63b0410e80c1043209b47d780730a32076433b86290e3e15f429546bb8582128c25086670c521aec1e783c907863b04812901d01860ee42028411201a01d428b8344a273068425d84d11e6a40ac11081aea263168c081825a805300a4898900ca26b404c894c317204d00a616084bb093a01b4014801d226a40ac2689029204e145c189900506120dbc89451378d7618a438f8526a26b0f3c1e483c31d82409480e9135200a0c4480951358052128401283b9024e0edc24e801d002a320c642830907d202740bb814101c944ce0cd81aea2631284014802522624014189902709a240ac1e483c3204a407420883b8a263128424e8029004a0074184835520260ee418b901d204e0f0c268902aa25f0c5c809512d8d7644ae39d86a4a24f40a425d849d00da0b1480991272253149c8768342a24f00a400e836f06e20c248025125899a08940d751238b46040c1f851218266022288fc10d223b16b488dc6510e1a1cda076c32f00d1039e2de842680d703b400b80e680d301ac0098068a23311ac246452d89ce093402b81c88a5314b42488528a22f443c07151158a2e14aa889c2c906520b92888c49309fd443e05f80bd02ed44362a38386a1eb0b241704007800e000c87a510b88e20e1a35ac7010d69442639d86baa20f0b2417346af8c521aba882c0c101d143ae16490eaa2071cec33b5101846a43f287fc02501d51ac635886bca1fb0ae413550f18a3243c236dc51903ad18be31786daa1f7001c00090f989b60bca87bc62b0e351a1631786848d6318ac35850f58a2e0d0a879c2c905c943c638f852aa1df14ac876c6bb0e761c7a875c4d505cd43a606080ea8d8718cc36150e78e7619c2872c0c301d51cae38486438e56190a871c18f028d438607e8101005d437e07f80fb005d43762de811f084d163602d81c8856f0a7c15b45878b1a12842c350db87920ef481150d98626378a86bc24904cd43560cd81aaa1a7217c868c3a110b5433e8678d51006a34da867c033007234e2866c18d0569) (ReplayFast.packedGroup 6 0x14ec1c4514f8a76153a89cc2f707e5449604780aaa243184421e91c6a1f335441e38d868ea703342b482188ea3004c00f80ea8e9f174426285d283d30ab40f4474d886a46b23a5c19f230d1d0e2ca91aa8e83068c8c044778c2a11da39ec033224106ae26281aa8e7711b48d7473588ca469a173c2cd05cd1cb6152916c8e5311ac8ab42b5853e0ad2386c51d229d1c0616190f88deb00e48924677833619da351c2cd2271069e0cd81a683c30a940f041d9833e07620ebc19f03ad0d1e162834688f3118c23c42ef85860bba17ac2c305e9091e1518246837b06740de41b9833a06e20ddc19d0375078e15281e286870b141a141df854a077a0d6c19b0359081e0d0820685670a7c15942b1853e0ac216ac2c105a90bc616182f085e70b0c17943ab858e0eaa205c4650815103e232840e86ef11a41bb465f8d46197a350c6a30d411a0635186808ca71a8c32946478d46191a0acc70d02b1196e386865a8d8f1c3436346978e1a1bd2322c70d0c891946386865080231a5c008466f8d2e19ba31fc6970c7d1a2634b86888c631c0431846fd8e021bf2369c7010da518f6380863c81771cd405d46e18e6a1b82345c7350d151ba639a86e88d6f1cd435b47198e861d02378c7430de11b7e3a186de8d271d0c34947138e9a1c4a31ac74d0c691bbe3a686ee8dcb1d3437246918e9a1a42346c74d0d191bee39486fa8d9f1cb436746bf8e5a1afa31dc72d0c751b3639e86cc8ccb1cec33246278e76189a36bc73b0dad17be3a985ee8e2f1d442f747158e9e17ba389c74b0bdd126e38a849a8e231c4c24d46658e22126a331c7190935198638b849a82b3198c0ac465f8cca0562324c66102b118d632f81588177192405d40118c6a0042318c631002118b631680108c4f189c00846578302118c23c87050e86195c08981350e8216d42e887030e9a1a441118270a3970db41ae51c98086441a138c2a104e109ce1508272881b119420643d988ce0f621edc46707b50de6234837886830b141a04345858a0d1219fc2c5067d471e231847688eb118c23a51b9831a46e2172c2c905c9039e23680e6891b11ac2465179834645e28c2c2cf2309433630c90cca28f15a48a3518b899244fa338c2c30ce1444e2699112a1bb113486e41eb855a07aa1c5c47107150b8e16482e2884711b421142df85920b7a1afc2cd06bd0d66166835886af0b341ab438588e20e121c1c47107050e26238838884b30aac12c425d8556097212fc2ab04bd0ece16783b284f70aa413d41c9834607220e2c1a30389072e0d181ca842706941094217834a085a1ddc2cf07750ed616783b48387068c0e1430b85960c2a1fac46f07e90fce23783f287e311bc1f842578556095a12dc2ab04b5086e0d2821a842b069410a4219834a0862186c2cb06190c261658308860b0b2c182430785960c1a1adc2cd06b50d76166835c87730b3c1dc43ed88de0fb21f7c46f07dd12262358488885711b4215442788da109a212c46d084910a62368428890f11ac243448588d61212245c46b0915027e165809ea2ef0b3c8bb44b7896e462a891c46f22451c6e0d2871aa2630aac898452d834614b28e2c04321d5470e0a2806aa38304248dfc7070c9f1cd432751bd9e560f3c79e41c789e2071a7c8c4392319161625485848ceb1cd433a46eb8e1a1baa347c7350d1d3a6674c8f9083d3182c0f48176813f016c278830c8137027c04d802ea37712ac011913aa373118c30c8476a283186421d80d7233e45048da4f8d9f1a0f1c1e18ed29f1b3bc41e79058876f0b3c1db4e9b9f1e0f3c74d4e99a3723a641e78f8ca3730f1c1e18e96a36f10ec8c651b582fe46ce0898134a3630f1c82d505d879e0f1c82e51af824e024c0bb51ab8c2a119c8d383a10dde1bc43a687430e061b9c8d58476a35b044c23391a707421bbc378874d0e8619543738135235705241ec51a98c2a10ec8cf81810e1e04d432ec6a30cb946360c6918ca34f045c2db83a1081911ee231847a85cb010417251a589ce142a8d1c5390a6e12e28d0c7070e671cd4399519f88c6060421d8476a33b29bc1d08a72a337139c2835199809e465e01f8060a32b1a0c35251939e0641ac1e290baa32317cc2fd85e0876f15a41db4f9988de167c17e83f29f233a7c7cc83c51f21463e5f48d0f078a32ca1dbc0cd076d4636231861908ee407415b518b8956008c0e45189809e01828c3c51900e6126c0eb87190cf31a5c33c42e786c20b9a8c2c0c30771460e00d802300c146068ba9178a2ff00fc072917d803e01828bdc46f08d60ff28bcc04f039145de236846f076545d627784eb0c1508160d08204a2e70b3c06183b6a2e30b3c1db4e67807e019a72fce5f1cce0dc47395043a08641341b89056a2df068c27381c4a2db02340f1516b8c1e15d42e85165a2ca459a8b4c5450a8212e28b3c19f00e60762246c61f0919459688186368d571c0435551638a9a152c30551618bbe161a8afd15f079a0f04703515f9c020f1c70a515d894e12a42e3515b893e12842e3458d89e216328acc0dd02690e1e2358099070d455e311848a856b184c15a51558582131c16a5153899214640cf8073227e075c8a8d1030ccd4536311914ca29f01dc0eb46838e761a0a8a6c46b032e12328a5c099016141c68a584cd099241c28a5cf47098a3d228a4d14920aa)) (q (ReplayFast.packedGroup 6 0xf497252e980264b9e00f80e8a5cb06b4971c66d25c31aac16a52df81d60a6c2c552dd80e6020a96dd0f709fd241648282d4a5b3485c27f52d78a32199296ad16f16814b4e28e8342a5a311a404881588e03199c3578700a2df0aac156916ea54f0c8417252a389b60bba61ec3dd187701441854c2980ee14741a24beb80ea021a5c0c3290a192d0661e8c2917d62d0461d84c3254608745c0803918834b1c8994c3785560a9c1344c3186520b7a616c55d0b052d065a08c41254608dc6164b4197020f3c6188c3706524a9c5a052cf86524b3626982dea5970aa415592c9819a15a410d4bb3865a01041714b8197022ecc9518c3d18522fac11d8c41099a08748c592c78cd64b163918526a227010c8894c298a3230a20d3c1a7258719b431e8082a583104422e46818d0217ba95fc55f04294af60398086a57714648b3463b8c7619aa27ec49309f94ae626a82e4a56f0f748b952b587ba0c8c959c4e506154ac601f92af818603a2956c4d525570cac17252a9865a4a9e26982e4a54b0aac1538262a5470aac153826318594a8615582ad253f013c0e1529d854216d4389490593f64352480c90507260e344804905920a0e3c56d521987620fd22b3c5672431174e2da85d2a5373af480d82251e614a660ca848ca52f0594215521b8122486a94ac1290b8a109a949c093012a00ba915c61d245547c68f882b6a523044c947c5b504e11ca60cb8728a51b168412f528b832a4462944c61903160e4c23d528781ee16541ec52858cde198a941d0df005e082c12d5281871a258293fc0f5048f165c123527d82060fd293dc187021949e62ca85a8818f032c0638176a4ef443c01f80e4943318540c38a18a4eb061415a527387a61b7437186ef0ca610340a68106823b0aa408e8176a463028429d9230a4e3242c555838f15e149be555838d15e149b62a380a3071149ae09f910ea4d3010c07446938d261a6a287c115086a4562286c50d093a143a395c18b0e5602aa8d5c46301ee46ac23d526781aa05ec09a46958d2a04d2932c0fb04ad498e07b8158a3a710e40c391d2a4c3040c1f951d3a38e474c2e8525f859e0b34212525d86a2049c214525b8692494a92cc6490219495e2be80dd1e051b2632f86c8a4ab048c0bb52538be217d4928c429249f059c88546958cb61a52324c64f0c91493632e85d08caf10f432b524b82ce10a2924c03705aa020c923c63f0d59491687b86a6a48706448f15241807e03a291fc03f234e00ba91ed1a700c148ee02090f4a473193c34e82b6a3ff16f48ff51bf8302035c8df919ea46f00fc91ad10f01d148ce24f84af0b1148c617d8388a45f37e46bd81cd1b1948b62688588a457113c2455229832211448f15227830602aa09bc2b7026e489632d869ea3c318748f0411b81e603c410286850c59046608c811b005d488e07a810c8d73191c35c51bfa37e043a910c4d50b11487e31f8726a43b166c305521b8a6a0dda90cc5630c15078629a81e0a42f43dc33452158aaa1992909c69f0e1611ea908c6c30cc1483e0288062a403044c09b51f78c0607aa8f6c1130b6a09ca8f1c61f0915461e26a90f2a2db184c50fc2b70ba6286e38c869a88f3047c8ff418d831a11e250cc47b237e043250ad0f70e41284630e844f23cd27ee33786ac8e571cac23d492da40e0ada2ccc5c5085514ce2da8113054210f4308818108c61c0c38286910b761c641398271026a04dc2e985d10e9e01cc28c8555016a149c38f91030d0619940eb82050b3214cc38946558dde195232ec65d0e9105e64fd829b125a05e48f649fb943e05e450c843922da27ec0bc918d1431281e08b840e9407139c35bc04f227505e650d8179142207dc5018a1b0c3e05e435b8a1123c224b4503844f04d6461c80a4a118d6e286c30f819723c5283629e854e8d6f45b40bc8a1b0d6e07dc501c26b00d236fa46bc4e722751ade8b68a11140d0c6607b810c82f3286c30f831923c224b4503844f091605e40cb89fb05621a7432780d7021d0c6650d861f140e47ec503916d1422280c50f89fb0c26286c30f892d02fe0adc34e869f0d361adc34b865b0e3207dc46b838f141a14ec2a784f5142a122c1b6815f05a20e241748318942b10b42218a15022a16cc2068135078e1742508ca1f13f6184c50d861f142224b40bf82b704d61a7c32d91f7085a48028f2d1e5020d483608f8428a4170f1c827520989e20c2a508c4510322121c1fb8a11030a03dc15a92078d3a193c086520582ce02c2901c115086e16cc2075201925a09ac03580d7087e3b0a8ffc349085147f624c852aa3f70644228848aa3f30bdc1c251f7a3ee12146e2832b06d947de2218a15022a47d606b8134a3e7111c24551f18c8a1a7a8f0c45323c147be34d82b688f3186415b901d08f147b650c91b722da27ea8f5c643015547a6268850aa3ab189c3525187885a05ec8c3819713f60ac434e864f090a0fdc8ea51e7832a122a8f2c5bb0c99478e245844f140d47860c8848aa3bf194434f51dd822a16cc1d0840ca3b707cc03451d98a6a078a8ebc5b30819475608680f71421474e38c8704a3a3064488c51cf8a32459c33c8662a39b0db41b3834908b546be309817f056e1a7c385843d237146b63898702a35718d438151a7809601340bb5187885a122a8c0c1590e2d45b60fa8a1aa2af) (ReplayFast.packedGroup 6 0x27c61f4711828a11ac2369340800f4d1c6008c0b062a001a364c2d506260c5c65c8b59120233b2292d24705a90e9e68b8bcd0d920e9c5e284c1006e0c4c16a86a522122f441b8932917c90e9e1628d17176a181c2fb846f08da11c45e88371062a1c445f2854f097a145c9948a9510f22b9456e86bd22121b0c16b90f70e3e198427d85250aa20e9c2b785c922ee160c77b471188e22a0459c832b17b11b265ec8bc912022ce233cc6790d922f745e68be90e220f245e24bb588de11c426e84db176a027c5e447119a2e2f643888bd5080e2f449ab935917924d1c59c535988da11c418a837115214d5e1958b388e2345dc25092ab16711b2633c87110d924cd49ab935b06562d7433c87110d924d5c9ad83bf26b14d6e235846f07f54d661958b76a6af4cd49ab4cbd96ba4d1c65e53579a420efc68046c98e2219e49ab83bd266a0f2468743778d920dda480c46f08e224029abd33519660efc64e4c9388de11c426e84db1866027c64952bb8a2e32b261cc46f08e230e404f8cc0a26f00fc88ac04f00cd333e23784711886027c6674cdb81820862388c369266a341430385f708de11b42a78ac707422afa33ccd170cf21c4466d9115194a0d9468b93331a0a01d430385f708de349c89b83a10a9e2afa89bc517098244dc1a2511599b601d49998365222a130401b83bd19d20c5c16a86ad0c7e021c235846d086a10ec5625115a66611ac2368c9d080e2b1421c843b15960a6c4a84cdba666335466d83bd19291c461b491c48cf34ccc0b1816b17ba2f340a38bd517ca12f428b87110d8a442433c866f0e3e44542e48bb917624aec8c5826d043a4d4c14e5355898644fa9a9c2b9177d08ce2af80c10466086268bc46b08de0ff468b52e3a5c644ca9a8c04909be0bca9a7d1770942441a9a6c0a700c14d2e235846f06560fea316c62f0c594d2635f9328a68f11bc238805106420c1a9a2c01707694d0e2af8218a67b0d8499e53418bbe116a99fc5c908b54cf6236847106b20d5c00a849f220d4cee237846d24892a6e237846d08e20c1418384a7003a0d7a547c16302d6051a0f0c09103c12406192920891d711ac238846f120223ac54d8391151d4ce615a93379436174299ac46f08da4a02999c55d22ed4a0606183b4a48b0b3c8a34b8d844a06b2133c2b904cd2e0e5c6809f170548260288306943f184c2d98a1ea40b016c90451a188c610e42b98477234216a287dd281128d43e692284fe9aaf056c90241bb809206ea388c07521f513f627e82210446354227ecd57044a35ca018c04100620e7c27e871121f2361c8af83611c3637c4264851700ea4cb48c580dd010e4cc631f87270a4d4cb628b92c6a39f139418450f9878e1c4627e82d90082010c00982c71aa235b40cd84cd0aa643e46b491cf06c235846b58d5f0a2e1c4489b932906de0dc41848d5c8e23145c26c84e50e22357435f83712651473e02180411ada0efc6b350f98082010c6b58041008635b42a98d51099a066c27e82c721f2357426d91cf1ace173499686baa39f01040218d5103360d846af8517224d43e602080431aa2154c266819b05b2004c16383bf1ace0d846af8517227a449c38f84d92212473c18444fd85b6010402182df09fa35b487c8d5d063a3592997c6030a9d43e602080431aa243e46b484db1ad6154c266819b058e449c996c5191aa943e6021804105b60b7c1948d649b2b16f421144fd85b60b7c02084fd06520f1c70744fd878e13f23a5c19b0de913f616d82df008200c400b80131c3638646c38dfd1c1e0c746f484db1a9e07346ca84fd0e95353e25e86ed242e43523a5c4bd058e072489d8dcb0492076c6d48db70aae1d2a27ec4bd095245448c5866b0e46149c28c8da885b701040218031002e0054009849d0976127c25084d505ba0b6c26984fd078e386470d90f91a9e45448c5866b0e464cb424b8526a65b462c33490f70cd61c8c33386d7016e37f489e8df106ba0d6c20283ab07ae0c2c6f4926d0dda073489d8d94a39f0dbc9944d5380ea020a27ecd69093a0b1c6b58d511ada34dc2a991cf231619ac334872321ee13f40e68d532276076c8a98d5489fb12ec29485270ae613f2995c11f08553ace1108eb2a65301d499451cf8336128425d821d0442355c6ac8217043209241368d531aaa13748e753298a2e0d0a8a8c21d043e36dc99482191b2a09b40e691511b514ca610e82170492372a8a8c51921aa45448b3527d8b4649f2993c01d06b54c96182830d00a20ce2991c0750a2e43bc1a15321806a34fa98fc4cf007a435298ec41123094c6e267803d22654c6633185a896f32de45c34b9d840a1a0c3334b79973a2de25d3c2370b0d2e761e583cf173a2e9c5c29317846e458209bc17f026d4c5628c852a8cc71a8439c4207840e1a2433153138c2e4c462d4930f8e724c3635082b6a617185c15b5309893e12bc2c1530787ba0c2a982d0e703754c0e25484a10a154c061878068a5ff0ab415381fa835714640d550fb880e0d12376c4db062a13fa358c65f0dda4a1a003c371000e1ac487d52fba5f61c9297ec4bd09b60c5427f8a150a4d4bee31e92dca5ab1ac41a14b4196824b5495086090bf24be615682a72286153c0fd52f78aba45c297ac5cd22294bce0398c4aa5e31ad433052ef828a0392976d11b02114bae20883b2a5cb))) (q (q (ReplayFast.packedGroup 6 0x477601a90d48ddb12f437651b9897a44f28c7c2a525a145de21a91dca28f060c158447788c611da6f0c4cf1bc1449e01e9320a1bb166c90c4fef84724a927f3c19123e53c060bf82b49d6711248ff4479889611e2386c19f0e193ac604c91569bcb11b486e4de1807a0b52687c9a3072226a20ebc0730a32075a67ec41106b933de25a84b321c200bc17f83f299cb10bc8dc4ce1869a02741c24ccf80a20c947334ccb8b46498265cc4e109c6182a5d9c4d3176509162cb82449207111c92148ed92062a7c4768391152132ce08f8426920f0644243490392060e4c1c78ae29207241c1c68902995b380c18a8de0994301641834c959bc60c446ea4c798a3e0d7a639c4e90611319602a817698c7318c47c838f1565318e1c9838d11e5313e566839311f50de6048853506f1310e0c7809502ed30fe1e483cf1e0130be61f8c2f1ba20c546ec4c3f985e373261ccd9f1a8637ec8a98d7a986b30d410f82251fdd30d67598eee986730cc110821f1dbd30ce75882251fcd30be6178df90626377a617c31706223792615cb41039a3222610c5670431302e238809902ed30060c28108886310c48e34b0188c6119c5804bfb81ae036c4924bf1874210d47794bef8a7e12e25f2c4430692496c245815b02be10a42fe910a96fb157c2c14b778bea17f42f04b7188da49525acc18f22952d560bf9200969f185493c4b4b86e22ad259fc55504092cce112822317e12406237846d268a4d3a343c4f522f61a1c5cd46f5846e43f2343c0070937126c9998687078a45ec68046878dea1a168bd8ca089372ccc261819b0dea24041618b8308de11b42388687186632cc11283c7193a0b3c8a383b522ee318c059802509521544257835f192a2d2c8bc823f040a1a1495d849a8d0f2ccc01c84c30dea0344480846f08da0f3c189918f18860b3c8a383b522ee31d4059801f0952154410f8687040a08fc0e44687a5c21a1a599c6f516662fec1e78c2696672ccc9998c0e96671bd41e28bfa8deb1bd425084d522ee2ccc61383c7181d2cce48086f5094245dc26a8b7d267a2cfc1e38b328deb240437a92ab169e4cf460a84c319b22e6c676933f1a392cfe2618b9519aa33a499f8d0a966733945d58ccf1a691bd65f2933d16664ccc59f8b5516ee2dc40cd84c3265a1bd2599c0d1219e4cf430385f709ea2ccc2a78b5916e12f968bd8b4e96fb2df469583c71a092df61e683c11a1d2d3e5a793331a260f346904b4f9a262d0e1e08d00967300941af490196862ce44808c351802130c02784f5000e332c62780730a32149c38f8727220619bc0eb935503b6087c0e18b4f04922df2480c90118712f261878066969f11bc2388b4e97730cac02091149707136c26e917b18712d3e632809f18552d0e2378471169e027c5a14b7d88de11c463c809f185d2ce6237847117052a6e11591048e2310e457446c9800e2df21d3c19f097a4b5a119d2390211001e00382331761001e3888233000e305468b83a718321b2459c8bfa8d934cd41de8c0e874f2fbc99e8bfb006e12f4364851900e600dc1d348798a324bf2388cc210467001c68b8bb90e222f9443c8233266a342a43cc46f08e2137426d887884672dc423684710336130c60582330a220d7c0128015153600d45e492d921a92f2601a81cd187e46640538bc925b9302e01a84c30c6e199c86a81cd16e230fc8cc80a725b908ce16391030cca459c2ab855304da31cc1198d3495370c3c54d8ccb062a33da388c7111772146403980351a2e130c30385f70a4e153c38f8725220618f40eb92dd03b6029c9a981fa8e232ee400387111815324e3568c878c7e4b72605c46d08e20d6401280151a2e146426192c70a3200d4261918b043a149c392863d257a04b407147119772146401a8d1709861c4499892bc8e23001c5dc8d170e22146403980351a2e130c30385f708d611b42a785270e3e1c94881863d03ae4b740ed80a703f60a4c15c8c8718162c442188b16979b0ae40fd47118a3200d4261819b266a1c441b08bcd0d924b143544bcd993a32cc64982c70aa6449a5dccbcd177131ee29484992315312610e806a981711ac2368437087a2c225e6d10118912f2631e866d26aa08740744b39a6962cfa33cc37126a10e9e235846d1799001e6568679074e2ce463d851700ea0b140038d17097a2f2460590d52316073410e8ce11971333e25e8cfd199e4cfe89e83710e3e4b9e884932899c3145c25e85270e4a18f46a980a7191932e60cd84bd266a11ac237846d08e22d745bb8b430aa6027c5a7814509b6116c2e486ba981719e41d38c7b000e2ce499a8d17097a181c2fb8c0b0a9e44f45ac871f0e4a442435593290d920dc45fd9347180132b633c8711074d2f26235846d0cda19ac31e8bc8991b00fc8be80e898f731ec602c14517a308d40354bcd8d5a1aa431f8bc98e46021c295812d267d2d6625e846b08de2d545ae8b5900ea145c89e871f0e4a442431e9329068a354c1c883a115fd001e01a8c05006a00dc59c8d1717f6001c59f4b39967200d46104b3996e22ce46704bb58986435259cc03f16724b9c68b803f00ea018403380a7010618fc3568bb5195a13043644bb58656347259cc075058a4cd46858d17043a32341158c2118e6066c01a93550172199c33686270c7a011c5b8803f00c2029c04148799996) (ReplayFast.packedGroup 6 0x4b4e04b80b09e3701dc9694f179e3e3c5c1e18f1a9b2336446c081cd1c2134ee69d81cd1a953afe75b8ec907863afa4fdd31b13f63782a27c4c3219551366ba9445a88a371aa25c4c709823db2836c4c30992133c836544989d644eaa23c4eb03ce44eaa22c1cd1b15510ea01823ca047510c1e783c52045510e80083c71fed36c62a985551b613dde95d8f76a88351046ad8d63078635b2a20d441079e0f1470354419bba0f1c6e94f63878a3d8a6c4cda7039a3622a1fd12d06853d067a08e85078e3d222c0c3a101ae3b9a2bfc5810afe468aa1ec7b30f4a46dc3b5543b84d208a49cd543989f22b4aa1bcd9b1b4e0c5c6cf5435897a131c83154138ad2504a0d3c073034d50ce26481aca863133c31d542f898e41c29f6c18527d950b60898136a8574e9418b83151fe54fb60c393eca853132431d46638c2e198c15b5427818e0ed276acef307863b529b0d36114a121161b88844a84b130c31d4905899e241236fc0d70dbd508e06080e4a03b4074866542182ba05b4058541f85960b24199526fa4de2c529c0c4e927010916122814d04e15076227836c8cc7198c2d5537f8ea649f20dec049037949e607b937f24f147d621f91f4a83700fc05f80e4a80f185ca035419862e130448254178cc649e2a0ac18502f622eaa09c0cd0771504622285e0a81f318c474421b8502086a9bad375223150361c78938a817056c2455409841a15aa9d6c5fd0c064eb2714ce8d006a38a2a03c60f14f55016802902706263fe2a01c0c301c950062c485e0a7ff0f7419a53fd89d20c32794ce8f04463ca29fdc09907094fe630a861714ed3ad61108eb4a6af185c9ab53f79886038a9acc61726b14fd66fa8e0b062a378a516c5950b2e28b29f9cc951be94fc626893c6a7df13a41824489832a12229f4c49d27d14fb60bd893aa7d7185c55553e9893e15224f3c59513cd4f8630485fd0c0e17d49f053e78a3e0d6a687cd0f11914f96009801501494f8e064827504254f868ba81caa7bf12d41dc53cb804a039231ac0d7087e18449e5420f8bfa180c1d6820e886318d4325408988c60224218465d8b6610dc08a865ca52b0b3c94a88a08dd71bac34f53c181ee16549e052eda5da16b29ebc60f02f6035c2b993d6a7bb0eb42248426841f083c2b551a981ae46a22a0c6030206150493e82cb22d2068c0d2825e8a8315042a28603059e4ee48b481a304bd4c969928330a7b7062c1c8847a8c6b045431a53d9895212bc2a4516b82f645ac15b536f81ae061421f82b522d71a7434f864f0cb64dba32ec1350cba45aa9ebc0f50b2e275a9eac113231d4f4e94e8698a7a3096c12c80ff22754c6693a857526314ea621f93a8a343061c8d053cf81ae275a9e6c1a3034a09629e5c17b238e1c1c382864f0b764dbe9b781088dbf4a1c1e986df0dcd4f2639f85d089c313842834695a522044c34a53c789c214125f7c54317dd4f1630785730b514efe08193bf24f94f0e3048607221e039288dd11b18014f0606d857913ad4efe2b4825ea77b0fc41f6810106114eee16782cb07d94ee60d282cf0ad212e29dbc20d04b54ed602c825ea767036c2bc810e8b5f15742c445ab8b5e178c2d553b18b6a4ebe2b985d0a70f0fcc9c383ec94132b5c2bc8a08a0f3428c828831320f14eb6215816507e9260606d8980a4f703d493d53ab8b6604549d4c5d10cba04d27a6c0f71e994e9e2be81788b9f1ccc38c85750b9d4e9680b900306263fd29d1c0d7021d474e0c391a10ae6179c8e953a1889a48324ebd2ed0b5127564eb839113a94e7e1cf83f4a73b0fdc246539b8206097a9ccc60f021d4e5e0cb922a9a1f11cc687535f81ae036c4954c35986a3d7c74482231e4d13f627e935e8b9f173c2f385a88437086c11e539580a20e129c9c27f051e08629c8c6110872471a9c7c15b084d4e361d083d8a717063c605538987ee332a9c3c0fd07714e162148423024645c2743d1df18010f6e2ca83da986730cc7435383888a10a29c0c2f70a9119263248108a6ff446c086537d821a446c2d4537b82060972982d3050ccd4de600f8062a6ef15cc2d74905807a24120ddc4df03754dd60ae83f2a6e7057488c534581924d129b8c6f10d3515c62b886648c7700d496e863b21a913f627e8d6d043e36da0a4c03921a9043e2d787370ca2042e087814902154dbe0a681348caf184432b536d8c2e3d329b5c05703913d360c2892c9e4b088c7404e879e9a3a1c1118f24a6d301341fa5367889217829b2c12904f54d8e02d913aa6c3299c1c68a76a42708dc13551ff80ae484a88ec597223a47fa9afc4fd1b0d4d76533839114ed4d660c29357856e198c2d653538af2036c77f50d99c1643646ea534f80b20f94185534584ea08629a0ca73086629fa99ec5fd0bea4cf299fced7187e3c1299ec44f0bc14cc630785750b514c8600a801d00cd4bf62cb80f523014b86027804d04bd1ad630a818708f519ce33986b50ce1484e12681c8a35b06148d642eb85d60f6a8d6c61924264332044c5b723590216044800301094b5e1938051239d4b460288308a58b43e416a52bb816a2cfa930c7130e5e16a28d5c1872355472e28f91ca99ef166c67b5257899244f292ac0351a9d468630791a0a43312f42935201847601aa8e9c61123a547fe0c19222a3e710fc92b4741a5421d02218c1810861)) (q (ReplayFast.packedGroup 6 0x303468fd2b71825343605384bb08d2118c63094b705a9318601e8c1e965b12741878b2d18c20c5c1888b6b1a2a331c61d83dd19c70f0c6834c61861e2d24034830f165a329c18a8c911692327c24e8c3b07ba326c9688051269e026463080af164611841e392771785318659184a5094611840c78177023200fc6664b2d965a32ac18784bb193e2d246308c4d8cd61c8c3158c4c98c332ac5fc8b23094211845c4874b23162f0c10e8221007e399c630946701da01349a293f6999b0f1c5e14cb19cce2f0a62ed2dd18992dd6250849d18b92cb618784a50946128424e846106222cb45ba8b5f197e2c9c96b8051078633fca4883cf07922f5c8c28d11007e030c20a802f013a05dc0a0940296eb128424e8b75169a0f0c5ad8c5d87ba0c2c00f917096eb2dd45ff8bc7078632ea5e3c4a10976309498d932d07920f3c65a8cc3263a2f1a612c21d044a4ac45e34b75893a30ec1ee83c3079e333c5e94b2d893a33245b78d1b18760f741e18d0887ab0f545ba449788d2119428b833e87ab0f546588497255234ba24bc497165a1b2c35794bb07aa32c40208ba9199a2f9e1908066975311a423392a2965b125c57cc46308d20e521eac49708d2118ca5383d4868301d41a043d587aa2f9c24b803b22aa34ca24bc3d517ce0c3c24b8cb1062e0c445ba8d2f1a3e33342728c3b07ba0f14686449796ea125c5d4439b8736029c907449787aa2f9c18780411a6611a42328467255243cc87a8d2f093a0c546668d1f00a230ec1ee8d0d016e2bcc31783ab0782125c694921906c21c7c9738ce295e711a423186d10736029c03243d5984a32c41ea8d2f25522dd21eac3d519c611a42328d330a2e0cfc578d1090e3e46e21eacc251962010c1ea83611a660b9ca3b84bb297a1c843158c5c87ab309465883d528ee2bcc68f43d587aa0d245788d1f184a32c42018af386562dd2578cd29184a32c40218af9222603442f684690296055c2f28af32486275c5784af3a806039405f842701ce17c42fe854f12c210fc5794af9890a241c24385f128064e3a1eacd1f07aa3094658804308d211942338af915b22b941fb92292796522257ccc251962444c1ea846508ce0d3459694bf15f12cb66128cb1222634bc02182c9165a11841fb90f3094a2dd49cf837d060600bc03180af221d4e7e2328ccd1e460c5455043d59a523094658804305920344596846908ca11840a585e508ce118c57b8ae3112a0d348708d1f22262c2429d854f0be6186c3108b0d14e210fc15b896d0d3a04e409f86e102ee0f541be939ea983187c2424a8195122a0454394bf8c3e453aa5ec30f297311a423186cd072952d62348463297130965ba94b5007e309423484631bc21a9435386af0d9a0e5c0538061297711a4233804700a20bc466654b99bc252dea518396a95311a423194a8a96b0c4468f8ccf199908162ab8204a81f503c5438391150152ce02d94b29e47187c29d848b02be0e22757cf23044a088475754b389e20c22a58c59f07e53c8e74282231e4552be253849f0a1552b62b38214916f4e9c45b85790fe94e9e2b993a6a95715942b0860aa9533784a53d4a30729529627381c8a9471b3c35454178ab6156430551d98c2e505c15b4c8581224762641cc85190605daa50c53503661cb20d7c0d7021206bc1ec549f8b761a6c158549d856e055434e864f2055526e30c818b0465526617b9139292f05b41c45495831247c4055549381ee165430b82b70d3a193c374873318024a1c1e385a887b703dc1ed502b830604322f1c5e3056d3c9617b926c9e273c947894fdb9fb640ac1108f34a9230fa402c830aa91f134c87953bd893a12849de93870772007c18453ef860a4fbca46c4ed0c15522e65c8504a9130da41af849f21e60db2a43c57902f215f44e25485834607aa8fbd1f704bd520e2288906a903062415b547f88660e8485d468188d20a9429a868103c551f60c48662a8f706249ab547980ca012c028838880ab0c2c02a910aa8ef010c87a53378c264cdc93a54758a420d5aa39c5fd0be2153aa38c5010a0616e290dc26b226119fe0f0921b0d8e19fa343c6871a2d0e9627283270a11004616383430d8a1b0c00883a50cc151ae165946aa857184453f53a5a74a50ac7fe8311200d1d0e2178742a897133ca2554078c2a501aa0ac18328294e0e2de9382a76f16749db53bf8b464efaa37c4c923b94e862de93a0a6f7168c9bd536389e24d8a86ec0fd21b9454601a915086ef11a41bb42078342081a96fc23b25bd046e07a811aa6d301449b4546d839a3e0aa35c4e9097151a680b8f81039a3cc2649cc9305a9069e01a81cd034d40b67c581cd1e793e167c2902d039a3cdaa33c017003e019aa32c1d10cea1a72a31c88d0742226aa30cacd071a2ad2851c0190042019a77ac1cd1de93e4e7ab8f93039a428aa2fcf571f2639ac7df90a3098651760e6863aa78700fc9e1545b821a477c158545989d20dec96852e5809e512285ec07b083e04aa82ec4cf25c93bd685e83c51e093a2e1e183cf1d16073477a4f639d2e073482e906e9daf3a2c7b18e909d170f0c1e78e8a9d2f3a1474b81cd1dad32b66568df2a8af06548a544eb89d60712a2ad27d07f9514e28b85191f51514606b916a9b1f382c6c781cd1afd369e8a98da29a97369c8a98d4a9b27385c6c281cd1b25) (q (ReplayFast.packedGroup 6 0x1417784bf00021b0c64886c105e22ffa361c46908c61c72360d2ab1661198636086c308d2118c1ca86cb0d5e198465f46c3862a32fa360c3d5000a0bbc64f8001254e2d7a317c5cd0a510bbe18b8af90d961b3435786a70cc20f3c8aa83c3006e0bba002c3d5097e00143178cab062e346c1e483cf078634945f18d090d820f746648ba90d5e1a9463082d48d83030c1da841106cd198618a8ba88c5f000468d92ab16dd15d6020910689ef1b3c3594005800a000468d857505bd001600283d5097e11942338cab174a00dc1a083c305aa346c66f8d090d4a0f243578d251752104466483dd15750d0601b8341225a0b521a3d4a305a90bbe5c98b7b17162cc42548b9901670c9461e400b88d2119403b851d068d0026234846508ce118c57b82f715c50016000830f062e0b7c655400187aa00042698009000a34b418a8cc916de01440208bc8800b0014269800b061e48ec5b5400d87ba331a005c4d3000a306c25d82dd00160d845d18d23077e1734683800d0cd61c8c294400d8e96462c5ef821d255d002e66e84970d8a1b04884866f0c5e1c7c0068d0700164bd4691400b97463164005400d88ca119c2a983bf0756348c1e380b301722f7c6378145045e03aa002c30f09760c5417786fb05b60efc0028b53196a335c1e38ccf179500162a982c708ca119c28b849715e21b1436086c30cde18bc1d583c70afa003400280b30cc213dca198c1725de2eba37dc49d15021bec5c7849722121c7c92b4b8f96a6335c61e8cb495e3145c87784968df7334c578849685df0c54187849d05de1bec87a923b00262d345af930716b51bee24e8a8109420b741b086fa95032cf45ff8c13187a303237dca8116fe0d2437d4b7f860a4b445af83dd16b52a065c58b4d198632ec2e68c2518f51bee37d8b5f1a1a2d6a37dcc3b15021bec67f918515e70f345eb46fb8b9a0144232846307ba2e4c2948af30e4e1bec33784410e96462c0968c4917a52a0668183dd1a210bbe18a830f094a128c24e846508ce154c16d83bf05de0d845b28cc300a24b44579834d0c5e2a0401742ef861e43d2004c00107aa0bbc0044b2d8d9a1af2540c0b307551c765d486b30d9e0e5237ec05117cd1b4600f80e48aeb0cac5b742ef897611a423182ef072a1b2c3578ba90aea332418e8d1a8aeb11a423183950d961abc5d4857505e21bf45ff42ef85de134c37c42ef85de04b425d846908ca118c16b8395165a1b54368866f0df62a0438e8ba51a4a11042be913e8e3b119423182f10e3a2e7a540c46508c6307c60b871d8b9a1102177c4d3094211a4232846305de307c5bf83950d961b4435791090df62ea41a08bff18061bf437c8361182e0efc2e68441181a04cc68f8bae8dfb0c7460946f988d2118c54042ef89a6127417786f900822cc237ccba508d21194231857521ea0e5436586af22122ea424b8b8b171e2cc4968945906922a7c55086d78c3e153a2bacb3106562e62177c4bb05e211a423182ef0cce19b435786d317520e5c66480a716de0104190920e85df12ec17884bb227e0874112822117c60bbc63842f188d2118c1ca86d50d9a1b4c33787210e3a462c2938529092615d427d40098002134c1ea8ba30df2134c0048d2305e2125602183cd17bd0bc687a8b6b06563452005d18b0e9608748728bde8013134c60d80091a5a002c8c5874b043a08845ef8c6f05df010c874400b89a634b425d86670cd64cb435786d70e4633745b5804121ea134c69684bb08d211942338321198e0bbc1788493092a002c29583ab0b924b046834009806a34b42348467025a1bf46918c590cce19b4357863d010e00245b582f10082331c19090f498b31d2c0a28bde8dfb04b401a846508c6173422086ff0c7e4af462c46f989a6306c5d180351a5a12ec234846508ce118c16b82dd0dfa04b45968d230b9a110437c86ff0d5e18fc043808500122dac05382f1241e331a596c46508c6112c2288a9e8dfb2e8c69686fd06c23374996918b0e9608740358bde8dfb2e8c23484651a460da41df8d070dfa250c1a489448dfb04cca018bde8003000437e83d517122cb4234846317f231745e1874b0cda1b4c1ca4c5d97f22cb462e80a7169205148bf4c5d806a11a423183970daa18fc62e4d29802a01825bad3230afa462a37ec00107aa11942318ca31a52329c6558bf90b9a2e245ba87250e4e1bf4337844123161d2c096821d00d62f0a5baccab165a17341df8c9b097611a423384630a56124c69983970d961abc1778c9116ea327a699c0a7169201a41978c9e96eb0c8c5ba4d2f877e0f3464d92b7178534a600083d519462cb4250846908c60efc1ca8c9b0d961abc5d48c91079a2f0c95b8c9e9a1b0f741d94bc787ee45321a0c46908ca0d02000c3d5165a12840008d0d0d4a1ab45e391090cde2dbc59e849707862d4c5ad8411230a1d2c59b4b7b97262dec5c592b7173134365b78b3d007a45525e3c3c916c900061ea8b2d09ae000402880471a1a11a423383c31a521a9435782f117fe2f1c65d4d299bc2455401b8b7e800300048cb8d29079e2eba694c0011bc21ab4337874b01da2f5a686c001183e378435286ad0cde1abc68691970e962f8a686c46908ce011c02882f11991000605384a108d2119c23183cf07863434a5a83970d961b3435786a722aa00041788bff175e) (ReplayFast.packedGroup 6 0x11a46058c13156d1256177800507aa2be469184950792329a24ac2ef000a2be469185ad00020f5424a910695f316b40008c3105de0f5457c8baf08d2118c2d68ab308ca2b141aa886315b60bbc166800107aa11841ee83af083e0eb45f78bff07920e245ed8b2902be48fc5b24baf87860f246814af987aa0bbc2d68adb08d2118c5598ca3195617341df8ad119362ddc1ee8389013234cc47c4adb87fe0bbc2d6800507aa119c5608c0b079a2ffc1948d228b5b11a42338af90b5a0d241778adf08c62b6c1ea82e1175d2be62d6834905de0f542348c0d18920b8457a93a715f210fc14a896295f3303423485ad0692312443f83f718360d3c177800107aa11845948c251a062be430f850c989330342d6834908d2118c5764c3d9a0630961e183c71946444c5ed4af9859a10741d68af8983730342d6834905de001400083d508d2118c57683f717952ffe1e783cd19452e3e30d860a85c3187417045ad85de16b45c783f718362ffa60fc0d71815306e000846908ca30345738c138a1a142c2728f22981b00145cf4c0b8bda052c0ab85e525d92ffe17785ad171e0fdc5f3c00500022f2c1ea4b8f85de00145f38d2308ca118c58583d5171e2a7c2b9857907920efc1e68b0d1426329c6838bdf05b20a64a014bf9998e0c446534be788ca118c585889505de0b341ea8573161a100c5f3861b28e217825f3c46308ca2c225f1c09907112cde9559113166d2f2e69183c9079a29b66538bdf0e3b010c87945ad88ce11942318af70e5229b400283d515f61194231846715ee17b40ab85e50ae62bf48f0896701ae446c2d642ef87aa1194233846305de1c745e58af7089e2bf45e9c57315f52f2e234846708c6110c1a48ada97932b7c5d7c57315c12e8e1e18b4897330c741918ce3194d2d36232846715751c76177846508ce2cc438e8aba9663119c540c46315791c7617783d5088a119c330cac30ae62b02177c00500021194230846305de1c745988b4d15020d5c1ae801500f219841718ca716462e641c48b8b08fe2b125ccc4610bea17f429d948a8cc31194231866095032cc40028361194e2a041b08b31173200142868ca697332cc40028361194e1c7417780010a1613945a4932100d23ac41af4b4d96621c7417780050002059c03d835d06be0d846538a81169a14ec1c483010a152d369e3850509ca0e22598c71d05de001400083d508ca2d34598816700f60d741af8ba307ee113c5cc8311175e0e245c98cc6975f0f5438e8ba305de2d34598807b06ba11441ee83cf07862f4ca0d8b5a97471194231871d000a2c2c5cfc5ed0296055c2f2911e9713180c1bd83f4969b1c741ea846508c611fc58585730af22c3414b8a1296631c7417783d508d21194230846316620f845a6835f15c60d5c00a807908a20f3ca018b1b02ed2d3659883dd169a05cc3048388969b1c7459883e105de10b41ea846508c2052c0ab846302ee302c03c837f014233f45a683cf161615cc586845512da04240a9814b17112d361ee846508c20fdc23e844f29560ee400b806317320c445a64b99954a15cc5514b318e3a0bbc1ea8b3106ae0f0c232846108c62c945c58cbb158a0c441fb8a8496632cc438e82ef059a001400083d508d2119423084630786341c5928b9f112a2b8c37d834d17160fd45cc90e0973f0b341fb8451167a2d4c1af86fb17160fd40b68389172714ec9e34b8b87ca0df40bb4b898c9a16ec09a4af1879e2f4a38ec2ef000a0f54208841715e22e2c38e83f708fa111c67182cd00020f542308b3116a61bec5c4948b0a76182a5c4c3c316492dee5a986fb21c203941fa80c109ca2e22598c3d5079e0f0c5e9471d97160d541ea8001000a0bbc5788b7b082e10441e783c317a6341c166846310c61bec592846122c60b3423188630df62e4c59882f7065e1c72598c46310c62cc45ccc03f16b52e4e2318c4f150e0cbc5ad4b8f861e100a5c5c3d50d9e2dee234846316f52e262b584b895e30f54234846315e22dee221844906922dbe577857315d92be665c84b895e3105c20882ef059a001400083d508c22be46538b2319360f1c5e18af107ee11f4223948b167a0d6c29d860b0df62d4e00c802b01c92cf600a93ca95e30f54000800508222be4578840296630b3437d90e107ea13942824af9a39230c468383c717bd2bc60028ca715030cbc5a4471da8420fd237dc4e30b3612e2177c3d505de0d3c1a986cf88d2118c55984450d832ae42b98ab68cc30fdc562439b95ce15cc57442ef88d2119423182ef15c60bc61a58ac485df0bbc1fb94ae85df147c290800500020f54234846508c22cac17783f708fa153c3058ae507be0d2c68382df0786329a177c51f08d211942318b0915c6153c30d834b08ad001633083d5000a0bbc5c4866107aa001417784bf07360bc45fc439b8cc21b041ea800505de0e6c5fc46c383de4d8a1cdc2ef169201441878cb105de2d24361830f08d2118c3a5866d0da60e6a361c2ef097e00fc5e18c4d0e95198636186c10cc200141ea84bf00020c7495382df21e60d840218b53166e2cf4996874a8d871b0c36786c100024a9c5b246cf8d82198418e800107aa0f3495390f300862cda361c6c10cc20f5400282ef19460efc64d8b49016612a469746c18cc20f5400282ef00021b0418a8c9125562d32360c66107aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c1cd82f70602284c5368505091a187c29d815d0322121488583f108ba0d2c1a683610bf61bec578801916f50fee00682f1000a00041ea91e10c3a121488c844f02ba2d344b883f10b3e0fec17b850b10b90fee234846516510bc6006846508ce0bc41fd8b9915fa1874242844f15752e66233846507f62e3e5e983d487f7003417883fb000a0f544b882f70736119423483fb07aa001400682f112e20bdc30e848516b7113c558497188d211944b8815d02be06441f9860307122ca65738c1f12b925c688c85f30bea18741f994970735217600680051a290fee178800d07aa11941fd897123a2217422e848490bb11941fd83d5001a0bc45098ac712e244640b0800110ba290e234846515612176167846508c214eca55838907660f9c180885d14850fee178800d07aa11941fd897109092c9e01f940287f70bc40068b27223205842278a1300020f54232846107362ca429d83fa96530b3ca55838922160ecc1dc8301069600ac25c4b2785e2113c509800d000a00041ea84610bea17e4240861f0736031c1c483b5148f0c04517c5051a29284e00683d508ca057c88c89718c3e18741fdcb0f0ae62c42178c00d000211a4232846315c60fec178897106fa2b141b389b5a1e601045af497188ca118c562846908ca118c57189712216119c57b82f106020fec44a82cf001a001400083d5069612e468a85091616119423184610ae62c34593861b295525c6232846307f611a4571800d000a000445442f188c611941fd846915c60b3c006800500020bc41c488a98a764f1c68a42f188c6119444a846915c6119c57b800d000205b4a5883f30c06166c1c182f109710fee2318465001a00041ea8ac508c611942348ae3001249b44ee846715ee332c5178895059e33841fd816d21c204041c482d927c20ccc01f89b503663a6a1fdd4b12272180c2cd838305df0d2c25c400d88d21194233846305de00341fd8af715c622a41ee8971070522a6177800d08d2119423183fb15c622542338af7112e001400083d508c2229c1f180090602291c885816702be05cc04c8ac5161229b450988a90b722e3a509c46508c62ca40a38455161a15f414a8a1295e32d6c5788c9a96b70f0c6664b29a22601a45d18b5a94db341c1e183c714d9291e23183fb001a11942348ae312e314ec58448a988ca118c4b68b0d08b610fc61e8bca914f0e0c1c286030b7705b41fa43fb85de00141ea897107f616ec5cc8383070a17f40b3842a8b7725c417788a707060bbc4b888a7175e0b3c006800108c616ec2248791075a218c5f748a787f60014191832516d51e4623384630d2a2eba2ddc971001a00041ea846708c616ec2e0cb030ae62c022ddc2cf075a2fbc453857311510fee4b8800d05de0004233846307f617041678791148e2c0c45485ba948f25c4177800d07f617043c8853b059e00045238baf08922cc443385ba948f0bbc4b8800d07f617043c885430002119c23183dd0616004c8798abd08920d8a3c8c46708c6442c1c1816707ba2c0c7598abc8b830fec4b8800d05de000423187910b820b2c523910b1652059c4548b658b7a10aa523c2ef12e214ec00683fb16de118c58b844915991e465b7846708c62c0c34ac44915790fee00683fb05de2f9c000800d12e22f2423185c105961a54594886316ca112c3c84695800200344b882ef179210b45f385990b820b2c1f185fd265614ec2fe814b08c6228c523897517de15ac06b869497cf0004177800d12e2118c16783fb07ba0eb41c1853b11462fba5edc3830a762bfa5e4cb6f175e0f741fd4baf87060e142fe924a96df108c21285fd249d25c600683d508d2118c4b88b6e96cb10fc589c0d716252cde996918a8b3304a42cc4b1382a6052c0ab8135a3ca04d24b8c00d05de001423184692742257c231846901ae302c57645bb875a2fba170cae117ca2b0a107c5bb23dd0036006800507aa1194233820f15f615cc57e91e1183e259a107c00d05de0f54233820f05c22f9433042e188d2119c5e4420f8c3a2eba006c00500020f541fb8971179614341ea8001000a0bbc1fb800d041e0b844b88bcb16260e6c23485c32486187c245815b084a0f74606896315ea035c21f8b3719460c446614b13a2160e0c0af83010916187c282497187aa000400282ef07ee0034107844308a2303423281530296055c589897101ae041c32686cf8b7647d2170c3d50002001417783f7001a083c23282e11796110c1cd853b181a2c3a1cdc46908ca0e6a170c54b278d083e227922b1796057c170820f1726442a107c46908ca2e7c573400d87ee0bbc00083d5041e187400686cf16ca2ebe222940b27052d96234846508c2217c558885d0706442c1f1830102e6290e2dc860a801b0fdc00082df041e00141ea84651796329c22283c3150a341c188800c8d9f11a423293c70a762ddc3678ab0841f00041fb82ef000a0f54234820f0bea11f430f8bcb0a0a13941c186c0841f0bbc002800107aa11a4232814b15f23f9c5cf8ab710d621b44ab8ad701ae4e9c21f8b290c0617f45f7820f075a15ac521869583fa1a52594c38322160f7418081670b5a10aa57ccac90ae62b2a56dca8b0ae62a322e1ca970ae62a622e0d3ad070516b62e085c30971125629d910a85df0bbc2d68adb092a0fdc5f3800105be0f545ff80050002) (ReplayFast.packedGroup 6 0x135416f400d9626255a005c3d50012000423280d9001a442c1c2853f0a760b2c1ee82f706060474083800b06ce2b22083c4d521e6006425c400b80024fc40058465020e0c5c64d8b49158e125c8fd93c312de035c5e14107800215b42f6814b02ae179465385a71a0e1cdc1e28651020d047629f800108ca118c44a946b09aa0d9c562400d801200042b685ed08ca052c0ab85e508c600341fb937d1615003616680d907aa0024000846508c6003408e83b907ba00ac1c48bef09a209e40058a9e823b000406c83d5001a0eac08e800a87d713442c1400b88ca2a8c000856d0bda052c0ab85e500150f562a18301071104761bd8389060204721bdc0010a760dec9f8827997f20c5c18a8c90823b00241d5800108c20e2408e82ab04f247a41f58ca684f300241c483e308c20aac305852106060eac06c8001062e326c5a4849709162e2c2ea82790b8d04761c4830300120eac1ea831719362d2408e849788fe06546518063078200fc5e1411d80120e241f18461062e2c8c305852109ea0f9406c800108ca122c2ea854f0b8e0474587896f14624f5c58843d580020f548f48ca687ab00241c483ab000211841ea91e907d7341c5b583c5077a2f7c691803f08fe2e2c887813b01c90f568f48b2a8757100c00440d988ca00042ae855f0aa21184233837d113a227c1f59417055a0aac1548b41164a2c7c58e83d513be28cc52281b701720eac06c81d50c590fae232853b161d0f5658d8fef16410df600082ef8ada17b40a581570bca4df2005c9d701ae25148fd8a8480130004232846700120df417785510abe15744b8837b19ae33fc63480b907561b6435f800b18a50bbe30193bb0a7e00049c382f706060bbc26a90f3003251aa177c53b000211941778bef09a20eb4550437d80120004232846108c6442c1c483d505ee0c04181800d05de0df4268854f075a2a7c24291d1158e113c1f543ad875a327a1f5d14d08ca293c4a2936f15490df6166846509720d2c5098ac685df11942318019112a2d7c9458062801b0b3426a90f305be006417740098012442c1c4834905ee00341be43d5a82e15741f5437d87120c0c18082f722160d4c1a482cd00021184231837d07aa12e43c883eb8ab205bc1f843d588c6006443388632532018c5af437d859a157420884b9090a218a006c00109aa327c00084d1075a1be2004c00108c6003400484d509a20df41a4841106f612144548331150d0026000800d0aba180c9dd853f0a86002425c437d80020b8626a84d105c2327c1d6837d092e52a460143ad862e34521bed4b90d790b8600084d109aa12ec66f8cab1a5a0c5c1a08ba4801b180c1f58970801314ec231886717ca228a002c41506c900061ea8001000a0034004837d05c2170c88c815f0d820eb488583851a2a0bdc5c947918b5a182c885859b06a612e2360c37d001a170c0048485088a110c8e8914d08d22ae452b936f1299170e170837d0012003400283d50be617c42e186c1090e056c0ae842907e626d442546c180120df422187910c3a0f5423486c08b8700341be87910c3a00141ea8469148e170c68a88a925ae2d7a523c00d00120df417085f30f22001400082df21e6110c009848702ba0fcc8e78d14945f17d42f99498941712a42568301145d1e46000837d0c3e00241ea8005001a0b842fa83ad07060bdc52342e186fa0024234846705c22b7c2e0cbe515810e6e0a9814b08ce29644a78f01244a47d2170c37d0012003400083d508d2119c1cd857305c2121488c844502be2b841d6910a85c30f542b9837d001211a4233861d05c10eb6505884a87370df4004800d07aa119c2fa848508861114330437d801a0df41cd80051a2a0c9c5af439b875a0f5400680090736212c1be846708c60e0c1c2860302da44e43c885c087370df40068005073600345af4a0b8692441c0218af31a2210445eb83c719fd26d618f8d148247048c017484b993e0f0c1e48cff082234421fdc44b15650eb61ea846308d22bb42b9857915de0a5c505439b865a34521bec00d000211a4231837d15260e6c4da88a887370e6c006800509ca34521cdc37d001a00041ea830900260e6c8798cff0786327a1cdc39f16fd0df6004800d0002118c1cd82cf07f60eb41be884b17de28bc18085ad09720d4c2914a2f97de0e0c1c4835302da52c425c437d873600241fd83ad059e0034000837d11520b7c879834900322fbc1c148a9993e0c4465f485d90c612e21bec85d06fa0fee004800d16620d241fd885d09ca30ec5af43fb88ce118c5ed439b8012119c231839b07f6221e1a48abc87f70024002800107aa0fec2158167221614ec9e38a6c87f7002423384630736221c444800500020f542fe85ad0706139453643eb8bfa0dec94b83f087372174006897106fb0c04000850a85e3059c1be842a80130034002800108d21194233846305e20e6c57b8ae307f625c4004830111520fac1f885f314262c22454c4630736119400682f108ce2bdc2348ae312e2002400280011151284e285854e87d711942318897112a119c57b846915c60c042dc800908c205bc1f5860b0c3628ba4b8c3ef07da05b4301838887f7118c232839b07aa0fec58648a988ca118c23488a915c50fee23284630ae62c2a1cdc46508ce0fec1cd8b8f15f90e6e1fd82f1001a001400083d512e2)) (q (ReplayFast.packedGroup 6 0x24000856d0bd211a423281530296179418083d508c22ba423c8451090704744ae44798012290a230c2ef001211a42328b5a87ab11a4004846505de121430f8ae486030bbc00480010ada17a42348153029617941bd83d507f60db418043fb85de0024000856d0bd211a40a9814b0bca110c18043d585de0e04004846907aa110c4a643d5801211a4177838106da25321c0c447120d0dfe180894c86f7187422284848603047455c42f1884e17c42424127888a039a091c12702450bbe231800908d20bbc4af80010ada17b40a581570bca4f3c57642ef801211a4232846315c60fec000800908d211942318ae305de156c2c182990b110bbe23484630012000426a82ef06da2aca177c001001211a4232846315c615b42f4814b0bca10b4559844905de2bbc99c8a6485df0024234846303ea2baa004c2ef05e214fc00483d5145e0dec180846306fe0d24543437f85de0bc429f837b00120f545178463000213541b38a8685e30bbc00485f307aa4eec517837b06020dfc2fa846314161184178886709720d4c885809907010bc6004837f05e20002230c00906f60c041bf85f10002118c92d84790bb60bc458b846306f617044ba43d586f60c0400485f1000215b42f4815302961794233846307aa496c23c85db12d2047458143d588ce0dec54042f18c36160a177c37b060200242fa85f105de0d241c182f107ba0ff2177c46306f600041778ace8737100c1fe82f70b750dee180800917ca188c30e861f06f62b5452f936f12a90dee1bd8001001217e41bf83010c3a188c23e848324a60e6c1fb858309a213545f2856d0bda11840a585e5023e2e2c13c8a8b2622292a1cdc58717ca0e6c14a85588737119c2ba437b86022f94004861f08ce2afc000837f0012187418085830a7e2f94517856d0bd2054c0a585e50736241c1bd439b8a7e00042b685e902a6052c2f2844706f50c061be83d506020dfc004800108ca18741cd8a2f154614fc2c14543832a121a1cdc00908ca18741bf800108fa160c26a836d15910dfe004846506fe0e6c30f837d161d14162e88a1b26150e6e1bf80010aba12d425984a1001217e42fa85f308ca119c2318af70b760e6c28283f102ca05740b680fd22160d342308cff16be4a9c91f86948a0b118c1bf8465001217cc2fa80010aba119c57b85430b750e6e231837f08ca2b121bfc39b001217c42fa80010aba0bc41a4837f084e05940b383890be6119c2318abd0a860fc21cdc0090be217d4000855d05e20d241bf8cb3084e059c1c4861f0c3a188c1cd82f712aa14142ea936f14c1141656b8a8d001626ba1d6c31d01b10dfe00480010be217d42ae82f106920dfc1d68b3085e30e0c178910a875b2f9400480010bb6188c1bf84470737119c1cd8ac286ff002400085db0aba12d425984a1095217d42f885f30b760bdc178910b06aa0d24316912307e2438435e861f088e141400080d9075a0dfa35ec00101b2176c22f855d0b0e038467f8695993e0f145eb462d88fa150a2ddc5bb0711150e17b84028a7f000426a84d10759002e27c8b9e801300242a1800b23c2156429f85d5800215b42f6814b02ae17949e745c38ada4c42005c54300121194233800b23f63f9c55d400b8a8600242ac854300162f94004846715861706000856d0bd2054c0a585e50239002e00080090ada17a4232815302961794233800a8aeb29649b78ac28ab31194233896717ca253a2a1c0090002150c2ac85748ab7156c2ae8cb28aeb119c231846515ee2af41a48b6f0aba160c26a83648ab300042a1800908ce118c581846515ee15b42f481530296179455e844b023a25a22a1c46508c6119c0048af700021a54232846308ce2bdc2de8887270a15745b7453f80122c04004846508ce170457d449782c2122a1f3c4e518750f56232846715f5002e08e8afc8013000423284610012057c0b9800b06fa0c042458ac9089e2c3c29d9417001a160a180c46508c62c2a083c3310aea0cda006c4d10a9d002e004817302be00042f684610296055c2f2800b282e041c1808fe709161114216858309a2153c00683d512a90dfe5468a2312824f5c545430180160024083830106fe0e0c1a982cd0b3e05cc2308001282e118c42e80010ada17b40a581570bca13442a7937d15a50dfe2fd83e705e10c0604c817302da1184305837f05960c0417b800108c6218c2d684d10a9e0e066278a8686ff0fd420e838285c31c7c315410780160d241c182f70012059c7598be502e6118400094170b06100c170400b8c0600240b6838107ea00042ae837f02ce002c759858309aa0d9a005c53b000217b40a581570bca2b4c2b6937c801300042b685ed0296055c2f284630016041c00482f7070a0d249be8ace80130024083840287c7129425a8582820f0df408343d58ada4f3a1d5c23122610dee5468941023b10fc92691f4820f00040058be500120fdc06c8fe7020e0474222848b02b6039c1ee83aa823b00240058fe7020e00045f283f701b2118408e842d09160584545837b282e160c268854f15a50eae1d58388823b00240058fe7020e00045f283f701b20f541c483e307ba00042c3811d00021184a0b85830c16134420b8d231946305c18b94a887ab000406c83ab86f62a2a08ec001164a2c8c1e2823b1635041e5f2838507ba2dbc216800c81b3) (ReplayFast.packedGroup 6 0x195625783b88c7311bc90e462d83ca44ea313c2a301ea197a2f6cf65079a3daa09bc613022a10dc09b45e98b3a097412f820d04d5161624e85848bab19d40e945cf88260eca2e5c4c9166d170e8118ebe8b8315cc4c444bba74e282223cd41324f910c6195923a87e720b4415802e870344c41ff43078216061491c42058b460ffa05cc0b9040909060c2949281030e040c891190be6090404085f9229a11ac18383f302060a541328e4e87e74eec1f883f300a211e406593df02310c1e4838307120e47840c884bb043a161c1c08451223217cc1208081086217e423585c30b8204f48d380a7025a019c1878085248e37822e1c0ad246d170610e857528260fc489180fd050a084a2baceaf1fca087c76c4559862e041a2a2c4cf09863ff225dc545006a0e044838451032244642f98241010210c494c91e1014e04b425d91330cda18f404244bb8976133c836855920e1156e26384c10996432a2acc5830952141a2a2c907060f114409683068a4b50e44d54431a476441c19084a1270d0c1e05384731eae021431c86cd060e0e72207c03722a90c1e94c830f24763d0c18b850d1ecd041e292808481030c1c187890708a20e04053812d08e6041c1938321081e42948619065098239ec01b82d50d5a1a9c31f86cd01020e5c036807506de0d6484b440f860e041c1908327061e029c2399435081e404c7fc8e4f068f00dc1a3839c881f4534241410783224464483845107024a6418391e1229a09042a28107090600a2083c5f517c615641ab830f014e04b408391070a0e12a41d98583086209ac10e840f1cb239d41e18e7c881f021431e866d2316103a2acc49f0a7e041a2a2c4832051103e7b5840f1ec114fe253849f0a0d10c67278f352052404c7fc9005201a01d428b83710861126e25684a50a0d11e60568176860f241c2288191223217e494c838123c211ac91d80ad0a1a0e1ca138306870f0a542c34307860e0e1c23c8adb0ae650e44e14479a0ce429c18b8a88881f19841d08af8870f431483183c321690c1e2868a8b158226b45649439074242d2120c1ef0481098e891858c84834a640c8805f0a1a00fc0208017002a44642fa85f3120e11448a6838123c2029c183840f26c611e41c3835d093e12bc1dc8583052a0fc48918263048111e60c891e107024a648a6890708a244642f9805f008200fc183840f26c6143400b80a7277a4b4425483b90b060fc489182690483090479e90331f6a3e2c72a906d28b9103e6658269081d0c1e94c819100be005400991190bea241c228914d07020c1c23c8483852a09aa23cc04100be103e286940515110c1e183830b070e129c1ae43e999964d8c9bd42418a1a2b6c9d283e91f190776156861f0a7a182a0dbc4d309ca0c7c2854131854e2d04591819d17ee103c10e8295052e312c5c38ca925e600d428c918b22a6199c33681dd22061a0c0ec8479195e120c63b8235178202d459f8241036e06cc318876d0f4e1eec09882b10b964f4a241c479195e103c15482ab18be4b241178c99078e2f0223cc40f046e31da207d2a518ed0f5626492c728dd0ea626e84fe80cb019460c437da43e4af205dc19f00e6189a05bc4830d51021e00e8d2880cb2e840328ca506fa2d9a032cb6708f20f545d9836916ce2e8401a847907aa0cb4020847125ae3314161819b08d611b419d8c571a4e33c403984c90a32126c8c5862b0e3e1c94881863d03b2020c04380a7022623ac03288ed008e16dc313840f016e080407c83a901761bca24dc66b09071c8c31544799742349ca37866b0e46315c230c5190992149a1bec46b06fa34ac9998d05078a001c689832f08050df61e783c306fa2f72218d43f1bc10fee19491a486fb4cd468240b7816e02d41be43d59a2e073424d800717410df6636933b1a090dee30982b50d3a173c34d4301a60a4352178c91701aa261a122c1ff0b2e16d4122872f26610bbe0c8848c848b1a34348824484f310cc39a4157874215f421983d30e6a1bbc36e4153886a143c32a87348297052c4ca86171359052e0fa89aa801710c40844009855a1514305400188d20004004846505e20bbc2338ad907ee2a44573800b1361000617882ef001200042b685ed08d2052c0ab85e508ce054c1fb8adf279e256c4818adc82a70bbc18084430e520024000856d0bda11a40a581570bca054c5348279279e24e213cc46900120bbc18084430e52054c52682f107aa00048f08fe7023e156c2f884270b060f7426a84d104f1054e1778301088600040a991e10ab6160c26a836c82a70024000856d0bda17a423481530296055c2f283fb06fa258c08e837a87f70bbc17883d50602002400085ed08d2052c2f285bd2456056c9ee812707ba0a5c2c4922d09aa09e42e18a9687ab0ffc178437f89ca0c12180c30105de00041bf819123c2047c2c3823b028d0dfe00480010ada17b4234814b02ae17944a693cf156d0c0600082ef08ce17940a5815308d217a42b6800905e2111c222830106fe250c4b1800b12250dfe177844507f50dee9e78af486030fdc570811d12b50bc6177800106020f54178844306fd0bc61bd84d5090e056c61682f086ff000417783d507020dec004856d0bd211a40a9814b0bca0dfa1eac00105de00242f4846908ca054c0a585e507aa2ac42b6844f08a2120c574430185de))) (q (q (ReplayFast.packedGroup 6 0x224088879d13ae112c43745e586ca21ba2dbc18708ed108e16682cf0b6216dc99588a082231a84044886d022222ac08991a8822321b4150808902221a8408984230bde179430b88b31072290c3eb8883012229340bd80d70c91108e16682cf0b6216dc4508443084517be04486a10bde189e4418a43116517be436808902221a843878a911166286c22188a10bde07c43eb45ef88d2044c15082cb059e14d404885ef0e2e1a5c39a889324fa203c0bd86268e1f0b34167842d086a10ec450870f11551a8621f86a08e1f497c211815b0def17c424546a190da183c2da85730ba21d2435086f705163c0441646f790da15cc044860f0b6a17443a3865b0226499c3fa4491914e220a088c089022216d443741118112044421f886e82230224436886f0c1e15cc2e887490d423c0441681f510d102260448a3313be10b408881f703e620b48c688a4822302241678de508921e140448449148e059c0888a33054221b443287610c2a06048cf8a6d0e1e124423182cb059e46ac518449185960b341c8838510b102263cb808923c21d8c24887290dee20b23e8c61728a11bde43686170f0a10d4a284491811247843b1879710da10b44348785148621640f887c70a6a024424881170b6e119415082cb059e185c0bf86f710b649f497e87fe8def185c39a930d0ded1e5e044885f0ec70b24166844f06c50226044879703ee225c43684910c2a1d8c5218875203a4f6a3cbc74301121244217918c8e872914432408990da0b2c16682cf115e21a4452889b0e8610bc4468089231a20e43e88535114e21f2044c2cb059e1d0c446927d1012165c150808911121e5a56cc5970ffd2a8e1b88aa295930b24167904f079e428255dceef07863b3a558c3c306223bba551c2c905963b7c1e18eca953f0b2c16682cf1dc63b9c1b88eda90db2914436475982f6060c3ac4a9185960b3c2ca8a90952f3a0475082211d55221607b8c00900b0b2c16785950b2e2012438c46708ca2212400c2cb059e200493e8870949b0b2c16780f701ea2932549c61505960b3c2d48b4f1523165c5264a2385960b3c2ca8597144529b6047808d15212146933922524e9211e9b983ee908b16cc30985d08d271a4c94847e382d6182a3efc31106e22174896932885c3440c17047a9a0f20c4418b9082896f066c2648517250a44ca116c22d061e12dc011801b00cd1c362cc845c892307d4416422d845a1c3424887a90f0a1f8c259802d09460b2400d82cf01d6162c06e85df1df23b4c1de8ef08e1b08b438687a9853612cc251858b092300b400d84908e1b08b4259802d0946006c075870d0b1629b2386c22d003600b40758a1b0bbe29b2248c0e914d90d0e203836510bd08b6116821d13f60b2c7a582cd1e9e3d5c1b8822d0e1a029c71a803700ea020c31b863f22121ab424883428e1b460c25b422d85923d0c10e822d0cce1c3489980351cb11c36164870d1e8508b61648f43045a1c362649064845b0b2416690490f523d0c0cd82cf20b20b2c81d82bf0e1a46ec7c784df1ff219942a9855720ce08b47f1470da206076c3868fb68f53145c83244b785920b2c9f987df096e507c3d48d8f059a37b41658de3283e128c2558509148621146fa47dfa83e0b2c167927d108e1f7c6e18261105a090442847dfa83e1f7c259802d09460b341678dff1bda35fc54b87fd042e36cc11081ff1c1e204c2038a931c112a5e6bf941f0fbe12cc01684a300362a5c6d98221043e383c96f8d64952f507c16582cf24fa211c6ff84b3005a086413683a110252a4e2ef858a95231f1c1c5885895030b2416682cf20920f0c84741bd89be06f2536c2c9059e293e7c690671dfe0f1485c4a4d901e49f444944498892277a523c2cd059e2d92416c82d148b0b24166836694870b2c16689b4848b1df43ce82450ef51fd60bd87f5116e0472519c44513bd222616482cd08aa0daa424c24f0391204e16682cf102616644244805900a49f44444a3190b6189c93e87fe8d1f1a3c93f48af915e1854452483983da20e2511c77b24fa1e324efc2cd059e36523c1c9df0f0520e60f8883894370b241668362942703742be93a89417111c4eb438b8a8e0b2c16680a30715277e18780230592006c03189df1412375c1e28d6694130f041de8d5a93bf0b241678d631c020f2c6e949d7823e497a4dac53b070526c69a187530192039a4c4c5b322ee183c2b986ef279125be2b283b2920f241c4d44969887e254a4b3c017002a04f4095495d8c16107436e495ba9460e624a2cec51ffa0f148104907922246bc4d748ed841209aa092c12500f915d6757857491d746bc45c48a98aba162a2f6c5ed1d19227e208845a84c74434131489d80f2148a44ad06d28963d1c25e8f44910f19a424992da90c73bf41e790c690bb00dc16a484b861a129c1af43b18132024c1ad40fd85960bf407e83f1076212e23ddc0370982137496247a78c3a113c242449189220b523c8c53b27f90b6e87a82db05bd1db62d1939a8aeb15d47a4472f8822504a131c263013d1be6290841706b91b76a5583b88db3105ca3a46c188220ee235fc21d290d1af604784690d3a1a7c327864502b204be082812f01511a569bf91308cc3127c257858a8cbf197c0b7817302c205a415582a704ca320a32fcb971822087468c918b099219ac391862b18a1) (ReplayFast.packedGroup 6 0xdd43078469005a0b2400d82cb059e174439f87130b1e165c150927d27761ffc1fb87fd057f42b482b90a108a20f140728ab084f30b2c83e424590da15cc30780f901120b34167881d100a166444b85b30ba21d1439993c481f303e4239840c81f321b40888245087209e43838733011203e415f87f881f321b40888245087209e4383873301f20afe2cb93c481f30b3c166859910da0444122843904f21c1438c80f90c2a200c2d985d0848b03e44368111059e0b3404488270b32228421782790e0e1ccc54940f990da1854239834308d2044404482c905960b3416785730af215dc2b788b7104e2a442cc88a1085e09e4383870b0dd2091419e80f9101e0a8c15f83c3081240dc1ba8716857f0b3c1668089104e166443781110966128c2c1886d213a2b2423a845a81f30b3c16688270b32228415f82cb24fa082444983a120ee0f647f582ed01f2081a1b9c089059a0b3c40a859910bd0d0e1a182c9059a0d9c08884b30946160c044886d059a0b3c40a886f10ca16642b9843908ae42b21a1c86d05960b3416782a1114e12ac28d42a182220224436802d00360b3416782a10ae6209c43788930b320e8c45080e50b021e72150c1110966128c2c1802d0592006c167905721420f141de8abb215a0394203845121a504461508111148a022416682cf0b4d044615083430966128c2c1802d0592006c167837308460ef40884423805a006c16790bb0796039477b4373805a006c16783c907860f3c0728ef285430d0c15084b30946160c16582cd059e0dcc21184910322122c2fa838309560dc484083bd211112ae0448285102d12461b982c9059a12441b1886489230dcc248842313ae0a8425984a30b0621b416582cd059e10e484490bb06e216dc25583a110e9124616482cd0bc9108e2118373880e291415080010966128c2c1886d05960b34167886f10be183c2b985b309220e8442d927d114e1ffc42c82a30b2e0dcc930449185960b3c840837110b2290c434440781120b3416785308687022416682cf080e0d0c2988343080e0a8443682c905960b3c248857310de17bc81c83710c4d17be2b9842d078e11d2248c4b30946160c16482cb059a0b3c821905f0bde0e842488859114e216a248c4b30946160c16482cf20be101c1a182cd0596410c2f783a110da11442488a430955124643684910957220c40084ab10ed124616582cd059e12422f7c2cb059a0b3c43a85b79486124645394628687101c15084b30946160c16482cd059e275c211906b0686417a211c86d05920b342b985e4880f0a8425984a30b0621b416482cb059a0b3c21185b70bde101c2b9879d252a10d482d903d07420dc42488892880f0b24167906b20be101c3c7843f252917be25984a30b06022443682c9104e206c2b9843320d516de25984a30b06022443682c905960b341678599175e209c40b85732085108e04482cd059e108c2d3c70d1029108e25984a30b0621b401682c900360b3c211905f0ae61e7407280d71da1108e25984a30b06022416482cb059a0b3c21190430b4e116c2cc8817148620822d3c2c90966128c2c18423059a0b2c821886d005a006c221851b0b6e0e842d3878e8b6f0b24016801b0f1a169e07280d71db1146e16582cd059e0f5c453880111064f5c3c44423854212cc2518583011221b4016801b05960b341678573078e209c2cc88a10742224c453888301ca2a8a150c4b30946160c436802d0592006c16682cf0846411c8268573077e0f1c43782a11d9a039423ac451115616dc0c38a4d2381108e25984a30b06022416682cf08ea108c84983bd0542146c298c44b0b32205228dc4b30946160c16782cd0846424c1de82a1059641d4188909908ea146c228885f10820e841fb885a8a3712cc2518583059a108c1679093077a0a84164836708ad12ae2cb91a0884711d425984a30b0621b416582cd059e15cc2bb83c915020f0c43782a120e611442118311115621741fe86a507ae49f42db86af101e1c1c338868e88eb00b400d82cd059e11d41e183cf01ca3b8a23ac4b30946160c016801b059a0b3c84983c501ca3b92211c2cd059e0f0c73142a185920b34167904b21220f0c84d42798c2a11d2122c2c9059a0b3c82283c3211508b6166908c82af165c2d4411785960b3c40c927d0ff104460729192811321b408b860f0b6a12cc25180890b060a8416582cf045a0444505815710be15cc232824524fa216c2ca947f074209e485c86f30d2e11f439987170b4e21a429784f50a9d09160ab8117045a04444368a0b10be1ffc2cb84330c1e4f1439887192761055e11683a3022308b443681170c1e04443c28a2302ae20b40c2930f2789055e016801b01ca044415788390ee612cc25180890b06008c16484ab059e055c3bd81cb1d3206cc3b741578966128c044858302ae0b2416782610b85055e08b886d0222022413682cb059e1ddc122927d053a1e3406d81570e52110c3c7422d822e21b416582cf148a2194116927d15b24682206c2cb059e49f4116c3fd0459045e044886f011204443ce811711560e8e2288a1a822f0224088879d084621b454882a105960b3423186150bde228408b842f0b6e1c0c3778713140e103429783a30706220a1d1c3a30a3610bc2db87070e661d5415f82c9059614c41ba8a930aee0f0c35d90408bdf)) (q (ReplayFast.packedGroup 6 0xb06160885d006e4752167c57d08721742000c001014606cc16783a28e0b3b140e68e8287471f6425a81a500560084252801900c236ac6ba8221043e372c96f8d58859f000405181b303ee201a000c1a50346095c077800103ee07cc137c70d106d00060d18021094a12b400c8061289a141c0fa81a50346006401080611b7e000412b80ef0e0a028c15282cf10761d9c4118189228e023434f8d991b5609bc0ac42cf834a068c00c802100c2513425284ad0a0e36fc28584f50146076c9e886030b1e095c0b6815d1b864d64191882b22ae0b3c1d14207816a155410347058146076c0d281a3095a1c12387cd891ae11c360c2945a8e0b095c9e881650bf609ea23ac47506cd1bce3b682688d9f3dd40e68fb08d6338e40e68e508d4305a43f1468f87fa0cda2e9c6130ba519c626387de848b318ca074121824209122e7c23b238515962b285ce83bb11ac0ee46198c3250aa324c001179d189e0008c968bdf00045ab45e5800233ca2dbc00119dd16a60008c7e8b4f0004604459980022e422c0c00119e915de0008cd08adf00046734531800233ea28dc001196d143e0008cea8137002c0ed80a3013512ce2619150895710dc9d5411b8342046a251c17b23e9126e30993188923183c9bb447782fe143a23ac36d08960d7a229c099221511260d281a301ea03dc3d0876d0f5d108e07b9258881b07d413444098056006407544078002319a1ecc81102261dfa1d1c8350ebe0e4441742438d3219ec34f82a5011a0624396824302b10e2e30994811e021d5a1bac25f0f410dce2339262868700dc95e433d88861ca2082c76d07f9028e08281f101450a2630d854e814704140f6833d0512041405183430eca21ec45188370f2a0e441b1c43b03190d0e19e829b05120414051876510f6228c41b88b107220cfe21c818c867b07bc08242cb9f1240c40e68f3a85933e0c0e69026851304140f7828882532d4c25a802b22e21dfc418812910650a3e3b683fe85130b2c0d181050bea07ac164828f08a20a22147c1a5059617c40d181050bea07ac0b3827b0c4618740f88795020a07c4458843f051d0b2e1648105096a1294165844f2456057ca4282970bfa5002165c10505920cf416591fb16a606940d183e3067e1ca4245815d02be47dc134944d047a1dac3dc91f30f3d0cfe08281ed067a0b24165842d23f6068c19f944d04d60a04147433f8f4a1dac3e887b6867b0cf4082428f820a07c441b879511620a3c40f433d83e2126a176c44306bd0b861c7887a859f009c258861f0916110c1af91190a9e0ca41b342cd9a7634e2165c02100320182164c10503e2219a051c0a30a8e5212144c15f02ce00ac00c8147052a03a2094c0d717e1041614487d5052e1ef408287c302521dc40bf82b10d3a193c06a810a851f16d4089861302fe3c04a16916d0d321a6c3488719054609ca144c1290b920a2414742a38e9e0b840eb428f8faa1dc4082828e82531f3c09482a30f9904a6094829b08721f52094c2850f820a6c14a87d50f7a16d408287c30c2604a434d87190afa174215fc5b522d90a8e91487c485430adc34e864f11090a3e3de828f0f96042414e428f820a1f0c08a843710a10a263b882810f8204143e1827982fe0ad434f865b022647d212cc4b5094a162a0fcc437108904a608292750f8504160fc828904fa1f04089817b0d9e193409487bf01ea07cc3ae810501aa09e2094c2b9034a068c3b687c904b2163c09481f985261f52094c7d301ee183c3e7812903f21d740c1937c820b060c082412982520a261488770825304a43ea8289051e1ef2144c12d0056006410e80d501c60ae40d28ead04423a0a13cc28b0f7904a62b987d2821304a40844245842209ea116c3dd240904d66d88db70aae381a08bc435087e10ec5864109834a171413d40f982fe05f43af408b862230ca044c185056100b6908833e80474074944401b8c22471a005c2cf059a02242cc81350116061c4368615001600b4164801b059603e40728a23004611dc383864f0e6616a47c683fd24fa49ec3bd40f981120a2407c4089826a022c0c3886d01f2022440a877d022e112440d842f08ee1c1c327810901b60a643ed4117811203d407b8116826b21b404581118c2a46fa045c00b0e85008e011842f08761e3a011c793086a225a005c2cb059e022c07c861d0046002c1fb884680470b2c167808b24fa03e40448a11102a0dcc3ff828901ea1e140bd80d7086a045409a400b85960b3c045927d01f2008c227845306e61ffc3b087590f0a119415180f514da035c00540238046006c031811101f2022401682c91436205414480e5045a282406b8d66822303e43b18110845b00b400d80e50f05044604580f905960b3416791e1114e08b2045c0f90ec64784088808b045b21643c2802d0036039406b8a9e811703e43b1837323c21e1408a811110b628cc438886d05960b341c593fb070a1f1c3b0808b054a05f407b86b0822343441b940f9845a03e43ce8343022212cc2518583005a0b2400d80e501ae2aec54f40f981f208b445583a310dd08b616682c9045a10b4219836306e508b64368573022212cc2518583048a08b42d982a104f20fdc853427986e6044425984a30b0602244098279005a0b2400d82cf057d08b625984a30b0604444368573048a33e4116834304f2) (q (ReplayFast.packedGroup 6 0x2c42152c2a5158a10cc56842cf885e2b1a152c439085e2b2a121c24317d22ec41108bba84872ccc63a821f184d07fe21d842f12a107e622291e6826f30ac5f94109846e0eaa075cf29044a3ad2045d363199500ae000802b0f3e0a5414b828b05021dac3dc87a504f21e8a015c0010056022c0fa876105360a143ad87b90f46062415a869b0e321eac2da861324520b3c3d9408b800200ac075808b06de07d43b0875b0ed60624158869f0d321a6c34b86910e3207fc3d18109050e1ec43dc813703f2480c21b8a1f0af64ca4876913c83ff196c0c480a3011a00043b5821d054a06940d1826d02260a7430d81ff0f421db43d7846702b203bc12f8243232107fe0c481fe84b3089475641ff822607fc13885b10bc2090e2169158831b16f49b341298c6e4af2015c02b00021eda015c0a303b62f342bc80eb0146076c0d28fe11e7a087c76481fb043a00ac00c829101c503ae10e84b5094a1622045c0a303b6008401380a5031a0e2c12180eb04b20d8c045812910aa0e3c41f412990aa12c4013835b043a12d40d2802b00421294256801907e645341fb80e910d61624186857905c230ca045c08b030604a2045c46b043a12d40d28021094a12b400c830906ea0e3c41782a7032e4e5c91a90f30b16022c2ba4375804212b4184846b043a12d40d284a5004e12c400c882910860a9c3948197272e110c91a858b10a60d7c619857d05c30dc41704129a452187c10e84b50056129400c80e306ea1ca424584850efe056c1fb8589025245c48f980e710790dd6914802b0032087407184b5034a00842528027096212b422784430b160d7c1ba82e106ee0dc4619830d07ee45349a9883a86ef1e1c440887310fe037432e43758afa15e445a42e1834a3b947f4821f1ea5096610e887b106e0e4445188670e52114422784430f2a22c444c88ad26be05f432e40eb84860e2c0c6818904b221ec170884d0722228c43383750f2a0374075844f088622c444c86130afa12aa075c01900560dd410e80eb0f2a12d4252867311160fdc3d388b10b1647ca1bac19108a2121c1fb86731115096612c838b031a1d64914836380021ecc1c887ac84b30e2c12c875d01460624152800108921af415842438eca0a5c14a836304860e2a1b1c38b031a0a2c3f787e507220e3c3f587e10fba1ca40cb939724524e7421684430fe61dd40bc87e713121fa219fcc29221243c212cc0010ed506f607a80f7037906360c681f504b246b43b0425984b200043d9418d84b206343ca833f052220da19fc8a305360cfc458418d84b2228c0c688b105260d8c41b418d887a063441b828b04fa1fbc32b881e84b309641ba8001050e028c1c5808d054a1dac3d687a302fa14d408987ab089e0da419d844906ed0dd61ba838b80021d6a1bac2590ece1024121c28101460a940d281a300021d843af87a30ed61eb40c486130716044c2da84690a6a1a7c34c918f0e2603bc2c7824306e91d9e145840988121d96000879e8ec715cc06b8d6c881312d4252858b034a102461a425985360a5412c87588ec300043d2475f80021ee23aec0010f591d6600087aa84b309640d2802b003248a43f780e918691d5e225811f21c5016602c8c648eab1c5c0a341198232051a3a7c0a1005d1d269b1910d29651d1e97882f28ce7036c07b8e87056116b602192ae837b19cc0de44e989d25232005c00b0b591bee00586fa8247002c0914119801604623a2c00b28e115fe005857e8e87002c5f7473f80164a4a39ac00b25051cc600591688e2f002c91f45b98016468a25cc00b0b71108e00590de87b3002c870402f801600ba1b9c00b097103e611b82668003000411f80f904df0ae4134400181f20ae4000837304de09ac37a821d046a108a1b9c00101f20ae413586f5043a08d4398426f81f209bc15c883b07b21a64348869f03460694405876d111e119c05182a506e600d4135821d052e0a5414080f7030a462c45a8799104619b408991ed0c7a056404692dc86e703e413782b900020dcc13543d9856222b40c481f70ecd0dce0d18295046a1e6406b8e7e84df03e415c800103460dcc132821d052e08d411b880d0e62108c13785731e210dce07c8001004200641b983d9043a08d411b80610e621c5c211c1a5034638b471b8e1f084638fa398c1a503463c3c7bd8e9d1f3a108e05a84230e951c5e0d18d6f034a068c264918b0cce19ac34187230c563dcc7bb8e92884715545ce43d9a1fa03e21b9c1f7034606943b680f9057220dc1d1888a81f300040d18f09000212d40d2802b094a068c00c8f7901f200040d18f89099238e48c5866b0e46068c3158f7484df13243ec918b052e0a5414582810cd620343bc87fb0fee1c8c78086990d2218ac8f640f9843e088474a92df1f150006000828104de07dc05181b3000203e405182a5034a068c14b829505162034412879b0ed2505441e876d02260234158889106e61a7a07cc26f03ea000413781f701460a540d982a5034a068c38b87fb0efe1d7c1ec876d01f20234418846708451c5e00082950c2606940d187170eda4dbc7a6878a8e2f0004051829503664dbc3bc426f80020a5c145826f04d222c40d181a50eda20dc3098f4d111509be000828b014606cc40381a50346095c077826e89471a7c32d84a28ba30c5c42e43a381ee1c32000d0fd0001) (ReplayFast.packedGroup 6 0x203e21d8439123507fe0ff8ac5086a254a3d4d0790f5240ec18a90628eff1dfc3be86fd807a38ba01dc03b1c39167e02086fc85fb167c17e480d9efa3cac0e68ffc8d631ac4717480b935e26544d689a50c1e3d32404ca831516090452548078a7a4b92402c9071329200e1548176900317e4304854e8fff3aa47e983cd1fa11ff621789728ff31fe46df47fb8be64cba3fccdb9062e371a3fbc25d11da097a3fac03d09ba07343bf47f3849a09a23f7c42304d1160e24e84a90b051fae1af841906d91fa603d812306bd1f9e18a8d828fcb37ec6f383151c2d1f8e18a8d408fc350ec13547df92b6455233cc2690f961eca1ccc37107322cb478d40b9a32a02e228ecf0d1e9601dc7a744f78cf20dc427b40778a3a01dc1b892d50cf11f762d183fc8fb715547af47d986e24ca459683988faf26a48d689948b4b138c2d247d58b42096a3e9d05724163b3a291c52306e503f667b80fd21b91f3e30a860f162d132e26584cf285e3dc23e6c229046a033a37dc5230df51f2e2fd85230b4117162e293648f930d9c1b6834f08b51f1e003830c8f8b15ec8b847c3869a442a3e0c00706151efe35d81c28f7b168422247b980a607223dbcf3d1e42088c74147b384ba097c3d8c22904d51e3e79d878f1d8d1ebe23681c88f5b093c22247ab833209a412681768f4f0f2c34247a38d0a0f3c8c946398c72167c1b942fd85fa13ca3d0c39114ad1e7e06391708f3b117c44f83668f371e6c1e583cd20011e6e7fd83cf205d1e661e48ec28f2f0f3c1e690608b4316842ce83728f2b14842224793a40a4fd23c7c21f1fbd1e3643190648f17036c08543e5866a0f9419c478989de212227bc4f707311e1e47e857311fd1e1606084868f0717a4134477f89824b123bec4c121f221723bdc39313ed1de602593948eef13544544775a2ca4b723b9ce331e3200cc96e44b9897217823b8c07b02ed1dbe09184268ed709b43a94769871a28aa3b3c4cd00722e3224cc49921a91d9624c862e8ec34b7405d8636890f121c10b475f8336067478546a18a420d7a210c4210d411d761a785228eb7519415b4755801610a23a0c07508d51cfe091835100f91c5e22285e105520a72389cebd043e3f62388c73f01611b765f19478845b0c7411646c9887e102235dc05700a605da359d37b076d1a5e11192ba8d0f009407446858d0a1a1c77b83c91da11a1e1de83bf1db11a1676a8f0280b30d6c1ac8521084d001e00380588ce7001c91e44e9800e13a232ec0070ea9195e00394ac8c17001c4ae4607800e1b722ffc0072469002600380088bef001ca13458b800e30822bdc0072955159e00394168ac3001c9f74509800e445a258c007188512b60038cb88957001c8b14487800e159a23bc00724d5031e00380c688e3001c38b446f800e469a0f4c00703d111b6003917488b3001c3a04457800e443a222c0070c1505de00381768813183c9d7420f82fe083c8da437582fe527c23b42a1806a00cc74140e38952158435b825e802313940594007800e45ec60a40078022133c222803701c645ec971847108120dd4222800725ae0a840088311198111168bd8b9a86eb00441e2801100760dd422b91550d5a19bc22280e308b22eac8c58c2688b3004401d837508ae4554356866f01c64ccc5ca918b181d115e2228d352666342a222c3cf00210dd600882a1081211bc238830f06220c5c9048cc106ea345a150d17b19d9019655b88fd07222b3a008c4570d0a0a84032801106c2111460a44578d0a4d2c204429988ae0a6422c40118d0a12ac2048bb31a2e2e0c30385f70a9e4d1c008846d08e224046908cc11a02347467682c30aa62d2c66c835718aa144424344ab88621022252d2c326a909160fb8244890f0e9c38f921888d7462c01a92c280231a1415080652666102495693470082135487982e725520c3c68b8687170606745cd8007006611ac6608d1d19b233b40248517097a01d41b8801088d732f466a8ce91a1619e41b893490d6511160718d1d19b2172c5cd4437852a116a204d17b16c10fe633490f70c65090e250850682eb0e444cb4171a336097a0b5c8d703e2466a0b1c4a90b11038e8bd8b6104860874150806502c631ac5ec80c1028a038a0b1c1631a42089460a41638542019498b846f02ea05c4235816302d60ff4641424387f2090c10f8bf484870fe406881fd0542090c03243f983fa0a8403283f9177e090e98b824287f30a84032821d23850fce34180b88757139418640e3807e038a1c5c27b05390dde273850886eb0cbc9ad43638a321aea170c1f103890a8617082a108d611bc1b183c106ea0ddc1c5832907f10e2e9008bd886ef0b841b183c105424804364437586c60ef41e082e1054248045e2436385c24ccc1508363193a0f2c1ba436385c24ccc150836306eb48045ea436385c24ccc5a192ad16b90b862fb85ff085a1784150846b08da045c170842f086625da170c46d08d6045c4b9843912d90a86150842d151d0a8614d9335054210cc170846b08de0dd41fe8d0085430b84216846b02c605ac23682910536051c538846d08d62c3430980d108da11ac2378af7030a0a82170c46d087210bc170829b052229d2170c29b085e46b41b181f705c10dd6235846f08da2c0c1d08b0c86c710bc236847106c60e44388436388722422170c46d0872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120423984430bee1f4c1ce86d50d9a19bc390884b1e2e18ac453448187fa112611a8385015e02b4224854308860d842404449846a08741c2805f00ba02bc05680a7074613c422480c70bee0d4401744f186c20a5414b8791101619e2224c4490bda13c41df83c11dfd13c67e48e75104e42da224ce771eca3f2c41390be870b0e1413543a380021e94224870c824b04940174385852a09a411a8229015a071c02f805d015e07dc0f78281052e13dc1c2832b065e0d9c27884d70eb205dc1d181230d6e256c254862508fa14721c2c385043a029c7df90a51eae209c73546798fde05da1c2c269045202b40e380af052e13dc1c2451d87661a121d1c3a304d113de02e81f719960fdc2d1810312b21db43128177288e200a1c2c1f7070a0cac1b389508747220433c4385838e08d40f78281052e0874056838500be017405781f7014e0c3c27b81a303621fcc35b81770952048c3cf83a30c1a256a1d1c3a3233a24f406b8ef087470acc34c867b074621fa27bc51d10aa13dc23585cb00e63ef243fcadd190a276a40bcf611d1a0f1c7b5480b852e116c091800128791f6e3868a6089ef13dc73247a38fb63c9a27bce5d09ee38f23c8c36d0e7e116a3c4d05d1d163bd22a3c7910a9d13c63ac807c84c7205c14e41c78f460c940e3854304c6110c94585f303de4d8c05780ad0b3e09ac37a82350fc212062fb8a4e84c71e8c19281c7251618742f981ef26c6150c02f80ad04d609a42cf86f5046a1f843d980fb1016000403e8901149d071e3d189df064e0c94187805100c2465c44181fb0b3e09ac10e82690dea0a5414b82810a8e1e2412681c703ca098c1b3836d0886259c0bb84810c16293a131c4d7005621fc278845d001611142408177082a1064131484b915244ca3d1c26b052e277c3d181ef0c4a09ac1348327064a167c02882950452022c4eb836706da116c1a8834910951e8e4ef83270f4609ac134805103f6151e114876d0a8e07ac0b6928d2289151e2a393fc8f4709ac2cf805103461e249b184f1038e07bc0f2808711061bd414a82970502135c3d586250f4604aa503c7fb0f65277e4ef8325091a05741358269064e08a40f893630ff6097a4efc26b13ae08dc13582970b3e01440fb836d232e0c9414a879d149d0be617c834b06e5275e135829513330a5c31a4989a21a027a0a1c143027a05da4bac123085525ce2eb84ac84c7098c9b147cb8c061f2a4aec47907f9256e3c486b725ca457422243f187b20fc419283f4908f03144234959a2460c9493e495194be0e8c55f42fd85fa1e9e30387a380161112279c53909e51a163d18685079a1e9a496cf131e3d22de45b899a92373b1479c821f1fb922d64bf91ad130920fe67e84af0d81200e210883e819303240628803042914962928a8891234cfc45a8890921322946f04795a7b2159a28fc51f0f29195632a835e91db23b45664907a5ca2f8a480c41107691dd628c877490970cc44259325082e13a23e9c8890fa523b647d839115692306a308a88801300248ff81e8915300f445448b789f229f245ad33f187e0f2c86447bd85561ef2459d171149d22c61fe91310e5e49f2457c24307d522b6528918d154d22ae8318efb079e431201dc037007522a601a80391c49229e7a38f71079e3a3a452d12f26a1228e176836c848712a412148a1a1f625d244dca7712ea4dbc58b489992c223041c88974912f41444fd8f56912700dc6494891a0de0f34834488f888611f4446d15d08d9222e0ae87b2911327ec76b4885a246504c0454883802e45f2440c60304bd21fe2f689fb10b121f671480331c691df618b877c90f712f431541af82f606ba071c56901c521de264931482af185c0ab4875812602c2439c181224107e630e81f887cf0c9c1f3487183ee00aa437c41106c2127c1ae802510db12841dc446d836211b2259c22509651af60c186bc823b05ec08e4233830a08ca0d7c0f7035d156626085588e6b4f3439a486ba21a4d8a434c8df0f422972432cd0f1351218e530857314c5217e052817690b73a9c1e78fce90b3418483383cd1da521567cd9097210a429403b8fcc85db0bb41b3451d9e3a14747ab452383ee00ac29148539fea3af41e7901a8fd71fac1b34815a5c220523eac25b279a108a12bc7d50346095a08dc555023518d6421883d231a18d23d3c3c10f4e417a428c35706b2129c426c01d227514163078504909316d499b4847819205da421c84314b921164df899926de2452421cad126de254a420d36f15a1148e2dc85228f47464c3d191b10d0920fe0638606907b10e421d89588c6b298c31a89369077100c32f46398c7211121bdc18506f520e629e84ea906f1aec89d48358a060dca419c2770452162a418c567245903869b1833481bf037c070802e905f03dc496482d862a37a2415d2fb0c55156601b85589053185c15946fb8bf61bea413c07308d51a2634487268d571c943558de11ae9129601a84a488db2d0423648239942208a412d36309ca4ed418547c189d21f02411d363251a0c1225bc2c5096d20862a7914f18f1022e045876c903f01ec01747e38fc6350a40ec1950161206e0918424903348a41fe407d82ca01f421148178b8a116a40ac2ab084600bc0bb80c904bd1a06307859501221a02409c0f50e191f1e6ab914322961f1a408c45701c9) (ReplayFast.packedGroup 6 0x85a130c261001113de08185a309ee49f2293c6d10a4d2026005842a8b831afc2e08178900710fc48a47eb91920e4c4d447a79452289c1c888d88f0b20f44b48ad08d5725cc8f444fd89ca47a21c1c38316d912ee0ae83ff22311156253932685a726544cf89ad07ee09044d240b785a61fe405b43eb803a228a1c1c7c916890b4e6e184550d564c0c1ff937b05a635d46e491270706087491684bb050e478410a806b09f90e0e3d285191b310b4e6e186ab07fe4dec981854b03ea115430f9229283a0fac3c2829d05a60aa41c14785843a35d46e48d99224e1f22355cdc30a96115418783f70d561e143f584ba8f0b115430f9229283a0db4035858708862d1c3c246ab861e08743d342d38d5637246ba8d990a321e941698db88d5705e403589270ec61aaa305c3df0c151ff61888d5c8ef71dec46947f3a2e2170a3f7ca9911e20e4455447db862237a23e4c5190f491eee6b283cf1c1d1e6e46388cb11d6233a3ccc79b1d6e1e64764445588aa100c6e146d1a2560b5205bcdc91a7a36e46cc84c7016e217222ac455061e5134368407d82da01f2368cdc71a7a36e43dd8d8a88ab1b4422a8295053612ee2c384bb1b951156368830f06da115414a85871b964e9c35546d19b860ff42a6854b061e1b443ed806b168e1f243f5c5c90d551f2641887c90f3612ec76447db8da207d44cc46d19b860ff43ed806b06da2d1c8b086d109560f7c2e147db9b860ff42a6854b06da0a5c5a387c98a0607dc01586d108be1f2431c40779e5a3c547988f0900ee3cba3ebcffb20ba3cda3e9c1f126c51ea60f8913a8f4f36e44fd8d748f4b13246204791878e37023c4cd751b9608946ac47858b861d962bd83b28dbf159c1f546dd80260c2a1bfc4c90eca435202ac05506fd1b46280850303ee00ac3a2800b08b51aae6e48db90d5614a2359c0a508ad135e00f84d682a705f40a9468588da20da33cc19525a50c16a5983048ce7211c10b46718c3e28321c2c3851fb118d611d85868bdb18848a745418bbe117a299c51907a91476299887289ef200c0bb40a18712028446b44ed89a6466a182d37b060a3284276825c89e337d470583171ba9135e00e812b0d75120600986d0889313042639030886f1acc964441ba6c60cca20bc043291d02fea0180e5017e10aa1f7c2d900890fb6435809e870b406c1108f30870735d46e58221044a36ac3c28d5886cb1aec46b42fda24616341f683ef09de4daa080c3e903864d8c0e2810129610bb6423821884f71d0c1c14249856e4fe458a4205822e10e43fe400980120aac13441c7952e24b410f82251f4506fe081927d02ee0ee420a841f06c9026e1b68367082e1a82004c6f504d608d413587b1052e0a54134800900d207dc28680af015a029c99090a30136167c0209115102a17cc301820525161b74a2f88a124de4fe48df889a813709ac3d8821d04d2002403481f70a1a519c0e3876d07fe026c2a18a4f12020d9c29281be813701a413582690eda0ffc14b8295043a07dc28681ef13ae0db41b3879d08b60d2404d88230f51071e135829504d20a0410e800900d207dc28681ef015e02b4a339321049e4d8c3f992e50d6e05dc5f184a702561fac1ad85250492071c20d8415088a0fd423e87a91011092620181be838f143429288908137026c4d040098dea00220dfcf67218639e42e59094801309ac13d81c7001209a466593890206256419581bf110607c414b80e307720924208829506da18d2124c367052a18d20dfc269199603b419584d712b24e24441802b03f606fc14b8624837f040c2d1824904be079c0df87a68493168c124820d0a820bf20ddc3cf1ebd002600483850a9a0cbc196827b05da280c21b911902ba06ec13485e9110622ca21bc27b005600241c282970a0614041968269086e0db44eb44378a96153421b87bd052a1f2422f4437801610da1c2c00904f6071c13483850082018402780870056108c50343b58c3e0ff21cec54f229e4f9a1c2c4d728e60a5c13487fb110600ac278861f0a9e201c2dc820d0ad617a41cf83b501de057414a848b085a110c3ed936d10c624dc36f8a5885db07c400441bba2fe0e14921409b81363b5c7a0409b9d321e241764009843a09ec0e3830f00120cb4197853f048607ec936808701360d6c22488968137220c043847522fe22ca004c27b03f609a444180870056002402080610846026c027826903f608a48fb4009801225420dcd36f15ad002613d8481038e0cc427b81fb24da09a410e800906ce22540e3827b03f6076c134823f11060c3c1b689011d3222241ce884b0cce439c17681b90376137481f42ed9ec63a62004c087009e093c1b6836700c20a0423f82ed08fa110c2908967001113de13d81c70a3a13dc020832b00c2013c0fd926d11da3e4c3eb448183f61204134451d84f607ec1348883010e00ac27b804105ae0184211809b009e17a439881ea89ef071c278c3fd066112064418087005600fc8cc822b0846026c8fb4449889227ec7a78f691e9619c471a44499e86412472c85cb20c90e8e4ea88d0873b22247a04385807e050409d867284f70e1413541218b8a04841ab85fd17c5048613d8121103d0e161c2805f00ba02bc0568269073a040c4ac83a302ee031c40f439d83ee254411a821d015e02b4053830f08920cac197889506da)) (q (ReplayFast.packedGroup 6 0x48411780e8834f2d045f98c89170a069c6234125a062394c2528f3a82430484728846b1e71048609281211c91049615084a501063c5431f872710f504863588e2f0292388a040c0af015a017402f80b3014e0c3c95081ef253e1adc9b184ef0102087439a806d02421dc43a08a8f0fb212947248e410732392a090c081052a02bc05692a100be0484408823c8243020414b81ef0b061ada040c0af03de1adc27784a9094e4d8c94f805d288e4a840d180ad00be04944b988cb010216142eb85dd0d09020605781ef253e1adc24e84a700be017405692a10952049412b80fb26c6511c0d184ef12e6232c8988ac50242020419585ff0fe502060f980af015a4a2c04085f10a120e2a090cac5015e07bc94f86b709de017c02e80ad254212a409287d500da068c4b9944726c60e240f980b303ee029c312846d024210b436c83612386132c50388950aea1e3c48d81c70076146437844cb9e621c4c2654121958a02bc0f7929f0d6e13bc02f805d015a4a842548125093a129c12b80ef034625cc898944726c60e240f981b1158e0cac1b681210e1a1a02563c0af03de4a7c35b84ef00be017405692a1095204943ea806d1fb6029c727902908d63cd2562c0af03de4a7c35b84ef00be017405692a1095204943ea806d093a129c12b80fb2262029c14d85090fe60cac72790291e6a3f6c23541258346211c3b8812505d91dc60d1884704a61dc401747d99e7638bc79687d91e5d243e06b80db121d2aee0bd93d4869b33841a6859f06cd28c62fd85f308da28c2558c5f30496109203ec07d0f960972551cd9d14da3ea250ac32700d11a3e0f6800887f33f8453a8db68293130c1fc814887570eac34740ed816603b227fc4bd09fe28543154695a6f64d8c34a4a43826e290a54bc26b152d2a7e0f888d6953301a405b4a9787fa00a236ec2df21ea127436e44b9894e127c91984b887c30f840bb4a93a43e0d0a548c30524f92a0611a81468de30c5c29343e787ce1bc2517c1f700d1226e384815523d51cae0aa872a8e2b06148ec46f187ee0bdc517889b07111ba66fe86e7879e35821d0c1830c2e5274a4a41518b2a16cc1d092870dce1ba4378871502a2475a1f3c2f70bea180c1fb9374874b036c4fd433386660ce2059ca81064e1b4454081f7074a00a40fb8a81064e4aa41d284d125ae0f9c1818067007e139405985c29437286c0984a8195024aa40538a752052404c7278ff9200a131c01b831110ba1ab431f92dd1f5d2a3e7d58e4d00e6132a540c1f7065e143253ac2b900110e2e11e838a94e33fec4fd8f36807722a401d4a6d83e60022349c6931e011b0636085c2949b1d0c3e14a47830e061452e4a45a596510a521c131170a2fcca188c468f2b4fa43ca4657888a092c32b4a3380960292214c15b085128c612781c49457100c7054823a6c6208a514c0f514490e361c68adc944f179c9e2482d905a38623cfc3fd27fe100a1f0c3e10f3d288e121922c89d313a4185430d8eda4a341864a1f899212fa50dcbbd079e323a265d0191c9a11ac798447988f244c2075c0eb1fe23dc410f8f06840b132c8384117822e08124c2c97f231a2612505c4d50e3928260fb850c8e833ce472890310e82403a0b1c49d02c51eb60f387ac940f27e48c68a1693cf085c1fa4673908e19cc9ec842493bf1c4c79844bf897e3db42628f6e897f130c25f84bd1ee122de45b8a509393193c18c48e1830a060c470441b9406106a28fc54d0a3d26fe20f8358914f4d74471472d8cf6121e642872d11e51096453848680b301642124175a31a05d2407c7d50bf625d2340ca6314b2295c51b8a61139216d43404803901e200c4df49db8522120a4ebc46d0395275630792789013160c6168808931306248f880a8908709a405b483d907a210a1d5c0e9255e2622199c3ab066520ce0f8881f866a4d8c05b46778cee130c96c46b3967a1acc07247b58be2207a308c4730c211d1e01581f70f6903f625080fc8df70b0c3a342238c061bea103c223040d207e2fe8832840b081440f47cf8f9e12848b949a99b960efc6e049a185f623224ccc01521fd262605e83f492ef436c800497380fa096a4b7d41307660ee43b681e5018d25b6254859d27a125a679e89052001085e2f9821681c30384a26496786620ce4028919692b7079ca2649599b9636e41e18dc08063350c0188df292a31d0c885492da68a051a48ac033007238ca475c4351595236677c90c1078e42ca3e7d281023e1f3a467c13f027211ba435c01726f1156e435855b1e9212fc7a248cb82ce0e243f448c9813a0e22453c2a90425228609188088f8700bc04e87c29137057c88c42bb857618922cbc59713cd135e26b913a90471db441148979bfa377418b8e189123250421a8a84911b262419a485f827612023cac7950b111f3e8b9928109521d523a7c6bb049a217a308c7cf0c222c622a4c5490889027604e874e9113313c54448818b2e4c4a0a0c1f304d504ee0a0813b02ed1a1e00a86868a9311b42a4428f851e09a2180c4dd0601108e211825e90ff0f743b248738b7a25ba435c55b099a130c83746eb911a44ea2d0c57b22e50f6e37583da82e316840b84855823e1092082c10504d1207e4bb843312d9205606590bc90170ecc9ec87648da3476c0044639806e38ca10bc5fb0c06181431c40c98192) (ReplayFast.packedGroup 6 0x4be20d3c0e9065a200400192fe826f0d842ce4131898e2a4c31540e981d204c45b482a700123222098c2a7026e00240d3813702622cd41e783cb16e64c5c5b141a796820a9c09b8009167607340988905061e197c60281a716c60f245b9413797e603a409b8131283231f2133c4c10ba103a61a180e904ce2d1c15682a7016607ea133c2ab04cd03a61a180e90cbd099e11a8266868704c41558b7900761c1407c84e51916311c26785190c561e94392863d177a03741a144e58262301c5f68c1d0a32149c187831123d213945fe470582621c145d683cf18451c16098803b05561c143cb85190f4a08741338a1a8f2f2edc1e78c5a8e0b34c41e78be086cb45bc1b24347834616e429e896d10710c5e059880d28d21ac43828317098200dc05980a705961f7c1a3836f08e6038a382c0b30d62000ca3380a71e721514a34880d1f6201cc92493a52252333c38283cf128a40cc3bec3dd25ed1c163828e948ee34d8c4834769809e44dc00191968ec33a5c0768d5a8e9f04cc709474183ea09aa1e0c8d9079a0f0485c473f90b21e5c1e590c08e270c3c368470180060182289c5131ac10f5e3fe8d6085eb0bd41eb92ea8df70dc428b86fa849b09343df46aba6c6235c19a45098a1235ea2cec86f220e005400b883e896b1324899444d889a504a013c027096903f625780fc8ac71674a0440218042158a2a3c61d0a8d006e21c801a8d03180c558462d80a618b201dc2d10075061e0c388e08cff01ec4df46778c021ed2339c00310e918ee05980688c4b0aac3a74249a19a0922305c2ab12dd178e9e689728b0b182c3e245758bba1aaa293c4c70a4d12d600e873e81fb12d407e45638026268202ac4e500a91566227888e8a470dcc1a785228a8f16f4a08401b830e006a28fc89b1431145602190e4871b20b46fe43059af61f9c6bc42eb9b8e0c546dd41bf877e358a071c1f70006230417586d1015e02b40f79467071a0aac081937b060a2a4488a80e3008206fa1c6c00303ee07cc9b08185071a145451a80f5240e07dc1244515a19a1da434e864f24f50e3600181f703e64d840c285150d3a193c514810c85d7000c0fb838d03e64d840c283190c9e1a7486681f700060e340f993610a3e061418c864f0d3a192c37280f715d6178c175451f800607dc0f99361030a0e3418c864f0d3a14568668aa6871b2a741c68afe80c7010419580628a2735a418b8d5a8a1300e46b044fb89f63d6c2608f3e89f7130c26790528997297c3098ad487b3187c2a343019dde35b478383d91db2131c1808f051d2200f426586f087b30f647158f071e0a35b474884fb039a3a7c5dc8efe89f73a441ea84cb8a323aaa252c4c710550fc60fa800887b30c046b643998a3e14fa1c5c21d04d50d36261911107a90c0674880b3142a0c041b792a91db2133c01e8eef1dbe49b41888a0305aa229474f43019dde4aa476c92d71dbe0c44267803d05aa1aa43918f071db2133c3158eaa8543137433b423982ce057c0a34201a6ae05e20d3c239080601ac8f0858683030f644f34125824a25dc8174125824a407c1e18ffa824b436c1df8ff681d32d040d882ab054e03b4889884281933e143eb4081810227f414d892481030a5c14a828b127d01f6202941280e3372c1108daa800729b4001406f82460ee202fc03525b9000e001832b2052000c2cf832b00fa0204059830f1c9e017c7ec8fdd1ef23f5c0368f2080bf393c053805f0342029c03882c300de01cc0648f871e1212f426d84a5006a01741018774819301cc161804901923ce401a846b0ec208043ba40c980da3cd2038d0071efe3cb425e84dd039a4b64a37406f9eea3ec478a806d839a495202fcf81202e400c25e80491e6251a407480350c760c04a3780750cfe1c02001c08101660c3c001812480bb1464812862a800701f404080af015a017402f80b3061e029c06485a903ee029c001806d00ea01c40378073188e3eac7d88f75188a2a8c7d28fb30982137416a85590de21df435383470fbe144428a8513000243dc0c0836f0fd200bc27d817724ca185407783d9145a460203ec081015e02b402e805f0166029c18781a500fa167c064806d005e211c5c28073188d032644a80c9024b394471c8e470fea38ba064d249101a0322074cf3128d200d4961946e81933ff479594251f4901f604080b3014e01f479894691c9a405ca128faa80fb069404080af015a017402f80b301d208740f980c9024204dc423802f00fa05dc07781f70e1a297a090c1f713550326059805f00ba02b4057808101d2087405380c9220a048409281a71c92390443c8e52834f084c15081a684273c5479d88791e59069e261863b1f66353c7d341259f62394479c94292061048688281a5014e04dc3588847054200bc03680830c7e1c9c813946d1e2a21ec79d40c98166017c02e80ad015e0204074821d034a029c187832b112a0db48e180c91486211c017806d0e7e491409086b10542020c31f86ad10ba2032090c0af015a029c059832b148608741b6830f02420bb414385870d7e25a2090d1c30abe170a064c1f3015e07bc0d28081015a017c0fb937b07ee032438d84af0942158c86e89e707e2084c0b7834d050e1894339407d834a4f8c03d9345094201f2074c0a70166020402f81a500ba02b405781a7108e00bc036830f024a))) (q (q (ReplayFast.packedGroup 6 0x17742ef91e703ee13dc2af8231034a03e40f785df0bba0ff425c85a327020fe2070c23101c20a4c13540e18abe08c414382191106157c11882870432143c300829b0526066423385df08da00944d885dd034a14541fb8309245a12e4a2680e106ba223228ac5df0aea1fe44488dc486130c3c184450f8bba057c2af8231050e086406284f7268a175c287860303d20972287c5dd0bbe057c24584f70fba0fe227bc23109330a1c95f446d88ce177c1b644698abe08c42c444678462157c910446388da44ea220c55f034a472c63c84d50e850c4e0fb802b0b71028e0ed80a30e6105461898150880f0c4c94e4159862605621fcc5dd0bae11120f4c1e90c0d0ef642c873f02de3be21a0c31d230d0c4e20385810b6e11041a0864907f20ef4287856f0aba4adc28d83130bca08ec916434188820d041e585b68683143c2c084f70bca0c4c28d83f908d215bc2cc8441098e1574168846708c61df41ee80cb25d615942bb836706822af4187847d08fe17fa189c599088200dc189849889ef0fe4234856f09a2177c6164469878a1102232c447023e06440a344418c4e143c1fc92ad0bdd101e1fc93170b510fe62cc85310b02101c2db85a707f20f3432443f98a2a15bc2e683f90bdd101e29885810a2a15bc28785a708ca189c1e78649018611042bb872f1202101c1ee82210a3627ec18784f6888311a422044658a2a15bc09b857708d24ca4362866f0c7e14542b780350e96462c5f584650c9114561e186270b2e15dc1df85b70a1e0d8428a459788d211042d34515886217ba232c21d025a1452220d3290d8a19bc2628b7487f3030c2328463164e4904096821d08820fe48c54499893245521e4c415079115fe26785a1230a0f7c209844489ef0c4c2f2863b0bdd12668978ba887f319bc37f43af894e11d203ac07300ea2a8a184cdb9120a35d20c6c18d0b0d0bc661782db195905560aa922685cb0c8c19480a1065e02da109c00307dd069e01783af0edd0636511815b8c36069a067c61d089e063406783090c3a47a42eb84a4819f0a5c0674127899247f486a40cf831a033c2d7844f0c3a121424586db02ba16242608127230e0ffc1b4801307ea2e246394127889e063430e80cf090a122c0ae815b23c216bc0738a11272e5054093828708e617241fb86db04d616242af856d04b6084c0bc8597262602044f489f317f61d344fa4213863a0c3c2c4855f098201ac956878f13be246c29487250e421b4c87b839506de1c5c4ad82f10dda3ae2093c18d0ada033c508802b23c2113c9cb861d0b920a240938485052e484c2dc83f7063a4ab403590cf0abe0d1ca2682e50f1e277c48d84bd0a52126410942e582f225fc38a8982824f063430e844f230e00541b4848b02b6033c508802b051220842bf85af024d063614b844f0c3a0b9424283f7031a21cc2f0418da3c201ac22780cf0c3a1214955818c85cb113c8f0806b019e43cc00b854707f20b940c643f98c3a4cf42bd43098652121212cc7b704b20c04181c21f07f10966110825885bb1c7c88181d71b3106fe6b5874f1a9906368af8301037e359a067c2970f2a113c30e84d50bc216fc5bb9191031a0b7416b84a1093a28440159397090a122c1b4815b02ba057c1ff80cf0ea60864435826b09ed033e18483890cbe0c0c06787c286131a8400e8025061215ec1fa43c18782236418083bf1de11e568f0829700d513de4d48dc4849b13dc1fe40e981d209323c5c0e927151d960748810873303a41cc473b81d2233a32bc0e90cad13a607484e88e2f03a43ca470581d2202a36fc0e90f591aee07488368d6703a435944d781d2135a2d0c0e90b411a16074885e8a9303a42a444f781d213da32fc0e910fd04ee074813a8b0b03a42c2465d81d21d922bac0e90ae9182607486de8c0f03a4342460581d21f12176c0e905d918060748846828703a40a145ff81d21f022fcc0e90f5517de07487ae8ba303a43df459d81d21aea003c0e9000d162e074865c8af703a4303456781d217fa2b0c0e90bed1396074858a899f03a42bd44c181d2159a258c0e90ac112b60748b70895703a425844a581d212b224bc0e9095511de0748476818f03a4063447181d211c2237c0e90e75115e074846e889703a422b444581d211120bbc0e902ed105e0f392e487c30d24225836885d70bac6df43c981d20f821c1c0e90c3616f4256434383e2280a196c8c713260e3c4cb416f879605ba17cc0e927b215ea122c185244504a612288c0817702ec09442ada4ea477c3c54211802e08443ea42ab85f22542154c3cf1ad1028629d926d01410a9e2e68300834f03a441841738b9a4c520b7c3c9060105a601b84a480ab14ec02a89b482c3000ca1040f9a4420cd2074c5f90c1203e497c81a701d20b9424e81730c12058491d836122164b4495c8c370c0a0104155816f05520a9c0b4865f089e0ffc1fa8a4505390aae0b08c37034e03a40b48451088e43d416f82db002e12841dc8c8082d3069c41d4161834e20ec2fc849681f30d0c074832d082e03e45978b6d02c20d845a882ad0b95058607492cf0cbd03e61a18b47065a058420b8169028e17e41a190cf0c0218241558605054e03e438b821d0705105e0d3841701d10d0e95480e8865b03a49548b3a855b2cd41128b470dea2dca0d3c60901d217e40d3865f0652) (ReplayFast.packedGroup 6 0x19c4218855d23c2490c0c88903085a04f435d944d135a26bc4d289a7029605422aec05f259e187c2a785390ce210c40fb82f103ea15722afc0430ec9157601182d3289a44ec24085148a630b6c02f452d81b6004228dc0230a2b035c008450f899a1324858415790c628dc53181570b6a047227ec5d70bba17dc36f846289ef140441a44a5894a00f401a8e56894b18e479f424b8496449c6bb409d813a00bc252910a807338a401c887c89d72f8c07144e9915238c40198e84897314f429c853b109a4f9a259c8d72892153a252c07b02ed1266200805e85f30be41dc448995122ad41c788fa88f7005c2bd446da6c613ac1c440f9866e0cd407c90eb0b0e1574067945488cf1f2c2f14441809e0fca132c1f504c910a606b889884f70d2c13d442180960fca1fdc3dd06464ad400f930322e10fce380806687d311e43a4937a824f01ac09380108787100c02f42c980d62fec008418d80d60042098c587274e0c0202fcf350262409c26190131f5e393c01a8dc32052146443d83d50de21c941648ff90c7a013c020934d00bd04c66e1813125523fe2098d0291b86393c01b8f351f5e1f2428c8131043a0374293812d00220c3c3a88e6681f7002c32e402980ae529407d810307860634014852d09da090c3f943c380ae2a7a1bbc4d307f50636268805702d500a6273805711ae07c489a84e700ae235c0f881c90206076c3b4818d0a5a00a4889824322e635d46e58d3d1b92454c7d283c31f5900a602b88d703e2090c02b84e711ae07c429681c904a6040c11f8769031a0fa410283f3005245cc05c40298a5a0c3c014837687e7092c8938f2a87d3015c1f3c8d703e213b205cc3e71e563ccc79080b905a90f9e89989fb0cce3f541f98ff680e301c46ba418d89ce015c0e4825301f6040c46b821d0a5a05b40ae81e7031a09648e1856700860494302854d043a288c092824322e504e609c813f02ed09161228dfc875b457425243a18c2e184c58c437d818208ac934434d8f0e15cc55c839115a10bc621892cf05b60c3c06c90f505e20b7c1c68017093e12841dc834d06fa52fc201437d989e151c56a836b8ae62b4a1a6c01707720054187812906b6151c1a692710ae62b521a6c017077251cc33893e5069a11fc1e4434d8852478a19fcdc51a7a04cc011432195d632144f04277888a09dc27242ed9be20dc46f442db863a0c84176843105b63812190c31d07ba1b72185c18f02310c26a37921706990bb618e90f500260b7c24e830b07ba1284a3b8431219e4b3c16d83ad1afa005c7018d451ac612cc3e48da084cf184423d407d86ce008a036c37d0c55004675e8e231d0601f47628d591d8e004475b80410b3e3ae40368e95009e0bb4033407d9ab200449548eb68023388c6ac8ec704ce3b141688e83061201f44fd83110b863ae40088ec080fb01f475143099d8e099c76280370612149c28c8ea286130c3c18884fd1d71099e76382670d521c8c18442ed9ab23b1c020800306423ae48c482ec861321ec75142ed9c463a540368e8280fb3a0c18084cd04b2170c3cc807d0e5e3aea03ec57d0b8601f419f427f843a161c35f806b060109c62be8300849700dc01e8d38848b1f6c6ee423183ee140c2698a9882b303dc9c6412f82f61a7434f864f0c8a04bc0ac4157822a044c52d8a3704121712011c9570046253c4aa81f7117e060c18c864f0d3a4c2c122402382ae25041188953049624dc011895503ee22fa118c957049624dc30b8231125e168c08181571282061415b869d0d32193c33a869112aa07dc30f88bf074240ac1c7814d129a14ec22285b1122213e40e881b10eda1fdc0fe8271126105560aa902a8463055c4a0895512ae08c430b824583ea24da118c95703ee22fc88e84f91221055e11888bf048a254c1258937235a46341c88955129a0bdc4da827f02ae24ba13fc2f70a76168c93e81ff107a107430d844482af08c445f824512a6092c49b8957219a1a74399918d01ea055c1e6949a849707d44aa4245978e255c49b81850c2e0adc34e864f04964e24122424b849624dc4ab861707ee25540c282b70d3a193c004827f048b0914497427f83e20fa2125c93712ae185c4aa939d02ba061415b869d0cea244412584f5036e07440d880b704d2168c3d9424b922208c445f83e7129a24dc4ab861712aa4e740ae8185056e1a6433d81f1123e4d8c3fd94a10f6624ba118c1f712a9086630b8306842b40b4819412781ae036c493405b8a2e0b1486a81270ae2199a026c09f00b6069a025c04b009a1a12041c0a700ea020a0c9c2b904521bca0adc2b90fc1054e74683cf1ed5039e0fb802b0f8503862c286050af61d541ef8420818b056c2c340a38c2a1cac50c409788ce157c11882870432031400f80e1042a025c0518603288e097453a922d0671028e2af8231050e03842ee85d70cae00a42c4409784621264234809707f2092c0708028812f0c24118855f012e1624233829b01c2157c11893450bbe17742eb84d1076e039c143855f0432009400f886b088213a486c836b147623a4541894113fe054c5424097861217742af82310bae025c14386030432007c062846304ba0ae43d9409781c217742ef84890462157c04b80a3152e064c13f82ec861303841189123050e1d4a070c5df0bba03848f384030abe08c491680e10006)) (q (ReplayFast.packedGroup 6 0x11c6f984fd0eed00c60188dbf05721d2c333866b0d061c8c0d98697047e09a20d9cfed08c23e7a018cdbf004f0ae411490d6801f15dc284922f1b7e03146fd875f004e0b8c6c68d9f1af637f40188d4318721464039850f226606cc0da8667001e440c0ec8dae85c715dc01380171b7e48bc062821d186a1a0433b8497170237d20ecc2290ed60762013c5771b7e48bc2698589245e15346df82b909a60004137826b050208a414b80270a160ca46fa402789a6138c280928d075a108c171816d004d162615c8bcd0a0e508413484e30f65161602084408b0300fc1f945779fea0ae40048dd08aeb21b48794571944e1b22138c0db04e1158601f848107e50f062b083c08adf007400a83f28acb035c06d892886170c2c69e455d9afe38346d38d468a63354469b8d5f0b9635aa270c54b09c1106e0f8841a89a3176c2c3442793ce0ff21fcc16702be1bdc21340c589a20fe42a5854d0c120a5c06243f9a26a138427183f9115d148e2078d3c8a0b0ca402f44e9803a026a260c30f145d128e0fb92cd1531128611a826a87af0f3c1eb448780d64d7c008447187ee150a237c2f706922eba150ce791c6a0a8471e446d833606847934457861e0ffc9fa42bd857a0662090c585083a2ce204cc121013104c62e48130801f1a0c59f8555001e1992160c35308b90036006918c80ff01fc160444d8386014c236422384461f2c2d242ad94ea09fe076805e81bf037c13f899a81bf0ab406f898b01ea11344c380db0c2608ca06fc2ad089a261c2be80db01be23340c1827f1336184c93a869d0d16089c0fe811504d64f0489889b284ff09fc1488916889b0ab414582950502266c48b8279131d0ab64e1829713860a6c035891701ae0ab417dc26b00210ab614989c284ff0a2c149898701aa04b413f40df81be07cc4cd40df85f626ec22691e11386037c156898681bf113406f8283131d037e22b898b05f626ec08a844d23c2270c2b98195030a1d1c2da93130a0a165421989b3135626dc0818757023e11bc06f445785f626ec08a844d23c2270c2b98453830a2202226c2fb13760abc0d28a1113550bee17d81850536270c80e939087b706141ed930a8873339455244378e2630ba218c30f185e01a4217cc2f14da4e92212c76928d10f8e9b180a0870700fc1f9873b0ea101be0bb80c700dd0d5653a903484371324a2740d99aa20f3c6c34013a8ee036416d81ef259e0b7c87a8431093a128400980172276513410d89810021086e11e821b050210dc93e83fe81830304934434d9eba27ec82a430d9e024dc490142fba36e245a155c31d05ae13cc1b9420b84d2017a0d2c1f71336245c9b789c282c3000c19b816103e607bc0d2808b04be4a342f987c72516063c6c7943d00060cdc0f781a50116058494687c702be07cc2f4833905ae0aac18641a582c2000c0f985e900be09ac19c82d905ae0cdc0d2820b061a0bec526430d80be1bd40b0800303e617a419c81ef1aae0b6416b8337069a022c12f830d003e12ac072917107820b9c3e5434d83e61ec402f431b8d860cda185c29d1b923664136877482e314fc0b840df8956037a167c7cf10a909de91386b90635039e29d80e681d305940744027802a009a07ec59b01f900ee01d84e8842300941084021803e00820cfc8710a4501760cf805c84931204359421587c62022030c2af0491012e001803f00c2012c921917e83d3085400883cf101905fe212825504ed051e39d848081331fac4cf400d801a07dc0bf8473025207a408f809917c6114c1aa8867031e001c216878b028e005c05e830a813311cc216817f001a07a408f85fd013232ca0a3c18f0b162d6204cc18f02520264063842d16b2438c3ac814683d310ec011400d82fe11cc094842d0056222429d81e90b7a186c92883530c521304006837307060a220f4c1e9072610e454641e9887223fa0bfc17f03ee0b3a0bfc17f072610bc47b417f885e2a1208ac9c102fe26f408a8919245226b208ac12d135a04540bfc9c103ea0d340f4817e869b27040f4891903ea26748a08287132107a614d89c5138226b40fa81e91339045608a89bc83d307a4914811483d33e444de41159232035c0f48113022a26444dc834d04fe0a040bc434d88860f420f4c919069a26e42218729133a07a44e283d1819e0db21a6c34d138a0e8e067941c869b24641d181f5133905fe4e2899d12323c0434f865b138a267448c817f01ae10fc13f91b3069a05e21d1c11503d10d361408990867f008c21f88ea83d3128c780415188ae0fca0a5c1fd0b89051e9908470827b008c0358514813b02746df843100bd027629881f705a2017c96784310ff651cc09e809d0bea14e429d853d10ca5134231883900264f448759107094207dc297853b0a7a0e8c0d884870cfa1b8425c883900ca51cc1fe895d24fa0e7c0a3834d07a210b49068784828f14f42fa947308c6015c00f87fb03ee2ddc2269393082a06640f4409d827a017c967843103ee153c144860d0c42291c04e886500ca21a41a6944d05664c4c0d881f10d3217ac39683a2813b017c9678531027a100c3fd84310eb248c44da91570736059c0af816d026e02740088147067d027602180c3013904f602f8431259e07dc178861f0ce2153c29c813d21ea267c009913b289904f602f83f7259e187c2a785390a5e) (q (ReplayFast.packedGroup 6 0x8b600c806880b7016c726419b807e108202dc6f5220239cc02d83cf1c4d016e7358e5700b64ab46a1405b9c6639cc0cd805b1cdd066e72b92a91a85016e00780271c4e1d9c3338e57099a0f1c734819b079a39b409b8e611ce20b1428b805b045a0f7471d83b709ba4854722405b804e389c72b83cd1cda39c40078915099a0f1c73481371cc2066c72d84db00b505f6141817d155a4e5c544417d954205f4148894682fb2aac0f988ef049605f41458a0082fb05f42d9860f14250a0e19e8a888497044c13e8a3c848b16d4364423b88860da210dc0a10a19081e046808f13a107360e68dba83f30ff402f41cd86e236f20e5c935281a22ea0d6c92113ba0c344f1419da26605be266821a82b749b422640fb9dba421c1e3907e81b3153424b850301f5012653a803d8f763752016c0d9007a08ec0168a751ba900b610281cd033a06c453a8761288237646ee8ddb07f60f346e68dd70aee137c024802d0a1a090c187816f07be056a0b7c3b725d636b40e58dce805b07346ec83fb1b9a137c16185771bb606742a5854d099e05bc1db83b325d636b42028dcf0aaa145c1b8802c82df07346ec854b0a9a133c1fd8dcd0092137c0ce83df092e104ca098dad0aaa05bc13685d922b60eb42e3850b0a420c3c37d8dce82df0b0c10385191b3500f606c81cd036206b401e831102de00442e1805f03d20f3c1fd900882df0c3c0b788ab0c761eea0b7ca75288205bc1fd83d7048905be44b83cf0a2500f60d680d9039a08ec0fc803d02de0a0c1548a750a1a5104121832304950aa615687ba850700f42a5854d05061e348aa86a90e46118442d4283807a05bc53a9441099e0fec125c24b079e35ac6b38d5d22aa137c02489090d4a0dc435782f51abd092e01e8de91c36385426f804922aa242435282ed0d5e0bd211dc1b102d106b60d6885283f329d41548e18835b29d437440d9835a29d406c41cb8aaa1bea0d6d1bd0021054e0a98f4281b303646bb4169839600440d6806902d1072e0e581e900be0cbc6dc41cb80220f3c0f4805f065e372a0d6c011062e05a66dc83cf1b95054602081508033006400781a8803305a405982d1003206a4368946909f61b0c21880a71c9a224c7d541a983ee037a0b4cd43014e37ec0b48d9e834341ec9b18f968033000c0d48d61000600640d0831d1be900660d681a105a2003c00181a90a1250840538dfb1a8651bc336863d1aa61cf46f58df706c204dc6f983c71bfa031426a90eb066e005400c81f907fa072c4f3821d246507e6001881d28ae0ec41ac81f92611072e0d0836105a2003c0f988b5052a15020d6c0031af5068600181a90a120c3c053857701a20b54356863f03421dcc74441a18aee0c3c4fd821d034106a60d0821d035203442bb830f014e27ec71988931e3106a616880268343000c0f9826b1b7d00360068a86830310c4a5981f70ff20c5c4d5417380d61594008413f81ae008a083c24b1b72041c69e40e587920ee2068c205018a2252067d1e10506171a05ec32307ee0f6202bc1450e51009e2bb802700ae033c05e9012819f1c7424e80bd008618b406894230902033a068c043027e0a542b340cf8702072205ec23500d61c74934849d0c5a11da02bd1010aee009c007805f00ae033c0d0822f043a0cac021829505160a0414b9403017a034480a8dfd01ca0efc7aa40e58a1e06a433587230a1e3eac0b9901881a3010c59e8481063a0344216836105ce117c37c849f08fa0d6c1ce926d13ae008c265916b02ad02f602180e5017a2cf42409403063a068c0d6823b05ae119c0c0845b08fe15640e5844a8303110c45084a703020ff211dc1a3220e117c22e849d08fe12b440781cb83ca072a0d6c369202a206c19f41a180ae033c18e85ad00d649a497480bd08ee06841fe91e10b82406a0d0d27d07ea17cc2fd81e513ad033e11d84d50db6471418e832b008618d406783aa80af015c1f3413989a6469207cc4d30a15015e02b8053018304e424040b5897a3d72013c577016a009c0608a0b20350306060832b004e36fa060c05f004f009c15c80091be9009e0138a751bfa29d415c82350086282c134834101f102d62bb800f016a08d42d6856d004e0df42368c0501821e8c7ad8f0b1eaa3d7425f8f5909ba0b1c2e683631e3103062d680c1213e0efc85540c18b5a0304734909d006a0dfa060c0c1077e3e52060c553058e0efc8548e6d09ba51bc33383a71f8102d62bb80b5045e030205ac577001e02d47ec856d004e0e142d681a10aaa3e047988e4d202e404426e84cd006a0b1c0d686670cca40640ecc5191f5502d62bb800f1e6202d401a8e4c816b3f6405a8555043a13340d6866b0e46009ca3b8f81202e406426e84b720160d8480a81ab1f5502d66df80318656017a013d113004e08d402f4027a20216b48e180c52022406c1df9014801f15dc0079101004e10946df4027a55236fa007c577004e01042208577001e009c954868f28d1009e6bd800f0aee35840ed8d9f1bf6009c6fe84d51872087c2348dae804f08948a98d42801f15dc00792a90b0a29d4a34400f8aee003c6b08d7b1b7e009c01885091bfa02d410f8dae816b03146cf8d4326c60b8c336866b0e4606cc05a81d885c7462c9aa90ae83b303146fc8dfb26aa199c0398237018a066c6fc8ddf0586136c1d386310aae) (ReplayFast.packedGroup 6 0x121a029c0130785011600180a701a236644498db88027004c0fb81ef01de06540018d5706ca1b0c17580408027004c0778003103a18b4253849d284206540f78d570ba2095c049805328ae1b0c3559389076e0fe41af83692392438c28d401381de000c40e862d094e1274a10819503de355c2e8825700a651241b286c300261aac19b847d01ca47240228107852a146a072c4ef0346065400182d90ab208443884045a20e005c09e828509c9004e0778003103a18b424e81ef032a355c1b286c30026058c17580450006029c16f81270ab604b4083404588a2049a009c0ef0006207431684a7093a50840ca81ef1aae174412b84ef0126014c1048735045e011402f85590025031e02f87990b86031c07240ef81de06a2094c0031b91047ea2680c512b103be0fb8003289a03bc2398019014e143429f8b81061e0c8c6e48db928ae207429180930d4e228c36683b1039a0e5a077c0031b85038ea2680c51b9502d68e2838700462e9c28a40b389aa30b4984842680d3000c03440af8a3e1ad2056c8f1004e06240fb82b70d3e1c2c54680ad15521fbc05783e1087102be0568aa9237e252a056ca8d2452252c033c0d7060d015e2b991d880832aac02b8a510c2e01044a3801b01ae0904243823300222a7407a8a25045e44c202bc17d00360f0a020c01b00be100c1ff829b155a2aac0208a51051a28042c3805704e101060c88573003620a40c2931308a61a6434d85e7144a19ec38c840902064dec21981b115122a8408f8be502ee2a5464281e513a5006e033894700822a9c15c8a51219a1a7c385801b05362ab2033c041154e0ae421d88ac80832aac0338aad0c1e01045008579109e02b4148828514a228f406d8185105216d424d82330cc60dec34c85930b22053425e869100ba09ca056c04100ce2aac5008579128e03740be8a51053a20a41ba869d15421a2c0a5822680cf010450091e1128e0374149828714a228f49f5820f085a0f445444041852e2aac1458a5110521a6c38c8aad052a0a044a382451479000e02080b3000610bc53681f701de037a001c1f701be000c8ed81f700ce02b40d885251516292c30b81850eb502b65368041062d019e536804103de019c94f831680cf01040018a6d016a07dc033876926f60ffc02f4041800629b41e1812901c60d8405781510006167c02083f30ade150c24580ad0be62f8c02090f307fe127c9b4841f06bd038e09480af02a2000c536804107e6519c2b780b5003207dc3bc836901c611442218561025609d411e84868253000c91d40ef8d860c5a05aca6d016a07bc0fb80ef0ee20c5c06f40ef8ade000c05a8a6d003202cc0fb80e301de060454440ef9146284498440b580064ae2056c0af00820fcc00194670c0617d4245911921ea0ffc221857526d1021e02f8a2f052a00c40fb802b06560cbc19287fb03ea0a6c0f88883010e02b429d8389136a23240b3815f007e162c2168587073622c438d844d04b207a44c240ad83ee28bc043888305360cac14a80ad08ea0db41b38c8d095e198436040ad945e00c40fb802710ca07d44348087030e0cbc0f8829b0ff60cac1878295050a0e0c01d80ad0a9e1834158869d0d3e1a64409870d13921c2c34887a701de0534028825b0d2a07f49478a40815b105c9f3880d0596514c293405195a22ae49ed88fe809704a40134031945e09fc0fb8087015a00c430f854f082e014402580110c3e153c29b88a306620c3c0fa861f073a0b4c03b83a51019014630f854f0a6e07dc04380ad0062014405e91d112ce0044451813e806300c451740ad8c3e453c1728327091a057c8ab4067845a02d4034804f00ce0054056944703de1b0c1c4913b09d6129c45140b582d2037a013c1a11af602d4062805b03b200d4287800f23ba19b431e81b3004e04cc95e83cd1f8d06ce02d81d9001e02d4062850f23ba19ac39181b3215618ac7e04027816a15dc95480270a12003c0d98eeb1d123bb41bf830083670a0c0d980b500b603140ec80350a1e15dc007802721aa3bb43358723227a3b841b092cf1dd106ce0d08dfb0366016c0dd8577001e0d846bd83d50a2e14647dd41bb816a03140dd41b3816a03146fd81b3001e06ee0ec81ba836702d406281b31ebe0f3c2bb92cf1ead06ce05a805b03b20f542bb8519259e3efa05ac0b5034237e205ac28300b6076400780b523ba19ac39181a103660aa2141c1a11af5076602d8035034207c41688283058a36fc9178dfb26c610dc0ec42c585060b440d0805b05520f544828519286d0aa60d08dfa85070aa414181a10dcd0aa606281a11bf90a0e0d091011b7d076629385191b3d06ce3158d9e834307dc98081b303420a0c95489fb0aed06ce0d092a90aee03148a484a505aa1aa439181b3216218ac7e341b383424aa42bb80c52292129416a86a90e4607641418225044206cc154803f15350aa6776862b1d4907660d092a9094a15dc80c81d90a4d0a0e0d092a90aee03148a4805b1eba103c35487230c563c620d0c3f1034102d626180b4834313040f8805b050600d401b8f5b1e32003c0d042838506003c1548f191f8a3f0c2618bb5110e0f52154c1a11eb614cc85741a183423d7427f84d909ba1adc78541a18986477433586690e4643dc315863307520682141d44b05aa1aa43918fab0c564062125c1d71e31))))) (q (q (q (ReplayFast.packedGroup 6 0x534028400583e21d041408229052a152c15c80e10652140c28080050c3e0fdc26780d9076607641a781f2800b041408e86bb09ae205400240e1816603b419480c5288102ce0fa84a10a9a02b4280850301da444c05b80b30276072419180e103f502ce059831281c3030c2bf80e083f749f417041c981da444c06283fd0c3e3f9c9408958827702b40769113016e140424087a8815b07d405640c18ae64e62056c0ad04d608ac13483ff08060a3c08184e70c5a030409d9242818302b4135822b051e153424081f1096502ce41c853d068e094c9db92e9227502b60769113016e139ca5783ff080602b430f868700d64ba47f3922903920d741f440ad89ce08bc89894a526d61ee40604003800602ca000c001015901460008050839700040e540d9800603620fbc001085107ce001822283df00045e641e980020af2037c00300dd078e00182ce83bf000c15541d9800613da0e6c00304f506ee00082f081c3000c070404d800601320d3c003034d06ce000832c835b000424440638002018a0d5c003084506a60008a32830f00040c341a5800209220d1c001114d068600189748333000c3b74195800623220c7c003042d0606000862482fb00043cd417380021dea032c00100c905c6000886482d30004476416380061ef20b0c0011105055e000886882a3000c3e54119800604620a7c0010bf1002e001800a8247000c091414d80061d120a2c0012829050600093e4814b00040524127800207ea08ec0010331044e00088d2805f000c0174111800222e2077c00306e5039600088d081c7000446e40db800223c2068c00111c502c600088f2814f000447c4085800223f2041c00111a9020600088f480eb00044864073800222ea02cc0011185014e00088bc80930004485404580022392015c0011189006e00088da8033000446f40138002239a001c02b0003004c0a08295000207cc04281a48003000400981f700322e04286830f0282087400180d1014e006c022889313f635c2022c003014e35dc6ed88271b35006e0018d3f13f634e2000c00103e6006c00c84d30026000ca1081f704d609a411481708037004c37a80590091006600c8085174e004a00cc003008a014c00d831b008a000c00980b100a601cc00d82b904d2093c0d8808503ee0aec11a90cf27da087418e945503de0064216813708b64fec20284130a92144403a808101060ac434c867b0641020e9fd81f714fa299453d85731cbd02060fb918d14fa04448e9808080eb000c03a80830c6e18fc8848727068a37bc10e80a708d648647a84019810a01140fb80130576014c05882b904d2093c039801b063a51541fe81ef0032038c14080db00ee008a071c1f708de0da41a7841d0a91036e0228a5d03ee186404ac1570045006600980b1057209a40298073008a006c187828103de0ff418e9455073e06c404281f70576045c375801f012a15ec17c91f90a5e0dbc19d80db0026000c11a90cf008a0ae49f68019014e352407182b1231a1a641cb867b0daa321c0ef40e3808a004c15c93ed010a07dc0718a79147229ec49d93f90b6a044c2b9811c81c707dc30c91c70e0619ec37781e3029e102c53940db810a011406d89cf1396474c4e640dba31a06b200dc013057209a4201801a80e71b0c039401b80361b0c665401b8036000c3c94053816201140fb80db00a6037a06dc003002602c415c8229008a036c082833681b7004c15c8269010a011406d831d02c220140018d8e81b7004c00180b1057208a40228105067102c687e8012808b0114042c013052e0502039c00308620cd400d404583e6011200dc01303ee006a022c045002609bc0a08229043a1bd402c807308e207dc042809312f24dbc58c409384822c1c9b7896a810b000c0fb8a7f127a1d8c53e4073800619e4a2b801303ee208c00d8a090006433c3f28305096a19b4335863d0e462824001838d0fca006405380730fc60c5496e862f1f7101ce3ff81ab1c210116042842d008a07dc265945114bd0116001881d012a355ca10867928ae065400981f7088630140498073174e09a406f8001008a1f34058928b110a17cc06d804909da1eca06dc00306720cdc0b0836107d902c623e83f70e09024e22180030cf2515c0ca801303ee006c504826b04d208a4140882308ae064c045855909ad02160fb80030cf2248c009897b127a061415a86990cf6515c4b08c85036214d4a10861300e608a4134825f0502163c203893280e709ac009405997a2004a029c1f70026143400181930802363a022c673042600ba009c01303e6011418783c2808b049c02981f7027a281406d8011028a039409380031aae014c0fb8013027a2d6450280db0022063c05880931b8a0a9402c85ad0089014e001812701ca029c029806b219e0c2a029c053024e000c07782d705b207bc6ab9421002607dc096818f09560a14039913b0ba2129c254825719b624b4008842d01b6281a039c003014e0534042863f0c7a1c9c33681511b3251346e480e30a320c7c262852b0afa01ca0a8c00302a251bc6e44151800635d20a6c0031a79052e164918d02e504a67958225200101de8db884080e7000c0538d991a7a038c6e480730b9a11ac6e282e700ed049e10e8129000634f46cc8003014e01cc2358d7481df000c022c0451a79039614b829b03ee) (ReplayFast.packedGroup 6 0x4a406ec0b301ba128c0b38027061e13d410e803102e201940fa8297280e055c15980a10d3a27ec2ea40dd8686010a059c741016601a40aa92cd01ba02da0aac7410166012c30f8069025305541ce84b9002a43d405b40dd818a152c0f880b3009607d430f815910a2235c2a3801f053a05fc2e240cf81ba4c7c06740cd89de1ada059c0b302b21d04066815509724f9ca268999121e0042066c0b30e8200c401381f102e20c3c03680370252144425385270d6e0b2a059c2ad02b21d0404e8023016e140c28086a309ea07c40fa80c5092e370c066801902f6163c12a80b304b208020acc741010e010a0aac54f0c3e012c0f8809d103d04b603c8176825315bc1ad4109816e12e43e983350dae012a066c1c508aa070a037c7e107f900be0668569277200bc189889d00dd03d62b9866281bb3ff44828f38819f3cec01b877f0926149a05ac069008500de01b86fc8143010c156806d808601c403480b51e5602842a28fff1c8e00d403680231f4a033c7fd81330ed20042036ce47025a01b47d240a19ffa3ffc1878f2b101a028205acfff016a2034723836d1f4a033e79580350f9208743b4801122c204a205acffd1ffe3cac18780a18612391a038c04300be0cac03440439a7a37246ba84c91b32010c6e2803500e20044099806c80e302846dc80712226017a038cd75006a02846dc8dc91b3214646e3887b0f4a0f5438f82dd043a511488181db0b5a4d8c8b38dc11b7609b416384db074e15441018cdb1b55010e0508db90086177c0388dbd06c202d2038c0a11b72010c26a84691b5601c40088d3d1b9235d410f85ca80e3173c021c0cf014236e402180dd043a441403840dd9aea34f401a80a11b7237246e584c50b9644cc6de866b06c21c8c04e836b0a51033e69e80111b9602846dc8dc91aea1e242e58dbd026e1e42050cdc905a20282057c1d722a6440c38f857d10ed028669e8db91aea366401b84c700da1f24096821d01ba063204bc6f5149d006605780a123c200640c1809714b229842ca83190c961b940ac8a5b0a8e0a5c37a82c88143025c52c80f70032060c5318a610b2a183c431937c812f297c057801901ea168c08180971496265453080cf14ae52fc3d987d30141033e27c808f071e489c0aa82770c821ce432785ab079e042a04bc0cf0046035c04b86590c9e042a04bc09702e6033c01180d7015e03d49c481030b4605d43fb85bf26c6077452f4097815e05cc07a80cf004610d452d85470212025c90d4175804605ec8d98a3682e7033c01180d701ea02bc1fb9123073e298c431843f07a61b8c329810a819f297c0b980af132a29848f08a630c1e064407a85a30032187c9ce8903149613e41c793b314ae044c29d94bf088a52bc98180ce82e702bc4ca8a6123c2298c0c8801914be4e7452584f902aa1ce424840f5944209a407a801903060434325868d015e017c1fb806914c2091c52f81b102cf027405b40af803229740c5816714960e4c0578a6082cf006452e818b02e6059c52b91250c861c2435a8a6082e71e840b3c02114bd044e08989f882ab191c32981548227044c4f79229074601ac5fd813113f9044e4fb816713da009c089839113e200844fc416782e6009a039c07312760e4c1c889351272008449e4055804201520a4c49f029103a60ae80e882b70d5470d414d8016067a0a4c4af039904ee27c947c814b07c405241258f3245cc092411983ce05fa076c58d02b5039e50e87ed0fe224ac28e89ea81b30c9493640c9804e008403181f500be0364064832b28990366401817d02ea2112064c06303ea017c18780b7064a158400880d9112a004401d82d5078a0f2c356814b0cde087442580c90f3a3cca06ccff31ffa20340a48f2a818f01dc03180210fa60cd420b85610ade153c310811d03e21adc0d484a90b06031a03bc063010e20ca031c50100be0ca419780b705c20c8c281850108f2168c06c403f8d9e3c52010c06300be018c01085ed00120cdc01f830f04d6087486787d300a3363c1508d7f1c160c24706402180ee07d413582970a06018c29d802101ce5304177848d02ba057c24a805102d61e0a028c1d900a20b02073c07703ea09ac14b806301ce1bd401f89db239a117c1de40e780c601dc0fa8269001209ac01f81b722ae02844da90cf02ce057c0b685e9091a0764028851106a60a6410e8a8103fe03867b287a5217d01de02f806380c6001417240638a76153c30685ed297e1fec144803f0042038418e806322ae26d493683fd0736057c09b807706920d2c16c941301ce046486e811703be1134898826b043a433c04ace131b021f246d24077826e08e404e826b04d20a040118077012903862f694bf0ff614ec144803f061e0ff41cd82f70f3e26d40048087113e0db43c280230022035453840c38fa6097201fc03f01da038430f85f30a7600842c0813b00be0c740ca80c3073504ee29d8021027500fe076853b004200fc021813b816e07c435540ed81c2188425040e1a20214ec2a78021016616046e140518a0607640e6834b036e0d9a002c00500a103660058496800b03841fb82b9000a187c1cf850109ea152c06c865d0b1e3f9c0a28023035e29649ab8ac080a3001415c87410452038419184f5004e0ff4082818707be02840ab80650c2e0adc34e869f0e661c2c2d58573092e)) (q (ReplayFast.packedGroup 6 0x4006801f06ce0c7c02586f5000a002ca6084430c3e09a40f888850a961974281826b091a0574239821d0012006c013815117a21ecc867816b008e205c07d803306e2005a019c001004e0c3c1ca86cb0daa1abc33782f3091e44ca00fc001001a012c002800b2982110c30f826903e222142a5865d00360d845e8809680170004280804b0dea09ac14b800d0012001400d8021023a07c4019800b028218b40d28783219e0764288801f069e116c08b805c803f00042808503052e006c0068369029a116a005c04b04d60a5c019801b023a05dc11a804b00021404281826b052e00cc0f8854b0a9a0024134801b001a433c1f78281006a007400f812b00161d740b14035800209ac10e80050036235c091878308b6045c0ec851101c100ce00d811d00021bd4004800504d21404281802102da094407f8103092e0ccc005855f08b60f0200dc01b05a202840fa8482803707d424180010042021c05b801b066a01dc04f401b8002003404380b70036018c40c4001800202d200bc039212e3ef43e48f4e8003103400b82610002100c10e802b9a8e35fc70680350f92368a00bd0fd03e2000420180170002040424c4017816a099400081f504d64dec24c4013a432360a000c1f500d2187c000914f295e031400b8013015a00cc1ff4013802e01a430f800d0002453c062922929824464015815f00aa455c1b080132565005e034861f001a00048a79303018a2f9429d91850af6005ca47803d0c3e0034000914f17ca14ec2bd8017291e504c03483fb04360a3c05b4033a88214ec1bb81b7008a16ea015c971036e0192009c481149d00060fa8033000201a400980270c3e082c01585fb09c6168c25880f9192900ae006861f22320574a608443041600040348013260652bc01383a3092e00ac2e38c9502721fda019c3ff0066004ca57800d09c6168c02280f907d65292019c3ff00d200cc0818269008501162d1818f04d208c2019c0130a9652bc006861f092e00ac1fa812106ce08ec23d948e805700340db84e9239d000600984f5001a48a41d181f5000200ac529936f129100ae307802b126a15cc9d1402b828a03d2000caaf14aa185c0004013801a009c91483a303ea051401980130396014c02c8111008a00aa029c38f122625940338962802700cc00681f5004e0e8c009838f01ae014c57a821914d5014e06b936f0366014c53440678ae604ea022c4f901e9004e06b804500ea0864009404581ae4dbc0d9804500a713e4060403383ea003491483a30066038c029936f01b500ce0fa800d0ce248a40338207028a24d44a489430f02247430b930b060e262434e86990066034c327867b021a078407980ba80cf07d40069229028a0e8c06b810b00ce2abc9b78a5280cf194439b864f0d3a193438c930b0ae22952032d12305fa210a006c1f500ca008c241800c80cb07d400c800d04d6019414b81b880cb185c033405d81c23be47b28225218100360fa80b500420c3c013800d013a006414f80430062021c03e93ed009601b422480650c2e4c2c8df8ab3014e218404786bd131203cc078807e809702d4021832f00bd006e20d8338801b003400d80210169003602580270036017401094bf013207d4034800d0376363c3e993f480bb012c00d81f5004201a4a5f800d08621f4c27887fb00dd003601094bf004e003400c404b83ea00640c2801b004207c41f186f509ea14ec135910104520ac4025869d0b1e138c33a809101f200b601681d0809709bc3f087b3104a525a00dc0b301ba07d414a81450096017400d84f50a0614042a686a3004e001424b84850b1e055c9ab8064803701ec040801b00ba07d4059829501ba002414b80270ff602140b88d9100462ae421e8ab2810b478c445826e80f702040f8807b06b6007446b808480f707c406e8a3101020e64042407980f201ec0a740818096037405981f1052a07d40c9826f01d21f4c93e93890cfe0474040401b80ba07d4059829501ba002411a823703e20a5c140821d0035021602580dd03ea002425c87d30a9e0ed419b4081825a060200dd0cf028a0064011829f01121a7c322801b011e04bc05480f7012a06fc5618133054d006e072801b010203dc55d405d83ea02cc14a81450db2017427a84970b1e0214048c11526ae0062042c05d0a96153436c804b0a06037413781630a22125c2d181f10b1e02cc27a842d046a07d400490cf052a0a5c14081450032008c044869f0d321a6c32d86910e3204a4058809102124d5c04241098d3a19d414f821d025e074c07b87a515860afc52040b1816251ec55b405d885a012c18780dd016608d40fa8009219e08dc11481f1052e0a0414a821d06760064011829f01121a7c34c869b0cb61b1c33d86910e320424094805d10ae02c455c8a3f011a04bc34991ed1092075408d4129938e27642da91ed0ba62d5430982a280bb0cec64281e106f206c40da82e90586364c19a8a1f026e04d402e41098d8e26344be89a3157632140de83788097012c30f80dd016608a40fa810902521fec2a784b90eda12ec3d9412983e2037405982290212012c30f8235046e4b34a57930306b6007401284b30eda0ffc459410984de037604e80dd0ade0d6c2888129061e02cc10e80a1006e149c4fd8f3a81bb0374084415583ea0a540f8811d0d7504a6025861f00d2) (ReplayFast.packedGroup 6 0x276c092401580360d5c1ad8015003a00948b880210332002c2f88fe68043006c223800a80330fdc008836706da228c2288095167a5102005c009010a04fc18340098012011401c800b01460132005c00b00920024022806f237e00e2005c009008a01e400c8009007201340c5829b00164e443838733008e0084792800480330024034807b00ba28aa004c00900f60024034803d006e010400c805d1bf10066026838f00322f94028403d8012006c005843300d2011402e807b0c1e15cc708810f01ae01242288018801301340c180090036019c00580370b660064022803d0ae60fdc1059483224601241cf80d724e5002600c844300be002400d800b007a0fdca418e09087e012201ec04d001601140c18573001627540104031804e0e4c019401788ca111c0f140018062044c00087290036005c228804e8063000401e805900364dbc01840478b2a4f1201ec001003600c40bc8001007a012c0c4801729060fdc02b8046807b02d4157826a800300f40008113011e0a6c143805922820152047c031007a00047c88112800300f413e829305220002035c01100d1013e035804e81070ae402d405f8076010a02dc043007601a2027c083026200c2011c4f9010d006e1d1829700364784035802301ae065c17d401b852e478430e848b085a04f415c91e1004600643e8801a807f075c14580928077017c008c32b012e0db40cd8a75002200fc027832b012e0db40cd803b065e22540b08a75061e023c2bb82d50d4a440c04c805b000a026c0e1405b80b6076c04e821d13be4a6c2688118813b15dc1a689fb0495026e04b856f0656026c027836d06ce29d419281ed08c6188c4584099865600fc20b809706da0d9c0b08a75064a0262047c03f082e0cac04b836d06ce058453a8325011e02660a480d9069203b41c480050d6e033423c816d093a12a41dd8257073611f4145817e811f00fc20b832b012e0db40cd803b065e22541b381610ade29d4187809b011e0fdc23e844f1146240422c8445261208fc12a82590171023e04b832b007e0db41b38a75064a15bc458808f075e45e201fc30f010e0cac1978895012e0db40cd803b14ea203416a86a90e461ab431f80110d620b2c01f887b257a3ce406a89fa812f29d404c8097002d026608381470b01025e1c1852c812b10449758901095e2ce203fc04100fe13e4003409383b60012000c00101cd0246000809280830004020408f800207da045c0010575021e00080de810b00041d0408380024d7a040c00104cd01fe00089c280fb00040d6407b800222da03cc00103450186000806080ef00044d54075800205a2039c001048501c6000853e80df00049fc406780024d02032c0012335018e000850680bb00042864059800224aa02ac00113d5014e0008a4880a30004533404d80020342025c00101050126000893c808f00045074045800229f201ec001142d00e60008a76806f0004539403580022792019c001009100c60008a1c805f0004582402780022c52010c00114dd007e000897880370004569401780022812006c001157d002e0008a7e800f000458c40058002049a001c1ef0003000400181f5052e09aa000c0050002000c30d8007141a002a003c00507e20004001806d08920b4414488070b920c3c01b82d50d5a1aa43378723019e14a4165400383ea000400280030ce2001c018800b903e0b440364007801a000400280030c3e153c29b80210012001c19c88a3066a007405e40078002000c134823f04d6087430f800d001200142a785370a7251cc00d82d905ae03bc10686f50ac6500c8678005001605bc00386670cd61a0c39180171aaa1f246b54017802e18ac0ad86971b69005e6d486971b2d002e0028d511b0e360c6c28d731ae21a5c344887a800f00140ce400380360474006800100060db41b3845b083200140058009066a001c19c835100420ff41f280a502ed002e001801b000207e406380c88007003400082d70036002c22d8361002e08540b28b7d000a1fec5d3825b04160c74001401780360034000800b002e098c00f8235043a116c1b0842d05ae0b640048269219e00bc20a80330362053c0f28035004e463401c40278036009c06b80728073000400d802101121a6433d8039190a257c9b78aee8073278c9b78920806b007c0068009002e006c0058263043a08d41b08530806700040028009061e0414028402f801a0014a3987fb085606842b5816504be07040a6401f8036003400080050016005c131845b06c20b64a3980bf0479005e00b822900e1005e00d800b085a09ac0a5400b80e2002c00d811d0002003416c80050ff6006c0108269167a0694a11855f03ca06aa005c00b07fa000400b90cf00160014010830f066e017c04f826b043a014200bc2d1000a0024036400b8016000400b832b0b3e332a00bc00b0206000400287fb002e0cdc061800b0002005c002833700020bfc0818f99224600341b482d705b20014a39801b00420474017876d011601e402680fd0c15005e005800d00020b5c16c80050ff6006c18e811d003e005c08284f3277e05344ae40178002003416c800b063a006c08e801f04d649f41b4800528e6008403c801706be195425380cb02a9007e93e8103001a0da400294730ff6097423c925d002f107c2ce81a6801709a4038400583ea))) (q (q (ReplayFast.packedGroup 4 0x5c87e8235219e087411b801102de44cc33391030006076c043801f8e1e364c0eb82cc8033007400c81c701d60c0411080af1c41003600689fb003d009600680408047005c706402190f636a200fc0170035007602d82b90f61006e69f8ddb03ae366a00cc2250605005e53a805a802b020c002401180ba141415c8011000a134c03284e103d50046135800503ca05b4269822900c64a34137400d80220a2c00a8011061e01a4006801b0012010c00b807f13b60a0400f827900a5005e1878069002a0454004800d008600440c2801b010a1d6c0d88193030a0adc34e864f063200ba00ac011043a0c3c034805d0046385c6c18015000a076c6a54015861e01a415c804280230c3c03490fd00850036006830f00ba008c00a400d801a0044002401580d228aa008c031004e00d4019808d031602ac321870905260202006c031004e07b48d68008800f002c00a81ed000e006c1fb8011002e0cd4174800900320f6c00640078066005400d81ed001202141fb8007003206244178ac0803311441b6400783da006c0038008802b07b400483f70036005400b8007800e4dbc00f40178122002200ac00b05a2276c036400b83da0c8c936807100e60ca406283f70022006c00c80150016005c1d9801d0042079401481428043276c08f8076803b) (ReplayFast.packedGroup 3 0x32003c2b9000a021c0ed8019000208d400b90cf046e05bc89986672206006c14a82970006007416d82d1057200140f381e504de001c007926d00f9007615c800503b6006400b855c8033440437a82b9000a076c00c40038006016a00dc017003d000e012830f21fa08744fd8017046a08dc00190cf03b6007410291330cce440c00d401d804a43f411a8003052e0a5411b801102de009c0f281e704de08fc0038023002e433c10e91330cd61c8c33386832206004400e8029007e172c017802106c23672017cfa11fa61a5c7544021802e00843178da48053005c867821d0f92390a003c31d000e022c0f4824c804f)) (q (ReplayFast.packedGroup 2 0x16021800385720e2c001806b0572021c000800503b60024044869d0cea001c0d88d93059a1c3c28c81d722061c7c00940078002073a001ca750055000602d8019010e000c15c80050002007402e832300160c3c936807513f6003a000c019000e000411a8237002e433c0b791330cce440c15c800503b6) (q (ReplayFast.packedGroup 1 0xae44ed8bd113b6002400286f5002213d4000800727da018434e8675005a021a000c0050dea0044000400780160052000c00102a5001600280030075) (ReplayFast.packedGroup 0 0x16c001805d00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30276 : (runProg 6 (evenMask 217) (s30276,get4 s30276 0) p30276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h44 h56 h76 h84 h86 h88 h94 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4440,(R Z7651 u28 28),(R u1 Z3 1)⟩,⟨Z1241,(R Z5548 u56 56),Z1241,Z1241⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6200 u82 82),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3256 127),(R Z6870 u4 4),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4646,Z7786,(R Z269 u38 38)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5753 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2496,(R Z6470 u28 28),Z2496,Z2496⟩,⟨Z3543,(R (R Z7038 u82 82) u85 85),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z556 79),Z4877,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,(R Z5858 u124 124),Z1808,Z1808⟩,⟨Z2679,(R Z6656 u44 44),Z2679,Z2679⟩,⟨Z3756,Z7167,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5226 u38 38) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2022,(R Z6038 u70 70),Z2022,Z2022⟩,⟨Z3009,(R (R Z6760 u4 4) u82 82),Z3009,Z3009⟩,⟨Z4151,(R (R Z7336 u28 28) u104 104),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4504 u56 56),(R Z7675 u28 28),(R u65 Z26 65)⟩,⟨Z1297,(R Z5599 u38 38),Z1297,Z1297⟩,⟨Z2340,(R (R Z6228 u82 82) u118 118),Z2340,Z2340⟩,⟨(R u127 Z3299 127),(R Z6888 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4708,(R Z7822 u104 104),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5780 u56 56),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6552 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3619,(R Z7069 u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z656 79),Z5098,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1848,(R Z5907 u28 28),Z1848,Z1848⟩,⟨(R u113 Z2743 113),(R Z6688 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3811,(R (R Z7215 u28 28) u82 82),Z3811,Z3811⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5274 u56 56) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2084 42),(R Z6088 u70 70),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3062 127),(R (R Z6787 u4 4) u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4202 u84 84),(R Z7420 u85 85),(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4556 u38 38),(R Z7739 u118 118),(R u65 Z65 65)⟩,⟨Z1356,(R Z5674 u38 38),Z1356,Z1356⟩,⟨(R Z2372 u38 38),Z6290,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3394,(R (R (R Z6934 u28 28) u70 70) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z440 65),(R Z4765 u56 56),(R Z7845 u44 44),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5805 u38 38) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6584 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3666,(R (R Z7113 u28 28) u44 44),Z3666,Z3666⟩⟩,⟨⟨Z710,(R Z5148 u38 38),Z710,Z710⟩,⟨(R Z1893 u38 38),(R Z5966 u4 4),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z6722 u4 4) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3874,(R Z7251 u82 82),Z3874,Z3874⟩⟩,⟨⟨Z963,(R (R (R Z5310 u56 56) u84 84) u124 124),Z963,Z963⟩,⟨(R u42 Z2143 42),Z6130,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3162 127),(R (R Z6823 u4 4) u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4322,(R (R Z7470 u85 85) u104 104),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4605 u38 38),(R Z7759 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨Z1421,(R (R Z5723 u38 38) u124 124),Z1421,Z1421⟩,⟨Z2401,Z6411,Z2401,Z2401⟩,⟨Z3463,(R (R Z7009 u70 70) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z502,Z4855,Z502,Z502⟩,⟨(R Z1760 u106 106),Z5827,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2621 113),(R Z6624 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3710,(R Z7145 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z745 79),(R Z5169 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1955,(R (R Z6012 u4 4) u44 44),Z1955,Z1955⟩,⟨(R u113 Z2952 113),(R (R Z6741 u4 4) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4016 u38 38),(R (R Z7278 u44 44) u82 82),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5503 u56 56),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,(R Z6162 u118 118),Z2219,Z2219⟩,⟨(R Z3224 u118 118),(R Z6850 u4 4),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨(R Z4386 u38 38),(R Z7577 u28 28),(R Z4386 u38 38),(R Z4386 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4460 u56 56),(R Z7659 u28 28),(R u1 Z8 1)⟩,⟨Z1262,(R Z5558 u38 38),Z1262,Z1262⟩,⟨Z2312,(R (R Z6207 u82 82) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3261 127),(R (R Z6874 u4 4) u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4680,Z7793,(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 Z1536 94),(R (R Z5758 u38 38) u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2503,(R Z6482 u28 28),Z2503,Z2503⟩,⟨Z3561,(R (R Z7046 u82 82) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4897,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z1814,(R Z5863 u56 56),Z1814,Z1814⟩,⟨(R Z2696 u84 84),(R Z6667 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3761,(R (R Z7176 u28 28) u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z766 15),(R Z5234 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2028 u104 104),(R Z6063 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6764 u4 4) u85 85),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z4160,(R (R Z7341 u28 28) u118 118),Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4514,(R (R (R Z7680 u28 28) u44 44) u118 118),(R u65 Z30 65)⟩,⟨(R u94 Z1315 94),(R Z5621 u38 38),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2345,(R Z6234 u85 85),Z2345,Z2345⟩,⟨Z3318,(R (R Z6896 u44 44) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4718,(R Z7827 u104 104),(R (R Z374 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5785,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6562 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3635,(R Z7079 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z660 79),Z5111,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1858,Z5939,Z1858,Z1858⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6699,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3823,(R (R Z7225 u82 82) u118 118),Z3823,Z3823⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5281 u38 38) u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2096,(R Z6099 u70 70),Z2096,Z2096⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6792 u4 4) u85 85),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨(R Z4216 u84 84),(R (R Z7426 u28 28) u85 85),(R Z4216 u84 84),(R Z4216 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4572,(R Z7743 u44 44),(R u1 Z104 1)⟩,⟨Z1369,(R (R Z5705 u56 56) u124 124),Z1369,Z1369⟩,⟨Z2382,(R (R Z6304 u28 28) u85 85),Z2382,Z2382⟩,⟨Z3405,(R (R Z6973 u28 28) u70 70),Z3405,Z3405⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4775 u38 38) u84 84),Z7850,(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5809 u38 38) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6595 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3688,(R Z7117 u28 28),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z727 15),(R Z5155 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,(R Z5991 u4 4),Z1899,Z1899⟩,⟨Z2855,(R (R Z6727 u4 4) u70 70),Z2855,Z2855⟩,⟨Z3879,(R Z7256 u82 82),Z3879,Z3879⟩⟩,⟨⟨(R Z967 u84 84),(R Z5455 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2153 42),Z6136,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3177,(R (R (R Z6827 u4 4) u28 28) u118 118),Z3177,Z3177⟩,⟨Z4346,(R (R Z7474 u44 44) u85 85),Z4346,Z4346⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4612 u38 38) u56 56),Z7763,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5730 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6431 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R (R Z7016 u70 70) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4859 u38 38),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1765,Z5831,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6632 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3719,(R (R Z7153 u44 44) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z749 79),Z5179,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6018 u4 4),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6745 u4 4),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4046,(R (R (R Z7285 u44 44) u82 82) u118 118),Z4046,Z4046⟩⟩,⟨⟨Z1174,Z5521,Z1174,Z1174⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨(R u63 Z3239 63),(R Z6855 u4 4),(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨Z4402,Z7611,Z4402,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R (R Z7667 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z1273,(R Z5575 u124 124),Z1273,Z1273⟩,⟨Z2326,(R (R Z6214 u44 44) u82 82),Z2326,Z2326⟩,⟨(R u63 Z3267 63),(R Z6878 u4 4),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4690,Z7804,(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5763,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2510 49),Z6535,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3589,(R Z7052 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z618,(R (R Z5064 u38 38) u84 84),Z618,Z618⟩,⟨Z1819,(R Z5867 u56 56),Z1819,Z1819⟩,⟨Z2700,(R Z6675 u44 44),Z2700,Z2700⟩,⟨Z3765,(R Z7187 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5256 u84 84) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,(R (R Z6075 u70 70) u104 104),Z2039,Z2039⟩,⟨(R u63 Z3019 63),(R Z6775 u4 4),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z4174,Z7361,Z4174,Z4174⟩⟩⟩,⟨⟨⟨Z35,Z4530,(R (R Z7685 u28 28) u118 118),Z35⟩,⟨(R u94 Z1321 94),(R Z5644 u56 56),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2352,Z6254,Z2352,Z2352⟩,⟨Z3325,(R (R Z6907 u70 70) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4726 u56 56),(R (R Z7832 u104 104) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5791 u38 38),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2536 113),Z6567,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3644,Z7098,Z3644,Z3644⟩⟩,⟨⟨Z682,(R Z5129 u38 38),Z682,Z682⟩,⟨(R Z1865 u104 104),(R (R Z5955 u4 4) u70 70),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2823 63),(R Z6710 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3859,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3859,Z3859⟩⟩,⟨⟨Z917,(R Z5287 u84 84),Z917,Z917⟩,⟨Z2125,(R Z6104 u82 82),Z2125,Z2125⟩,⟨Z3124,(R Z6812 u4 4),Z3124,Z3124⟩,⟨(R Z4234 u84 84),(R (R Z7431 u28 28) u85 85),(R Z4234 u84 84),(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4584 u124 124),(R (R Z7749 u44 44) u104 104),(R u65 Z118 65)⟩,⟨Z1377,(R Z5714 u56 56),Z1377,Z1377⟩,⟨Z2389,(R (R Z6330 u44 44) u85 85),Z2389,Z2389⟩,⟨Z3437,(R (R Z6979 u28 28) u70 70),Z3437,Z3437⟩⟩,⟨⟨Z459,(R Z4804 u38 38),Z459,Z459⟩,⟨Z1712,(R Z5813 u38 38),Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R Z6603 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3692,Z7131,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z733 15),(R Z5160 u38 38),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1906,(R Z5998 u4 4),Z1906,Z1906⟩,⟨Z2912,(R (R Z6731 u4 4) u82 82),Z2912,Z2912⟩,⟨Z3885,(R Z7269 u82 82),Z3885,Z3885⟩⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),Z5465,(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z6144 u104 104),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R Z3200 u30 30),(R (R Z6841 u4 4) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩,⟨(R Z4360 u56 56),(R Z7483 u85 85),(R Z4360 u56 56),(R Z4360 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4628,(R Z7768 u118 118),(R u1 Z199 1)⟩,⟨(R Z1470 u30 30),Z5743,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6443 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4867,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1787,(R (R Z5835 u56 56) u124 124),Z1787,Z1787⟩,⟨(R u113 Z2636 113),(R Z6640 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3735,(R Z7158 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z753 79),(R Z5185 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,(R (R Z6024 u4 4) u118 118),Z1978,Z1978⟩,⟨(R u42 Z2971 42),(R (R (R Z6749 u4 4) u82 82) u85 85),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z4130,(R (R Z7292 u82 82) u118 118),Z4130,Z4130⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5534,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2238,(R Z6184 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3248 127),(R Z6862 u4 4),(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨(R Z4411 u56 56),(R Z7632 u118 118),(R Z4411 u56 56),(R Z4411 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4492,(R (R (R Z7671 u28 28) u104 104) u118 118),(R u65 Z22 65)⟩,⟨Z1286,(R Z5582 u124 124),Z1286,Z1286⟩,⟨Z2330,(R Z6220 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3274 63),(R Z6882 u4 4),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4698 u56 56),(R Z7811 u44 44),(R u79 Z335 79)⟩,⟨(R u94 Z1545 94),Z5767,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2522 49),Z6546,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3614,Z7062,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5071 u84 84) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z5872 u56 56) u124 124),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u49 Z2707 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3774,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R Z810 u76 76),(R Z5264 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6083 u44 44) u70 70),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u63 Z3036 63),(R (R (R Z6781 u4 4) u28 28) u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z4182 u124 124),Z7387,(R Z4182 u124 124),(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4544 u56 56),Z7735,(R u1 Z43 1)⟩,⟨Z1330,Z5659,Z1330,Z1330⟩,⟨(R u42 Z2360 42),(R Z6276 u44 44),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3373,(R (R Z6920 u28 28) u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z426 1),(R Z4751 u84 84),(R Z7836 u44 44),(R u1 Z426 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5795 u38 38),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2540 113),(R Z6576 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3660,(R Z7109 u28 28),Z3660,Z3660⟩⟩,⟨⟨(R u94 Z703 94),Z5140,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1870 u104 104),(R Z5960 u4 4),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6714 u4 4) u70 70) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3864,(R (R Z7235 u28 28) u82 82),Z3864,Z3864⟩⟩,⟨⟨Z939,(R (R Z5305 u84 84) u124 124),Z939,Z939⟩,⟨(R Z2134 u106 106),(R Z6112 u85 85),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6819 u4 4) u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4250 u84 84),(R Z7457 u85 85),(R Z4250 u84 84),(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4592 u38 38),(R Z7754 u44 44),(R u65 Z129 65)⟩,⟨Z1389,(R Z5719 u38 38),Z1389,Z1389⟩,⟨(R Z2396 u106 106),(R Z6339 u85 85),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3454,(R (R Z6996 u44 44) u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4829 u38 38),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨Z1751,Z5823,Z1751,Z1751⟩,⟨Z2594,(R Z6612 u44 44),Z2594,Z2594⟩,⟨Z3701,Z7136,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z741 15),(R Z5164 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,(R (R Z6004 u4 4) u104 104),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R (R Z6736 u4 4) u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3980,(R (R Z7274 u82 82) u104 104),Z3980,Z3980⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5480 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6152 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u94 Z3213 94),(R Z6845 u4 4),(R u94 Z3213 94),(R u94 Z3213 94)⟩,⟨Z4370,(R (R Z7571 u28 28) u104 104),Z4370,Z4370⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4637 u56 56),(R (R Z7777 u44 44) u104 104),(R u65 Z233 65)⟩,⟨(R u94 Z1483 94),(R Z5748 u124 124),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2478,(R Z6460 u28 28),Z2478,Z2478⟩,⟨Z3525,(R (R Z7028 u44 44) u70 70),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z525 15),(R Z4872 u38 38),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1797,(R Z5854 u56 56),Z1797,Z1797⟩,⟨Z2667,(R Z6649 u104 104),Z2667,Z2667⟩,⟨Z3742,(R Z7163 u44 44),Z3742,Z3742⟩⟩,⟨⟨Z758,(R (R Z5190 u56 56) u124 124),Z758,Z758⟩,⟨Z2003,(R Z6030 u70 70),Z2003,Z2003⟩,⟨(R u42 Z2981 42),(R (R Z6755 u4 4) u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩,⟨Z4138,(R Z7320 u28 28),Z4138,Z4138⟩⟩,⟨⟨(R u88 Z1228 88),(R Z5539 u56 56),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6195 u82 82),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3252 127),(R (R Z6866 u4 4) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩,⟨Z4424,(R (R Z7647 u28 28) u44 44),Z4424,Z4424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4452,(R (R Z7653 u28 28) u104 104),(R u1 Z4 1)⟩,⟨Z1242,(R Z5549 u124 124),Z1242,Z1242⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6203 u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3257 127),(R Z6871 u4 4),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4648,(R Z7788 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 Z1532 94),(R Z5755 u38 38),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2499,(R (R Z6474 u28 28) u44 44),Z2499,Z2499⟩,⟨Z3553,(R (R Z7041 u28 28) u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z557 79),Z4878,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1809,Z5859,Z1809,Z1809⟩,⟨Z2685,Z6659,Z2685,Z2685⟩,⟨Z3758,Z7169,Z3758,Z3758⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5229 u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2024 u104 104),(R Z6040 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6761 u4 4) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z4152,(R (R Z7338 u28 28) u44 44),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4506 u124 124),(R Z7677 u28 28),(R u65 Z27 65)⟩,⟨Z1298,(R Z5608 u38 38),Z1298,Z1298⟩,⟨Z2342,(R Z6230 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3300 127),(R (R Z6889 u28 28) u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4710 u56 56),(R (R Z7824 u44 44) u104 104),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5781 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6555,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3620,(R (R Z7070 u28 28) u85 85),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R Z5099 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1852,Z5915,Z1852,Z1852⟩,⟨(R (R Z2750 u85 85) u118 118),Z6691,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3813,(R Z7217 u82 82),Z3813,Z3813⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5277 u38 38) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2089 42),(R Z6091 u70 70),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3063 127),(R (R (R Z6788 u4 4) u44 44) u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4206 u84 84),(R Z7422 u85 85),(R Z4206 u84 84),(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4558,Z7740,(R u65 Z70 65)⟩,⟨Z1361,(R (R Z5678 u38 38) u124 124),Z1361,Z1361⟩,⟨Z2376,Z6292,Z2376,Z2376⟩,⟨Z3395,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z441 65),(R Z4766 u124 124),(R (R Z7846 u44 44) u118 118),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5806 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z6587,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3668,(R Z7114 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u94 Z713 94),Z5149,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1894 u38 38),(R Z5968 u4 4),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R (R (R Z6724 u4 4) u70 70) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3875,(R (R Z7252 u44 44) u82 82),Z3875,Z3875⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5311 u56 56) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2144 42),Z6131,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3164 127),(R (R (R Z6824 u4 4) u28 28) u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4326,(R (R Z7471 u85 85) u104 104),Z4326,Z4326⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4606 u38 38),(R Z7760 u44 44),(R Z189 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5724 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6412,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R Z7010 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R Z506 u76 76),(R Z4856 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1761,Z5828,Z1761,Z1761⟩,⟨(R u113 Z2622 113),Z6627,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3715,Z7146,Z3715,Z3715⟩⟩,⟨⟨(R u79 Z746 79),(R Z5170 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6014 u4 4),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6742 u4 4),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4032,(R Z7282 u82 82),Z4032,Z4032⟩⟩,⟨⟨(R Z1154 u24 24),Z5505,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,(R Z6163 u118 118),Z2223,Z2223⟩,⟨(R u63 Z3233 63),(R (R Z6851 u4 4) u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨(R Z4388 u38 38),(R Z7592 u44 44),(R Z4388 u38 38),(R Z4388 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4462 u124 124),(R (R Z7660 u28 28) u104 104),(R u1 Z9 1)⟩,⟨Z1264,Z5562,Z1264,Z1264⟩,⟨Z2317,(R (R Z6208 u82 82) u104 104),Z2317,Z2317⟩,⟨(R u127 Z3263 127),(R (R Z6875 u4 4) u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z300,(R Z4682 u56 56),(R Z7797 u104 104),Z300⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5759 u38 38) u124 124),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R Z2504 u104 104),(R (R Z6486 u28 28) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3566,(R Z7047 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R (R Z4901 u56 56) u124 124),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44)⟩,⟨Z1815,(R Z5864 u124 124),Z1815,Z1815⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6668 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3762,(R (R Z7181 u82 82) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5244 u56 56) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z6067 u70 70),Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R (R Z6767 u4 4) u28 28),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z4166,(R Z7342 u28 28),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4518 u38 38),(R (R Z7681 u28 28) u44 44),(R u65 Z31 65)⟩,⟨Z1317,(R Z5629 u56 56),Z1317,Z1317⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨Z3320,(R Z6900 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4720,(R (R Z7828 u104 104) u118 118),(R (R Z378 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5786 u56 56) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6563 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3639,(R Z7081 u85 85),Z3639,Z3639⟩⟩,⟨⟨Z669,(R Z5112 u56 56),Z669,Z669⟩,⟨Z1859,Z5943,Z1859,Z1859⟩,⟨(R (R Z2778 u22 22) u38 38),Z6700,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3830,(R (R Z7228 u28 28) u82 82),Z3830,Z3830⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5282 u38 38) u56 56) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2109,(R Z6100 u70 70),Z2109,Z2109⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6806 u4 4) u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨(R (R Z4218 u38 38) u84 84),(R (R (R Z7427 u28 28) u85 85) u104 104),(R (R Z4218 u38 38) u84 84),(R (R Z4218 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4574,Z7744,(R u65 Z115 65)⟩,⟨Z1371,(R Z5708 u38 38),Z1371,Z1371⟩,⟨Z2383,(R Z6310 u85 85),Z2383,Z2383⟩,⟨Z3432,(R (R Z6974 u28 28) u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z450 65),(R Z4780 u84 84),(R Z7852 u118 118),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5810 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6596 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3689,Z7128,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z730 15),Z5156,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1900,(R Z5992 u4 4),Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R (R Z6728 u4 4) u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3880,(R (R Z7260 u44 44) u82 82),Z3880,Z3880⟩⟩,⟨⟨Z969,Z5460,Z969,Z969⟩,⟨(R u42 Z2154 42),Z6139,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3188,(R (R Z6828 u4 4) u28 28),Z3188,Z3188⟩,⟨Z4350,(R (R Z7479 u44 44) u85 85),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4614 u38 38) u124 124),Z7765,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5731,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6432 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3491,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z510 u106 106),Z4862,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1770,(R Z5832 u56 56),Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R (R Z6635 u44 44) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3722,(R Z7154 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z750 79),(R Z5180 u56 56),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6019 u4 4),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2961,(R (R Z6746 u4 4) u118 118),Z2961,Z2961⟩,⟨(R Z4122 u84 84),(R (R Z7286 u44 44) u82 82),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5529 u56 56),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2235,(R Z6170 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R (R Z6856 u4 4) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨Z4406,(R Z7612 u104 104),Z4406,Z4406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4476,(R (R (R Z7668 u28 28) u44 44) u104 104),(R u65 Z19 65)⟩,⟨Z1282,Z5577,Z1282,Z1282⟩,⟨Z2327,(R (R Z6215 u44 44) u82 82),Z2327,Z2327⟩,⟨(R u63 Z3268 63),(R (R Z6879 u4 4) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4692,Z7807,(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5764,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2514 49),Z6536,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3591,(R Z7053 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z621 15),(R Z5065 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1821,(R Z5868 u124 124),Z1821,Z1821⟩,⟨(R u49 Z2701 49),(R Z6676 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3769,(R (R Z7189 u82 82) u85 85),Z3769,Z3769⟩⟩,⟨⟨(R u79 Z792 79),(R Z5258 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2048,(R Z6079 u70 70),Z2048,Z2048⟩,⟨(R u63 Z3023 63),(R (R Z6777 u4 4) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4176,(R (R Z7378 u44 44) u104 104),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4534,(R Z7686 u28 28),(R u1 Z40 1)⟩,⟨Z1324,(R Z5645 u124 124),Z1324,Z1324⟩,⟨(R u42 Z2354 42),Z6256,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3326,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z406,(R Z4728 u56 56),(R Z7833 u44 44),Z406⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5792 u38 38),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2537 113),Z6568,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3645,(R Z7100 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z689,(R Z5135 u56 56),Z689,Z689⟩,⟨(R Z1866 u104 104),(R (R Z5956 u4 4) u70 70),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2824 63),(R Z6711 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3860,(R (R Z7232 u28 28) u82 82),Z3860,Z3860⟩⟩,⟨⟨Z922,(R (R Z5300 u56 56) u84 84),Z922,Z922⟩,⟨(R Z2130 u106 106),Z6106,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z6813 u4 4) u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4238 u84 84),(R (R (R Z7432 u28 28) u85 85) u118 118),(R Z4238 u84 84),(R Z4238 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4586,(R Z7751 u104 104),(R u65 Z126 65)⟩,⟨Z1381,(R Z5715 u124 124),Z1381,Z1381⟩,⟨Z2390,(R (R Z6331 u44 44) u85 85),Z2390,Z2390⟩,⟨Z3439,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4815,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u42 Z1727 42),(R (R (R Z5814 u38 38) u56 56) u124 124),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u113 Z2570 113),Z6607,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3694,(R Z7132 u44 44),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z734 15),(R Z5161 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R Z5999 u4 4),Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R Z6732 u4 4),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3886,(R Z7271 u82 82),Z3886,Z3886⟩⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R Z5470 u56 56),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6147,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R Z3201 u30 30),(R Z6842 u4 4),(R Z3201 u30 30),(R Z3201 u30 30)⟩,⟨(R Z4362 u124 124),(R Z7487 u85 85),(R Z4362 u124 124),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4630,Z7770,(R u1 Z200 1)⟩,⟨(R Z1471 u30 30),(R Z5744 u56 56),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,(R Z6444 u118 118),Z2454,Z2454⟩,⟨Z3505,(R (R Z7021 u70 70) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4868 u38 38),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1788,(R Z5836 u56 56),Z1788,Z1788⟩,⟨Z2645,(R Z6643 u104 104),Z2645,Z2645⟩,⟨Z3737,Z7159,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z754 79),Z5186,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1980,(R Z6026 u4 4),Z1980,Z1980⟩,⟨(R u42 Z2977 42),(R (R Z6751 u4 4) u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z4132,(R Z7294 u85 85),Z4132,Z4132⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5536,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2240,(R (R Z6186 u28 28) u82 82),Z2240,Z2240⟩,⟨(R u127 Z3249 127),(R (R Z6863 u4 4) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨Z4418,(R Z7643 u28 28),Z4418,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4496,(R (R Z7672 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z1287,(R (R Z5584 u56 56) u124 124),Z1287,Z1287⟩,⟨Z2331,(R Z6223 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3292 127),(R (R Z6883 u4 4) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4700 u56 56),Z7814,(R u79 Z340 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5775,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R Z7063 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z646 79),(R Z5072 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5883,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u49 Z2712 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3794,(R (R Z7196 u82 82) u85 85),Z3794,Z3794⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5265 u56 56) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z6084 u44 44) u70 70),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u127 Z3056 127),(R (R Z6783 u4 4) u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4186,(R (R Z7390 u44 44) u118 118),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4546 u124 124),(R Z7736 u44 44),(R u1 Z44 1)⟩,⟨(R u94 Z1333 94),(R Z5663 u38 38),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u42 Z2361 42),Z6282,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3375,(R (R Z6925 u70 70) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z429,Z4757,Z7839,Z429⟩,⟨(R u94 Z1645 94),(R Z5802 u38 38),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2541,Z6579,Z2541,Z2541⟩,⟨Z3661,(R Z7110 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z704,Z5144,Z704,Z704⟩,⟨Z1871,(R (R Z5962 u4 4) u82 82),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z6715 u4 4) u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3866,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3866,Z3866⟩⟩,⟨⟨Z940,(R (R Z5307 u56 56) u84 84),Z940,Z940⟩,⟨Z2135,Z6120,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R (R Z6820 u4 4) u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4251 u84 84),(R (R Z7461 u85 85) u104 104),(R Z4251 u84 84),(R Z4251 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4600 u38 38),Z7755,(R u65 Z130 65)⟩,⟨Z1390,(R Z5720 u38 38),Z1390,Z1390⟩,⟨(R Z2397 u106 106),(R Z6346 u85 85),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3456,(R (R Z7002 u70 70) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z4840 u38 38),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1754,Z5824,Z1754,Z1754⟩,⟨(R u49 Z2597 49),Z6616,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3703,Z7139,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z742 79),Z5166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R Z6007 u4 4),Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R Z6738 u4 4),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z3982 u84 84),(R (R Z7275 u82 82) u104 104),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩,⟨⟨Z1129,(R Z5496 u56 56),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z6155,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3215,(R (R Z6846 u4 4) u118 118),Z3215,Z3215⟩,⟨Z4376,(R (R Z7573 u28 28) u44 44),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4638 u56 56),(R (R Z7780 u104 104) u118 118),(R u65 Z238 65)⟩,⟨(R Z1499 u85 85),Z5749,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2479 u44 44),(R Z6464 u28 28),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3536,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4873 u38 38) u56 56),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1798,(R Z5855 u124 124),Z1798,Z1798⟩,⟨(R Z2668 u56 56),(R Z6651 u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3746,(R Z7164 u44 44),Z3746,Z3746⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5191 u56 56),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2015,(R Z6031 u70 70),Z2015,Z2015⟩,⟨Z2983,(R (R (R Z6757 u4 4) u82 82) u104 104),Z2983,Z2983⟩,⟨Z4140,(R Z7330 u118 118),Z4140,Z4140⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5540 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6196 u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),(R (R (R Z6867 u4 4) u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,⟨Z4426,(R Z7648 u28 28),Z4426,Z4426⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4456,(R (R Z7655 u28 28) u44 44),(R u1 Z5 1)⟩,⟨Z1259,(R (R Z5556 u38 38) u56 56),Z1259,Z1259⟩,⟨Z2295,(R Z6204 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R Z6872 u4 4) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4676,(R (R Z7789 u44 44) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5756 u38 38),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2501 u104 104),(R (R Z6476 u28 28) u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3559,(R Z7043 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u28 28),Z4890,(R (R u12 (R Z586 u4 4) 12) u28 28),(R (R u12 (R Z586 u4 4) 12) u28 28)⟩,⟨Z1812,(R (R Z5860 u56 56) u124 124),Z1812,Z1812⟩,⟨(R Z2694 u124 124),Z6660,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3759,Z7171,Z3759,Z3759⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5231 u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2025 u104 104),(R (R Z6054 u28 28) u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u124 124),(R (R (R Z6762 u4 4) u82 82) u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨(R Z4156 u38 38),(R Z7339 u28 28),(R Z4156 u38 38),(R Z4156 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4510,(R (R Z7678 u28 28) u44 44),(R u65 Z28 65)⟩,⟨Z1308,(R Z5614 u56 56),Z1308,Z1308⟩,⟨Z2343,(R Z6231 u82 82),Z2343,Z2343⟩,⟨(R Z3316 u124 124),(R Z6891 u70 70),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z349,(R Z4712 u56 56),(R (R (R Z7825 u44 44) u104 104) u118 118),Z349⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5782,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6556,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3632,(R (R Z7075 u85 85) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),Z5104,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1853,Z5931,Z1853,Z1853⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6695 u118 118),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3816,(R Z7218 u82 82),Z3816,Z3816⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5279 u38 38) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2093 42),(R (R Z6095 u70 70) u118 118),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R Z3068 u124 124),(R (R Z6789 u4 4) u85 85),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R Z4210 u84 84),(R (R Z7424 u28 28) u85 85),(R Z4210 u84 84),(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4560,(R Z7741 u104 104),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1364 u28 28),(R Z5700 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2377,(R (R Z6301 u28 28) u85 85),Z2377,Z2377⟩,⟨Z3397,(R (R Z6964 u70 70) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z446 65),Z4767,(R Z7847 u44 44),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5807 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6588,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3670,(R Z7115 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u94 Z716 94),Z5152,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1896 u38 38),(R (R Z5970 u4 4) u85 85),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z6725 u4 4) u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3876,(R Z7254 u82 82),Z3876,Z3876⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5312 u84 84) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2145 42),Z6132,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3166 127),(R (R Z6825 u4 4) u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4334 u38 38),(R (R (R Z7472 u85 85) u104 104) u118 118),(R Z4334 u38 38),(R Z4334 u38 38)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4608 u38 38),(R (R Z7761 u44 44) u118 118),(R Z190 u84 84)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5728,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6416,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R (R Z7011 u44 44) u70 70),Z3467,Z3467⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4857 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),(R Z5829 u56 56),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2623 113),Z6628,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3716,Z7151,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z747 79),Z5171,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6015 u4 4),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6743 u4 4) u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4038 u56 56),(R (R Z7283 u44 44) u82 82),(R Z4038 u56 56),(R Z4038 u56 56)⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5506 u56 56) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2224,(R Z6164 u118 118),Z2224,Z2224⟩,⟨(R u63 Z3235 63),(R Z6853 u4 4),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨Z4390,Z7596,Z4390,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4466,(R (R Z7662 u28 28) u44 44),(R u1 Z15 1)⟩,⟨Z1265,(R Z5564 u124 124),Z1265,Z1265⟩,⟨Z2318,(R Z6211 u82 82),Z2318,Z2318⟩,⟨Z3264,(R (R (R Z6876 u4 4) u44 44) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z308 15),(R Z4684 u56 56),(R Z7802 u104 104),(R u15 Z308 15)⟩,⟨(R u94 Z1538 94),(R Z5760 u38 38),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2505 u104 104),(R (R Z6488 u28 28) u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3572,(R (R Z7048 u44 44) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R Z4903 u124 124),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44)⟩,⟨Z1817,Z5865,Z1817,Z1817⟩,⟨(R (R Z2698 u84 84) u124 124),Z6671,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3763,(R (R Z7183 u44 44) u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5249 u38 38) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2035,(R Z6068 u70 70),Z2035,Z2035⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z6772 u4 4) u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z4168,Z7356,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4520 u38 38),(R Z7682 u28 28),(R u65 Z32 65)⟩,⟨Z1318,(R Z5640 u56 56),Z1318,Z1318⟩,⟨Z2348,(R Z6246 u28 28),Z2348,Z2348⟩,⟨Z3323,(R (R Z6901 u70 70) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4722 u56 56) u124 124),(R Z7829 u104 104),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5787 u56 56),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6564 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3641,(R Z7095 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z671,(R Z5113 u124 124),Z671,Z671⟩,⟨Z1860,Z5951,Z1860,Z1860⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6703 u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3854,(R (R Z7229 u28 28) u82 82),Z3854,Z3854⟩⟩,⟨⟨Z888,(R (R (R Z5283 u38 38) u84 84) u124 124),Z888,Z888⟩,⟨Z2121,(R Z6102 u82 82),Z2121,Z2121⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6808 u4 4),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨(R Z4222 u84 84),(R (R Z7428 u28 28) u85 85),(R Z4222 u84 84),(R Z4222 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4578 u56 56),Z7747,(R u65 Z116 65)⟩,⟨Z1375,Z5709,Z1375,Z1375⟩,⟨Z2384,(R Z6311 u85 85),Z2384,Z2384⟩,⟨Z3433,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4781 u56 56) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5811 u38 38) u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6599,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3690,Z7129,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z731 15),(R Z5157 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,(R Z5995 u4 4),Z1901,Z1901⟩,⟨(R u88 Z2903 88),(R (R (R Z6729 u4 4) u70 70) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3881,(R Z7264 u82 82),Z3881,Z3881⟩⟩,⟨⟨Z974,(R Z5462 u124 124),Z974,Z974⟩,⟨(R u42 Z2155 42),Z6140,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3194,(R Z6839 u4 4),Z3194,Z3194⟩,⟨Z4354,(R (R (R Z7481 u44 44) u85 85) u118 118),Z4354,Z4354⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4616 u38 38) u124 124),(R Z7766 u118 118),Z194⟩,⟨Z1447,Z5738,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6436,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,(R (R Z7018 u70 70) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4863,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1782,(R Z5833 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2634 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3724,(R (R Z7156 u104 104) u118 118),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z751 79),Z5183,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6022 u4 4) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2965,(R Z6747 u4 4),Z2965,Z2965⟩,⟨(R Z4123 u84 84),(R (R Z7290 u82 82) u118 118),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5532,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2236,(R (R Z6174 u82 82) u85 85),Z2236,Z2236⟩,⟨(R u63 Z3242 63),(R (R Z6858 u4 4) u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩,⟨(R Z4409 u56 56),(R (R Z7616 u104 104) u118 118),(R Z4409 u56 56),(R Z4409 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4480 u38 38),(R (R Z7669 u28 28) u104 104),(R u65 Z20 65)⟩,⟨Z1283,(R Z5579 u124 124),Z1283,Z1283⟩,⟨Z2328,(R (R Z6216 u44 44) u82 82),Z2328,Z2328⟩,⟨(R u63 Z3270 63),(R Z6880 u4 4),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4694,(R Z7809 u44 44),(R u79 Z331 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5765 u56 56),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2515 49),Z6540,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3595,(R Z7056 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z622 15),(R Z5069 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1824,(R (R Z5869 u56 56) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2705 49),(R Z6679 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3771,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5259 u38 38) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z6080 u70 70),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u63 Z3024 63),(R Z6778 u4 4),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4178 u56 56),(R Z7379 u104 104),(R Z4178 u56 56),(R Z4178 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4538,(R (R Z7687 u28 28) u118 118),(R u1 Z41 1)⟩,⟨(R u94 Z1326 94),(R Z5647 u56 56),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u42 Z2355 42),Z6260,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3327,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z414 1),(R Z4730 u124 124),(R Z7834 u44 44),(R u1 Z414 1)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5793 u38 38) u56 56),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2538 113),Z6571,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3649,(R Z7105 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R Z694 u30 30),Z5138,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1867 u104 104),(R Z5958 u4 4),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6712 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3861,(R (R (R Z7233 u28 28) u44 44) u82 82),Z3861,Z3861⟩⟩,⟨⟨Z924,(R Z5303 u84 84),Z924,Z924⟩,⟨(R Z2131 u106 106),Z6108,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z6816 u4 4) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z4242 u56 56) u84 84),(R (R Z7433 u28 28) u85 85),(R (R Z4242 u56 56) u84 84),(R (R Z4242 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4590 u38 38),(R (R Z7752 u104 104) u118 118),(R u65 Z127 65)⟩,⟨Z1382,Z5716,Z1382,Z1382⟩,⟨Z2394,(R (R Z6332 u44 44) u85 85),Z2394,Z2394⟩,⟨Z3451,(R (R Z6981 u28 28) u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z471 12),(R Z4823 u56 56),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1735 u38 38),(R (R Z5815 u38 38) u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),Z6608,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3696,Z7133,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5162 u38 38) u56 56),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R Z6000 u4 4),Z1912,Z1912⟩,⟨(R u49 Z2921 49),(R (R Z6733 u4 4) u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3970,(R (R Z7272 u82 82) u104 104),Z3970,Z3970⟩⟩,⟨⟨Z1037,(R Z5473 u38 38),Z1037,Z1037⟩,⟨(R (R u42 Z2160 42) u44 44),Z6148,(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨Z3209,(R (R Z6843 u4 4) u44 44),Z3209,Z3209⟩,⟨Z4366,(R Z7568 u28 28),Z4366,Z4366⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4632,Z7775,(R u1 Z201 1)⟩,⟨(R u94 Z1479 94),Z5746,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2475 u44 44),Z6448,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3510,(R (R Z7022 u44 44) u70 70),Z3510,Z3510⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4870 u38 38),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1789,(R Z5837 u124 124),Z1789,Z1789⟩,⟨Z2647,(R (R Z6647 u104 104) u118 118),Z2647,Z2647⟩,⟨Z3739,Z7160,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z755 79),(R Z5187 u56 56),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,(R Z6027 u4 4),Z1989,Z1989⟩,⟨Z2978,(R (R (R Z6752 u4 4) u28 28) u82 82),Z2978,Z2978⟩,⟨Z4134,(R (R Z7295 u28 28) u85 85),Z4134,Z4134⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5537,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2241,(R (R Z6188 u28 28) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R (R (R Z6864 u4 4) u44 44) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨Z4420,(R (R Z7645 u28 28) u104 104),Z4420,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4500,(R (R Z7673 u28 28) u44 44),(R u65 Z24 65)⟩,⟨Z1288,(R Z5585 u56 56),Z1288,Z1288⟩,⟨Z2338,(R (R Z6226 u82 82) u118 118),Z2338,Z2338⟩,⟨(R u127 Z3293 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4701 u124 124),(R Z7819 u104 104),(R u79 Z341 79)⟩,⟨(R u94 Z1549 94),(R Z5776 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2525 113),Z6548,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3616,(R Z7066 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z647 79),Z5092,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1846,(R Z5895 u85 85),Z1846,Z1846⟩,⟨(R u49 Z2719 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3799,(R (R (R Z7197 u44 44) u82 82) u85 85),Z3799,Z3799⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5266 u84 84) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6086 u70 70),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u127 Z3057 127),(R (R Z6785 u4 4) u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4188,(R Z7397 u118 118),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4550,Z7737,(R u1 Z45 1)⟩,⟨(R Z1338 u82 82),(R Z5669 u56 56),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,(R Z6286 u118 118),Z2364,Z2364⟩,⟨Z3378,(R (R Z6927 u44 44) u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z434 65),Z4758,Z7841,(R u65 Z434 65)⟩,⟨(R u88 Z1649 88),(R Z5803 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2542 49),Z6580,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3663,(R (R Z7111 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u94 Z707 94),(R Z5145 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1885,(R (R Z5963 u4 4) u82 82),Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R (R (R Z6719 u4 4) u28 28) u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3868,(R (R Z7237 u28 28) u82 82),Z3868,Z3868⟩⟩,⟨⟨Z941,(R (R Z5308 u84 84) u124 124),Z941,Z941⟩,⟨(R u42 Z2141 42),(R Z6122 u28 28),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3153 127),(R (R Z6821 u4 4) u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4314,(R (R Z7463 u44 44) u85 85),Z4314,Z4314⟩⟩⟩,⟨⟨⟨Z174,(R Z4602 u38 38),Z7756,Z174⟩,⟨Z1392,(R Z5721 u38 38),Z1392,Z1392⟩,⟨(R Z2399 u106 106),(R Z6347 u85 85),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3458,(R (R Z7004 u44 44) u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u42 Z478 42),Z4849,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1757,(R Z5825 u56 56),Z1757,Z1757⟩,⟨(R u49 Z2598 49),Z6619,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3707,(R Z7140 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z743 79),Z5167,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z6008 u4 4),Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R Z6739 u4 4),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3990,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3990,Z3990⟩⟩,⟨⟨Z1142,Z5499,Z1142,Z1142⟩,⟨Z2217,Z6156,Z2217,Z2217⟩,⟨(R u94 Z3216 94),(R Z6847 u4 4),(R u94 Z3216 94),(R u94 Z3216 94)⟩,⟨Z4382,(R Z7575 u28 28),Z4382,Z4382⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4640 u56 56),(R Z7781 u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5750 u56 56) u124 124),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2492,(R (R Z6466 u28 28) u104 104),Z2492,Z2492⟩,⟨Z3539,(R (R Z7030 u44 44) u70 70),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4874 u38 38) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R Z2669 u56 56),(R Z6652 u104 104),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3747,(R (R Z7165 u44 44) u118 118),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5213 u38 38) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R Z6032 u70 70),Z2016,Z2016⟩,⟨(R u42 Z2984 42),(R (R Z6758 u4 4) u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z4144,(R Z7333 u28 28),Z4144,Z4144⟩⟩,⟨⟨Z1235,Z5541,Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6198 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3254 127),(R (R Z6868 u4 4) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩,⟨Z4432,(R Z7649 u28 28),Z4432,Z4432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4458 u56 56),(R Z7657 u28 28),(R u1 Z7 1)⟩,⟨Z1260,(R (R Z5557 u38 38) u124 124),Z1260,Z1260⟩,⟨Z2300,(R (R Z6206 u82 82) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z6873 u4 4),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4678,(R Z7790 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5757 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2502 u104 104),(R Z6480 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3560,(R Z7044 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u44 44),Z4894,(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R u12 (R Z587 u4 4) 12) u44 44)⟩,⟨Z1813,(R Z5861 u56 56),Z1813,Z1813⟩,⟨(R (R Z2695 u84 84) u124 124),Z6663,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3760,(R Z7172 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5232 u56 56) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2027 u104 104),(R Z6062 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6763 u4 4) u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z4158,(R Z7340 u28 28),Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4512,(R (R Z7679 u28 28) u44 44),(R u65 Z29 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5617 u38 38),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2344,(R Z6232 u82 82),Z2344,Z2344⟩,⟨Z3317,(R (R Z6894 u70 70) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z353,(R Z4714 u124 124),(R (R Z7826 u44 44) u104 104),Z353⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5783 u56 56),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3633,(R (R Z7077 u44 44) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z659 79),Z5105,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1854,(R Z5935 u44 44),Z1854,Z1854⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6696 u118 118),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3817,(R (R Z7220 u82 82) u104 104),Z3817,Z3817⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5280 u38 38) u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2095,(R Z6098 u70 70),Z2095,Z2095⟩,⟨(R Z3092 u44 44),(R (R Z6790 u4 4) u85 85),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4211 u84 84),(R (R Z7425 u28 28) u85 85),(R Z4211 u84 84),(R Z4211 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4568,Z7742,Z88⟩,⟨(R Z1366 u28 28),(R Z5702 u56 56),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2378,(R (R Z6302 u28 28) u85 85),Z2378,Z2378⟩,⟨Z3399,(R (R Z6972 u28 28) u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z447 65),(R Z4773 u84 84),(R (R Z7848 u44 44) u118 118),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5808 u38 38) u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6591,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3686,(R (R Z7116 u28 28) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R Z719 u70 70),(R Z5154 u56 56),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1897,(R (R Z5982 u4 4) u28 28),Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R (R Z6726 u4 4) u44 44) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3878,(R (R Z7255 u82 82) u118 118),Z3878,Z3878⟩⟩,⟨⟨(R Z966 u84 84),(R Z5445 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2146 42),Z6135,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3175,(R (R Z6826 u4 4) u28 28),Z3175,Z3175⟩,⟨(R Z4336 u38 38),(R (R Z7473 u85 85) u104 104),(R Z4336 u38 38),(R Z4336 u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4610 u38 38) u56 56),(R Z7762 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5729 u56 56),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R Z7015 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4858,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1763 u106 106),(R Z5830 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2624 113),(R Z6631 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3718,(R Z7152 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z748 79),Z5178,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6016 u4 4),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6744 u4 4),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4042 u124 124),(R (R Z7284 u44 44) u82 82),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u88 Z1162 88),Z5515,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2229,Z6167,Z2229,Z2229⟩,⟨(R u63 Z3237 63),(R (R Z6854 u4 4) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨Z4398,Z7604,Z4398,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4468,(R Z7664 u28 28),(R u1 Z16 1)⟩,⟨Z1268,(R Z5574 u56 56),Z1268,Z1268⟩,⟨Z2319,(R Z6212 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R (R Z6877 u4 4) u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4686 u124 124),(R Z7803 u44 44),(R u15 Z309 15)⟩,⟨(R u94 Z1539 94),Z5762,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2509 49),(R Z6490 u28 28),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3575,(R (R Z7051 u82 82) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R Z5059 u84 84),(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44)⟩,⟨Z1818,(R (R Z5866 u56 56) u124 124),Z1818,Z1818⟩,⟨(R (R Z2699 u84 84) u124 124),Z6672,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3764,(R (R Z7186 u82 82) u118 118),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5255 u56 56) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2037,(R Z6071 u70 70),Z2037,Z2037⟩,⟨Z3018,(R (R Z6774 u4 4) u44 44),Z3018,Z3018⟩,⟨Z4172,(R Z7357 u44 44),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4522,(R Z7684 u28 28),(R u65 Z34 65)⟩,⟨(R u94 Z1320 94),Z5643,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u42 Z2349 42),(R Z6248 u28 28),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3324,(R (R (R Z6905 u28 28) u70 70) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4724 u56 56) u124 124),(R (R Z7830 u104 104) u118 118),(R u88 Z396 88)⟩,⟨Z1606,(R Z5788 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6566,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3642,Z7097,Z3642,Z3642⟩⟩,⟨⟨Z676,(R Z5118 u38 38),Z676,Z676⟩,⟨Z1864,(R (R Z5954 u4 4) u70 70),Z1864,Z1864⟩,⟨Z2806,Z6707,Z2806,Z2806⟩,⟨Z3858,(R (R Z7230 u28 28) u82 82),Z3858,Z3858⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5284 u38 38) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2122,(R Z6103 u82 82),Z2122,Z2122⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6811 u4 4) u104 104),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨(R Z4230 u84 84),(R (R (R Z7429 u28 28) u44 44) u85 85),(R Z4230 u84 84),(R Z4230 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4579 u56 56),(R Z7748 u104 104),(R u65 Z117 65)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨Z2388,(R Z6316 u85 85),Z2388,Z2388⟩,⟨Z3434,(R (R (R Z6977 u28 28) u44 44) u70 70),Z3434,Z3434⟩⟩,⟨⟨Z455,(R Z4783 u84 84),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5812 u38 38) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6600,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3691,(R Z7130 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z732 15),(R Z5159 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,(R Z5996 u4 4),Z1905,Z1905⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6730 u4 4) u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3883,(R (R Z7267 u44 44) u82 82),Z3883,Z3883⟩⟩,⟨⟨(R (R (R Z991 u4 4) u24 24) u28 28),Z5463,(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z991 u4 4) u24 24) u28 28)⟩,⟨(R u42 Z2156 42),(R Z6143 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3199 u30 30),(R Z6840 u4 4),(R Z3199 u30 30),(R Z3199 u30 30)⟩,⟨(R Z4358 u56 56),(R (R Z7482 u44 44) u85 85),(R Z4358 u56 56),(R Z4358 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4620 u38 38),Z7767,(R u1 Z195 1)⟩,⟨Z1464,(R Z5740 u56 56),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6439,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,(R (R Z7019 u70 70) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z512,(R Z4865 u56 56),Z512,Z512⟩,⟨Z1786,Z5834,Z1786,Z1786⟩,⟨(R u113 Z2635 113),(R Z6639 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3733,(R Z7157 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z752 79),(R Z5184 u56 56),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R Z6023 u4 4) u118 118),Z1977,Z1977⟩,⟨(R u42 Z2968 42),(R (R Z6748 u4 4) u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨(R Z4124 u84 84),(R Z7291 u82 82),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5533 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2237,(R (R Z6176 u82 82) u85 85),Z2237,Z2237⟩,⟨(R u63 Z3247 63),(R (R Z6861 u4 4) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R Z4410 u56 56),(R Z7617 u104 104),(R Z4410 u56 56),(R Z4410 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4484,(R (R Z7670 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z1285,(R Z5581 u56 56),Z1285,Z1285⟩,⟨Z2329,(R Z6219 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3271 63),(R (R Z6881 u4 4) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4696,(R (R Z7810 u44 44) u118 118),(R u79 Z334 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5766 u124 124),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2518 49),(R Z6543 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5070 u56 56) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1830,(R Z5870 u56 56),Z1830,Z1830⟩,⟨(R u49 Z2706 49),(R Z6680 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3773,(R (R Z7192 u82 82) u85 85),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z794 79),(R Z5260 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2052 u38 38),(R (R Z6082 u44 44) u70 70),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z6780 u4 4) u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4180 u56 56),(R (R Z7381 u104 104) u118 118),(R Z4180 u56 56),(R Z4180 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4542 u56 56),(R Z7734 u104 104),(R u1 Z42 1)⟩,⟨(R u94 Z1327 94),(R Z5654 u38 38),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2358,(R Z6274 u44 44),Z2358,Z2358⟩,⟨Z3372,(R Z6919 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z415 1),(R Z4732 u124 124),(R (R Z7835 u44 44) u118 118),(R u1 Z415 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5794 u38 38) u124 124),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2539 113),(R Z6575 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3654,(R Z7108 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R Z695 u30 30),(R Z5139 u38 38),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1869 u104 104),(R Z5959 u4 4),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6713 u4 4) u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3863,(R (R Z7234 u28 28) u82 82),Z3863,Z3863⟩⟩,⟨⟨Z934,(R (R Z5304 u56 56) u84 84),Z934,Z934⟩,⟨(R Z2133 u106 106),(R Z6110 u85 85),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6817 u4 4),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z4246 u84 84) u124 124),(R (R Z7448 u44 44) u85 85),(R (R Z4246 u84 84) u124 124),(R (R Z4246 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4591 u38 38),(R Z7753 u104 104),(R u65 Z128 65)⟩,⟨Z1388,(R Z5717 u38 38),Z1388,Z1388⟩,⟨(R Z2395 u106 106),(R Z6336 u85 85),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3452,(R (R Z6994 u70 70) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4824 u124 124),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1750,(R (R Z5816 u38 38) u124 124),Z1750,Z1750⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6611 u44 44),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3697,Z7134,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5163 u38 38) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1918,(R (R Z6003 u4 4) u104 104),Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R Z6735 u4 4),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3978,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3978,Z3978⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5477 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z6151 u44 44),Z2189,Z2189⟩,⟨(R u94 Z3210 94),(R Z6844 u4 4),(R u94 Z3210 94),(R u94 Z3210 94)⟩,⟨Z4368,(R Z7569 u28 28),Z4368,Z4368⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4636,(R Z7776 u104 104),(R u1 Z213 1)⟩,⟨(R u94 Z1480 94),(R Z5747 u56 56),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2477 u44 44),(R Z6454 u28 28),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3517,(R (R Z7027 u44 44) u70 70),Z3517,Z3517⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4871 u38 38),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1796,Z5853,Z1796,Z1796⟩,⟨Z2657,(R (R Z6648 u104 104) u118 118),Z2657,Z2657⟩,⟨Z3741,Z7162,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z757 79),Z5189,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R Z6028 u4 4),Z2001,Z2001⟩,⟨(R u42 Z2979 42),(R (R Z6754 u4 4) u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z4136,(R Z7306 u85 85),Z4136,Z4136⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5538,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2273,(R Z6194 u82 82),Z2273,Z2273⟩,⟨(R u127 Z3251 127),(R (R Z6865 u4 4) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩,⟨Z4422,(R Z7646 u28 28),Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4502 u56 56),(R Z7674 u28 28),(R u65 Z25 65)⟩,⟨Z1296,(R Z5586 u124 124),Z1296,Z1296⟩,⟨Z2339,(R (R Z6227 u82 82) u118 118),Z2339,Z2339⟩,⟨(R u127 Z3298 127),(R Z6885 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4703 u124 124),(R (R Z7821 u104 104) u118 118),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5779,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6551 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3618,Z7067,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z648 79),(R Z5093 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1847,Z5903,Z1847,Z1847⟩,⟨(R u113 Z2738 113),(R Z6687 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3810,(R (R Z7201 u82 82) u85 85),Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5268 u38 38) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z6087 u70 70),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R (R Z6786 u4 4) u85 85) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4198 u84 84),(R (R Z7416 u85 85) u104 104),(R Z4198 u84 84),(R Z4198 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u38 38),Z7738,(R u65 Z63 65)⟩,⟨Z1341,(R Z5672 u38 38),Z1341,Z1341⟩,⟨(R u42 Z2367 42),(R Z6288 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3380,(R Z6931 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z437 65),(R Z4759 u38 38),(R (R Z7844 u44 44) u118 118),(R u65 Z437 65)⟩,⟨Z1659,(R (R Z5804 u38 38) u56 56),Z1659,Z1659⟩,⟨(R u49 Z2543 49),(R Z6583 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3665,(R Z7112 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u94 Z709 94),Z5147,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1892 u38 38),(R (R Z5964 u4 4) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z6721 u4 4) u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3873,(R (R Z7250 u82 82) u104 104),Z3873,Z3873⟩⟩,⟨⟨Z961,(R Z5309 u84 84),Z961,Z961⟩,⟨(R u42 Z2142 42),(R Z6124 u28 28),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3154 127),(R (R (R Z6822 u4 4) u28 28) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4318,(R (R (R Z7469 u44 44) u85 85) u104 104),Z4318,Z4318⟩⟩⟩,⟨⟨⟨Z180,(R Z4604 u38 38),Z7758,Z180⟩,⟨Z1393,(R (R Z5722 u38 38) u56 56),Z1393,Z1393⟩,⟨(R Z2400 u106 106),Z6410,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3460,(R Z7008 u70 70),Z3460,Z3460⟩⟩,⟨⟨Z491,(R Z4850 u38 38),Z491,Z491⟩,⟨(R Z1759 u106 106),(R Z5826 u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2610 49),(R Z6623 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3708,Z7144,Z3708,Z3708⟩⟩,⟨⟨(R u79 Z744 79),Z5168,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R (R Z6011 u4 4) u44 44),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z6740 u4 4),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4006,(R (R Z7277 u82 82) u104 104),Z4006,Z4006⟩⟩,⟨⟨(R Z1151 u24 24),(R Z5501 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2218,Z6159,Z2218,Z2218⟩,⟨(R u94 Z3222 94),(R (R Z6849 u4 4) u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩,⟨Z4384,(R (R Z7576 u28 28) u118 118),Z4384,Z4384⟩⟩⟩,⟨⟨⟨Z249,(R Z4642 u124 124),(R Z7782 u44 44),Z249⟩,⟨(R u94 Z1530 94),(R Z5751 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2493,(R (R Z6467 u28 28) u104 104),Z2493,Z2493⟩,⟨Z3542,(R Z7037 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z555 79),(R Z4875 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,(R Z5857 u56 56),Z1800,Z1800⟩,⟨(R Z2670 u56 56),(R Z6655 u44 44),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3749,(R Z7166 u44 44),Z3749,Z3749⟩⟩,⟨⟨(R u15 Z761 15),(R Z5224 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2019,(R (R Z6035 u70 70) u82 82),Z2019,Z2019⟩,⟨Z2998,(R (R (R Z6759 u4 4) u44 44) u82 82),Z2998,Z2998⟩,⟨Z4146,(R Z7334 u28 28),Z4146,Z4146⟩⟩,⟨⟨Z1236,(R Z5542 u38 38),Z1236,Z1236⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6199 u82 82),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3255 127),(R (R Z6869 u4 4) u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩,⟨(R Z4436 u38 38),(R (R Z7650 u28 28) u118 118),(R Z4436 u38 38),(R Z4436 u38 38)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30276 ok30276)
