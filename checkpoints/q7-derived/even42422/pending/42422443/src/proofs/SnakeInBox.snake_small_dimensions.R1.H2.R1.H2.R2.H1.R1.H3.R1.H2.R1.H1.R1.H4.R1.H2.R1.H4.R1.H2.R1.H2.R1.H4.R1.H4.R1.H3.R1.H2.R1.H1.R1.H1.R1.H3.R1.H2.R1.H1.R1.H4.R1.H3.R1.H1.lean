import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s30745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 8855220874082240544808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 1004423674323501094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 101167015591986) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 864785690951942188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158069854226) (lf 8855274919476792344620) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704470204565) (lf 1004423676739420234) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 134156257230956) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981059645553156100) (lf 94561490010128) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11585104751532957909018) (lf 981890277923356724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585337443753263136) (lf 990893079265738760) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326217) (lf 1062960569982451786) (lf 3326217) (lf 3326217))) (node (node (lf 10805813397) (lf 8043555121041219354652) (lf 10805813397) (lf 10805813397)) (node (lf 13960265924) (lf 1117010363385823308) (lf 13960265924) (lf 13960265924)) (node (lf 16846250187) (lf 114359142055956) (lf 16846250187) (lf 16846250187)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12349415590) (lf 7084387486198430908456) (lf 12349415590) (lf 12349415590)) (node (lf 50033618214931) (lf 13959299135) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547861) (lf 12348751928) (lf 16443547861) (lf 16443547861))) (node (node (lf 94568470126730) (lf 10939367476) (lf 94568470126730) (lf 94568470126730)) (node (lf 11363716797751741530132) (lf 8855392013067104190508) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116066455) (lf 1062972122370768988) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007261) (lf 936846584934170674) (lf 2007261) (lf 2007261))) (node (node (lf 1761431) (lf 100059182432272) (lf 1761431) (lf 1761431)) (node (lf 1581213) (lf 1117010363385823284) (lf 1581213) (lf 1581213)) (node (lf 1990819) (lf 97865930522636) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 129749620686936) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 963856087936040988) (lf 1319055) (lf 1319055)) (node (lf 1053955576127045770) (lf 105014769303560) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177901) (lf 8117450179329202356244) (lf 16175177901) (lf 16175177901)) (lf 3457359))) (node (node (node (lf 1105927) (lf 117658683621392) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8855364989270316662824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 1004418177570586674) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 115462009143366) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 927847087293972544) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191374874) (lf 1062930883167813640) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056415) (lf 8117450199120411656248) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 116553870311440) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 8043645209526441345082) (lf 12953526433) (lf 12953526433)) (node (lf 134156258156740) (lf 8117396131735627300876) (lf 134156258156740) (lf 134156258156740)) (lf 3309867)) (node (node (lf 270365) (lf 927827290380402716) (lf 270365) (lf 270365)) (node (lf 59929625501773) (lf 129755190755336) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 107763280150566) (lf 16040911023) (lf 16040911023)) (lf 3539291))) (node (node (node (lf 1188972292932182022) (lf 783718705078321192) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11142328850567594852366) (lf 819749693805723692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 1004423676336767044) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 129756331606096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 954848888546885648) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 8855392014166615818286) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820749) (lf 14764703752) (lf 6241820749) (lf 6241820749)) (node (lf 17249018097) (lf 945863679793578052) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237069845) (lf 756690504405811228) (lf 51129237069845) (lf 51129237069845)) (node (lf 15369674949) (lf 8043735284817523802176) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 8707800028486463782924) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506491)) (node (node (lf 30239724216359) (lf 6715389554328785485864) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322785372643846045710) (lf 14966489108) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140753663525072) (lf 101166478721066) (lf 140753663525072) (lf 140753663525072)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 92364077432872) (lf 2751782921) (lf 2751782921)) (node (lf 7583965263) (lf 14966669354) (lf 7583965263) (lf 7583965263)) (node (lf 66528306044981) (lf 114361155321906) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 42333143932939) (lf 1080958479508570156) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376620322978) (lf 8855301941074556616748) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098995421161226388) (lf 122609505861712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056437) (lf 7748524321546269409330) (lf 2056437) (lf 2056437))) (node (node (lf 10537312389) (lf 94563100622864) (lf 10537312389) (lf 10537312389)) (node (lf 16845856947) (lf 116553870311476) (lf 16845856947) (lf 16845856947)) (node (lf 942183) (lf 111057654333448) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 1062963868517204048) (lf 3408145) (lf 3408145))) (node (node (lf 10537312397) (lf 6862972507520915324956) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 8855392031758801862734) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 73733) (lf 3539327) (lf 73733) (lf 73733)) (node (lf 32438747504683) (lf 864783492532666408) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 1826904) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 134152767569976) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 927841589735833654) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 8855419034664868462636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 1099008066416705644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 9002947954557074407474) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 131948911951888) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 7822284278442500816950) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 111060070252556) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 1269903) (lf 7084369465202851627036) (lf 1269903) (lf 1269903)) (node (lf 51132727140427) (lf 122607492284424) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211051) (lf 8117504222524730900500) (lf 7584211051) (lf 7584211051)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 774708756574732316) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8043744278822639026216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610195) (lf 1062954527366152242) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077785) (lf 129755660517446) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512728584) (lf 116553870311491) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 990883183660941320) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 936849884542795832) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 954876376337989648) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 954865381221695546) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 882782498684698636) (lf 7986798663) (lf 7986798663)) (lf 3506479)) (node (node (lf 1319069) (lf 1080949679992700956) (lf 1319069) (lf 1319069)) (node (lf 51132458639373) (lf 1004393985764278284) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695761) (lf 11140923430) (lf 62129722695761) (lf 62129722695761)) (lf 3375457))) (node (node (node (lf 5033271307) (lf 864783498371137576) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 927836086473228332) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 945864786217418822) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200461496) (lf 14093713490) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14161240211) (lf 92362466721808) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 864791188308672564) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 882803388063301640) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 8707854102468317904964) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 8043537106642709839900) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 8855419045659984740416) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8707854071681992327180) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 10847144907794660253702) (lf 7600833269868454576168) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405666967755) (lf 1004418175557320724) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896947) (lf 114360618450986) (lf 7986896947) (lf 7986896947)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 981877083783725096) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448785) (lf 1062972119015325738) (lf 5436448785) (lf 5436448785)) (node (lf 13724904574675183108148) (lf 11946229810) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42334217707533) (lf 954858789453594670) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639475) (lf 963864884029259820) (lf 3825639475) (lf 3825639475)) (node (lf 65426915254343) (lf 1062972121699680338) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985325) (lf 9002902918560800620594) (lf 17248985325) (lf 17248985325))) (node (node (lf 1237015) (lf 1080958476085461008) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 136347495530548) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 129749620686856) (lf 1925349) (lf 1925349)) (node (lf 3391763) (lf 990907372917162066) (lf 3391763) (lf 3391763))) (node (node (lf 8117288054694580748428) (lf 7822203199355556839452) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 8855419056655101018196) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 7674647256766074994708) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260747))) (node (node (node (lf 4630618117) (lf 95668450738192) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380184383498) (lf 8855301938875533361192) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 118211795902611) (lf 1826920) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 115461874925636) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1116992774085738550) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 954858784151732270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 882782497342062600) (lf 8120901719) (lf 8120901719)) (node (lf 14093889000144529899582) (lf 9002956961756329164850) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 101165808402580) (lf 1116992771199516688) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564859) (lf 954863182198439990) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 120955675049996) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 1564823) (lf 837755297698627612) (lf 1564823) (lf 1564823)) (node (lf 59928551710789) (lf 122608834625544) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 8117513229723985657876) (lf 7449731119) (lf 7449731119)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 837759151358033948) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 9150666016837537234984) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 1004410481391730744) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 120959835799626) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422724115) (lf 1080981569252753494) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 954858784151928878) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 11945787400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 1062950674377801784) (lf 1056889) (lf 1056889))) (node (node (lf 14698127515) (lf 1080980466318344208) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 954868679756578880) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 891789699013197836) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 1466531) (lf 7896161312436369653788) (lf 1466531) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 1004410478438940684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132188991568) (lf 8707664934791293583398) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3490145))) (node (node (node (lf 10403029131) (lf 963862690173468712) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1116987273641361452) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 1004423676470984774) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 852056) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190509587) (lf 92364077334544) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184553) (lf 864793387331960884) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827035) (lf 945853783786012680) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 9002956972751445442630) (lf 3285391) (lf 3285391))) (node (node (lf 10478164980977407000588) (lf 774704901304713244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736546106338197510) (lf 981897974504865868) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 93468420816916) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 127005338443943) (lf 8855211866882985787432) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967695) (lf 1099000914557960212) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 129753781469226) (lf 16443662547) (lf 16443662547)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 819747496258879528) (lf 57728185999369) (lf 57728185999369)) (node (lf 16107839694) (lf 13154902084) (lf 16107839694) (lf 16107839694)) (node (lf 16443662549) (lf 108863999754296) (lf 16443662549) (lf 16443662549))) (node (node (lf 95118293049483) (lf 1080959579020197934) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825639445) (lf 7822347323339725979692) (lf 3825639445) (lf 3825639445)) (node (lf 12618104419557713690646) (lf 12818645080) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2105581) (lf 8117477217419641045042) (lf 2105581) (lf 2105581))) (node (node (lf 5838921751) (lf 95662612267024) (lf 5838921751) (lf 5838921751)) (node (lf 1532077) (lf 963886874261880884) (lf 1532077) (lf 1532077)) (node (lf 1990887) (lf 6567788564747913576460) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 1062964968028962898) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 819740897712701468) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 134155384815679) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 801722104512135188) (lf 132507057873069) (lf 132507057873069)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 105564055535632) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 963862685006004264) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 1004410480989077554) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 129755526299716) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 954865386523361338) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 7822239238048180518958) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 801722100888010760) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 990889781536456754) (lf 2105567) (lf 2105567))) (node (node (lf 12349341846) (lf 981890277923356688) (lf 12349341846) (lf 12349341846)) (node (lf 1441187619047669792) (lf 8855392018564662329398) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 827461) (lf 7674647252368028483596) (lf 827461) (lf 827461)) (lf 3162407)) (node (node (lf 8191210140627507527822) (lf 7896071240443822080028) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 14965997576) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 1098959680724205588) (lf 16175194287) (lf 16175194287)) (lf 3277145))) (node (node (node (lf 22541129293831) (lf 927831143905607708) (lf 22541129293831) (lf 22541129293831)) (node (lf 130303739125901) (lf 7084333445201925619756) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076869) (lf 1004413780731969604) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 115462680232016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82814444134824463330082835) (lf 783712100156669968) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136297) (lf 1116988373153185838) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869909) (lf 13556596744) (lf 6241869909) (lf 6241869909)) (node (lf 1056833) (lf 8707773037675025088580) (lf 1056833) (lf 1056833))) (node (node (lf 14698111115) (lf 6420223628153316507676) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565911115702338) (lf 1116998268757835840) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1108016365720617126) (lf 8707773006888699510796) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522871)) (node (node (lf 1315106069726691332) (lf 8043744272225569259548) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1695823) (lf 122604942458892) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 936839988938145830) (lf 140753663541484) (lf 140753663541484)) (lf 3260771))) (node (node (node (lf 13624270987) (lf 94568939159596) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 8855256905078282829868) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 1099000917913403462) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056411) (lf 129757136912476) (lf 2056411) (lf 2056411))) (node (node (lf 10182981046450943836164) (lf 981877083783626768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 105558217064500) (lf 1531963) (lf 1531963)) (node (lf 8657805401) (lf 1062947375842476040) (lf 8657805401) (lf 8657805401)) (node (lf 3350935) (lf 936859780147445834) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 774704902915325980) (lf 10537361549) (lf 10537361549)) (node (lf 15503909063) (lf 981901273039798348) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 101165002326036) (lf 15906726091) (lf 15906726091)) (lf 3260741)) (node (node (lf 127005338427527) (lf 783718699239850024) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092566125297862) (lf 1004410480183771174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 8117477213021594533930) (lf 16846315731) (lf 16846315731)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 819747494782468136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 1062972118746890278) (lf 1712209) (lf 1712209)) (node (lf 66528306159701) (lf 107764085456946) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1155085) (lf 94568939356204) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 864785691555921964) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269653364932) (lf 1062960575552520266) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846119099) (lf 8117396152626348228658) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 819749693805658128) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 1080969471201902644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585337443484827680) (lf 101162049536008) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3293453) (lf 945870277937086544) (lf 3293453) (lf 3293453))) (node (node (lf 10805813389) (lf 8855211860285916020764) (lf 10805813389) (lf 10805813389)) (node (lf 1622212) (lf 1080983764853276748) (lf 1622212) (lf 1622212)) (node (lf 16846250155) (lf 9932832788) (lf 16846250155) (lf 16846250155)) (lf 3227975))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 12349415590) (lf 7822257249148155150376) (lf 12349415590) (lf 12349415590)) (node (lf 63227757748243) (lf 14966980688) (lf 63227757748243) (lf 63227757748243)) (node (lf 1117027414004498644) (lf 120958627840056) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 774704907278172292) (lf 131952334995508) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1099000919389798492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1941725) (lf 8117504239017405317170) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 105557411659792) (lf 12282159251) (lf 12282159251)) (node (lf 1417373) (lf 1117012562409111604) (lf 1417373) (lf 1417373)) (node (lf 8929278100447367282850) (lf 101164465455116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 134148204068952) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 981870486713958428) (lf 1564833) (lf 1564833)) (node (lf 1053962173196812426) (lf 1564680) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906676909) (lf 7748524305053594992660) (lf 15906676909) (lf 15906676909)) (lf 3490127))) (node (node (node (lf 1006706695) (lf 119857706909712) (lf 1006706695) (lf 1006706695)) (node (lf 8633913991695816810658) (lf 7896161319033439420456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1744981) (lf 105015306551346) (lf 1744981) (lf 1744981)) (node (lf 66528440295513) (lf 13288276038) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44531361882121) (lf 981890282822516800) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 8855274920576303972398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191309338) (lf 1098959680723648520) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023663) (lf 8707746009480191049784) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 119852807847952) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 8855301948771138011194) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 8707691942095406694412) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 4362346513) (lf 954848888547278876) (lf 4362346513) (lf 4362346513)) (node (lf 51132727140365) (lf 129757338238984) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 114360350015526) (lf 16040714415) (lf 16040714415)) (lf 3178845))) (node (node (node (lf 1188972292932182020) (lf 92369915904040) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11142328850567594819598) (lf 837764092583641132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 1062972120760156228) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315284664) (lf 134154378182736) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 1116978477548142608) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 9150539919346505515054) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820701) (lf 851976) (lf 6241820701) (lf 6241820701)) (node (lf 17249018049) (lf 8117513256112264724548) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237069837) (lf 7600815248872875294748) (lf 51129237069837) (lf 51129237069837)) (node (lf 14295801989) (lf 8855392024062220468288) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004648) (lf 990868890010189836) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3350935)) (node (node (lf 30239321546759) (lf 6862963506918730334248) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322920481182758551566) (lf 801722101760671764) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1990771) (lf 107763548586026) (lf 1990771) (lf 1990771)) (lf 3228009)))) (node (node (node (node (lf 9518817189505810874372) (lf 3342709) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7046766631) (lf 927833887449972776) (lf 7046766631) (lf 7046766631)) (node (lf 5436465169) (lf 860285396771553322) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 115460666966066) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944059559941) (lf 95668450787374) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089971177395601554) (lf 9150449846254446313516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653250196) (lf 122609640079442) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846266589) (lf 891810588660383794) (lf 16846266589) (lf 16846266589))) (node (node (lf 14295474325) (lf 927836086473162768) (lf 14295474325) (lf 14295474325)) (node (lf 12550758555) (lf 117653516156980) (lf 12550758555) (lf 12550758555)) (node (lf 942187) (lf 114356189265928) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 8707854109065387671632) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 7084333436405832597532) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 9150548944137946316878) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 134150351650836) (lf 62129722712141) (lf 62129722712141)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 89620666875920) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488267) (lf 7822284270745919422504) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 14765514844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 108864805060676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 954863187500105782) (lf 1140973575) (lf 1140973575)) (node (lf 65424633159703) (lf 9150666019036560490540) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 666609712007053320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 945853784188928050) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 136347495333904) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 8043645207327418089526) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 1564827) (lf 819740899189112860) (lf 1564827) (lf 1564827)) (node (lf 59928820162635) (lf 122607894986760) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211047) (lf 936830093333495828) (lf 7584211047) (lf 7584211047)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 774704902311346204) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 8855401018067335692328) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 1062972119552196658) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077753) (lf 134153707094086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512712200) (lf 131952334995532) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653868811560468630) (lf 8855301942174068244526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 91266444738568) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 8117513249515194957880) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 1080977167783411728) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 981886979388571706) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 8117450174931155845132) (lf 7986798631) (lf 7986798631)) (lf 3522863)) (node (node (lf 1581217) (lf 1116978477548535836) (lf 1581217) (lf 1581217)) (node (lf 59928551661581) (lf 9395757068) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992464) (lf 129753513033766) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408225))) (node (node (node (lf 2885902347) (lf 92369916100648) (lf 2885902347) (lf 2885902347)) (node (lf 131403384938639) (lf 954857684640104492) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 1004418178912763974) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 129756465823826) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 819747494782369808) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 954863182198259764) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853149) (lf 891810587452260360) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 1062957271447568452) (lf 3195139) (lf 3195139))) (node (node (lf 85837127537679366701088780) (lf 8855193845887406506012) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 9150666030031676768320) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1062926485121990668) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 10847144912192706764806) (lf 7822194198753371848744) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858300559) (lf 122605479329812) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 11409227818) (lf 7718199347) (lf 7718199347)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 3825541129) (lf 1080956277062271016) (lf 3825541129) (lf 3825541129)) (node (lf 62127843418129) (lf 1098983323848310826) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724918087123332661300) (lf 129754318340146) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 42334217805837) (lf 954858784151855150) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187605) (lf 981879282807177260) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 1098993770618060882) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985309) (lf 7674755359649806499890) (lf 17248985309) (lf 17248985309))) (node (node (lf 3691175955) (lf 1116987273641295888) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 954876376337989684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 115455700959314) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 7895990175650529263644) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016382146554406048989228) (lf 7748434233061047418900) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293515))) (node (node (node (lf 172037) (lf 10939170832) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 9150449844055423057960) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361361107) (lf 15839256684) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 13154058308) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 864793393975787578) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 1080959575597154350) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 76971719622664) (lf 8120901717) (lf 8120901717)) (node (lf 2105595) (lf 990889780731117618) (lf 2105595) (lf 2105595))) (node (node (lf 10738647188) (lf 864793387331960848) (lf 10738647188) (lf 10738647188)) (node (lf 1564855) (lf 981884780365316150) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 9396092940) (lf 893029) (lf 893029)) (lf 3260709)) (node (node (lf 1826967) (lf 864776895462899740) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 115461539381256) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 945837292588253204) (lf 16175194347) (lf 16175194347)) (lf 3408215))) (node (node (node (lf 13355901063) (lf 864780749122306076) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 783720896652492844) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158341) (lf 122607895248952) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943320) (lf 13556842570) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570207763) (lf 1080983768276009050) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 963865983540887598) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 12348489736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 9003074058645175894072) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 1117009263874179088) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 963875879145537600) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 909804096448970764) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 3557138473) (lf 8043735265026314502172) (lf 3557138473) (lf 3557138473)) (node (lf 100344827885064449117683724) (lf 1004411577950584844) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192107217) (lf 828753597881057318) (lf 132507192107217) (lf 132507192107217)) (lf 3514795))) (node (node (node (lf 11476770955) (lf 1080956280485314600) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 7084369473998944649260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 108864469794886) (lf 121510330785941) (lf 121510330785941)) (node (lf 13946292525157864652858) (lf 15838576728) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 29139004465157) (lf 927833887449874448) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 102259682132020) (lf 16711688377) (lf 16711688377)) (node (lf 1827031) (lf 97862440861704) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 1098987168514900038) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875768844) (lf 6715389547731715719196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504384708614) (lf 1080977167783411788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 6567806583544469602324) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 100616656707719) (lf 9150359772062875484200) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 12819152934) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 134151828045866) (lf 16443662515) (lf 16443662515)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 12349415590) (lf 7822239234749645635624) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 14966882372) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 111063023042616) (lf 16712114405) (lf 16712114405))) (node (node (lf 774704907278172292) (lf 1116988373153112110) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852204085) (lf 8855364991469339918380) (lf 7852204085) (lf 7852204085)) (node (lf 12618104419007622332438) (lf 129757338239064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105565) (lf 909824988243640370) (lf 2105565) (lf 2105565))) (node (node (lf 1237139) (lf 954858784151683088) (lf 1237139) (lf 1237139)) (node (lf 1532061) (lf 981901273039798324) (lf 1532061) (lf 1532061)) (node (lf 1892515) (lf 747674510937079820) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1098993765584797778) (lf 3375389) (lf 3375389))) (node (node (lf 10551816850932691550222) (lf 864776894657495068) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 120410416439435) (lf 122604941836296) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726061) (lf 828743702276407316) (lf 15906726061) (lf 15906726061)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 10939367440) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 981877083783921704) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 891817741525762098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 134153572876356) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 981886984287633466) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 8855256906177794457646) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978123) (lf 882786895388639240) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105535) (lf 9003001997752602951730) (lf 2105535) (lf 2105535))) (node (node (lf 12349341844) (lf 1080969471201902608) (lf 12349341844) (lf 12349341844)) (node (lf 11806492703664705568800) (lf 9150666024534118629430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 7231952416195958210572) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 1318945) (lf 8043645193033766928412) (lf 1318945) (lf 1318945)) (node (lf 51132727140421) (lf 120959097602056) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 1098959680724336660) (lf 16040943823) (lf 16040943823)) (lf 3359067))) (node (node (node (lf 1188959098322862084) (lf 1080953531236483100) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15906218125) (lf 783720898263105580) (lf 15906218125) (lf 15906218125)) (node (lf 64327672078421) (lf 1004417079266902084) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554745) (lf 13959364688) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 85765396856848) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 7822347324439237607470) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869901) (lf 13959299080) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 936856480538820676) (lf 2105593) (lf 2105593))) (node (node (lf 14698373275) (lf 756690502795198492) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512599404548) (lf 7822347334334842257472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 936825694213242892) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 1315106070263562244) (lf 9150566931048665137180) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 44535523139655) (lf 1062972117002059788) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990160) (lf 990883184466690086) (lf 132507124990160) (lf 132507124990160)) (lf 3309923))) (node (node (node (lf 11476885643) (lf 819749701120606252) (lf 11476885643) (lf 11476885643)) (node (lf 30240126951443) (lf 9150404810258172526636) (lf 30240126951443) (lf 30240126951443)) (node (lf 134705007206597) (lf 1004417079669555274) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056379) (lf 134155183489116) (lf 2056379) (lf 2056379))) (node (node (lf 10182981059645553156114) (lf 1080956277062172688) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 32439015923739) (lf 927847081589604404) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337443753328720) (lf 1098976173398310920) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3178761) (lf 1062960569982320714) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 7600833263271384809500) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430036103) (lf 1080980466318344268) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 107762072190996) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 6715398561535624495238) (lf 7600842277067709333544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8191291231262545068174) (lf 1004411579695415334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 8117504234619358806058) (lf 16846315699) (lf 16846315699)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3195253) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 837761893560385576) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 1099000915765919782) (lf 5436465229) (lf 5436465229)) (node (lf 66528306159669) (lf 108863597101106) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15944059559947) (lf 927836092177694764) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213631667) (lf 7822284272944942678060) (lf 133603213631667) (lf 133603213631667)) (node (lf 990909030104334484) (lf 1062972121162809418) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846332141) (lf 828760194950823986) (lf 16846332141) (lf 16846332141))) (node (node (lf 14295408787) (lf 837764092583575568) (lf 14295408787) (lf 14295408787)) (node (lf 12550824107) (lf 1116998268757737524) (lf 12550824107) (lf 12550824107)) (node (lf 843877) (lf 945866977925742600) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 990906273405534288) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 1704134) (lf 1117012562409111628) (lf 1704134) (lf 1704134)) (node (lf 15772246187) (lf 120956211920916) (lf 15772246187) (lf 15772246187)) (lf 3260743))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 1507497) (lf 8855274917277769089064) (lf 1507497) (lf 1507497)) (node (lf 102158438020456222141603906) (lf 14966997074) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 12348883000) (lf 2023543) (lf 2023543))) (node (node (lf 94568470126724) (lf 864791194952532022) (lf 94568470126724) (lf 94568470126724)) (node (lf 31339772796967) (lf 8855401020266358947884) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 134153237332072) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058959936815324) (lf 936846586007912498) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14429642899) (lf 5100699664) (lf 14429642899) (lf 14429642899)) (node (lf 105565599924380) (lf 1117024657037197364) (lf 105565599924380) (lf 105565599924380)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1099008059235991640) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 1080949679992504348) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 1826824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152620) (lf 891794095985967124) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539279))) (node (node (node (lf 1543577607) (lf 131952334995472) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 8855392010868080934952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076883) (lf 1004423675128807474) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621122665) (lf 120959567364166) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035389073414974177288) (lf 1080969474624847936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 9150422825756193669166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 11140382728) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 8117459206319666413624) (lf 2023647) (lf 2023647))) (node (node (lf 3959644179) (lf 131948912148496) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231119008) (lf 9150449853951027707962) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 7453367388276404027404) (lf 7047274567) (lf 7047274567)) (lf 3408175)) (node (node (lf 270353) (lf 963856087936237596) (lf 270353) (lf 270353)) (node (lf 59928820162573) (lf 134153237331976) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855513644349823500462) (lf 11140792358) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277149))) (node (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 864785690750517292) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 1099000917779185732) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905708437688) (lf 14093582418) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 774711497837576208) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 8855401021365870575662) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 15838576648) (lf 6241755165) (lf 6241755165)) (node (lf 17248952513) (lf 990899676335767620) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129505521677) (lf 7822176177757792567324) (lf 51129505521677) (lf 51129505521677)) (node (lf 15369543813) (lf 8043744292016778559552) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044840) (lf 1062926485121859596) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375425)) (node (node (lf 56628540153895) (lf 7084324435803647606824) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920481182758518798) (lf 1004400583371014164) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7852679251) (lf 108863060230186) (lf 7852679251) (lf 7852679251)) (lf 3260777)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 954855485616848936) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 909832139498405930) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087124272316500) (lf 11946098738) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 24740957921293) (lf 864786796906020910) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376418857106) (lf 927836086473424940) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 1004423677276291154) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 8117459203021131530290) (lf 2056429) (lf 2056429))) (node (node (lf 14295408773) (lf 954857684640038928) (lf 14295408773) (lf 14295408773)) (node (lf 16845856939) (lf 119852807847988) (lf 16845856939) (lf 16845856939)) (node (lf 13060808272824844976194) (lf 129749620555784) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490065) (lf 9003002014245277368400) (lf 3490065) (lf 3490065))) (node (node (lf 14832345237) (lf 783712102170083356) (lf 14832345237) (lf 14832345237)) (node (lf 58829174317131) (lf 8043744303011894837332) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722662989) (lf 7305712375291212873748) (lf 62129722662989) (lf 62129722662989)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 92369915805712) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 7896071247040891846696) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953392339) (lf 14967079004) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 111063828348996) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 963870386754863158) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 864786790262145070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 747674506507681800) (lf 5973401685) (lf 5973401685)) (node (lf 1007727) (lf 8117513246216660074546) (lf 1007727) (lf 1007727))) (node (node (lf 12416376981) (lf 864791188308672528) (lf 12416376981) (lf 12416376981)) (node (lf 516143) (lf 8855301946572114755638) (lf 516143) (lf 516143)) (node (lf 860261) (lf 115458116829196) (lf 860261) (lf 860261)) (lf 3178789)) (node (node (lf 1826971) (lf 7822239228152575868956) (lf 1826971) (lf 1826971)) (node (lf 44535388921869) (lf 122608700391432) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 9002947938064399990804) (lf 7584211023) (lf 7584211023)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 11208351879) (lf 11208351879)) (node (lf 3020251149) (lf 9150548923247225389096) (lf 3020251149) (lf 3020251149)) (node (lf 51132995625029) (lf 1098983324385181746) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305946681) (lf 114362765934666) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 981897979403911246) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9150449847353957941294) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1062940778772611080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 990893080071340088) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 1117005965339246608) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 8855392020763685584954) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 882782499758440460) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 1368227) (lf 7822347314543632957468) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 12818939916) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242064) (lf 134151559610406) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3440993))) (node (node (node (lf 5033517067) (lf 92364077555752) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 981879282806980652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 108864469663814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255332443) (lf 134154512400466) (lf 8255332443) (lf 8255332443))) (node (node (lf 1220629) (lf 837761893560287248) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1080963973643681844) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 909824986230177800) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9003074065242245660740) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875818004) (lf 9150341751067296202780) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504854511682) (lf 954876376337989708) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 91269397528596) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 100617059377319) (lf 7895981175048344272936) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 1004423673115541524) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 120957688315946) (lf 16577896691) (lf 16577896691)) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1116985074618105896) (lf 7046897705) (lf 7046897705)) (node (lf 7583965201) (lf 12819251250) (lf 7583965201) (lf 7583965201)) (node (lf 16712114419) (lf 134152364916786) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000834017446539126980612) (lf 963865983540813870) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852171315) (lf 1080958476085723180) (lf 7852171315) (lf 7852171315)) (node (lf 12618104419557713788998) (lf 1099000918718709842) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105589) (lf 7748542335944778924082) (lf 2105589) (lf 2105589))) (node (node (lf 5838659603) (lf 837765192095219728) (lf 5838659603) (lf 5838659603)) (node (lf 12953542829) (lf 1080977167783411764) (lf 12953542829) (lf 12953542829)) (node (lf 1876131) (lf 666609716570521612) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1098993765584666706) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 8855220867485170778140) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 9150666041026793046100) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429720636300764741676) (lf 801722103438393364) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 100066497314832) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 927833887450169384) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410819158163) (lf 15839518828) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 120959433146436) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 102265520750650) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 1116988373152989230) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510676) (lf 76972793364488) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105591) (lf 97863514914866) (lf 2105591) (lf 2105591))) (node (node (lf 101165808402580) (lf 105558217064464) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564847) (lf 1116992771199696950) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 129751768203276) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 1564815) (lf 7600923335263932383260) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 122609640030216) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 990873288056700948) (lf 16175194343) (lf 16175194343)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 89620667269148) (lf 13356032135) (lf 13356032135)) (node (lf 11611234445) (lf 6715398563727063498796) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 1099000916973879352) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 129755928952906) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 756690501989793808) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558569) (lf 981880382318805038) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 13153894408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056881) (lf 909834882774548548) (lf 1056881) (lf 1056881))) (node (node (lf 14698111123) (lf 1117024657037197328) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 981890277923455040) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 8117477196528920117260) (lf 16577781927) (lf 16577781927)) (lf 3473719)) (node (node (lf 1315079681447624708) (lf 8855392004271011168284) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 100344827939109294114947084) (lf 1004417075508805644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347153) (lf 7748542329347709157414) (lf 141303419347153) (lf 141303419347153)) (lf 3539297))) (node (node (node (lf 13624254603) (lf 1116985077504344104) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7600878308063751618604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1062972120894373958) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056435) (lf 16375513176) (lf 2056435) (lf 2056435))) (node (node (lf 46732801187861) (lf 954855485616750608) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 954865381221548084) (lf 16711622825) (lf 16711622825)) (node (lf 1827023) (lf 990889780730806280) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 1062958370959196230) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 6862963500321660567580) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430101703) (lf 1117005965339246668) (lf 14430101703) (lf 14430101703)) (node (lf 16040960235) (lf 765693307493105684) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 127005875314855) (lf 783718697629237288) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 14966636582) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 801734198066298922) (lf 16577880275) (lf 16577880275)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3309947) (lf 1335435) (lf 1335435)) (node (lf 12349415590) (lf 8855256902879259574312) (lf 12349415590) (lf 12349415590)) (node (lf 50033618231379) (lf 14966898758) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114389) (lf 114361557975096) (lf 16712114389) (lf 16712114389))) (node (node (lf 85771370446980) (lf 102265520603188) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864341) (lf 7896161321232462676012) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 134153237332056) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443613405) (lf 9002920932959310135346) (lf 16443613405) (lf 16443613405))) (node (node (lf 1237127) (lf 1080959575597105168) (lf 1237127) (lf 1237127)) (node (lf 12953428125) (lf 1080980466318344244) (lf 12953428125) (lf 12953428125)) (node (lf 1990891) (lf 93467883945996) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062970465587003480) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 85767007666204) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 122605478772744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 7748515297854340235284) (lf 16175177957) (lf 16175177957)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 113260637044752) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 1080956277062467624) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1004411580500721714) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 111063962566726) (lf 16577650871) (lf 16577650871))) (node (node (lf 927837190347636870) (lf 1080966176089964602) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135802102669463) (lf 7084387489496965791790) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398212635) (lf 936830091722391560) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 1098976173398753330) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1116998268757737488) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320480) (lf 864793388137316410) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906676933) (lf 7453313345080875483148) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 2214830097) (lf 8855301932278463594524) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162629) (lf 122610311200776) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 97867675353126) (lf 16040943791) (lf 16040943791)) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 774711505823563816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303820) (lf 7822203208151649861676) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076821) (lf 1004418178778546244) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956283577) (lf 120960238452816) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 864776894657298448) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 7896161322331974303790) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 14093533192) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 8117504248913009967172) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 6715371533333206204444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 8855365002464456196160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243881) (lf 8117504218126684389388) (lf 62129454243881) (lf 62129454243881)) (lf 3391803)) (node (node (lf 1315106070263595012) (lf 6420241649148895789096) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 61028331806791) (lf 1099000914021089292) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731837136) (lf 1062940778773151782) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3342691))) (node (node (node (lf 13624369291) (lf 837764099630121004) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 7084387488397454164012) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510330671253) (lf 1004418179181199434) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 15838576744) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 1116985074618007568) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67623924949035) (lf 954868679756480564) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585317652275527712) (lf 936849882931986440) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3211529) (lf 1098989367538155594) (lf 3211529) (lf 3211529))) (node (node (lf 14832345243) (lf 7822194192156302082076) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 1117009263874179148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 108861583835156) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 8486322024707362447522) (lf 7822203205952626606120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297806) (lf 1004418176765280294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 936842187961401386) (lf 16309182643) (lf 16309182643)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 864783491727261736) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 12819185706) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528306045013) (lf 111062620389426) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 42332338626571) (lf 981879287706239020) (lf 42332338626571) (lf 42332338626571)) (node (lf 837769598262853778) (lf 8043645201829859950636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 1099000918181838922) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846332125) (lf 7453376416366379712562) (lf 16846332125) (lf 16846332125))) (node (node (lf 117108525670547) (lf 864785690750451728) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824091) (lf 113254932774964) (lf 12550824091) (lf 12550824091)) (node (lf 876647) (lf 111056580591624) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 114356189331536) (lf 3375377) (lf 3375377))) (node (node (lf 14832378013) (lf 783712100559470620) (lf 14832378013) (lf 14832378013)) (node (lf 1704132) (lf 1117024657037197388) (lf 1704132) (lf 1704132)) (node (lf 9224444023324234301610) (lf 9932963860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9150422822457658785832) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 1564760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 129754720993336) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 100066497495094) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 9150548925446248644652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1099008064269221996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 8707800049377184710706) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 116553870114832) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 864791189114060854) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 108861046964236) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 1099008059235991656) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 1116978477548339228) (lf 1269911) (lf 1269911)) (node (lf 44535388921925) (lf 105015306240008) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 9002902902068126203924) (lf 1957999) (lf 1957999)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 756694358065217564) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 9150539916047970631720) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933972369477) (lf 105015306682418) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926621122649) (lf 13288407110) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10035389081661512728588) (lf 113260637044812) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 864786791067549742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 828753594659684360) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 8707773031077955321912) (lf 2023615) (lf 2023615))) (node (node (lf 6107127827) (lf 136347495530512) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 927843783054819386) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7674728317161321299980) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 532513) (lf 981870486714155036) (lf 532513) (lf 532513)) (node (lf 59929625468997) (lf 134155384815624) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 120957419880486) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 94563100688428) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 1004413780866187334) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477880) (lf 120960372670546) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013756563) (lf 783718697226534928) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 9150666020136072118318) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839352759550854397980) (lf 16375513096) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3162371) (lf 1062957271447437380) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 7895963154052764991516) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 8855401031261475225664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860028456) (lf 1098955282677694476) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408193)) (node (node (lf 30239724199943) (lf 774711499985092648) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 1004413777510744084) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679219) (lf 111062083518506) (lf 7852679219) (lf 7852679219)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 963862685005807656) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965261) (lf 1062954526829281322) (lf 7583965261) (lf 7583965261)) (node (lf 112434528969722038816768052) (lf 120958225186866) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42333143965709) (lf 95668450983982) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 954857684640301100) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 115461539561554) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056413) (lf 891810589734125618) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 981879282806915088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 131948912148532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 120953259130888) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1098992666073170000) (lf 3522833) (lf 3522833))) (node (node (lf 14832345229) (lf 7600842270470639566876) (lf 14832345229) (lf 14832345229)) (node (lf 58829979639883) (lf 8855401042256591503444) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722466349) (lf 7453286327881157722132) (lf 62129722466349) (lf 62129722466349)) (lf 3244363))) (node (node (node (lf 106501) (lf 94568939094032) (lf 106501) (lf 106501)) (node (lf 10994736874783114616842) (lf 8043645199630836695080) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133605092925651) (lf 1564776) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 114362363281476) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 1080963977066709046) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 95662612316206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 9395339272) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 945853785262669874) (lf 974959) (lf 974959))) (node (node (lf 12416458901) (lf 954863182198259728) (lf 12416458901) (lf 12416458901)) (node (lf 1581247) (lf 9150449851752004452406) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 9395961868) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 1237135) (lf 7084387479601361141788) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 108864469516296) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 945837291514511380) (lf 7584210991) (lf 7584210991)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 89620667072540) (lf 13355835527) (lf 13355835527)) (node (lf 7315234859) (lf 8855419032465845207080) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045651) (lf 1099000916571226162) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024345) (lf 13556711498) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1543675923) (lf 1080977171206242382) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 927837185985052718) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 11408850952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 8707854095871248138296) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 981901273039798288) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 927847081589702720) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707745985290935238668) (lf 16040911047) (lf 16040911047)) (lf 3391797)) (node (node (lf 1400995) (lf 9150512887853136592924) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 14966423564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577380161132323209296) (lf 801732000116785190) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3473761))) (node (node (node (lf 9597722763) (lf 954855490918711336) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 1080958476085526572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 122608834773062) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255332411) (lf 14764703832) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004465171) (lf 864783491727163408) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 1116992771199516724) (lf 12953526441) (lf 12953526441)) (node (lf 121510666338460) (lf 936846584397053960) (lf 121510666338460) (lf 121510666338460)) (node (lf 3260675) (lf 945864779305205830) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875817996) (lf 6420241642551826022428) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 963883575726948428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960523) (lf 747678908983590932) (lf 7449960523) (lf 7449960523)) (lf 3522881)) (node (node (lf 96218610196615) (lf 8043555127638289121320) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858267791) (lf 1062972117538930708) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 11409358890) (lf 16846332147) (lf 16846332147)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 7084369471799921393704) (lf 7046766601) (lf 7046766601)) (node (lf 16174948559) (lf 12819300408) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320661) (lf 107764488110136) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 81000834017453136196747268) (lf 981880387217866798) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 1116987273641558060) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 122610311200856) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248919773) (lf 909824987169898546) (lf 17248919773) (lf 17248919773))) (node (node (lf 5838659591) (lf 864786790262095888) (lf 5838659591) (lf 5838659591)) (node (lf 1581243) (lf 1117005965339246644) (lf 1581243) (lf 1581243)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 9003002015344788996178) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 9150368772665060474908) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 8117369114535909539860) (lf 16175177963) (lf 16175177963)) (lf 3391821))) (node (node (node (lf 565253) (lf 102265520603152) (lf 565253) (lf 565253)) (node (lf 129204361732267) (lf 954855485617045544) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361377491) (lf 16376389748) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 13154189380) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 927843788759089210) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 819750794793762862) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 9932275720) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 1098976173398622258) (lf 2105583) (lf 2105583))) (node (node (lf 12349259924) (lf 954868679756480528) (lf 12349259924) (lf 12349259924)) (node (lf 1581121) (lf 8043735279319965663286) (lf 1581121) (lf 1581121)) (node (lf 958565) (lf 134149814779916) (lf 958565) (lf 958565)) (lf 3326245)) (node (node (lf 1826959) (lf 7822284264148849655836) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 12818513928) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 81370840498196) (lf 16175194319) (lf 16175194319)) (lf 3490135))) (node (node (node (lf 891803995751956615) (lf 85767007789084) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15906218155) (lf 6862972516317008347180) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158293) (lf 1004411581708681284) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 134153975529546) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 774704900767711248) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 1080959575597350958) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 13288128520) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 8117477227315245695044) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 6346436651858344083484) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1080969471202000960) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 909804097522712588) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 1315106070263595048) (lf 9150539909450900865052) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 100344827939109294114897932) (lf 1004418175020449804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011731837136) (lf 909818391173873702) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3162467))) (node (node (node (lf 11476787339) (lf 783720904101576748) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1098987173548294214) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 14764802140) (lf 2056427) (lf 2056427))) (node (node (lf 10182836931262867980292) (lf 963862685005709328) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780456) (lf 1116994970222805044) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241853521) (lf 97863514603528) (lf 6241853521) (lf 6241853521)) (node (lf 3326211) (lf 8117504252211544850506) (lf 3326211) (lf 3326211))) (node (node (lf 10537361557) (lf 7084324429206577840156) (lf 10537361557) (lf 10537361557)) (node (lf 13893165191) (lf 963886874261880908) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 97866467393556) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 100617059360903) (lf 7084333443002902364200) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 1004400584578973734) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 8117369126630537445418) (lf 16577880243) (lf 16577880243)) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1384614) (lf 9150404808059149271080) (lf 1384614) (lf 1384614)) (node (lf 63228026216531) (lf 14966931530) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205973) (lf 115461069619256) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 94567463469188) (lf 105564055535668) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852171285) (lf 8043735273822407524396) (lf 7852171285) (lf 7852171285)) (node (lf 135804116164759) (lf 134155384815704) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007277) (lf 7748569357542543196210) (lf 2007277) (lf 2007277))) (node (node (lf 1499287) (lf 1116988373152940048) (lf 1499287) (lf 1499287)) (node (lf 1581229) (lf 1117009263874179124) (lf 1581229) (lf 1581229)) (node (lf 1925283) (lf 7674611223571009454092) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 1098999263142838360) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 954848888547082268) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 122606686879752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057823917) (lf 882786896731209748) (lf 132507057823917) (lf 132507057823917)) (lf 3408207))) (node (node (node (lf 107762072780933) (lf 116559171977232) (lf 107762072780933) (lf 107762072780933)) (node (lf 129205167022219) (lf 1116985074618302504) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206032956583854226) (lf 945860937054306354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 114362497499206) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 105558217089088) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 837765193303277614) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765561280206010400794) (lf 81369766199304) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056431) (lf 7453367412465659838520) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 113254932774928) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 7822284280641524072506) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 828739303156154380) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 4362346525) (lf 9150449837458353291292) (lf 4362346525) (lf 4362346525)) (node (lf 44535388872717) (lf 12818645000) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 101166210285606) (lf 16040911055) (lf 16040911055)) (lf 3473755))) (node (node (node (lf 1188972292462395396) (lf 774711499381112872) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 8855220876281263800364) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 122608700555332) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754200477940) (lf 13959495760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 85767007469584) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 8043735274921919152174) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398294557) (lf 720904) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105537) (lf 8707800059272789360708) (lf 2105537) (lf 2105537))) (node (node (lf 1286173) (lf 7084306414808068325404) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 7896161332227578953792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 936825695286984716) (lf 66528037642281) (lf 66528037642281)) (lf 3440955)) (node (node (lf 1368103) (lf 774711498374479912) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551622) (lf 12819005460) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140753663541456) (lf 97867943788586) (lf 140753663541456) (lf 140753663541456)) (lf 3178857))) (node (node (node (lf 13624500363) (lf 864785697394393132) (lf 13624500363) (lf 13624500363)) (node (lf 11289668611578937106450) (lf 7822257251347178405932) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 134705007206549) (lf 122609103208522) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 16375513192) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371454885892) (lf 783720896249823248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11584834533905444192282) (lf 963875879145439284) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585337443753328672) (lf 101160975794184) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293449) (lf 8707854105766852788298) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 7895981168451274506268) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382981) (lf 981902372551442508) (lf 14027382981) (lf 14027382981)) (node (lf 16040943787) (lf 111060607123476) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 8043564134837543878696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125265038) (lf 122606687289382) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 8707800044979138199594) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p30745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4845778b210c560ac2842c0e1021d1c9e393819aa107038406d901d1fe54036806835c8e2f1f1c38b80fca103048409947b78fa61eda3a9c8130ea541fe02681b89ecb3d94140507d8b72176283dc11f05ee04da83cc1c9026541de307907586ba41ce3bd8808a0e30344824506fa01e2022836c04d20be07fa835c53d06cd41a62cb859d0a45419e0ac8f7ca0cb01541c150638d9a09ac0dc506180aa155c1be505f816e02cc010435d868e0d7282ec3330c66047c1634fed8db213fa770c40f1fd9367e6cf844908c6117c6ce4d9f9dc2115c2298d9e9dc336bc2358ee0887b0d5421e505b8242411a82cc1bf028205b282bc1c10faa05b4391c7710e4541060e39040a0ab0524338841d0981414e2da85b30a454146199811f0585413e3e6881190262042826c1c109c613fa825c6b50d7a1a92824c347006a03f4806835c887b17f421e504789e618e41bc84a8a08b38ec6c584551cd910f6075843ca0870e0c1c383e706f9410636c84ff1f860cf281fc3530b0a148a81ec1a5036604c281dc0e1087d40e627884f3087140de2aa85510d9940d61aa80e108793ee636e8fb8a0670d5421e50318a8a0124817c563205b017c815c7e70dff1f1c37f47dd823e0b223c5c0ad065616bc36a84151f92173c3a1c78b0e8517a605682628a97152c2f482a90a1a07ac37c87dca053161403f824684e70cd413950278a56158a812c26f204717042de8522896b123c25a502180ce08c26aac38707060fb41be473f84a21cfa6a2cd451aaa352c1d88d689aab35146aa83af1a9d3566295835c9aab0ed46a2cd591aaa0f1c6a2501f8d7a1acc333501d8242129a80dc3b707663ba280cc0312029405e0ce81a702654056298835e8e7f0f2c298856d068e019c01882310e7e0d7a3bdc7c70ef5404e0ce81a7027140460698033053e115c7c28f8ca01f1f1c38b500d8efa1c663b18718965f155c597500b81ea05b2804c4b309fd401e2d7832d015a0982799c6d5082a140204cc0991e66013401050059ec61cb2801c5e708c6034407e828120031d343894fff9fb21b6c3664ffd86a213d4279837c9ff7118c07e4eed80da08ba3a6c8190e9904ee29b85331dd904de09b819f02753fe60758440855f0cac1574ff78dfa1dd219fc327067d3fd6015835a9fe70d4402780bb06f93c1676d83c71e093fc603a839e9fdf05440a6839e9fdb1054204893e9fd70c9c36a8fc11f923fa63b28fe790461d0a7f2c2091ad93f8e280816b1fc31f2c38ec81f0e393f7e0e58fdd824204e27edc6d50b5a0f942e7878b0f393f6633b86750a453f5e26e8a929fab370c1048cda814b15f42e240a18142003c05241ff839a07fa7e9c07507412cbe0e68b2e9fa339841d88e4c868b0cbc1a24fcf832e031a7e6c14309853f2e2d785ce9f9316bc0f0826287fb13d405d83fc9dbf19f421984d09a8f351c76f83c91ac1351e1e383cd1a8d3b766ae8f0b07963b727e3c1c7067e3f162808fc38eda1f463e987d09f830cac16a833f838e0cfa7dfc11f03960b9409c4fbd8ce205241804fbb86621a047dcc5b30d993ede2fe80eb05153ed62f685230c5e188a7d0c50d1f4216527d9c52d03b53ec62a6804b06e53ebe0ec8fad80ba206e39786fd90361bf27d5c41b090519a633d86cc8ccb19a435a86649f53063c0514fa78dba1a927d2c7ef0e613e8e10b81d89f431fac40c87d69f3f00bc12981dc8e2b15ac2c946f18ef21bc438a80f89f3b026c0ba817f03713e6e18581b89f330d6c2ca8f938eee1fbe40687ee8e7f3e4c39f4f978de2201c3084f958c7a04ac1634f9390321dca7c8c5fb0d060a327c7c45701a603fa7c6c537053e07727c5c63d0256129a7c4c0ff1f0f1ccc3fa87149f0b1ccc378871501f93e0e2db85dc9f0306840cf82730d860b227bfc5b904e53df633c84d09ef701cc04d4f7586a63dd27bcc12f0bc304b40dc45db8bb61adc2f04f778ad60ed42ca4f758b0a01fc1d04f738a0e15827b8c0031ed9036e06e80db03711286250863e9ecb1d3440c88028e733d9439c43fd8b860ff2138c33504e13dbe27a85c308013cce0ba817f013206e406d81cd013a00840ba817f1e653cf60e88f3c9bcb37a41bf8de49edb179c140473d89ea0ff237cc6f90e793dae39d87878f8e1e1a7b4c6b10b9e20843c5c8230fed1dfe40c878a8dd31ba43bf4f678efe3d9640c87de8f331ff43cc4793869e1e4a7b1c8190e7d3d863c0878c9eab15b47aa4f5f876a38d27aec12103713d6e3ef88031eb11eae37887aa8fc315141b846ed8dda1f827acc5630a1218323c0c6ed0f013d5e3248d369eab1fac2ca46f58dea1d027a9c78b10321faa3c9c53f09020d9a136c33504d91bd637a87929ea3206439c4f4f8a8e158a7a6c0cb1e971f3c385c7fd0e153d2609281290041048e093812300413d1e08e811b00413d1633c815109a13d0e05680c8965f0154100433d864e0cf250fc0df0515285e50b82dd059e0b6c50f4a17942e2cbc1688a32942f0b4c16f8a169e8334741298df09e7f094c69b4f3d81be17cc1454f3b8392047c09c4ec79e763b1c1e58ebe9e770ee41d98ec29e73073428c828504053cde35d86b91e6b0134799c05103713cc6174811f026d3cbe01d83669e5b00e40874f2b888e11646d84f29805200cc0178caa9ac7358c6b283c91e39358e1e583c71ac5) (ReplayFast.packedGroup 6 0x24aa856c6710716130a843cfc706322bdc18f8b05134e42b436c89a7028206fc28087cb0e3a421a87bc40f162143d605883e4a10f421c0b750f3a15e2c42878c6e5218b072c86250bd838210540468f33217a1f3c0cb870b018d43be2cf8522a1db06840d78130a1d718ac08c8498a1d3105485b50e7823e0b1a859c5ad2165439605690e0a1c700e404e50e1867a430406350dd8b5e437286fc23304e1437686390db90021732862c2ef0689347e0ad84d2963f094c68f4aef829219c41814a1582de424c063471fa0862854588871f134e0c845828327038e42dc85f84d709b613843b4876d16462c7c3a9870d02a207240858191010624ac065821304122bbc099471fa0860704272871f216e2c1238fc4e50382410c862831f062e29c457b8093028205bc38d871f0e3a1d6c38587cb0a021a9c181822704522ad42dc8271014e031c49550d9834206bc0994fcf9f9e05ba86bd0c1067943560a884d2a1a740a458b8ab5017609c27dcc2710eb63ee2868cfa50b2942f60e090bca19f07240858190a19b056c34184d2a1970dd41ff85d18d8612a22e5c5d10d52172a864c1c10a01431e0df90c2a18b2c445928a150daa103c85789a706420c8c5828a71064e071c85f858f216e1da43b584db0ea61fd459185cd0ba213c40a885ad0b5e08541058b17156a0cd405d81c915de06e2857c1c109ca140485b87cb160a1c7485750c38dae0cf2860c70d0ed942fe36c833ca17b3ccc85dcfe102dd42e60768132a16f1b647e2833ca16b047c09a50b3815e0f8a858c7f50b9d42be18f831714e22bdc049814102dd42b62728b10a15701d405150a9877a3492853c16f1fc21402852c67909a520063b78800a147427428150a18b5a173a84fc501213b1f443ff509b8f3a1c1a84cc5b904e1425e2e18270a08b16c41314d9f9b3e411284ac0c9202b40542e750938e161c7a848c7ab0ef1423e0858132a1073ccc836cf4b0191418e0578b16a0873f1c495473f9c4e378470b873f1a4540963798724a037072c1a24f4d882a3d3479947d783361f5a80cc0c70b9a40563878800a01314d483b4ffb86ea12a27fac0af01913f8e2db85de9fb702445884fc788222c427e0c5b904dd3ee611383029f3b03ac2fe828c9f33003400b810e9f1b0cd48414099807202627c0c33520c53d6e01c8f9c86a70d4c8214f59868e3e627a1c5291eb11f7619987dc9ddb0cd48124edd83823f8a6acc5291eb5351e0e6906c9053009c7fd48278da24022412c3271f8d208e6a38edc904310247ed481f8772406a40ec3cb203120660158d58902719dc7dc45e9865a17a2406c3472029201e1a38ff48ffb15cc77647fb83463e023f0c3490fc11f4e0198f8c8f8f1b647e047a38c5e197a130c32d04c10e5e1a583968ee3070c7a1436d86920db21b9c34906e50ac619582b084c70cb4131439386960e4a156c32b05590cee193833a86730c9c19c435b868e0d6a1acc34706b10d7e1a3835e88530d34214436f86920dba1b8c34906e110961a68424884f0d34213476f8ee21dba3acc7710eb11d2e3b8874a8e1f1dc4387419b8fa6066a390c7d30e411e6e3e9879a8ec71f4c3d1470d8fa61c32005c76300151cde3b187368e0b1d8c38247018ec61c02379c7c70de51c0e3e387028f5b1f1c3d647f58ffa1fea3d0c7fd0f411d1e3fe87468f63204c3d8475190261d423dac8130f69036640f80d88f7b207c3de4797903e1e5a3aec81f0eb91d3e40f874e8e57208c39546f790461bda3ddc8230f751e76411879c8eb7208c3ad47db8fea201a3e2c7f50f891ee63fa87b88f1f20343c7472990321ca2373c8190dcd1e9e40c87a68d6320a435847d9904a1ac23ebc8270d611cae41086b08ce72074339450d8fb21432394c7d70a191c963ed850c83371cac0cd47118e52066a37bc7250335036638880d880171bdc00546f38de6002a377c6ef00151bae375800a8dcf1b9c005508d807a11f41b342ff86520bfa180c32906010c0e1948302872b0d2c1ca442b869a10aa795c4611e5541ae1a7906aa0cf13c48334fed838e3fb27bec4f11ef93cbe1a78f2ea03b13cc80e503f839e40fa81dc35520753cce0e28f32a1171b6419f4fef86a63fba7f8c3531fe13fe62fe8ff89f3f14cc7cf4f9183a23e427dec3291f793f4e1a98fd29f630d247d84edf89e23b7a7bfc3351efd3d162758f4484df0cd41374275866a09d2200c4f5080109060e78240848b073c1224243839e090a844c3531e5d133627884cc86cf0d3c1b343a586a60e921cfc353073d0e761a9839c943f074450f43fb89ea0fea1fcc4f507f10ffe27a83fe858b0ccc16242c986660b22165c333059510e61aa843886270cc41894201839a08020fec1cd03f9080e0e68202848f073c123428783a20a1a145c1d1051511061aa844088770d5421d41fb839a07ea255c4f3095512a627984a8894f13cc25342c386660b0a163c333058d0a3e0e8828e85130744144428d83a20a32124c1cf04910df61a8837c87430d4c1d043a386a60e8a21fc355087d128e27984a2894b13cc25244d589e21352268c4f109a1133e27884ce89a713c4269506186a2418282ec2ed20b940e61aa9038a053073c8144f8b89e63e2a7dbc1d11f6d3e561998f948f2700f43c95087811e2c42800c5b90bbd2c860688281200203fa577c111023e)) (q (ReplayFast.packedGroup 6 0x1eac3c24c9d8a5a310e8798fb2976f1b1c8f981b106621aec0d18333065e04e4099879308ee197c8ae82f7040a48246218bbf240e2eda621c0492416326464e8c43052a00a4902520b8052012402f86fd0e5e482c6528c470a6e0a540ed520b8092017c37d86e90a8a47fc1b9848f1925482635d86c70cbe48246365207978a481c5d3520998e630ec63b92078c920a5438f52059f66480e40d805ea403206c0ec51ff8a52192481851fd8162066a8e3c0d10526471a8fdc5e723bd47e63d68734a3ef1b9c37d805e987f12348198c3ea3eb1bcc39a51f386660cd48f8c55700aa080a8f7c0330532471a8f6c517002a080a8f5c53303ba3e947bb51e9802a02728f3d12102d9479603487350e06025a8f1c3e71ee9478603685730729477e32484630c1d477629f847b1e5d476e198833323b303ac2fe828e8b231fbc2c851c986620cd48e451d786620cd459151d581fa41bc30751d38be60a228e8c705012d473e0338096a39b062c79651cb8c921c7a8e4c0730481471e07e8f871f6547162a291c380920dca8dec0332379470635d86c70ccd46fe2f580d7085146f67c281daa377077430791b98fb61cca8dbd1ab05ed46d62f3860ea367283416a8afca36306c40d18138a35f17c481d51ad8362068c09951ab8d761b1c32f51a98b5e17328d3c6d721c3070c87051a5a1fa07628d1c1cf039a09ba8d0c6e10bb144062fd9100a33f18a413c82d30559452e010905f2295467601981d4a337023c0de816ea33309c4139823703e2148a881c0b1220514363d5850ca32f40748cac6b50d8617628c9c05f1036076a8c8c15b0d0613428c7c6db0c3a198a860d0c10675463631d82ca9e6f1adc79b8272a23f0714205911ea31318ac08c82b085e30bc48c447d98eba1f628c5c53906b946263718344a30f334c10b8e24a17707040a184dd217613fa793c2531a653b4e1298d229da33b4c768864d1e4d3b4e32486511da546160498d34a143157c8504f3f9ce6094c6974eff9e7e3a0276bc6270cad03a66a2881f1dae0f2c77f40e581d203940dc51839df635941d98ee69ac7358c772494d882210144a6414f8662053c0dc512b817216dc8955137848a16ec89b51818b8602ec1ff5073a0e618328acc11922b12bbe1148aeea2ff0c0c8bf833ca17f08a43388149217e0c0c8bfc75d0ecd2e1e5c38954a2fb15ec122517b9fd209828bcc1c7217d2e1e36e8403170e251c2058fe316e92e1e201840508223f8c4a64955970e25542078946970f104420a8b8692630b3c49851778902188a8bac1c3200e1b5c7f387650675137e0a184df2015453e338914ea2271cac8894fcf837a1c343908fcea2e73d2c063511b8daa071488d5171823218ac0cd8757055d07de05b81f704e545be082810d00411c4638880c6a2db10b42535165a2ca0554143516b808e07aa8adc5c322b545a613681af059545967db91650511459e14a8ce6a2cb17ec26851638f421f3a161c2c30c6e0a328b0c2791f79457e13c830086530464194515d81be0a1a3acc12b09510ca6194862b04f20abc3ac86b0a2b702ec139514f8452401c8a78302a2b318ac157515787fa40a484b515582b2134a84dd09b0191454e1718345228f1ad435b9146a2a31c843b0514f8eba1d127bdc0391ef5453601c809aa29708d4138514982423fea8a2c1ed04de09b43619144a28f07b41399145835e0b228a1c42d1f1545060a28300a27f08cc84bc0bb212d44f63768774a277077c1115139807641aa89bc5850e7944d62d080a0a2670ddc1fd51318e3a05ba7e8cfd11c5d44be288851d0c45347e12282410b0a347a896c7b50f9944ae1bb83fea25319dc12351279e963d72892c7bd0f95448e19e816f22431c843b6511f815e031a88ed0fd06b9446e2d680af203144662fb863ea22f052c0a68020a22b048425447118e161c423cfc7bd0f3d444e3fb85cca223042c09a510f86d20e0a3f9c5af015a1e943ce870f0e961fdc3f950f78b5e02b43e487cf1fce1c2c3fa87f3a00e43dc06347058e0a1fca886cd311a4a0ebc694510b8f3a0f8a884c3b31c71441e31a86cca20b0e2c881c5b107c544062fb86cca1ff16c413050f784a21732879c56321a71bb439750b78eda42be3e88502a087410c1e483b71c59410e71a83b31ca13f6e05685af20313d7605680c6964b1f3c3fa870b0f923f9c05685af1f9617a410880c8964715ec1214b1789e63d7238fd0430e3d2c4637285de9257070c04890e08e3f1c7c4954b058212040c0104a7183da0b240d78f7e8e3f2c9458286d9038a1c7c1918a7116222c5c0578fdb21c12c4659186dd16223f8a831c22906052c460e28b25160a1b64591871f16220c8c5388091082e418c8704b2586421c7a591cb250e3e1b5487b832106360c8c5828a71038e430c85b876b09ae1fd4588858f09b6173459185a70b5a16bc33c815121a6134a851c10b026d421e0e390b69f8f428c2e64fb9885a407257bc6ed0fd92ad604690fa934f09b413985bd048d1c7e4958fc71256269c58884e521e62c948438a71011a06f4857871f216e1a9c0538197015e02b4582816f162e2ad418b871b0b6e3ee457b471fa1e62c9436e89a7210e29c404681bd0e3e031c385876b217e431458250f3934e105436a90f2a1fb1cdc3be50fb815a08a4063900721f33f9c3835087a10e) (ReplayFast.packedGroup 6 0x11243248b7c98b313cc27a85470a8a30048308c708f5730c43d592bd0f26316462e8c8518c1326e3bf834b19360e4a642c3b3006230c42959039191a01a41a584f309e213d46428b7716f22db41af841f08420e3c3b98c9b8dce1ca4020836b1935321681c8c8d088e325a62ecc590d8231742958c85257640e422c8c8aa57740e495d869f19213216226925698bb0edc81c86c109e2317425c925709c6271c34f832318c6094c5494c5998b21a7c6424c59a07231f46408c59089a0f24278825316f22a3c26e832313854af681c8083034a06b42788bed17ce06445f484b9257a274c2228beaa57b2f9c5f6903917d21b0427192568f571eac5f0521b8972486a95dc3cd00620d7c3bb87ef2575326e2a18ffd18e130e62f9881d81be0a323d5c4790902110c35c84f30d8a13c434f8c9b103a317c62e8c5918c212e440f856b16fe41c42588791170a1eac33382ed24363cf461c481d985a0d1c40e87770fde30c42938c1f2577094c7bb4c9b98621ae427986c509e232146508c9b1922318c1d984b90a5600c45bf835f09621dcc5c287a70cce0bb490d8f3d18954ae61598f3ca44f14e491352b78dd21e9c21484270a120e2c1b652b5809615341b84f8f8bca3e3a377c7ab0ddd4ace8278658a56313c40c784eea55f06cc0d292a5026541be289906ea55b06cc0d292ab8f2604ca954c99d09ba2c32953c53d21194a9623b927ca5470d7c87e9226a54313cc27884f5073e0e7400d851d08810e9627884f500fe16141d2529f8be60a3294ec4f109ea0e7c1ce800f0a220d9a94dc3e50d52140294cc7db0c194a5e1828324a52b00dc8d2835ea5270f241af50ff816243fa948c1b3034a04e2947d2830a014a3636c833f22f702c42d8917aa51706cc0d28132a5131b5c2d681c3081a4a1e858833aa50b1b5420a8f33250742742e747d98ce21f648b052818dae0cfa858d0b10ed548069008062a4ff0384220527d89e613c493d50398be240e293dc0e1087549e61aa8ff8a4ef0a7c0ed4bc997a641845e4527589e213d4939c5790739443612d80a0a087410c886527183960bcc1a2526f882e0ffa936d04f0cad49a637086668cd31b74334525b85d20b2292ac359227a1582107c651041e158a79cc2b31e720a2a8efc52923bd493e011926919ce495492d853708860a7c2f28717249d49ae02581e8a4d300f40698cb6a0e301a41db9070a4cf094c3e95265852a0a7c65c5263860a40a2930cf891f3d495692a925aa4bf1b0c2eb525da1e6109292bc41b09ae495a92dc03d196d495692a8ce6a4b319e42665257899a12e41db8b78a4ab115c2f28023053e14dc92a8f8fa4a23e3a92ac4570bca14dc14f861110161cdc3e980931611494e2bd85a4a4a3403c927c8090c21493628c8200a49715e41d052498c921832923c51703fd49162c283a2a487434c0ec524180d20ee404a523fa1a207625d3c56b0b922e9a91ecf8b051548ee3d388030c2148e62a2804906e132662a28c98a46f15b41289020a46b0acc100516b8a8e45aa919c5450ac548c62e48560a45f43cc213522d85660a2a7c2cf851f3d48ae09084a4a4530f2c1ad5227806e0772658c02f005232c2051c01b01454896848835ea447131481d52218036027a0f2c5370bce076c140874d0e59078e0f181e52049487e0df9122a43b03447c2521b81ae17ac21552198da6195c90bc33b102f1dbc40b52158dce1c4a909c015013d4846008801b0139482600d8286a40f1794308520386620ccc8ae51f98a3a0a228f6c25303b141c625c8394994f3e942c94c9980923262652c6e906e132661ed83708fc71e3c3f14c938a8a1582647c0970e0a3dda641cf6107251d063a08703239d31de0588fea98e717c48194bbf977e076a636c189014531a614d81da989b3e5c3c2408981121b9a61dc70118152e865d087e697e70cc41998335048647b412041a3834630ec5f94c49a3521d0c2f44c4788d641c261fc0330426464a61dd1f30705304e2f880e108f240ca607c333065e46da606d11d03b5162e2c587289817012402f4bc585120a1c28c8bc1802e080a5dfc7350ef60d6a5d7c04100bd06c60d8835a97430124906428f8092480a0ebc58500fe09220d8c77d0e02017a0d1cbf323e60cc419983350346143c29285110a2614fc29e81fd040608140208015002e092414781d706c206c463b8ca5189a329c60983490a8a00a42b6824f03b21cb4374872906e617ac2469033192506c61988333051e0cd412481b11876311c6058c4906921514014856d049e076439686e90e520dcc2f28c3e83630cc4199828f03621b1c5d084a920662ebc5df9207089231a25dfc64924112ebe2f38c73191e00a414a848f0892035c0ed91f908512e866368c990692179c1988335049215145d786e90e522e843f08c0f07b215ac1d08c0c975f1cb401482951f652e862a2834917412e9e1d5859297431ba439487e10ae615b41ec83a11905075e5e28bc1175e2efc5d08ba70ada0d242a2824f0bce0a54394872d03ad483e90181d8a41b1bfc02f520b8ada1ca2904c0292061481e6398c3b18ee00a42f382950c92183c8dc8fb28347068c5f94c438a5a085414c8c42a15f15cc1c9506f80220d9a5dbd0af0ead068e0d881a3026600f45db83669053034414b91fb20de20a28fdc529052e47ea902c42921e7))) (q (q (ReplayFast.packedGroup 6 0x1b6489148258db2209263cc0af081a16b41f244cb80fa132c1d14c75806e4a8a638c073048d31be35b86bf0d4931b636d865e98d71b8c9384c6789b63cca632c5ad250931860a1816e98bb12b482a912509f905b60e0816c82df07040b74c598da23b5a62bc033053e3e3a1c6c6e90e520e3491c4c5589e613c427284dd16fd276627984f1138a136c4ec4c03a55a300a629c4812515312e24791be988b03441499048948712c45214c418be648b261fc0331f12076a61ec6d1217530465c4840b12a130368d98aea9807443c5d8450d8a1a10a25fdc0d10bce3d948fd4bf78fa62fd680287fc979348e43c38734976313cc27a8c1d20c22fd25d7c0df021d273e29f8f2e8c9f085c296829923de001c61f45438312453220fc5470a8a2e7c10b864f0a8a151c20f8bf70526150c2a3854518062fec282816525162f240148bae883f06cc0d281390366069485c85450a8e14142a1816525162f24014841f139e3cf41598bfb175f2ebc39a81d9049630325d7c5430dfe2eba20fc0290a8e151420f8bb10a0a14242a186491822076494c87329823092c6084bf789e613d45fb464f8a8a151c327856e986b085c0ed4c05a372076a327c5470a8a193c60289ce8c9f4ab43274bfd806603f2327c64f176215142a3850517de085c5cf4bb18a8a151c2218c35139e40e45fe8bb1088e193a61ac5450a8e112422d8bb118b20f6c9454bfd888615142a390391762112c222816518b247745e44bf7987a41845fb4bb189e613d45fe906118d52ebe5d78ffc973f13cc27a8bb120c22e7a602c6010a8a151c35c86c518093046945816517923074606c0391ffa00546364c058cbe472c2b74c0389e613d4830854518392f2627984f51791300612c8bff80e6027a5fcc2b3060a45725f7c03718192fb6039824497cf082c5fa4be18e021e225dec04723252e6610b8ba4972f0acc1444b93838a3d32322c527241511c61458312884311c481c441f8a8e15142b743a5a27a409a1b5c025206105960b28c3117262e641b58bef083e0e949508c90883f13cc27a85470a8a19121d2c421074a2e5c29684f109ea107c2b4839c88430e945cb802f0e5a1eac5e1441f869a3d8c39490210bd6179417c8c4b187232a21b5cbe1173215b40338165074a2e4c5cb802f186214b4041825d09e213d4950839f073a309400a85170a223ff460e854506d60f341e58c2d211a306a1b5c34d09e613c427a8a93151a2a44210836b083e40925ccc165074a30225cbc253049a30425c9d27502c92e2e2788b8a82cb0594351802f186214b460f8c3504a62e4c1dc856b21a12e4e3d58ba4971b11fc61b4b8b831a13ba0f4c547008e08440f447ab8a5a3e8a377c52d03b1191663a90611805114e2bd824687b711cc93e435f838e1b6419d8fc31fd9059604181a5035a1eac0b28bed17ce06441db8bf118621ae43628beb0cbe19244eb864482cb1eac1af84530dde05941db92a50d721b14278865f07b62e2c5c684b9088a2e4a5c6cc9508b62df25c5c6450216275e26e89ca8c8b13c45c243db876e13c464584b9170905961af87ab08a61bbc1db92a5186213c44eb8b8b171a19243228c8b097205941ed8b990a050f6e27884f516e20f6c5cb8c6e97331f543b784f102ca0b345dc833b16aa0bbc10b8a3a82cb059408589c6972f13c41bf8bb91912030c4a14b8d993e325425c84f309e212c45bf4b8b89e613c45c58c9f192a11145c64b8b98621b043248c8b089e495a4ebc9d70c96192462949d7993e194462a46ef9862321c4eb86ef0c9231fa4ebc6b90d8a197a377cc7f254a31f437784f309e20dfc633848f172e136c5c046ef98fe13dc63d464f89e613d42a3854517f2418462b450b8696486c06b86ee88a71eac229850a8c8712f425d87d68a1730c427984f5175a00942858bf920c20e0a285cc5f18ca1924294854718b9114e36287ab0d72197c1af8c310a16114c3248c2888a72e2c229456f89e613d45ff906118dd142e618850b0a8e15144e7450b9862327c018852b177a4a4c3b9877f190e142c3ba86ed0efa1c041a386c50d72197c229864f0c8630044eb85190ade2f1c10b8c0a8adf2e647a88c31139e31e439485730ade15c4358874b1ffa01045e382110ac2017480381e89803327c27984f1090632545c6c4b909622e325dec46508b2327a5c5c0310a5614242a38545139e11948399292939f13cc27a8c0520c231e2229c3c9006214ac1a384f108a6321c64f845925261dcc3bf850b171649f43948b8509ea0e3c26e810b139d2e2e2788483192a12e45c949d789e613c493f450b89e613c428585e320e249fc64a4453806214ac278846525261de43ed845309062e4c26e860d13ae178c2f385e506362074620445388ca14ac27984f101c211042f1860c86bf1eac61884f309e23204651852906be110c2298b8b18c22ef464683551ff2311464b85e70c920a5483b4bbd99021eac1af84531f562e2e6188ca30a521ae436292a5191a197c64b864918b213cc27a8b8b091e31c48308c01177a31760238211205d2e2e27984f109ea2e5c5c5838b17010d7e1af8453804a2ef21afcca324fa32342f28c310a5232040348c5d190a318422983b309e613c427a8b7716f22db41af8421071e326c3b94c85807a41aa62ed27d191a32841dc8ca318621ae4362865f192e) (ReplayFast.packedGroup 6 0x4dce3a88c86a6234c2c98853618da212c48fe8c58a19f069c0d780811e8d429e2be83e907393bf636586c90afe09249b0807703713b6627486a49a8b03b409b481f82a2433a0f5c1c503d51d566b383b91df903a66a280e9103e0f341e48ed883d7023c27290a68097012c0f547478e8e1d5276bc8171dad4dc60e38502a6db168c2915359a6da24ea83fc6cb0d924d6483f82029f8b1b647e25163a2c6140292bc6d10c4e12c492b52cb86ea1d62498c0eb087d248649092cb1279248649882dd05ae2482498c9310e3d4dbe20a841116ad4db62078934a6131b0c9848c80a6d7038424153698026007404e536788320e029b2c37700ad47a600691e8a6c74844146531f8d7e1adc98f52bf8d961b2436182cb03724afc763c6cb0d92038c763536180f64d5a9afc4dd16a94d762a7837ca6b717cc1454faf80523eba9acc05126854d5e2bf82488ecf1d3c3b35355839e09726aacd550a9e0e0a9a9c62118dd44860df932f224205a29a1c6cb0d7e1b2435b9342a6a315f41d0534f80e201bc0dc5027a04e4d3c47952e38d961b24133826925c53e6e36586c9266e42b47cd534f880a23c29a6c00d001e02f29a5c0e7060e0a1a9a4c57f04894d1e13c9158a68b139451b52e780f606e284ed09d25cd4d0e81b8202a4db12cc9365341851a0b2a99fc57d1fa54cf60d48312a677073c0e888c3258622ca99cc11105954cde2bf8242a66b139476e5169859a086a2dec1cf039a07448b443558b7a1704361835522a6408c0e682caa66707848c453318ec61db2997c1bf06754cb621b901ca65710dc2ff5329838a102c281532785ba0d7a992c5190a3a1712882c40522094c8e534840514cd4c862728a94a0170504805531f8c321a9298ec4e514cd0b160e681d105892fb62bf8beca6373e747c553198aea1692984c375261132062df8c80a62f07bc02b531585ea4a4a989d16307bd4c46291835506a2128a8a9c1d106aa17f429142e385c6454c0f687faa61f0b744ef530d8be2188a985c42f20394c2621784a2a60f10bc7c5530585d2080a981c0bd03714c060e088dca4db1b4430584e124d93f160e38fc4a5ff0f346a446fd89521bf425150ad80ee09123cfd0ad0f3e4412936d26d09f54bf627590d4a5f70c1412152f98c521f6297bc6d10a054bd600d801701794bce09582ca9a1b0ee468650278822409a978c119092d1f6619587d8a0af415c28052ef882a4bba173c2e70cc14bbe204890aa5db1b4452846fd824a10fa375c05d0dfa1baa975c4d3099a05548194fc589ca3f1484552e98daa140a973c6d509f54b963a982b0a5c7269c0dc52e18a8a3272763c0e7037134f67638d431a760ec469e4d099a2234241dc8cb4a40300a4900415382b6054c21f4bf597ea07627d6c0290f5601247d642c982560b2296fc03703b54b7635b90c4998700dc66145918b221cc2935c54d24d54b6e0c78c6ea5b3072405052d79e0235ac1d98eeaa4cb039c95f4cf981ca10fa661d1a520713306660829319f105ce9328cc3052633ea0b8c171032605ca96ac03303b14b4e20d846ca5a3023c4f352cf88e64732966d0611fe609b258acb15081624a2965c92d05a6248a960d2c114814b260288200a58f01d404f52c59f3a0b2a961c15b06254b062028a3ca57b01540ff473980a24af20f4c54703d21ce42b0494b929610144a249a78352269c13652bf860e0a32949c6b70d86199a53dd06504011e1e9498a7b059e2a2a39dc73b0f0e3ec295ec2b904014aee1dc83e2a16f071c85b52ad8ee64a963748372934f0c2c03d89a6a5470c2c123529385a60b74539527f89da028285bc6d9216e422a93ec5c3083149c63258f24a4df063c050526181ca110292dc6b70d86197a92bd2b30a0548c60f690b8a42b18a432c520b88162a6a8fed04f0a05142e034850aa3f7485407f51ef81c60a2a8f6c3e91fa5311e14b8c46812f15ac7ac40098012025a7b6c0d11ed9472e13382428133073404c51c7805e49827c2c02f1f09452e8d1914aa333408c8cc4f598a623d62651c1c31945317626c8c5ca36714bc30651af8a4e48c20f2c29503c9464e01991c6989316bc624516b9e4e39f288dc40d2235437636b90dca1cb070c8725003852e400a89ec45f200931f60e28c7c98eb14e463a4c6189ba318261ac52d186944ae01791ec97f70a5c5fd4669866219a25d3c527174d448e19691fc9e6f02dc79b510581624412856c1492159443e0e18f5ca1d307148744fc9865a3f2281cc5392071369e3728344824f049c6d347ab80521eaa85dc21122d542e608f925a996316dc9374819806e32c21a3c347103141de23c91aea0e3105c8954f4589e23d1281cc03706b540be295880698af115c62b5027881628d2812c56d045d4086230835ca00b14d41ae4ff9898a0e8a7d5c9a704813e8e06d810e8eb318f43ac4f8f8a02458c1f24f898392423a7b2c6c30d7e17fc8294f4d834e067c0c84dad809e06e26d3c1f305910f86057840b07c1363672d8ca999be030c6974ca386723fa42f44ca181a230fa64dcc9b05260a7c7544c9b9b5a0a546c84c97992e0a541498da6992f363414f8e909923324475e829f1b31324614a82931b75323681b8f350401322e880828c991307341a885571fb131662588c58990f09e41504c818b76148a63ec0ad082a45cc7994c7b8382)) (q (ReplayFast.packedGroup 6 0x4b9aa2dc2e1211551662d792838daa485c20a9282a8af1b5490b841521ed2ad60de8ab49a9f0f0c1e08d4e9ad30ef46b45455839e376c44153d1839e4f42a29cf8b165d51463ac91ed0591513e37082eb0ccd513682985d8a89714cc653912a9ad30d5c41183bf077635a2a24c56d0b29511e24791c4980b14dc6029206a88b01cc2a15443881e5052a20c0d308ae1794215543f80760272a1ecf63045d50ee29682170f56434c91953738dca17623afd3730ebd3f0e90b8fc327051ef605687108f671ef43d954398c3e185c291542da0a6177a0acc159285950de0909078a86b05440e48190a43b19f4291839909a546768ce8033243950ce3188ffa902f205c32a54318be24072a17c03d06cd50b60aa8020a85719e426a467d8cfa19fc291414584b60512879d0f306dd50a603e83a2a84f1b742ee5425807601d404e48098aee15e426647ad8f5a2022a11c5170b49508637093e898d30854634414580720512a0fc29f186950762399222a15718c480e4145831242aa035cf6300d608c40a286e683e7005c0f98286a83715ac1ca5419804a0172896c72d2259505e3c486e90e6e44b63ef87ab0b1e324a24cd2e9225a1262a0ac6d50a01504e99b81d70e79504630a861b1901503e19986330d9950360ef8272a1df1664877540b80fe4912910c01124415026009801d013d3cd679a8202a80f501c480809311b5501e047809112e1501631c84a8a8070c3489453f78b723dfc9fb826ea803440414451bb8a6e46ea9ffc25501414ff673c8e51077234c22fcc5f90bea1b32255c6350d9a17e425553fba4963dd49fcc0b304e14fde0598246a2a309e48a853f585e6272a2f7c5ef0bda1b3276bc1c30da63b5c19d53f38cf60c4a822c0b120894fc62d881e10bd14fbe317862d0a454db62cd936ca3030da48c053ed8b5a10342e650c183864302095c63d02554fae17687dca7d318c432f50c1a182032237ec2f5043909ee13d82ae86f319e433a86bd18da187430d86fd06f23f629f3c4030bbd4f9630e8c6ca7bb168483e52178daa4f7262cc6d105ba485c62c53e3873610027e5c6db0d493f262af86cf015a3f2c3a18fc8a7c31b3c20a93dd0f9a1f3c40887f50ca64f7e35785cea7bb071420a8502a7b7185463643298c6212a2031c2cf06510186031800100c14f6673a8e7b08b238ea9ebc5530d994f5680b8190a7a70424081833520be06e40a68b04a7a3073413a53cf83864eb29e6c1c306794f2e2d785cd0e86098a9e1d0c1018d4e7601981db01ef3e1c07b539ba7864e749cd50d7a1ae032a9dad3b51c6a39ec2358d84a78b10348d344559c6a399c22a8d84a63733841da8cd8a58b1afc35985d8a3eb4c6c7ca412b82561d647c591ed258945fe35986bd0cbd436e35e868718d90cfe08f82ca832708a436b85af032609840ca819722fd064e3a28fe70eba1d9418181932185040687f91030ec61d2207dc6d721b60cfa001c101000603ea0ead1f503a94a3e36a81c1251d0d461a893c4a793138c26c89baa78f34cc1268deea043009c8104c578a6e315a85fc1c7217d4c2e2e9911ca1eb16c487a51cb8afe472a89ec02b227930d60148c34a25714cc89552fd8cf24bf295ec63526150b2631e82c8a3db155c95e4d558afa47b238bc0d30e2d2cd61a78d549433286459a93c716b12cd616a82e116694f1e16c8b26a70f4e1c97453c58a9e148a27fc6d109fd3e4e7c983589e83275c5c2464da6fa19343288e7e9bb74ec47a0824d1a69358658f8ddb049a35829e1d39b2783117c2308d8aa77f29dc0f08a5ca77b15f41ce53bb9ce2082c6e253b9936e13745b053b79cee39ec7378e0f17f63612960d1b90c252efe29c8037177d41d629a803508d641d43094d11a582103c68853b5a76a362c2328d7aa76b11a42338e3a9bff09345fb4ddb963e37fa664ccc9042e08246ed53b38aa207f284fc6d5213e1732913d2272705374e6e98cd2963f093c58f4a19947e28a416b8a18a763093c7a053af9cfa085c6724ddd904a2792688c409146933366668ddd04123442666c217041633322e2c54f07da17129d6d22721854eae85b89e4a44f20049bf50af80da42ba78bc44b08ba3c5a6d8c46308b611246d84d0fa0ce492a664ccc90416343a68dc2091a35447629e9318995b32b41058cb49a07489c29c80372239332e06984552091206e014805b10360772663c5371d01081e9d58cc7042a081c6654cc7998e340a9d5c2131ba7085c1048dd29dd714b429985391dd54ea62a881fea74f3a042358d88998f082c66353a5841632729d1c5370a7238ea9d0c5e70c214e7e6f5824f1ce54e7673a846b1b054e6e71d8e3308c635ea9ccd397198a338a9cbc217041237229cac21519c5028e00880a2998b085c1058cc4a72739841278de8a723337c10b8e7087e71b5494740a587e60292868c25321a124c62fe8930a71f094c695538d9bde093c73e538b87560ef47165389849e378a9c3c6d5250542c636b90b1218d4e1626e8b78a43f050490f443b81ca10ea0b6c14309ba05b29c1c6d706750ece6978e331c9e0ecc661c53919854e062728d30855b18a415641e581a207929bfc6d70b994df67108e710c9639d27e3c6d51f8d4dee0e386d90a064de67e19178a6ef1c840b453759002430a24ac62709290d3e1a8834f070545467de915109bd) (ReplayFast.packedGroup 6 0x35ce7318e5b08be38ba67dc631094d33de0a1912499eb070426e850084b315ec12c8c7099e3102c057929a99df0b645744ced838a4bda65cc6dd20f92f8e806800293a318f497947af9c2a0a4c6c543a5874a40ba3c2c4c512611d063a092368e33072c85a4645846e3bb2107c547041d0836023820c884701241a686e90dce108c8e24613a8a64182292d25d23891436225871889930ba48f8420d841a017a215c3a30182491a06cc58109920e8a060d40b212e0e7a05fc07907d60e7a043c3cb1c0610ac04383c507720f3405f8ea31b223a4c846847d0f2614942898ea91d4a488c74f836d1d4102fe2158087077202fc6c78e9b19da3a5c3c98e9d0c92094ca1d40bf8856021c2868d991972365429380bf0c26364a05fc42b009200942938087079a365c5f1834908361314a058d7304a6085c033856d1f5a44b4a0b86e7018202fc03591c5022a0364393450d88560da41dc83cd0f2600f42868ebb19ea3ae4759852f06da3ab423b80e106ce144c743450d8f2610ac1b4908d08fa143c29285110a26488c2868eaf19ee3ad475e802f0092123c22485e50c8a081410482131b9e3a1439c84a50f0a1bec0c68e9513a11e1637487a706de10941ec84b707391916017828f2255143621583490772151428687851d6e33cc74785e5042e01fc89686451be91e161b68cfb0c27085ca0b944686db123c2a28649089217941b6800706e64a643c2450d99e2094ca1d8eb10c923aaa043c087085733bc1bf8e0486db1794297848f0c9210a43d388030c19021e286808706da11bc221829f24ce1ccc3ed842b0c263aba215c52f0856184e29792068a1b021c1b6846f08f6110c75b8eb10e3233ea1b6c087078a0f34751836d1d7611d467a8eb30f5e3ab21b6c3cd19ea0f341b683b91d3201fc6fb8251010e110c744436d810e110c1e283b9079a0db4286861308de11d474c8ea31d7616146fb825106fe3a34744c0490a5e43ca309ccef1c1614347448e8b0092021c22183cd1d6611ec3098eb69d173a241bf8e8a9d13143404383cd1d121eba38cc0d3069a00b438c47af81a60d34221802d06fe3a4438cc049091e1ebc28483730f121c64380800b01f2021402d4e919d1a11ec7484e8981a6021c2218f848f5f034c0168049091e10a4a3987ae99df0f147044ceb869a0124247800b0f5e10a2286c3c519de021c1e6836d19ea11bc23d8569088633c467d8cf3069a034c29785e506fe33ac67b848f0a8a14321b6c087079a0db47448cf508de33c2744c36d010e3a242378e0a9d130f341dc83c506da51c404384431d323ab41d084751d120f9c2978e8d0092094c879c29f24ce206e40d8735011e403c001436d810e110c1e283b9079a034c1b68e991d460e8c1d084b707b20f9c67a8e8d1d66109e024848f084d0db6069808708860f141dc847b21e633bc1bf8cfb19e633b467b8ceb0bca0e842a2848f07b20db421450f3810e11ec22182532402404475e4427a1e6109a309c0d3069a00b414f92670113471c044872c86db0db43d4442b9d5619243094087878a0ee41e692c1010e0044066801b06ce144429f842b083651c47478e8908c63e1614f8f849d133a747fc8eba8857021c00883670a22006c96083b908563a24747ce8f1d693a26043801125820d9c29f80cd005a51b42258e88a8db03b49008c911f0910ae1e28ea11d3e3a942259200810f021c215946d258203b49008eaf01a63e143508c90a8e71c6438080f91d2b023c02d442ba8da10ac96083c5077240cca37848d1d2951b621592c1078a0f34759946d1d5a40cc2469472a8db3a8ca39848f06fe3a32043c42b07720f34a3a946d258200b41e28ea11d56094c1a680d31d6a0dfc3d58e8b00923eb439680870dcd51b674b946f1d653a1e2939033091a3a1ca37946c9d0f149c743547588564b0401683c507720f342258e8920661234a39946f1d2b3a4c299837f1d363a1e74a8e86a8e73a8c299837f1d7251b67468e95842e505c8e24e89878a3a7c129837f1d5e3a243d58217051d10ae96083c507720f3428e851306ce003ca36842b08c6112ca38837f1d2a0e8ca398eb9098a3aba74ace950be23a72a39c51d07420e8c1ec94730be2131475d54738a4e3a2410b9417247151c67518e931ff23a7aa36c3c507723ad47508e8f8a4e0dfc7458e97042e0e84a0b83d9247110ae2898367001e14742f192c1078a0ee41e6946d04a610ac7518e931ff23a7c80886a11d5110ae1bf8eb91d363a3c7fc83a10746012475783d9096e034c24790f3085551b696092018a4e00b412987ab042e1cd4900900f0dfe023c02f800701f14b0607683b9079a51b467b8cf328e24b021b6c78106d951c61e686a119e94b06299817319f63e7c32492c0a8db33d4676946d28ca0044679844b19e217c4a37c4c5087d51b667d846319e551ae0f68272a7d718cc9f5541389c6209286bc1c3011a435a892c1c109ba505489284c08483090405a94129f5b085c7d65469898a41da883c4f3220d519e20693ac85ff050417f51d58bca034c8ea415582aa10d4267546588f6065629f83668197163c9bf40c5818a0654065546388ba116c6c553c5815e4f12a30c4db0716518284dc0af213631e2a30c501224a130a7afc3b11ebd517e355830083d710440f5545d8b4e098267cc0bb0bf233e2973c24100ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1c661728718a033070c9c150158c5a4f6a7f4c07328e53f6e1a7825f054e417a7cdc1c120ad1936166864c9e2f15fc7cd4eb188c63c5a469c55120fd234605c9364919b425c966489d854e22741148878829305248a748ad882251da454c4130122163c80c48978daa3f6a441d1791fd2098a430c2a7065a07440e686d922f21db43b2819b10c21caa433c08f1105218e04888548e8716bc36a90070e86513a180c7651fce1db419680ad038617a4155819a845b0c04116830290c3189499c4835a2e614022a5c1d1039a3ac2116c22d0a95207e04194968faf007428f83a11196136c27288d325fa216a37ec55f0b9d0ca609083288b7b07349cc43138daa16b480a911e85fb092c00e81cf0026449217dc1cd0df90a9e153881f10c24c0c20c42a7903e0a9c44b87d708164c0c42242a7a182207c15381d1039a073c8d18fc104da20b436185a70d6e1afc42280a7035206bc2de8313218a073c41c81c705f620bc6f4824f27590bee41c8837106a071c1958323106620ac1678279028220948b884e309ba210441f916d10850a9e860881f03a207340e791a304da1b0c35f81a90b7a0c4c153886710ca0bf443142a7903e0a9c8d186c30b7a1adc17d90c51149190e25488ac85f7207c8d181cd039e0a9c17d81d10d7e09b40d483131166227c17ec2791c110bee96e91a2854f430440f8861039a073c17e864322f20bec8d1826d0d86169c05385bd054e22a2321c7d7260621cc05781c5039a073c8d1826d0d86169c35f81a9035e16f445791690db20c9c84588250eda135c3b183e507c60da41c484a909a62344469862b0232190a17ec81f05fa07440e681cf23463f0413686bf267a22f23ebc861039a073c7e088ce85fb2184843917905f622dc94388cd09ba0c6c42c42fb8eda1d8c63c82a986d20e12153c32b03a207340e786d7038638246f48dc305f60bf415382a90fad4c0e0e681cf1f81430640f81cd039e3f0486051fba7e60c92860c81f10c2430444b88450816233a860c1cd1fa9346e0a081ea995b02bc8604897903e218420a8896913343a48438897881220f2448c2e10abe187a447cd1b195922360e1930290c302ec2e193d0909b4d54a2a47b38f664152418c0d123f5145628f85150b4a073ca048dda903f223c430888d1062226484384d709ca138426d884d1122207c44b4831911e1044418537f8b5a10249bf4899a8120c8c9b48898a92f16249aa4899913216849aa54958b424da49aa489991320c8c426545f881e209244cc861111a2264a2f90e91061222e207887789ca421a430c6df03960d1444582ef10c2074c18f8876a8bf139444742afa8be0abaa3ec2d128f94a1e0ad9286a9270bcc7ef547b840a51eaa48c8fd096223daa47c61d22fd52360e384090b5a187aa45c18b291301d4871506b88f641aaa43c5d30baa17ba521c4b3148552162a3852d0416158a378c0350de1520e6c194631b0952061059192a023396473190111b0151fe20a840f12111bc6378835ca3770a548dd547d8ea64d1a943c1d1039e1a0c18951999a5238b41e58e548c3f1b5c9434617869e185c30f9198a8f708047ea4fdb838a10547ed54798dc241f2a3bc4e1104951d6370865ea8e70954a01441d8c561072a38c4e3201551b604880c6a8cf1b84330506d815e102c8369328a8af02341148d1c9daf182c16e8ed6836300ac0d844fb8da213eaa29ce791ebe3942893c411038a33b40489126883b1074978544f882a1732a0bc1c705ba4d82626c529189a1f829d8cde1049e389a999c1c528ad4c3e0e2906c9dc70b449994da19e5636842258ee2a60716b4a334d9d888a367297bc2f5026d4bce36b85cea3cf479c9e652df811e31f2960c2ed0c66198a94dc4b10e3d4a666f5824d1a5d4a560d686cca44b00dc29c83af244a486a8c1c53925bd354e29c92949a93460c6a98ed5077235227c8cf910999354e1d88d52994f00a42998ca703b1354e1e58d52a4e312243508484a4bb18cca275247811a34ba911c2952011482e29c81d89f87070c7e1404b8a9a012a900c0910189471e2c493b0a34b0c8c04f512d838a105484f51258136376a84ac6cf212943e638587cf0a014256057840d0b5a157c84a50938576080268dc2171a3531868498c60a0371b7c80d50f39c1e0a5473d500d9bbe093469050038dbe43127d6c08f17253e161148f6fa23e43e487f4ebd81763dba75dd29f1f3a039c7be4eb98a1e1464a264eb585da42d2759c9e5261e27ca0a7c1c9029d1a5e0e586e505ca0d12345c6970d161b32758c2e520a13abe0e084dd20ad274e26d84e509c2274a2bac5750aee1b32756d34f26053a3e29c8e8e9d57104c20388f29b7316e46e74d959b720a546ca4ea9a046148c2bd82709d4b251c25989409d4718cc8c74ea187fa184a74fd20b12213a768ad93511eea09ba74dc12519f53a6636d86669d2f17c421f4e9580ee01e42c34e938c2a186c2914e8f806e3a3a748c41112513a3e8d2835c9d1b49c47904e8ba2b63dd2744c335016601f40dc4e87a0063a92526c4b3095a2932742c5530c620df26cbc57b1b2d191628e86449bef12cc5a84df589622d4a1adc03506b5373e36e85de9b331ad436185de97fb033c5fe471788961c5a6cbc453048601dc1394bef8a722fba6c9ce5b1cbe19247314d918b6e4d726c7c6310ccd) (ReplayFast.packedGroup 6 0x11c01283cd0ada044629382110b2a48343f84001820204f43a281c5054e1b542d790b318f2058c88285cd0002427c7e384bb097a139a000c2a70c860e3c1c8834b015a0004799908318fa31943e480250092149c2a287bb0b2a3e843f5866d00d6108c2604001854e190c0e284dd097612f4000911f09261c2c3e792e880030d2c0e282a7015a1b542d7832d00025164974906d0a4e1f24592802500923f9c3ad872b0e8208b4131400186d21b5415385af065a07440e680010b9e3da43ff87f70c4a12448918fe702220aac13140018a4e15142de8f770fd61fc43f686e90e061bb48e78563000212c41b946438722071405686d50b5e401c7b787491fce1f4438687f70a0233d406491a90b9e00942938c8e8b9b04f40e281010daa171c15381cf266643dc28084bb097a124c04184e708322c7a273c369054e16bc19681d1039a31242e691130ffe1894248912302220aae15582cb0c85124e0e282a7015a1b542d7832d223e1c4438384931fce1cac2de826305561cea0b1c13d02021d1485981c5054e02b436a85af02c61d243ff900704c646a42e785470a4e1e3c3ca91e10eba1e443c6933321ee1f1437685010b7a139c25985628f2b0ed41dc8c7c8f1f0a9c2d78749200e42cc36a87ff2352173c293824f0eba1e2627292de8ebb51247a991e08e8b0a9c460831f06420c5c4428859156a22da0b1c1c5054e02b438680c702c6230418f8321110a023442c4163838a02b438680c701921b543e88501242e0cb48598c7900d20edc3a28493095a066c0b184e70f861dfca0d91e10e851d1605685af0e8a1fdc7f3900704c647847b08fb08e8b16bc8d485cf28363d848e2413d82021b54153883d027a20e4190831f062e20ac4178837106607040a0822921fe1d243e887210ec6448c9748cf5229e43d40888493108620fc1b48841060310b4252413d907a0a9c08085af113245e40e393ad0eda1d943b587631fce1fd488190ff21820e241da8527060220ac09e84dd106e4784114877f1ea91be628a882e828f0a9c05685af028d1ac66c582951aed051e9e7881f234d04f60af82a7003a073c0098319062e026c4178839238e4372080c101027a468c0a3831f063222ca0a3d08709ca0c6445a413d854e1ac40568101028e04f437c884910a61b6449588548df3071415386f90eba02347ae870b0ed645e4459867b26751be626e86f9210e21fa09ec1470d62040409e831710a104f60e282a70e8a1d740468f5d0e0e1c243ce871d062e22dc45d8f6f220622741c4813d09ca22d209ec67902de05c409e80f509a613a445c475d90fa4a1c44347458df20c5c43e46f9838a0a9c0468c611eb91ac60808147105620dc943884309ba0c5c8438838820304040a394950fad04063588147054e20ac41e882f03820504114810121fe0e243a487450fa21d8c891875d21ea418c353866b0ce21404281884309ae138c24984cd107e10b442046b1803a051c009809b0fae1ac415381cf10b2515c44246b185f20c9415386b110921be43a4904521e221740f087838a9621ea37cc70d10ce447a358c2a704523dbc0468862828f0c841538147107a20e48bc876d0ec6440c1c48301854e0c6c19192fd106e20bc85f8842828f1e5415380ad0db2051c19188851256231a0a3c2a70db243948bc876d0e1a1dc401287651fce1d8c843937b0b62440c87a90ff208a0edc03481470976216c37c414780920d2c8bc876f0eca1b640e282a7015a0cb435884911f621e243c1800b0f1e47840a384d90dee218418081111f1222aa3cac2a711820c6c19188b310fe08a408090ff07121d1497e875d15de230a37cc2a7039a440c87a90ff208a47843ca86f9272e012a42dd10321ea43fc9f891e118761e523ebc7d710b6233c153832106360c8c46288bd111245e4114917a8faf21144678f85118a1f5c8434f85854e0c7c18b8889117a02347c241d581a207529f7c29b0e3d36b60298daca1931b548644fcf811e3f3a9edc6190866120a9ebc08d21c14f4e88b8190a7a301fc2c28244a217031c354910b0e0d4ef60e490b49473138451c475f8ebe45829b8c0b900414db62078fc4a10710540e29082a6cb01d499ec03b013d4ce6000800701f94c5e35e847308f21a92984c47320694c0e256937a8e771cec02545678be211d481945658ace14142b2526b804e017a2a7c54f27ad1ece7b5926a883b1ecc20e4ea985b63f121a7c34f1d513a4e1a78e92a5e70d3c9b64eb9869e3ae2322c34f0c894b8e1a79438a43b0d3c90e467d869e19f296ec34f289905661a78158a59b0d3ca165117869e445a1bcc34f06f14a561a793eea44b0d3c9e9520b869e5042877c34f21dd433e1a790cea3770d3c9844c81869e32027b2c34f1ec9452e1a7914a960b0d3c582516f869e45ba811c34f2045351e1a78d46a0d30d3c8345053869e414a776c34f1dd902661a780989fff0d3c7ff4fb5869e3ed27ecc34f1fb1048e1a781229e8f0d3c7a34f49869e3d22010c34f0041148e1a78522855f1da43b287530eb60aba060cf7501824ef49fc51a386320c8c42851738066179c8dd517189624dea8b4c1ab2529453e0e09470a24b113491250c18b5e4bca6b4c4031ad13b6633c8ed898d314b4634427b822609ea05bc0b7262d3c5e9718f16a0ff00dc905505f8db24dc282bc5b928d5)) (q (ReplayFast.packedGroup 6 0x69484790f1071a1b240db84f1075227644e389b30f0616c44eb898d0962415c13989ab03be0b5c8c487570fa21edc82f83dd21d506b603185c7071a135c38381e9040a30c40d6841f0a5a15843f386ff0ef640e45d680291816017c0238bb083d313c41c681e90f1905961c684f10f221e340b281e983d213643a28a9283d32a3c0e98a3682cb0e343c883270e56135c0d683a502c906b636081b30d7206943e192ab0d490596193879109ae0e3427881ad0f1a06940f48165032240f4910831b0d3e0ba4143871082cb03b40b28189179d07a626b838d00c60c9c39587910f8a30c487882050b8e1b040d986b9034a1b143528c0303be42e43ca908b216e1db4752870d026603b4296818902ca2e6c88781e88f8b1b2435c93e68f8706940d69139190a06421d2c2050c820bd46188c511756107c1d24795871a13cc2788b5316aa2be45ac8b2706361b4431387d916791e46193878f83663e22395c321059a018c1c686c509e21cac3c6879109b22d4416e82cf16fa1e3c5984791859a1b142788b5505ba0b3c5c28b330f1f519c9f581df18051e3658684d916111cae16681b3034a4442193c74b00c60e34383878313960c9c39589b305ba1d02395c38d21e21d0416f8960864f1d2c1c6806312f20c9c4d990f109eb1d040e98960864f0c9c4ec838d0e0e1e0c4e586270da212c427889c70d921ae427a90b72116100c3b285d70e5649cc25d8c7e8f071b143c6474b80c60e3436284f102be137462a87070e962d543c18b850f1b1874a3a478389e212c458686c90d720b749f390b68e9713c41c684dd1526057c03190f10e821d160e98a3a80c70e34278928b01da018c0af83a90e0e1c3c28a84dd17061d2c5aa81650e891d2e36284f126f612c49f28b848e8b070436284f10e8a2e1425892e90f961c740b48141062e2d2a031c74b2516042c1c683210636018c1c684f309e213d426c8b7f17062dc45aa84092605018e27986c509e213d45478b7b16ee2de45b68b0916a22d240e986d50b5a19c485f8063146e2b449188b308e970e3426b86c509e20ea438389d913921c3c2d6874b13661d144e584b118511d2e36086b9038e4eb49bd858909621a9430e89ca8e8b0bcc8c74741871a13c4954473b853e3252388c71117e20a545f24711853e0a4c627470f8812272426e8b828e0f0e3427886f98df2138c9c246f9938e13644e1454b8a3a144c2d243a9871a13c427a8b7109ba27021c6c54b183e0ebc60d854b183e0ea41c68c2306fe30721c6c369071a13d42e6c4190709152e27884f524ea152c1ce44238a7a16921c6c38d09ea13c42e6839d183d0e361c686c90d7217621c6c3af076e171c37c8c31179e2e64618841f18362e9401d837f0a5a00a46008c1d0ac230241c687df00da108c9578c24871b0d2c2968561071a1f7a37cc3af076e0ea40d98c5b17aa44e47c491348b9b145c28e851f20d21732336c00d2425173635c85110a3e147496e454b8a2e13c427a92a11fe20e7c2a58015253a3ff42e6866d079a2f4c5ee8bd70a5e30c41b68bd88cdb135c5ed816501da121a2e6cc530a97152c63183cd17a1152e1e383c917b5145662a89d889cf18bc31686c321de468225ec4b320990bee2e184f5066a33e2116c2150426342209ec62b25e104068f68758813702d405c916e803b11dc6424001800220cc000801d039e004c0808879027a227c18b8321113a213c04d808d1a3904f636c8879054e02b4450841112550406000810111460c7c44f8323109e08b4450410186465252000c1010002105c25e84e7000204042db813d03a207342ef8b110d6a0cfc17d44bd80020404152c5b70dc20a92248c3cd1c710c762db82a5882e177a116c6d7054e104c04790e4828f18c433141018202139c2de882c820307440e68147020208b4458905105d216f443a422d854a07440e6831d13a2414417485bd10d221c41169170863b0a9409e81470a290a9608082a7015a0c7c3c1854b115e16bc36781c51152229a080c5cd027a0a9c08081e1063a0a9424882ef10d50a9608081d105490c762e6813d063a12f4048808f06420c7c424431d803a004ca04831d0139190e70482951cc5173609e81470546145617d84e7839a087a25ec1d10927348414a8d3685f70bdc50b8490828f0bec0a342a5854a0a6c70a4147827a31ac08081d120ba0a9c0a3822d03c210544574147854e02b425e81e1114a22bc0e184930b5e051c8ba9227234e094443d44bd854e02b443488730386124c2d7814722ea489c8d3825110b904060e881cd0201124e16d82cf10c912460e883919c520a54700413d800204f434f869505fb105c7c1413d8d421a7c09e82fd26d221349aa8849105e023c9c0413d86461a7c09e83910a2a22221c8c3230642124436a82a70b5e502428a884d072221fa248c3230df10e4684393cf079a43921c7c1c5018d0aae36a85ce827b100c000813d0556211420888ca85571054207883a845b21cc20a882c827b16dc34f94268223459c66841019b7a0a546e6400182020004208840b118d040641e8001080a20ea000c2a7020216bc09e80ad02c600049e791a7113245e444183cd0eda1d943b5870d1fce1fd43b8900721820094023856d04a204420b1c1c5015a1b542d787a50f3a1fcc3a5870f0f921fdc80382630192031c28091a90b9e) (ReplayFast.packedGroup 6 0x1b742ce868d1623230420f4aef866a09bc138804d14052a4e36d874e949b16e412f82a7066a1b8494a841e9407183c10049d98576107a4ebcb6109b62d4231cd1070c72148a4e3c51d048d11ae2358d66929b10442058b4e92970e0c1c3841720c122262dc825f054e0cd42ce8888919f06bc0d08138919710244a448c79da23a32462c67d26550396072903291871a6c20f48c18c7618dc29146f184be0a9c19a823b06161bc245dcee1117516062c0841e917b194479f48bb8822252a45cc8b1070522de32d865d083d22d67db922a9167365c13748b186ea1062457c30b00f6114a455c30b037122a63468699083d1aee35d86cb0bb103fe92880fe8ceb19d42914661a52a1982453c51d051522962aa9092914702344d948a1a85613ba378cf470371061651984b1145905ee0c2817b037113c623090210de21df400384f0913f425c20c489d853246f244cc1c9162d21e606f884c8faf167436e87d70d0a21e2444d2950bc1221e2008418910b14b45d08c9291070acc8f8487f8dc24a4c2ef487d8c1e080a43dc78d013d21e6307852290eb49a4332853b252921ce88b81b890e3037c01048698db6219e7ec86a48f0f1e1c5308a6510cb0b5c38f4863920e240c16b891290c34e3c730485d82b2134242dc29f0f5d216629b803324ed214e7698e2690a3094c2b5944a869b0d241a68e40909f34ac1268de8909b1d0414548458cfa134a421c67902b921066c182931c1920fe6ca829f05263ada316c6630c5a0a2a1d3cfd1271639541d38e38907b0ccc08f81b890770bb441cc6331d3120de13281b890670f9c830482f80a201340dc482d81d617f4916482b8a523d3a40fc5391889204e14b8f6c901f11fc8e647f380f606e2173c63305cd1fc673f821719cd1fb61d0839f0b0213423f4c26726ad1f6650b8a030e3e0b5c503406380c636b22a7c0630a9d1f5e03194868f8b018ca0047c380c63a223dcc0631d5915d60318574829f018c0a7468b80c61a2a3cac06325cd10ee031843a8957018c255479180c6322a3c7c06324491e36031934e8bf3018c2fc45ef80c617ba3c1c0631e691d3e031940e8e97018c7d1474580c63232334c0630cd11d06031910081cb018c072472b80c63e32366c0631f011ae60318f5a8c8f018c409460f80c640da04cc063013117860318ffe8a93018c7dd44f380c63de2210c0630bc1036e03180da883f018c36641b980c606e21edc21327290e965268a4686e7018c2fc926086db15ec12b8243036f4f4486641b3929a2dd42058946834b14a41b6406380c630a206ac72f0dda324a031c64700c62f1c0db872b01aa19046188c030d72107ca428c9d035a1fa401b8b9d0e6e10845d640638366069409985370c0206dc06a8063185a0f6c5da85e508920dcc307880b0e6e0e94210c0d500c630b495892a717363e7c5e143a5975a00dc1d2437380c630b41ed8bb5089213ca0dbc0d500c630b422184210a6e06dc5d6803723161de43ed837307b6481c5da43738c0206dc5d68b9d0912106c2a48372836f14dc22180d500c630b423e846f173a2ed401985e501a61d04214848f173e30c420f8649036e32723a0c44301aa1cee3d38803240d10860318c2d178e11fc23d8b9d175a14e40318c2d178e10845da80d519951ae661881b71805191e35c86470e5703540318c2d0366069438f813309662e34279470f82863aba323c6b901aa191c38f44f381aa13cc362c4b116311ae632080d50d721b14618865f083e300c0db86c1805232722b7c02904122ef22a4c535188d13d629a904889e31c0493544b58a32188a1d2c0d5175a40245e3437389e613c45d49279176903562b783a50e761cac0d981a50266018c616847d183606cc0d28133088603b438786c109ea00dc29c835d0ee61de437487b901aa32541508bc7091e511c25a874f00921b4440783730a92195206ac4430a7200dc0d981a502660d743bc87b901aa2ed425a86478c9230c206ac4430a7200dc1ae87790f721df43808063185a063407680491816016c0e980d5096a309206ac6050c8e30943b987a70dd213d403184f3091e0dbc2148425081603544128eaf12fe0c7c4dc472b8e761cac0d981a50266018c616847d18351cae2218ba50e562ec239dc063185a06cc0d28b8b026515be0318c2d09e21cec5f5818d09de2ee40318c2d088611f462f87410ade1cae014872b23151d060318c2d08fa317c2218bb90052462c3be87011816085c618473b8e1e0a7c64f472b9fee1c1a388c2530796330a387c0630d4230b2383c029008e082402f43a580c630b420d842107b60e9228ac0df031a1452364c01b048d1b0614a8063185a1a8461b451588fa043a27ac2cd25210f76127944886b314e41488358806b00d45f143a9891e3ec21d2c4f109e61c4493c873b17d10e3629b829527410d661ac90fd23050c9e4d684dd166d07a68c1853921fa0d620dbc1df17cd06b601993a480c7018c19181ad00c60e3426b86c90d8206dc35c84f107521c1c18f861d02ca1a940e385890b42095c387827103d213744e485ad275907a65c189c721ba2b520d6c063071a13c40d6831f02ca3d043a085150752018c1c686c90d7213c425882dd216e100c38785a10bad06b6191806282cb4d7c4d94063835a1e3c031874b071a13d44bc4063835a05943a580630366))) (q (q (ReplayFast.packedGroup 6 0xf146a54dbba2e23c6c2258dbaa2e311242318db2a2cf20945424c479b22175a283c507188d44d63dd84bea2470ad418381b8a06f166c81b46918d221a1458851178b864d7225fc143097d444e0c3817d03713ff67fe8e5aa223060c0bc81b89d433a848f651099af2441e326871e97171b0c5c54ceb81c633aa882c57d0739440685b8a069ff33fe428e946ea1fb43347ce4e299afa0a7c7254a17a6b617cc073c0e701c6285c1444d79853235e414f8e28892343f469284911c6943f687e83c7079234d287ece79079634c2804c3051bb538068049198986f35e41498e008b031b7c61b457d8afa1602877c8e9082a284a7d8ca45082a23d2770c24b1f612dce1af8afc928b3b844a2840b16e542ce208840f11f542a651a8a3d081a23c214cc2990536362a58acee116294286a42852d2485424e344917ea11f1d3c501507f8c3a199272bce07052a395a836cd97051941a66c0829f1cc5418e2c1857f116d41361058d6d052636f2824ccc31c652e6e6c3829f1cfd216e587841512491ac642d86b08ba31b6c5cd865e88631744218503da092413481e8d34a09b0f141d58d28a09334ac72683b91cc140f61d68e549ba334ac72683b71cb9346668c80871ba12c461998b10a01340248848d34a06f168c62d500987620ee469242418482376a7ffd09720523af27fecd811cc6382423191729fef36042348e629fe33cfc75684631dfd3f46a3f8a949f771b0c35f85ff19013ec69e88dda9f47250420a8b7a88cb4f647d18e3308ca39ba62dc6db18b53e8e22f845b1c693e7ea31948308c639ea7c9cbc711511936326937d1c4a19247144f8d947a10544784409939210244e041f783ee452a7c2c9c90abe272a5cdc53b0d222e6a7c0cb7d146e157c5bd4f799c5a35ec6f18bf71c753dde28794229edf47b42ab88cc8ffb361c1498e108e274adc38946f58ffa1bd48f046378c6e18ec7b6d0ef23291b0610b86c09ec3047c9a04ed7895e3b5a189c4090625185e0008616869f00041a7478f83921e3a250c553094122262cb8888970716d45c14b3384ca2cca1eec53307b9058e20a81629ebb13a49ed46458a221912776c0011dd9314e2fd8c52897b1b4425e4f5b806e462a7aac40d216502de08e80b6915f095c4574f53898a11bc28883a30036144c21f4f4f8b3a165c00085228c1f077c3074f49837a479a79ac45723a93c9620294609df71b3c8504ee58daa513a678c1c519e13b6e129944a98b3071c62c4ed383924f52763cd71049a344a75cc1e119453ade4848a83151a102c85b41ad8a8e06b2757ce3904a63492756cd8904a6344a752c56d188d3a365b6840b12813a266bd82931c052e960008ba49bfb37d45ac4df39dce3b6c1e08ee49bbf38ec14f8d7a858f0f1c72e42c5858e0b140914dd79bae377c16e8c3b147d377e51482df16b1375e5048c3b15f136b612e8d9704910efe1df8d35215234aa1dfc3bf1c5e0f2c73043bf878a0efc71c4da7802a07fa6cbc30504b91d563aa8f249b2b135498488449acf39bc69783b71c9d355e26a846f108933e616e82d3164d0abe13c8141055d33be18c824899d7039c0dc4471a4821c1438a41578036055c23848758b3221d2663c121222a1b1c2184c9f9e92129a5d2d0531749234e469821e992b3bf412e4c8f8c623a62646c59d0dba41a47ec910683eb1b740ef81a3039a07d231cc639083d322e3708eb898ff0484180485b81da216a63ecec7050d318e94a93e498c31584869907e98bf16e49d94c5ba52a2e34342841e98ab0b7c61d8a8a98a70c241444c5180fa0e7a627c82f03fd31260f08a6098770b6c170871e986f19e420f4aa7986e30ec2568aa6986f30dc5514c478a623e4c2c94c33a6a630ca622c1df03fa183e0d1860e987712cc61bc4b1153930ce98f90529863186c829410182022742616c385180604ca614c2170412375a612c6b30d7e175a611d3c9277125a626d84e512d121be2de886e983f08a46ef49d39b3231b237cc9d30df13076255896109c22592255c4e326890f6e1ed9186886312aca028522824b04942184c1b9a6e30261268df2980f38ec14a8e02942f0cc40dc47d9942e1f62601c05302420df25f9c6b524bd2fc61d58d5697d7093c6fe4be98b06090a5f3c44919d52f965148a35251a27e25f1d25b0bb12f760e7812d01b600f40dc805700f600825e9c6e10bb216cc5e94bdb979a094c61947d98fb21c7c1708cee97b34e2471c41f583ea2f5a5e3c24b23ae2f1a5ebc5970b3a3f645884bd5a32a49a25e9c5b51d26496a5e8c6dd0b3a4b325e7d40504052f1e603824d17992f0e29585271c712f064128b50977b14cc6634bb99a42021c70945438f1a150a5dac49d09092ec60e58da6975b23048734bab80f64a8a5d4d0d91efd2e962c38522974301ec1234431886212925cfc6cf0cb12e761828fb70fda161a5cdc5750b492e661d78efa8cc71b0c35b866297171af45c548ab91561e525c6d2950cbd22f645e916a861b160c1864b8b8b0e2302341c68325852e160c48136970716cc971925a96ff05e43c687b9001a027a186c30d04852de62fc903296eb08945b8c21f09920e0a521c6dd0bb11b8e8fa906085cf1b8c17340bd803602f21d2ca4307492d2e41781fa967b2f0414548c38d1e230a599cbf3034242b428b8782963f14b49ce4b198b2e) (ReplayFast.packedGroup 6 0xbda4fdcd0f24e5132e2d785ad13f50fae26583eaa0e716bc07d5005904a2c0a29ad0050a6a41ca8fec08f111d37567478c189a0b34141048dd4a347070c8d1488d89c213645aa431183720c446ce415993aa26dc470888d1399048e33c90671efa1334091815911a2492a1f8c2870f8a0a2467583f1264947d600b9234a3cf2c6c26d8b08a3c3267c2728b08a3af138426c8b0ca3ab42ac7c582f6a39b0484253918b8d6a462a218c1df165e068c25486b50861471e27084e31339468e2d79226a343157c2e55199a16e28aa8c5c6bd0d8618e243dcfa310f5315662a8b08a2e341940fd47bd865a1ef2759c08f01893a4635e86c30d8e18e2630c5792851039e073828a98ab2ac44cf8b1d0f12249a43dcad112822cc45be8b7b1f9228da42dc85b081e3a4243acc551d65210e0bf887a8c6f07f4307867b0c6d1aee28785170a3220745d6463783be068c0fe81fb1696183c00a80171085081e6f98207000221d435d42079be6088c5d886371be6092c2e3820718c1453685b8a82a26f005422946378c6e1f62451c8a32243209454148a3904a228a523c0470a8e291a86fc95f011e23ba31bc0010c6e1f72816c6d90e1d3f1e9088f2c8ca71b448fe86d10ca53e0e38f8afd05ae2baa02bcf4700ad3cee3ec8c169e3b138c1af4cf996b233e457c47f380ee1fca767ca67152e0b7454148aba15a22aa761c78d22993b0606f87909d7f385c69183c91c4537ce11181448bbb414c2ee43eb87d606e2451c8a3126936fe46b840b12f534568b88961011a23c2235c46b1a29318670b8dbf1c4a14e42a38c609ba7062c8714d43a16e23ba35dc21b0d751ece3d992b49a8337cc1dd83bd1e39304e6098d4107920f2c7674d419a860f1c6a04d4f8cf60c9269ec977011e241a69dca8d08162422371c0631b211aee35d8145070e0e0c20b91ed165e16e446790df0dc5291e81685608d7746543ee8bb124d21f647108dd30bb6105c4678f7f176204dc8ca92690d7605141258d4f074a110c0858a4708860e0c1258d3d291247a469d8b351185291e2e38be5044e291a6a7cdd30bb60e0c4679195176204dc80984030d76051480e889901c23afc7968d3d1a9d3afe8ca901d258a11cc23c8fa69a7b34f48f1825c9d4b1864310852292cb209447744ab92ca28ac25588249a9f28dc514941312c134fe5148961147613744124d3b9d1e3b0c76083b51d7d33fe3c6809c98273b0c76083cd1a7529267478e16948f389c70b8ea51bc128e62dc81f6945b3e0c81346c58e3e12cc36245918b22076250cc7930c9922f633288778f2604da252c4a50126024447044a5938602344a043af875e395224fc60f189d039624f80e4839f062c0504145839e051411fc69f0cc905161ed823f13e6406c4f288e510ee255c252823f07b6239443b895713e6406c4f281cf026e03b480989df064a0b7433d86a321161db4390816d13de134c8c88145085a27b42588cff216e030c69f487787b608fc4f9901b13ca46c446781372026226408589ed13d63b5c4ef44a593d612cc271932713bd08fe0e7869f0d4608fc1ed8137190a19342328a4686a3048431c84310d8650c41a8423f839e1a64346901b026e042c192869f07b60004252823f09f319344b68a3314a2222c51f423f8b2e167411f8285175912960e786a3203604dc085869f07b603b43ec864d1c42388c4b68a3311fa13dc27c808d2242065c9eb423f8b2e414c58841cfa362233c1ed8137202621dc11f8f3b1132042c2528189039e27c44f289ed13d6239420a9302839f073c79f8a1b095a292c47b8a2d147243a2252c321047f129463581370cca407c9498877119e0f6c80980010c3a0c9474c8a930c361a8431892951e7a304c9f98f7d143208f411f88bd1492255c4f289eb09c6421a524c0ed039e3cfc50d84ad1491286e50d8a2b059e283245ec403226e3442252d01b10ee0f6c09b88bd13e627c44ab89e511ca193487486a109c6137419289eb094a27ba45ed01b10ee04dc46783db01da404c0e787d9107a06ec45e8a3312da294447e8d4f0db245e49eb808d0eda065c9bb48bd9f8e286445e4fc7a73e19449c64f8d89c643a20e7c853039e4ec250cc8cf039e04da43bc8770b6e290a43bd18b07b6176c5d884031f1a28646ed8876943328647c6d19524d22ec48d888cf07b604dc8098f8c94334654962918b23620f6c09b8f7514321b7432385d920fa09142da800f002a006c0878fc70902466250cc5db232a49a45d8911506fe1b74700907d13ce514450c487793ca255c43b89e6a33311f47d3518b826e233c8d883db202646549348bb101423e3679d88991f19461e0908759280a08028bdd375218142ce20c88609493292c4b3917b14913e3608583a50fb2388235cd0b31f19073e0e7803900e647247a386b89433214c7008a18a3070dec02b4a0fa536283a8bdc6d50e1d315661d8c5514c945de80483248d8b1b1438f51738bde45da8b8c093012223527e3c383070e105c1be4f2b883e153c31f4ee9802a05744174ec999ca094c6574ea19d420e12187c30f02b913c60e984f099fb3b2410b8cfc894b11e48c844a39f162cbc25184a50aaa4b22094d45103f647b40fe8129280936862d78fc69b3b33ac1464d69909a3edc06f84869a9f105447e4d4b9e56368422e8d9c9047208c6b48d4f1dd2)) (q (ReplayFast.packedGroup 6 0x479a20ec6c516e64dec20e4b739f062dca15fd47f0822244210ec2bf04393416811827098af3d1c7c4409983be068c04c4c4d8d6a3a42614c1c512452c2e2728fac93b70714980489f89ca136c4ed47e199d60a1a322cd051852493a1f4c09d00e201bc279425784ae4aa21aac4b11615095e26d84e5134507ce62b8e5880330064091859b0db6000429e8b8c83cb3e7ca418e7508d239ba091c1e503e60bdc091835504ae000400c853d0b361a6418c86a30d1a23042438f9d239a183c9888f6f070907960f982f7023e048c09981c9202e006429e87e106aa1064151825b1e5200042cd869906321a8c346848716223e741f486b103ca4edc8528dff0e3d17f64b684b112cd15465978ebd24850fee7fb8e5c83e7087c0ef81a30246000400c853d04960d5480b81f30af21a64351868d090e183c8a985230d6217d476f85f910b644141f4864483e70ba41aa801904ae096c091824b059a07cc1fd83850bfa097c26441f380020d8c68781bb219e3e2480b90d9088614f42c4840306fe227c20c83d90802169c35f8551268646ec6408d57063201040f985e30d62313438f8de91bff12c495484e513410fee17483fd09920fea6f4d09f200936a61fe91ed1fb1364e85d8c810e79326e932819087f70fe41fd804d268507561a4804903a918366c08e63053e398c66d860d1b8507967388cdf042e079262ac29f1ad91f0e2f285e71c1519166c98ffc83cb39d46c181e51c1917f620c88bb1bd236047318bf71c990d560918c9b1cda0d542fe9399003214f435c812300020b342cd832306321a8c8e684ab1f3a30743e145fd803214f41b383330022003445281ff05664ea428c905b0d621a2c81983231b5231521aac123003214f4736811f0666326c000824b1bfe4e64322915b0d7223048e68419202217f41aa88a89bff097c09180190a7a0d9c007913905661ac442d8257212e227c6f4924b1c9a36047318dff1a5539b617b8c9b8646326a6fdd0d904e1326e00c812305d214f41b3821f03be068c0068c9b2686080c2aa88a89b53471c3e14c9b8a7a0d9c008800f1cda097c125825706321a8c84b8287249622ec64d91c71dee37ec7868bf71b5139b620c8257212d10765788b0115d2107457f4db599c2030c69847e186fe1d623e1ce671b0a115c73d45ff9b6a3c7c22b8f1082471f840858122884f00041bf92130831048e2138c0f0002048c92d90368247006401e87e1084e11dc8ea92a700020b3417b85ff05664e643e181230d7234fc4b48e5c8f874e641bf87c29acf3d5c69947c388060a8c000812308320f6469f8f6b030a25a441245ff803214f409687e1025e11dc21380010bfe1f0c2cd91cc8f870e1402a8ea123da1f0c8b745ff803214f43f0842700020dfc2ff833f239a1b0c2bc8419013610022ffc4270fc20bdc60782bb0002006423b853d0bfe15444544bc59ace39da3f0cc850031142e95a850a8c1b14dc2b741ef83de4a32292c6352039109e1028019007a14f41b3801d025e0414174810b043e077c0d184430002092c34686990632183c5e292f30bfe178c36192b7008201547748385096e10641ec8c4d084e18347368e4b19ce123c292442799c639a47238e1101ae109a306c5290c9218346ac880b0dd21cdc3f086ef0052335a626ce751ce23834721829518994b0e14a8e109acf3384a1d8e44961b39d47068e6f1cca359c727829509722c327b5ccdf1ce237147b58e42910f0dfc44352b7a296080a285ccdb1c7e39747048e4d1a56396401480490a154ad67318e5d089e39628e6d1cd05ed46de19991b6a56348b428c9234a55f1ac442d4309856e0c2420f43ffa1760ffa955ce8f1c6d4a961988286a54708d413651198aa64462950c29f1b053a2e10f82f68883120c7458440a53b01247d794190a0b141495286faa5370dd445d529186ee45ba745d36b0915015e02b80208a6b00dc29a41d79d16075a5e2cbc50f8a09ac63e51c7a38e4782136cfdb04d94a36133914aa51707042814019863e006232bc6d10cad468e4fe88f51456468c52240bd9f321d2c05e810e9fe73fcc13952879c8639c4a1d8cdea4f7425ca058ebc88ab352c22a8e65089a38ca93bc3fd117549d671b821719a949ce4fe8a2b148a45d447a401984ae0062930cb7d09622dda92fce8f1c6549461598bc48033096c00c4bc997921eaa264c4c9043d4736460833ea2d33a3c71a4fd987f60fe405c93a8908b40d493d8519108925166618e3a917722ec4a245ffa5e63f642ff50439d1e34922e2c5bd0b890bae10182eb03fd11162228e3087df0e1c1f783829ebb410c69f486f9cbe085c66d486b9fb609c22e2ccc31c6916f673b821719c1007e80e86c7239900662cd85a30d3e1a6419180190b8a007c10f85bd23e20e0a2dec89f070d007e17b8c6d202a2e343188013003e21bc819810f1b3d006619183190d321a8c346869f0b36168c245848301c2171400c821f039a077c30781a325e63d742fc842f025e3ba459a401985ee4f949f48b8d0c5e00642de886b06a6410a2e2c3870d321a342cd85a3113e0ccc00088c10b8a0e0a188c2b5056e0c448b481b8a48747b40fd93b3009a1002920c825140d489679e8fb70909484e20090bb816a4dc22e2c5750b8a107a602c02518093dae85d8f6b2471483635b85589a1f433c099433f867e) (q (ReplayFast.packedGroup 6 0x2352479c5db0806350a058cd6511fa12342ed840329221b7405885d920fa23bc2db88e720be23cc3e4879d220623c41c4838b11f24bf446a84e5264e23a26b2c00117a51d1e16e88e881634dcc5d882cd0b72239c2db88f301620c7c34b831711d2239447588ed04524d1c3a3945c87930f241e38d6491574e448244837975604b409788371155433e20f82b70f8942b601781d8a09f00a490750379c22085c66850339b0e085c65b5031995e085c699416b837a023c0b55011905e22927fed3a71c7127668ad85c313b13fce02e902b2465160e3688ff2848b160c1224ff79a6e0f2c71d487d883e0aec43e4ff38daa2aaa76ac3b51da93f666d5829f1e1d3f461868f17083d3f1e2378366836f06dc3414f3ba16e2a2a375c4e924f517d61a480490dd5154e293875c893b12742a985f50c7d303e199832f181e46ac79d442182ee10827d6d08715f13e6e2a08b8c9ebb14cc868912a9e8f03d44ef4f4181c2203a6d6d04f173d303660682db05a22ca262ec9e513d627b44f189ef038e31726cad37b145534fe5988b7d05ae2d4209dc539027519f68208a0689ab135435f867c99d70b6c1688a72896b143c25a4c898cf24baa63dc4e31f352cee112814494934ec45244aed859e0b7459d486590ca2bb25ccc3c71731314688a922b08f2412a60ac4dd18f501ee199883d19d601ea5f7c65120612f8617a88a296e314a4924494ba2fe3f2a187ca0f220101ee03d830e8cff464481482470cfe133244fcd9723f236b2371cbe124711b160d18c1517be520461745a3913e3d020b2c16509ca36521fbc7cd0f9e20443fa93df0ca905765f78e3882031b141b686dd1db2168c7a392c50d4a11cc09781050202480c0ae82e9232a17641c1934b203a1b8a0aed203025e06348ea82f7056e230c1598383166a0fdc00a8063050a0572080c6dd06da040483e8b708203168c36e86c506da04b47a3810105ed1b161b685a305ca041418b82870dba000496286a508e61b1205fc0bf18a22c5a451d087140d04064a5907d02011b162a08c888b470db42d185da8d234c8c36245a38d22122c27680a106da1b7476c84d70912168c20b840308860b347ae91db24f220b47db863d2172441470088a3111e34fa7aec36d0142105c20182cd202e0c949f98f751c02228c7ae45a386da1b9419792c526e60d042d1494ba32a252c165469188860db4244831f06323e747a383190dba465483e8fad040a1ac43484fad85ee0cfc095894a86ab0d5438f4f9f978e1e521ddc3bb1c713d766928d13103e34827a3d19528e932267b293728d233224348459b9c5e166c72d4d578a7214b471b4c898e3e355c3248c889aaf2fbc71b4c8997de38ea45ac7591169298e0f6915a8f3f32dc14f8ce688831ac42204661904a2bf21b6c66105ea0db2330c79f06da0ba434c868d0706087c8f9866093af3ddc2a593190c7e22a2426c6492585210e689829f1a6d198600c86608f3f0db431cc0010b2e16741c385d3043e0e0c36e8c890706252c8f986388d974a9442642979b0a383c14b8e7a8d8b29a45338a5314da1e7c531469197de38ca255c0a10072210a220cbef1af63284701436d8d3e0e1c20184ab05e64054636862f1e9e0bb453d863124b61624166838327323fcc1b691a30d4611921b6c4ab202a0bb416682f318da18bc7a78403003229ec9cc863124b60e0c7f98691143e042c351832508820db434146918b124e6c8d186a309150fde36582b524ca4afc03183f726b912ae25583868cd336442ef44f9815a02c448544ab8d3e12ac097838309f20bdc08f8333003219a43518403059a106434c868d0a860f9c1f683ef083e06e415d817727320c948668f5c895713e417b811f0266072433486a309160e0c199846508060b3420c84ab0d321a341f689d9273119a627c80010ba6165c2ce86690d220bda334c59d0b2e174c2ea84f900021b1409682f7236e275c4608f47231a19a476046c58ba613e400091ad16320bda27cc69f00320d0c19782e509f21a34330c54b1aad168e1c181330a9e0fb460144f985ca00641a18341065e000420b85d30642165c2ce83170d461a3405086390f8a13e48b88b230b460e0c2a78f2b06fa17e42418f988b47122c36283a5107e4a644ef44f9866a2bbc45988af0e89006600c822509f10dde006801706ed166e2308d8089f3168400c800107b60c7c191869f0b36168c34c866109f100662d080188d8b4eec35886c49f07436484c4019863e1a7c00c4f6b8c1e080a7abc6b524193d1e2ab83829e3f252c10f4f119cee19245e24f0d880a10444a4467d883e156433e4ee9904a2be26dacdb51cb93a860c58fc696df102c2588b6e99fb33f410982151a15365626d89ba991714b461f40078dfe001c02f49d78666275a608c5970fad2f9e626931097b702e48994581865e16025e3cbc717b52cce0d48b32973b146c64542698afe09a2438c1d110e10c1e1838b9c97af19f46ca4bd18bca2f9a50ac1bd1429275e36e8bd68faf07343eb48cb97a2176a446c88d13ad231e16688c687ff304420a88ca86ef0ddc1ff4e9fa5de3a7a748c97713063f0c46b4e6d811e243215fc2bf1fa137fe9b793589bd302844ef890114ce47f44b84d57870e0e0c20c83ed06ea3caa62acc551b99343e0468a6696e7024446d426984d242b220ec41d23ae) (ReplayFast.packedGroup 6 0x25964578aee92af0db40a2493187060f9c1c348f9a1b21cf246bcc0d143521760238209209d212e30a92dc8b2314cc2c848498002004400b922127a5208e64d922105191fde28b8511225e219a3c5cc710f1511069da84408f172eac0c847438d62425c535892715622c6c58e814915e91c1601791e521591bc60178029195d175ea018269083d16fe8e78705289116c62088a66899b39b454743f78a7a0db459d422984521d0a1b8c66522110c4618880e6866b144c28791f524590cc67db919122c909d617982f1028903a615880bf83be456a052c275026e0b3486c80bf12fe029426680e9130a0bd417682f312ae25cc4bb897121161da43a98ee3231250344b74275817e25fc2df80a5020a04344b88331059a04bc26680e9130a0bd417682f312ae25cc4bb908b0ed21d4c7719347231225bc4ba81df1fb61bc413a43318b7e02fc4bf84cd01d241fc4c240e989620dc205fc5bf017e48ac0748477070503a605f85bf02420c044c084cd026604dc0e582cd12ee25e426d8824817f04842df80bf026646b409b878b1306072c4bb84cd0242411c05288490dba32342eb82cd06fe040475288250c8e135c5da40bf8f16260c26683f7130a048482380a5109225c405f8fdf236225dc4bc80a105ba1b7464685d7104a0dfc26b8c12817f16fc4b8837512f60fdc4c286d1024202fc19a86c706660cc44b7916d12e625d42d892f9130102fe09785bf0f16260c0909047257a212476189791e9e04bc086837b06ea1fdc1bf810108f211fc80e80e90d7a217405f47f78fee11dc5f9901c8fef040423f88228f170fdc4c285bf11ae212c363863d12e61e2c7ee9081059a23e44bd840d12620da463c87a50f3a1dbc3fb901912ee0bbc77d8956926316fc1fb898510961b1c31e89730f16420447c85c7245611dc9b348f9a57a0484052884906ea026c180840124562c5ca0e8c6118a11e2e367812111ae072c4bb82d7082a209480c876d0ed61c3447c897b06ea0c043c5898091f31fd446b911f27da0f344bc484b8b7e44541b488d702423fec4bd8c790f3a1f248b6898118ce25e2331c38b1ea916fe4be84cd06e212cc256898512fe0fde31880a510921b6c1bc841f065e0cc4192437186e2260c1fb85bf0d2e25da2dfc3f70cc6255c82f90b70f920b843dd85bf13090fde4b9866312ae25c416890b712ee31ac4c283f712f1198e1b8898321e225dc85b82cd04490dc61b889850b8e198c4bb89651d21198e8018371130a235c0e292e90faa1dbc3e787f51096255ca2d91a10abe25dc9c393e107ee16a42d5852f1f4218144b8437191ae071497487c90f76171c2df897306e225dc74882cf12e10dc646b81c525d21f243ad87bb0b7e25cc3e68753014a072c18b897112ea45844c085810c6225fc9a382d106e116fe319905d05da0294549918f0cf619e44be8975130224c426c9055215625fa07fc5e701a203fa1b8c2f112ad02963618849014a260c2d985b506e22614749947486e30dc46df897b11f2235a052c5c7014a0dc44bd88d7081a23e22ddd2270eda1c343b192bb018d0dc6361914906e102964c189850d6e1b0c42488d70cce197c16682f30b7625dc4be8e91082a209425684d709b225fc4c090150c36445482d83252046029486645bb8d864f921b8c97f07b216dc2e185bf0b761334331837111ad198e46b898513061b544b78849015a071498a8957164a31ac2818977095a3fac4be897325c60bb4331437192f6170c4b780ad0d860dc41c791490e1625fc3e784b119d90dc64bd85c312de02b42db89830d9e169c36181c5229225fc2588ced28b21f343e487cf164a156c3da8fe70e16255c2f480c903be011c012805f21721bec4b986e906e243aa47cc1c5015e23e44bc83f712ee42dc4b2c2dd12e123e636885a70d8612c4259897f12fa407488a842d06d226047c7878b89b625e2266c8f912f10fde3c589830dca235c0e5900311f20fdc26b84e109b625f44c08679176e271c2dc8aef12ca0c5c8148ced099a12c4216897e976f0fdc26d898109c225f43c5898311ae071436888f9228625fc25889650a05271e4b7897111ae07144ab86d111f225cc31b81e1138e25fc2588bb71dc5271e4b9897101424af4216905b23223d3c4ba828904f234623c5c8d7038a400c4ab88f90abe0fdc4b884d709c2136c16f897d1302495c33c897f085a450c7dc919109a2133425189730d8606a4814878b04ea25ba1fbc6df218a1b4447c88d7038a14043e787f512ae0fdc8d0896513050fde2c4897105be1b4447c88d7038a14043e787f50f921d6c36f8317138e25d44c1855f1df60fdc92b897b0c02182c4bf897d1db22604965916112e5271e36888f9038a14044b2c7c90eb61f343a98971062e25d447c90f117621a5c4ab82cd12e64d1c8b08629233e25fc4c0926d03be078433c897d12de13a421689a709a123e620888d691ef1b5497646c99bb64024364828691e70a1c144801b138d23ae5298c4913bd08c62b682309003430440091788793358c1e492ff1dcd1d1e7828f08816302c46b288fc816323ac47a86d1016223dc2ed8403232a04848b688f90e8e23cc0e590811f1203b438788d491e7100c7c488d509ba2592475c8eb0e8f0b345d8874711dd23ae47484b30da2176c201860b11e61a5c47586290cae20543e8928b0642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc1a5887904aa391c6718def0092000c02d8bf700d606f43de487990f202825efcbdd049649ba507c463053e14cc06985e508521e9c4018a0e979f2f746c3803b179d2f7672983b51ced2f3e23e818b2422043a389ce9b247903f60698027091e1c4c07e4a0f8892481a40dc4630fa60a7c40d497192e21f4a4b7c29f0a5e179422b923b288121e60af80028e2f1cd4019829f0e2d1b1e23e8f2c82f705ec1e28bf082f705ec6af41b5a40621e203bc1b500ed14860d5896e835f1b1c808419f8a4206ba072c19f01c909161228d1e8ceb1b0c33a49db816a4f8a1d3c357074d07ee1008519039a143c68281fa8d03071c4ed43078d020c1a4c2c24b22ed23160978bdc8863073421846bb8a7e45ca28dcf931bb513d628d86ba835f146446240e5835e039214ec29d09e91d167498fca8dcb18747e5469785ea199218ac9850d2e43c43a2937318be1b9483e8c6b273202c450783150e8a4dcc34b90f118be4e6486c89850e8a4dcc2d985b521e231ac34b81cb00020c5c63e86b110823a941d24a0f8e3e28244fa8a0f224e0c7c4ef4543a05649aa18ac9850e8a43c40e5869718d62ec4096937318be1b9483e832f0a860c5477e8bcf04b9150e9cc919520fa3f442a18ddb13e627b42588dc519be18e4738498586420c5c3a291951762072c4c2901d2102259423c8100930b1d149b981210dca41f40e58efd0d2e43c462f85b70bb64654197911521020dfc4c280bd001e4d449cc825d1bb638044f341e183c209e46de49858a86095401c8984979f00e40c48cfe92cb00f423b90848e8b43c4372869703961a8c34685a10b2e0c8418b910d0e8a18dc59189650ba616dc5e78fd5199213dc9dd4bcfa04e213c5ef8d2a92cb168418b868d0b2e1d1459190f106421b9434b81cb0c6e443434f8bb1065e433c4b28bcf09262fbe68a8bdf814a4b444724bcf9bd223a4502895b28ae27d23a2d0f10dca1a5c0e5832f0b722bbc9fb8bab0e89259687886e50d2e072c197939918be1a34190863712ca1d125ddc3f724a52ede4678400976b50bc09b4bb3805200cc65e4ba38b92329a5c5ccef04b92dfe75885fe961b3b7c90e4af587b20dba107c56b07723d72106c20f20560832575c21917dd11c61dc84708427084c82748378a5a17241e28f731db51f9616e8a6e8c7314b442e456585223852217c0c31f5d05ee1dc8ef880a3077c0d191e9009a01440bd437385d24d0a10ec639044a0dcc953801d0902087436e842f06fe174c20b821f13f6077c0fa9259034635a4586859724b216842b281df034620da2b2c21d040a168422185c715d62bd47c993c70aaa19247a785650bc61f943ed8b7095eb3c440858a2295d739fc69b8e4b19ce302406a442f86e61684953859700021674631801d090208746e785b90b6e3d944fd92fb085e17e60d9840525324f1c3248c1a885f398c72d8e5f109e37443248a9686e710bc10f859d0dba00041b992cd1b720e1498391f086e70dcc2ce8597000210bc8c585d3115110be10f83730b3a165c36e8001085e0e142e987d70bf2148c346860e8bf317e43518486885f1b7402a837f0cd10dce0d181df043d087610e81ab235908762d080a10cda16742cb800106e6174c2da85b90b6e3a940c1831b16fe06bc21787e1056a0872217c00120a616dc7b2842f26ba0e121b9c5a101420dcc1b690a286e7168405084ed0dba4cf49b2806f25fa2bac57a837302161a7c2434af58b3a165c000918b11512bae2d092d8918b18d44624a23814a13947eb4a1b978e1d043584a0da1e6399c6988e7b180a33824e3cfbb080111368f88bce875f0f1c1d74445889a1114719444d889a116473249859f8202f24c1cb8b21cd0fa60d5803907d11b1607092ce8357068c0ef821f181e068c0d58983185e305c5d186c50c8252148158706930706ac199832f059a47043ec46c586663cf40d181df0d8e0cbc19f41ab8d8a0ccc79e81aa91d744e41b641aba39206ac197818923f51b163c982050496068c60c8dd50a72309c22c844710ba2ecc7a08bba8cbb34c41298e788baf0c8c4cd427d8cde09f48a041ad864606b2233c5d708ce118473745d79b0611646c241ad826e196c9f2813725ee0bcc18d81c91d6a474c0d686c50002424c80a861b116e482c81185d715fa28345898aeb163a31dc55845d7826e4bdc18d81c91d6a474c0d686c5212622dc80a80010c36408c99b865d188a1a7c3fe85d7209a0a4c4fe8a23183e27aa0d6c13725ee0c6c0e48eb523a600040d687fd1082424c350869f202a186c2eb829308ba383a2ebc65d17be35dc6c488b72046311499b904d1ae2093c4f0827913c506b618d813725ee072475a8001202a186c34f90930d4223ac0d68e7108ba39da0d6c65d0c8206b44c181a30bae3712475c65d17be362445b9023188a4cdc6b68d71049e23aa4c1c65d0c8211740d68c2b1b8e175e45b9023188901de03b85d6880b34ec20884051215260684389368e2b0ee438a806923a118b679e862c86231d04188497f8af2108a4bec02f041642824bdc61d09da121a4bccf45142119d635a82b70d9512ae0d784ab21b114162bb867483b714dc014829b0426076a02ec48f00923ebc282805c81ab14b410b80d50f5525de2968975842e01248274973898a502a01ac461006925c67c3800292df0624097812d1d85) (ReplayFast.packedGroup 6 0x3fc81b49278566314a212c927163a2bf49e28b128347068c21247f383461fca255c1a309552f3e0d190ce8623068c1884bcd8346448a4ecc1a313b121f60d1887c89ab068c26a4421834610823f0c1a30fc10c260d183089743068c62749d78346275a58cc1a3163102f60d180bc87e3068c1f843eb83460faa5bcc1a31d8103960d180e48d77068c35d449f8346127a5a5c1a31e552c5e0d18b789407068c6ce49718346444a4b7c1a320c523160d191108ba3068c2e8457d834615f2461c1a3211d22de0d18c8c9153068c45448a58346231244cc1a318b521ce0d188c29063068c501482f834622da3ebc1a316951f160d18c108f73068c44c479583461f5a3c8c1a3105d018e0d180628a9f068c2a7478d83461f123c1c1a30f7115d60d185748e97068c3ca443b834610ea3a0c1a30f211a2e0d1878c8bdf068c2f7466d83461e0a323c1a30e9517860d18b168b77068c3a0459f8346191a279c1a30bc113360d184f281b7068c06d441f8346107a0dcc1a303710d4620a937a8487050c60a41ad834600047d386471d49055e6be8d87196e25f44ba415383461fcc12440fb98da068c36d883b0002187430d86151d320b3417a82f30b3e1afc9059023188a4e6407d822720c6090c9a48bed06a20c6c007801b021e1a7c3508d11035a3cfc32e8ead08ba49ca07dce9905e60bd441d86db0b3e1afc30d86150002408c622939924160b3430e80fb0636055c34f8d11099a4fcc0d38153094e06b46ed8521202d1336166800126b63edc00880a3193e376c0d6c9eb275612b44f640fb83463a6417a883b0db6167c35f861b0c2a00048118c452732482c2d385d105e60bd4166832502be344407d8ddb0a4206b207dc9e511ca27c44ee89e901f61b5c1239175099a43922cfc1a31d32424c45b4599987204da123c1c30b5a02bc2dd90188167068c1238243174202cc279442b801e10aa0dfc1bd037e24d2286c30124f513160d181c910e510ae00d92a2876f00648ca434b8b42290a0c5c59f0b321b840008b8c81fb068c8318b3a81b329ac27184d9014a3d145364089878e31d2028c051000639f406c8051000639f472983db0112361c95380190b7a0edc2908d32811301440018e7d07b6394c9cc8205011240c41db8e77272203f400688a50032068c985868a81fb03b4671853d20d60d9c7e38b9b06fe110c73480fd1c8d02260768ce300520d2c01d91391802110c00c837f1bde19b491080a11c8e01b4958815f009238443fe883080a34e640e680511c6e10ac73e8ce327220224076818b0b7a0f3422e8d33007601d4a12809f02be092c26287f1173625c2262c53f18ae0d9a0c5c37f1c8e0ec4734805b0a1a39fc8ee8d328113014471b8ce3272210ac73e837f1c8e361c3c987f1098a39dc1d8948b1cd202242248e11052a062c62544c580a238dc01e842b1cfa0f346998075234a5092215c0511c6e4e641ed81a30af200644bf930b082e1754925839d27f6005433c887c80a3014473e835701b30db41ed405183464e6410283cb078e34cc73b805100ea3554a4580d90856361c25b84c51cd225bc73f83db114a1a4c20f4bc7862a0bda41bc83716ff434c8954b218c92362a02ec02900b92bd610e8366941f192485044cd805e14cc2df44a5894a1334052497d8a6614b473e48a7815a0e3a389c28b1f6e005c3898b348f5316e493e4333805208248504007853e001a197c48f0f5106ae10f833e834746b40d58bc712fa229c60b81a303be0ccc1978e8a92fb068c61781ab179a19044be48a7859a46c243cc60b103718a432b47a9a40a470a3c2c97f1962492a3c0cd350186398239dc475261903e6023926b0c9203e2397c0470c92506407cd02b0df9002600480f88e2f1a8473c44a389463dba058c0b111f51bf6108882a89ff12c427f45158bce2c82237cb7f1d6211a42288f14885301247f9442585722d2a131c5af04c50ea636786fc86df0ccc31e864686cb334c70b8e191c4a40bc024854525590cd639786ed0e661f6c7a14089800611bc3508365066a033406f808886cb11bc6d98349807a145219ac3490d420d9419a85151b150cd61a483650ade34cc00183350a2a36da19ac3650a2a112429982530092084c6cd836f215a081410483351add0d26001846f0ade1a8469982530a6642341a484291b0d0dbe24785e50e5a1ba43d383a906de10946b783d9096e0acc453839c885301240698f1b10363c4a1a4d08d0d4202262b780491a6600bc00180891b1636dc6d98dbb0bca2f442478067085235d43d48f750f022bd2044c04904a614cc1a48717005e3c8c7899267053e115c044446f88de1e1238bc0490a1a206c78d456f9a660f1472f837f1c8d0ec67a9846f06ce003c0088ff8831714cc39d417b80f242ec1d040038b12000c8b58e5307620ee40018d4d02f60dfc65a8d51009232d42999031209d01ae0c59211101d000e72983b11c6e394c1d580031e0e394c1d58bdd23ba000c787803b00d611f42378dab1e061c5c3e9824b17d601cc7d4406b9ca60eac5ee91dd00063c3c2998f2f0a1e3a846d58fd90066118c68583850ade376402a8007040a33f4a3d923505463a1a003c03310b246f4003873480b7123c507400397ba000c8ee8e7e8007394c1d583b91ce22f3c1bf8bdf0ad6118c14f87d30e6a403c5fe86ff0e5a)) (q (ReplayFast.packedGroup 6 0x2814509819313e903fe9cc80830002162407f8a0711d2281411481c711662c644fa90ef21f6284a07fc6b11af20ad4345933d06d901de191832100ee1b0c35f817d0b1203fc041818302f22fac9cc82291af20bdc0c580fa8453169c50388e922f21db43b5870d0fea447c7728a0b0b6e284a07fc32302fa1a8c03b86bf02e60c6c0af8229061a20c48e58f29002e306c9e38ec7050e14a423486b101fe4032186c17306360c8c1909399039206440a8934b134e0c32114cf4d1a6209346f681c91e2d05f603b86bf02e60c8c1908c6f09ae061c0c7817d17d64e641148403145a1ae2114d39911461ac46ed857f0d9101de0b9831b06460004190878d061e08a41e9868f0cf219dc3eb939900ee09bc186c6b1140e281450890bf13e901de35e830d00ee09ca3ebc17306360c8c3eb8ddb03921e2a3ebc323063605cc358818302f231c43eb9097162a10649c943d386460c6c0b9832100021e3418782290d4a107c26b818702fa0f4c2aa879104010f4e9cc86b90d62228a114c78d0b121a3445486b107a64e6445988e91426281411489f487a731142aa8201226e2bba187c5df0bb2100c45485970b3a1ac462692950fb20bdc1ed830e82e70f4c358831b06463e747a2817306363e744258323064221fc4bd8a8490ff0c8c18d8f9d109645e43b2875b12f621220b9cd9f089e063c0b9484b8642032a424c31b14fe09dc7ce8fbd1e8a2a7a1e9c32107a6032a41fc8ad14cd0f4e191832114ca240418d883f10760f4a41fc6db06460c8453289010b6245e43b687d10d4a19e49628a6d14de319c53345b189ae16c484343d38db645e43b587f50db2277c2c4868d07a629bc20a91a926fe294c53493991ffe015441843d38db6165c2ce8a4d07a51a1653289df10ea0b5441d8a608cd310548d041f39b0207cc731439d8ba61adc0cfc57900021674351869f0bbe16dc2da9053073a4d444fd9153033e005433483848aeb404c268453b83161b8430d80011095062e0c5868510fd062e0c586e10cb615d429d80010c2a414c44c468583161a1430e91388d0b174c0c5883f0d0a20ba41fc18b0f8a081a0c5c6e10002062c1fb859717191fe60e59080813300e407090e30132027a3dcc37524551a4e349841e8f5f30e418d8bae8f3714ac1ae467384a61eaa003c217000d19164169398806300c429892288c1b2e6476a8ee6887718cc934417386fa06340b9439f850e41bc144417386fa135c0e4943720f204dc86c811f023a0c84350831b0d461a3c34d87e1073e144c0b98385188e10ec17b8b4b222e132221dd2f724b618320b9c1371e52100c1bf87af25ee496c461939902e50e7e18d81c921b241e408f87e106fa1a6c34786a30d420c8409b82cd023a110ca1b843b1e52135c0008367001e19cc201837f0f5e4bdc92d8b8d11864054636862f073e40fc0b98ccd111e1ac432283b91dd105ce09b817317c10e7e2c3879b073d1ebe22182f7083a08140b9479b880600044e383a30a2e147431f92f71186376c9cc8c5c8ce70d9c007831b0392436483c811f0fc21a6c34786a30d420474a1b843b00020e14623854f185a3eec43988f90746147431f92f70c1b230c30693990d6243ba1bec37d007a3b4a287cc251f4d0df621f844306ce06541be853d0a1e1064302d2c51f4d143e769843f03920004302443f8392040c424437d888606541b3853d2096144c28781c9000210fc80e83851da605dc031837d0c0b42ec2108b3a897740649988c7881ef00cc07b81dc87af070c9e1417382e620fc6488c9723fe1eba065d07b20f100860658ae1004231ac56483d705ea0bb44fe8ab909762b7482d857183fa4e6225dc91b03861b5c166833b0ed21d4c21ed18903be4e621ebc3d7044a27f21ebc0cb15c200846358ac90dae08149cc81df23da04a425d8add123600846358ac903860cec70c8e210ed2123c3a98e1f231210f41eb44bb85b62ac21ebd05d15710f4e62293988197008415390150196232a1cbc59d0b2e2262065c02112360a9c201841715a22b6c057831515921b640658a5d00322f4a065c92b1235008606580211591078e79783828197246c0e180cb15c6422c3b6870d15a2104441290b709ca136c258899115be2b740a887b9014e0c8ca368a5c81972b8c0108bed1591008618a8ae300422b245f68ad115c20084564891b20321dac3fa876d0f361c340f18a5d03862b8c20980cb0122163c1238bf10b52031c2e591a1015602a4014805f0df61c043bf877d068e0f5c1e984db072d078e19181e28627180482541e395c200840f18ac91322246c80c876d0fa23ccc2728ad083c700845648bed15c500865708ae31126246c0e28415200627f42af8bf3059a0b9492b8ab915622b7402c8adb22921b0c01040598c520cac2af8415038a1b3c2d683131df642546328f69004a1fe43ff80590ea620443b1827b0caa3d54304860500d212ec2b881e30de6467c339402185ca416c0fe8121004202e48c1402186ea48ac31a8121039604cc153903b01c2276c010803d07052fce5718ae1200627f42af891b082a07140e58ab105be495c7ee8adc97e3246c9008a5c97db0b745584beb8f2220c25efc305179d2f76149919c8bff14cc91f446f9a9e1a92227c44f08de36c46c5444f88de17fc6c5844f1b5d0a3e61a8029051d2f463f994029627) (ReplayFast.packedGroup 6 0xc6c07681c701fe0c8c00e860100020c8434a8689030205dc09585a71e2e06e413682cb1bb642ec0a482410412299452c8a7d03c229ca104d08b0eca3f9c104890114a629a49f88a608413422c3b487510542082413c8a571d722412104d08b0eca3f9c36c8a75120629542058cad041217a2120c14913be27944f089e321161d9c64342298212062418d832301fe07cc08181c9038e000419086b50d7a1b0c2ec81770372029c7ed90bb093e1d2c9cc8ddb1a2223944f589e513e227744f4814928ee377440084d90996058c83991750aa60f8a0f9c12d0289071e34f801c81ef034c07b4187825a1e3a0c1ce13052636220c0c6950d12107a0bec1891e7d05ce3508f4c81ff03fc361801d02fa05cc0bc86890d2a07240c181810b82087c3668c030f520e120c1c2e90b86234a0c0c2e911a503fe0e4817302f200740be86950bde1a2420f818101fe06e20c0c2f505d2048431f8555043d05f65c2817282f700dc0198d7a82e705cc76981c9003a042c0818109044a0ba417a84b5084205dc7ed866d043d05ce350801c827704ec73083bb1cf104ee09d8e2f078238d209dc3bd058d048e20c88bb1cc2387472e8d2b10c20f34767410780022c1203bc8710589007600e822500ed030684b80c0803b0c8c18d817302f600748ab88bb02750076091801d1da6100c0bd817306360c8c0918107003a0b3419084d709d613b434d868f030e1ea420c82fb10e6425c4ec915b24f608a41bf83750942367c20e8a1b22cd05ee0b9831b0246041c00e807706420ba40e4817b08063b4c27584ed0d360fc43589437083905ee0b9832302f60c6c091817d027705ec18d83230246007403b82050642057c43081f31f3a41a409d89010b6229920bec2bf048222ea0bdc123003a05ea0b9c31b0646048c083801d00ee0814190815f0dba05f410e86a30d1a16742cb8181115216dc2e985b9073a2c8c2fc8172830300043618d99118231345e78403286a1ac420e417d86360c8c091801d00ee290c63785b70b72135c27593371bb61a443589251043d048e18d8123064601dc91082e9050d048e0be806f06464cf4091413b8d6238246c083fb177a3282091c01d031e048c03b820502be04ea0bec123031e31bc0c1831b064605f400e8077040a057c17487e10d62216c09d803b17fe027c03a88871cba39349c98e61176647aa09dc13b0881048e34c810702fa0c84091868d0306060420f836d0a7a4cf434582bd0242275a0c0c10702fa0c84091911d06d905f603b817d043a23aa0bec6dd25b617620bdc6a31da5007600e818d18de290c0bb81810636062403b8001043e1e440be81c70d6610845828e9502f5071e03b801d03120c6c0c68c6f148605f4352867702f700f40bb8181043e1e440008103025a10843c7817b0992064e213838482fb15040bb8181043e1e440c6800105d2040c084810b025a1084582878f22ba42ec22680790992106445d88450a15007600e836c820f0bd403b401d8a7a4a9c01e832300ee0004642801d08860874083911d0a9625fc2138d93063622ec40e8e631c9a382472e8e59071a1eb490d41739ba2213c7318d2b1c9a14dc382414990ea1a1441d8ceb13ca0b3c4f0407780ee0522095c6cd093d01de03b810b025632141b6412b864601dc0c48149063606040958ddb0842040c084812d1fb63e7a095c077021601dc0c6904b030205241918001064204ac4f58a8522f21d947f3875b109210840818109025a3f6c85d8021153241140ef82cb277d04ae0b98077031a31bc18d8323025605f436d8fcb16f219e487984d9121d05f6489860b096639d2095c07702920634191817302ee060418d82cd03120c844a582f7107a040c0848fdb02562a9c73a8ca90c163cea0b9c149059a0c8c1908a651202299c4568a6a82930c8c0a240ff864612aa03bc32100ee1b6c065407782fa052407f807702e60c6c19181c9023e2f443a587f31e2e08a4229915b0bb23444859417d829203fc03b8173278e05cc6ed86a31d8e306c1518f29053e0c6c190815f140e28148bc87650eb605f40c98bfb0a2a11a433e414981fe01dc151817306360c8c0af93990292071c8e58ddb18363b1c3518f290b7a11a428a83db056640da0e3c0772732071c15d83da84530c6c3f9826508a625c435241c786460c6c0b9807701fe4e640e3814902be21cc4548bbd0cba3bfc75684691e522c4a0e3c2c10e82107c28d801b225103fe03b817306360c8c1908183031e05e407f8229038e16ec41142298f224ea4135883c838f071c1908323063605cc03b8183031e03fc0bc800104521a3412c8b191152127c0d790971176106467e422982e6063c03b832306420c6c0c180ff0292079404186a50bb219e47f482290e861092114c37109160ae4345933c838f05cc03b832306420c6c0c1818f01fe0524151815f140e28148bc87650eb605f40c981e5038e362c6c3838d1006202c3a687371ee23eca0e3c0d1038e322c73f41c7806614520c9ce151aee383c29b846910b230fc399827d1f2d05f618d8a0504ee3e747de897882931ac41598d7881ff020c9cc80ff18de1a942ec866b0cf23fa4137817d0d6235e414c82770622029c0c988ef144228c4517814913ed064e0c98a4f144a42fc5004193a5021d943ad819311da10548d3419383263ef44ff417d940e))) (q (q (ReplayFast.packedGroup 6 0xdfc0318053062a50dc78f80ca80e704dc031c41706fe00e4031820720c201cc04f80990032465a039d06100de01cc84c82250251018e1f4817f02ea018c083812d0d15014e0298039082e03f48f4809d1d0a01bc03884cd24d103f620b86e100a6062c0bf817501fa018c934812d20fa1e0a029c41700a63a1429d947480a7014c83c91e8831f3d3c352417d87ee0d3a0bcc47d09021a920a7c14f1e7d05de01f80a082e716ec836415184961484430414f849605f47bd939e8297186c30a90231525048e00c85d081d71c7c25889a081cb038c350869f02963efc07280eb02460512075c0e30c421a7c2f981d1056e06048298c8101d604d620c838681cb039418c8c391e610396098869f01d600fc19282f9252e038c30e84430d421a7c80482e909223b3c39f40e381c60544361803f0be6053c09a869f070e0e0c59d840307da05cc9cc821f02ee4a5c09880e51bb627cc25989ea82ef17cc0a780e316760544361813507060e1c1f68173043e3efc8e9831705ed05ce159882d20c247bc2534151829e04d407186950d1206041c18b3b056e2f7c5e78f3d062e0bdc6fd84c8829f04d434a869f0d1217cc30d81510e9e474c182814e82a31a7c34a861b03a217cc07192dd0d8603ea0a7c28b002e3edc8f78cfb03a20e0c2a785230e260d4c2c341358d3e03aa071c5f306320a3400881950be60c6414680e300361a841448c390d2a1a7c34481d1029e1d3c0c08bcf0fee0b040988b8b0ff604d20a7c5f306320a3400b82891f3a3e2c59a414d905e04da0a5c0eb2449048e18c859881d71a54075868902462f3c2cc41238a7e17cc075828d03a232041448f9d1f16005c9ae83850a7e17cc09181d1029903ae07581238be614fc0e89053148503ae0918011032a052c0c085f324ca1a8409180eb1efa0a0c00d8319062e0c1429f81310d2a1a2401f81d10c3a053c0a88125189a0dd41834151a23218fc28b83a307f222ec6b0878714463c2c77b8d5d077244820a7c37f024a18fc3078e8b1be5052e2f986a10246037c00d8319062e0c1429f8131007e07446408ddb014a10640a54123829e17cc29f81d102a2320420c812282a317cc14583190d2a060418482c11be5053e2f9828b0a7e1a5434481d120a61d3c18486bb026d048e2f9828b0a7e1a542f981d10bba00fc18c8131060a376c052853f0f2617cc091831724ca1a8434a868903a2052c3a7873b029d052e6409351207a2a0c4848a95151a10349e28e5d02ce3602091c319062e14fc09885f30d421a5434481d1001e052c159860f0582148c0c085491902065430e8122829714fc34a86890be607440a5854f0c7615648298c810b99052e2f986950a7e003c18c830502624994350803f03a2376c96e814b032a11d40a7c2bf1efa288c72e414b83a217cc34486950a7e0c1496e85230632052c2c3814d990210620a5c57d056e2cea098c03f02620c6405041318be600fc9b1410b8c1e07fa081cf4b242d03fe000905281fb018c74240d994ca036484340f784be0a9c81140e5828a0b349c8939f27550076072801c807f007401f80e58c3a042c07f884a807f00fc191801d01ca0c6c910929e81cb00fc191801d00020c6c07280f718e2145c288857f09e644ba07bc14b007e040c0e380ff06460074190818f139e03f407b84671d1103f607e814881ef03dc07ec46717b1039600e831b007e0c8c07280fd18e1039636186bd007e071c00e8001029a039429f90890b0e3ed2072c03f031e00742f6814b0206072422a80e50261053601f8179031e00742f6814b0206072407f8323064205440d782f70c46274429f8455087e31ca0a5c31b007e07240e380ff06460074190814b029e05340a882f7023e1a543448179025618f415d919527323ec41d28d94825704ac19f41518cb614ec07d414f803a17c41918001205231c497e85170a2215fc89784390c6213ca0a6c103038e03fc1918321029a235c61b93b114d5053608193bc82970c8c190831b007e040c0e481c701fe3d140a5814d216a235a0a6ce1f186e063c5358b1b1c464ec425c90291c35052e0e38323003a00040a5865b03c1052e190803f010607240e380ff003a0bdc08f88c5014e06a40a581af0d6a1b0c2ec93991f6223d451588f721c1052e0d484b5067e2e841358180807f040c0e481c701fe0c8c00e8601064205cc0bb814f037205440a58e97007e4a7c0c08f171bb605240c88c37029a29fc54f8a8521161d943ad916114ee0bb45518c59203a2a720f0cbd301f5053600e810302e607240bb81b902960c8c35081511d2e05320c8c323038e072400e810302e605dc0dc803f0296060478b8ddb0d42054474b8a6b029b0df422a40f7920220fc532403f839200742f6810302e605dc0a78a0301fe0c8419181c70372052c0a88e97029a057c3508191001a07846ed814901ee036461b865b0c4614fc01f41e18d861af435a878b1f56230c8974191803a1a840818173039205dc0a781c70646000426281911bb61e2c07ec0fd225d064600e86a1039217b4081817302ee053c50180ff06420c8c35a81c70d8617640dc814b02a23a5c0af814901ee036461b865b05ee188c31e82bb0a7e2344553939908aa3a7c8cc40f79b0a399c707897d052603da0bbc1a90d420642081c32301fe07cc0848103039200740c487af0452) (ReplayFast.packedGroup 6 0x1e4c1bd825b0a4102ce1a781871c121e4c731886f065e397c19a8d2b005e0d3c0a887931cc621bc72f8c690dde3874125884f0af60c140594187869e0cbc72f835f0a5a0a540c34151865e397c2968e5b06e2398c32481511c12190c0c3d1b510161cdc61a8cda82a3336c72d8e5f06e2398c324832f1cc20d3c0a884771cb217948d988050dda202c39b837b0f561bf49c98bf91b8505461b8837b03a2396c72f8e630c920d3c01e886f0a5a2ebc0a88cdb28760ccc8278e3f1b8601040c3888286f7396c72f8e630c92387433293ee86e31e4c1a743638c460e9425a85ed044a087c1c2812f05d21cac8f8434f90de0cbc7178e8f04960d3c9c9944510c10d3e717832f1eb61dd437687790fb621bc72f8e5b0d3e398c3248f42865f396c1a78e2f1ae611642238e5d1cb20cbc1a78d731cb638bc22c869d1cb90d7e3c98e62869f336c72f8e5b042e0d3c731845b0892397472c83b11c9a4a9c72f852d0d8a25946958861207a057c382434f888600f40ca432fa8d23934730856b074e41dc25b90390ee61dfc1ca806500d2374c695431181ca3822187cc4b21223d6a186c08f01220292183c05916e60292181c2951c250bee031838285ab151c10891af15ee2e9a165c41116f50b1e0e180af22164382139c1ed2462451c8a290510d8608cc1398b7921d90b0636d8ed8857b0f1469942a1a2fa2c8c00a867b02cf042c9cc40b982ce016205acbcd140501b600c84230aee15a45dd837f261625fc35182bd0832221c1ec8ebd035202d405c90a5267a0b04163803f27322fbc6988caf1a3a34a46998d2712d201b415042c7a616108c2bb837f12fe3af405c82c5843e0b0634c887c857b006459d42ad85361592153c54f07050026381900f02ce0f3400442a58fe621aa0cdc14103361d8418142a1990648e214cc42b1d390a3610b8836850715cc10b824f07562e8a137d4471ece48ca135c39717a509062f38037244508f611e8b2f062e3ffa11ec03f0c6d08ee629934b17d508a632d81810c2a186c8114209840a2e7483e857083e71a1c3494193803251e205fd1310e4d020600c85da80b3064c02c88df017e26cc04090b7081627042db84031b9d02fe18a819280b301644e284b1017d064e02c89c5017e12c405f8641032625847c289c9010201644e28627173e20543e8812511bd064e0408059138a02fc80189b30962064c4e48fc311bd064e80189b3010202fc02c89c50c4e1a042589219216e100c300835f09ae237c4ce8ed7138608742874081810226cc05f900312c20b7c4ce4081848202fa02cc081062a237c05f88571392400c09081cb12c23efc7ee813313560b344ce805913820dd49158965070502fe11482cd03e627244e582f505da0bcc4b089ab133a26cc3e382090ed227143a991891dc602fc0c94229939620e44e5822918d626ca114c9ab0476272c0f989c90412271446f8fc3095a41fc4e1419383e627244e085ad11be10540e281190c560b543e3861f03261da410892e483e707cc5d893f503e502fe05f898c83e707cc4e082a5139507ce4d989cb03e608a492e89ab04770b3c4ce422983e6272c92e89ab1366422c3b487530dc2215411492691b1e139c4e2918903be37ca114c2f5139507ce46f840b1366272c4b08081138a07cc84590b70ed212b43a989c320fe0bb421e89aa83e70b3416a92690c6626aa0c9c8df13921b5c4e084091959049625892168103416c4d98081139618c4114942124d207cc3c982f505da29ec9cc8960810326cc12086d30c82237c0e1833b0eda1d8c092836906ea02044e08c791391049636988df03860cec3b687d120b6000491591150d8608ec25989c3024a08f44e48f3309ae0e0c23a836106c6412c5f385790325096631285cb0caa1624189423da22a18d4915875903e6259450f8479133a04041c8423b91be19047e190b71392100c040838483e7048442a81370266436480b82cd039626cc11d90b7104a135c0f989c30df2116c22e84b30cf23df421b8d8b139630c441741f393660b3442a81f30d862e0c04091148477237c09084030816432c4e041f393660b3482d885509ae22dc11e861d010248ac23a83828103416c4e586d311be070c19d876d0ec61c343e887690ea60cdc1b4837b06ea2704057840b223e4ca487a83e507c233c404184b3131a169c1c484d71386020409b90d90476258409b905b10aa22dc11e8ea506de07ca11ec6dd02020d84433423b90aa0ba484c899d13563dfc0ef82ad233e09dc4d886b1047a3a92040c855021a04148b78fdb04b20674040823b046a0c9212cc1210fe64262120c2dd133908a64e4820986520da446f8121041250cc4e0420998f21e943b79019059a323a0f9c20505ee0ca45978ba883c738e47af8e2c83c3339c42e8dcc838f498425984ad1701001e2948006835f151419740f9842203e20d6c64900660a7c42c8c9d0e6614243ed91de835707ec9cc4191a13a0aaa0bfd37b151105d67f787ec80a7062c37085d90b6646545ce80530002197c9718107870614fc0f140fd8c66311204cc6d307ad01ce2d081c70141018e18a805306fe105c03180730132028412a8f8306da4b148ca91e9148616d499f8d9101fa1a84080854109de4cb45d240fd948616d436e92c5232a1a940d680e3035613248f640cb88ce35ec22e8e328133)) (q (ReplayFast.packedGroup 6 0x7c1cc936112ce475418a81e4803f23540e28847003e259c9b082cd05a62eb44ae41498cf213440d4925920ce27ec34f80190906121c94887848247211c33c861d0dca052483392590906121c4fd88090a7a45bc94a90710245052633c86e50b12187436d88d508664f943178019031e2fbc4b5911b112e258c4ac80bb02f90316289851d0a324b24218400b8016279c20888e48017135c062800b014a070426b88e509d2279c5f789eb1e8e0524063911f032e02b44f4933513ba170c36886d50b0208fc4f8862f11124dca0a4c7090e3a05c2005c00b11c903164f281491049002e27780a513de050c26b89e717de104400586a70db21b4436a89e5047e27c430e80c51f9a1f04391919a818b050c1c4838b13d20b9c2a88a15014e02b47bf89dc8017279c20889ef0286070442f84d71dba14043e687c90f9e1ed43dd870b018e031488f8199015602b4054802913d2277400583891d7a0da426b835d09821aac24d837513d90d7642f80d323ed002e0e085010f961e5c3e487bb02863b7422184bf07a20f54069853100161df41ae41ab840a06aa1d2c41b20390e8e01f83e88317062c02985da873b4b2c20c43958dc6302a1c8c651047d0e3635c80e28313062412e438188320df645d80e285870b0c3ee437ba7323442128c02504a10dde76888c71c410dbe1c5814306de3c9426186a90f7e1e841ef436f8d4e1ab49898cf48203416c1b78be71d4a0d84080430f888e0c3a1b8c415114d091e20382468347069c0d142c18c3a0b02175c53f0e750ae60138f34855b14ac92a425184a216fa153d3c108d509fe687892481270c34489809311c508fe13f823f063227ca11fc03f12da08fc2728a3e847f08fc528803f12da42f447e427f944e28fc11f88fd007e25b40a088f703d509ae0a181ea847f23f451f8411007e25b42729087062a28ca0f2c41901c5074e039836c836722f409b8a19044a0f6c51f4073836601b42e980010032074c039814503af2c645e3407383a606cc03680190baa174c29e821f00e608743e2803f03ea32141b3805900221b2c3588b090e3e249453384b3248d074e0d9806d0002174c13541b3803205dc0e981b301c61a746da84f71b1906ce00c8177047e09fc6cc81d703a600040718d8d036632140e3833303ca4074a1b84ef086e232a0d9c1d3047e363413f81d701c606cc00092bd119506ce5b781b284ff16dc6e742499a5232bc6998d271a6e40c42948c931ece326211fc1d703a600fc02c8019007e02840718955057e0234100cd671a5d075e07181d3047e1a7c4e98641000214f400c8f772632494c4bf803f00b2028445d82bf07b20ddc84b808d05d634a468e8d331a2e34dc9cc90af0fc620aa0e9c01903ae074c071897f11e222ec0f0cda92731075e0e980190a7a16942bb851f12fe494c98c80e311760ddc84b873d058a233a0e9c081124a24240e982050a7a36e410e803f03ae32144a08f2f00b203d476341d391e2168448481d31249075e29e917d24a6003c57a88f0830f00fc1924173888a399c73784471c6904ae0958b2d16060b4c5b5412b95da2192084cd5319a902ce0c38490812f167c5c54023a722497a009c109021a00e41258319003209740b9812b007a00e4248812d0046004c00780970cf202cc34a82a704fe07848978249070e32e445c40b3807a00e4248904b1f9611947d381e11f463fec20c80b2812f1be4a058e351cf2025c728412b807200f400c825d02e604b409781870d361a3c18c831f049613bc0eb82ed05d204ac0f04187877e061c70041e1807a071c455412b9f1618f47ce84c70255075e01e803902e61a3c34d82a70d424e8c26b801904ba0c6418f824b00460034076915d055a08040eb81e11c02016415c8c070606025c72b42ad89ae04bc09682cd0072006412e824b007a081417a82ad0806061c70083b3128a3ba45e0845f180d0ab600c824b007a00e41df80e307020204455929b038d05ce01c801904ba00f40b983bf1c02478c1c1417380b200e400c825d06320c7c008800f01da0ab426b86a10d360ae4132906d02e60a1c2fb87e90fb90ae657c892515e61b640a08f48855b092c01e822507b630742e24265855a0e420dcc2b904ca06e21b1d34d01790d7e3178e98869f16e42da85b71b4e4d4219acd410e8d067e2bc85a50d32067a199cf0d1d190cbe2dc85b725e90c46221819503c90a9601f805885030004086916f020a0a9213fc96f1d25082e36986cf151107460a0915e839b0f1c672419b852632da0c3cf750b0a0faa0aac6c3093a10020a8c1551f21038e0a88e6301ca038c72f81511cc6061c29f80b31b02396c6108e0901a20a4c0e88dc3039a0c4466d886f041630d458f844b051e1cb439a8e591c7e3d8c3a686ff1e5e17c42ab91ed165e49ac0308d2b0a46097c1518005008a010c0de808d0ad208bc13f82810cde066a188c4430417397c0598d8110de464a0e8ce09016636041498e5f0066082c7d987350dfe1c1c66d40e383a2081472f81511cc602cc6c08e5b01c638248c9845d0d4239720e8c2051cbe054473180b31b02110c8c98310830f02cc6c08e2f0b360544731881f0621054666d8e5b0166360472f800788c6001a059ce5b1cbe21bc1a7803d02a214f405986410c92398c24086230e7600fc2928363021d02ce059834f02a2) (q (ReplayFast.packedGroup 6 0x7bc5bd83b7032629c469f41ef96a245e43b687d1047a071c04080211282171c20a8f33007e038c26b86f9119e04dc80984190f5209c40098f7d22b603840f7408b9c4a2d444a081c3038e08f400c808b16f64e0c3b687630ed21d4c04080211c4e334c1028527044606cc0ef81ed1c2e2cc40d8918900922ddc1b28c7906ea2db2040c941038e08f400c808101162dec2d78b5103864e0c3b28fe7044344ec2f4408b849608142e381b31c4a389c70b8507055902060e38b51047a45e43b687650ed61f443868fe70fea022c0408221082e077c8228b6c81172d4436c8941015a2dec7d1803f0b5e485c1b882630ee246a42e780590116149c106423d85a60b8c5bd86dd04790b8e16985c71f450b4e1718b7b151e00fc02c82d3038e250405084a505e22d441778d2285e3070436a81c7040a232486393d721ae1db40cb80a9015600a48fb872102d203bc58442e3807e25041698059094a06f41718b5106721db438680c7015e2db420b80e285c743c40e342d3838e0d745a882d321e22dea169c35d16a22a3c4a082d300420c8402c8317156a2d22169c1cb038e0b8c1788b3116fa0b4c584435d92820b34547803f00b212940e186d906ee45e2199c40d1fe9096626b904b2291071e0e38c6b16a21b6451b939903be00fc02c81c718d62d4451b8b0910760b6c9978b31165e1da4194875323122dda0e3ca372732077c0e3894104b2038c20b8b6d015e2df4368835d062a2d441d2945b07ae1d947f39045007e00849ee84a484b3071c1ae823d88063f8c19941c79f46038c5be8b7b0d9e3e044a08419047a2d441d28fc3104a40640e384d70ed21dac8a488110fea096211ec0e308320d740e5834505ca0c7c43d823d22b50d7636e86df0d6a2d441d28b7d0da625040e1833b0eda1f445bd8f8125122db47d18ced2292071a0ebc39703ad0bee17d8386865f2c5407140cb88ce032c71a41e383c6514a043cd39010e3a9a0f1c3af03c50b9e197878c83a3074401f896a83a3074452288fb037a0d7411f82e7144a138c41387cb0e3a453c509435d86ba0b9e0e88a4505ce292c25684e3062e0de21aec1d1148a0b9c52584ad09c6289450980f506ba31ac51842e791f606f40e88a4509c6284c17383a7047e209c99387cb14621c7480583ba874f23ec0de81d1148a138c173949303a229142718379a08228c2173c12103a2291447d8001096608fca19949306f21b6c318832914823444518841f06d202bc36c85a71f1d07460e88a31007e25ac8bc83b30ed907460e8831f11f628f40bf809102720c840508d3083a30e9c30e88fb09ae13b42748a3d0d7225ac5278143077a0c5c0f58fcf14262894353876105ce07421dec96b147a23ec51886d903d50e9e01f896b11ee284c1d388fb147a07ac0a083bb862e28921d3ca31074e422c3b6803f12d60ece47d8a3d0d7204e47e741d183a228721d3c2cd05ba0b3c11f8ea314390e9651b82e116f90e2e26b908686ef4f5c3b681970e4235140b4436f807e26da1aed0591fc23fb219ac03f175d0cbe143832f0fc10c1e1bb8665047d0ac609c8a0884ff16bc9d641a791c213744a7417f857e05fc0c7c03f014905fe48881bd034e2a840c78aa509c612b427e87cb0e3a05fc537900b062e2a020bfc18f154a12b40bf41a794de0ac4488818f154a0c1c55585830962069c17782e513e229e419a87570fa209fa19ac18f154a12c44888ee314be0cd440a87d10f6e33b4875840323023a7a19ac2cd2312077c6629214860f31ac158c911031e2a9454491790ed21db43a987d1034e0b341588aab10760bd453c843d13e1069e0d38136856312c413fc2bf19d9069e0d382b1007e0294488831704fd0ac60d3858305e641fa0d3c03f0562135c23f81a6856324441588a6f1512029418384792642069e54491790eda1f4448881c5031e2a9427f81a715560b343324307831e2a94241860118b2187455542b181da2a2405291790eda1c840b68aa90db211dc23e919104ff2a040a081eb152906a687c8eb2831f063c550803f014a138c0d48a89034e09fc15841a9835231ac55541a994de03d40d484e3097a12cc30587cd0f620e9423641a98c4a18f43188a79155612f425987cd102229bc169860b0cad063e01f81a91222029418384e915522a5415f818f02860cd43188583266a03b409b87f9059a069c5444335814a244418382bf152a13a455481a9038a0484254836906de452454d4307814a06a448880a1031e34c20d4c03f03510ac63f28aaa84ff20ec53c82cf14dd06a699080a4834f0afc412418f861a023454a417d843208441584171860e501c13f414985c2157c448833b0d5e205a09cc03f003d048e05480ab23ed007e60e896909ca135c46a8411003e04e40918847029200642168bef014217f46ad806d12ad04e600f84d712d2139460e8123108e16845f780a1029210b42fe8d2e803f135c4b484e5183a19e409c8fa712b6180446a8411024608fc00f842d086a159c2fe89670792505c050831f12bd04e626b896909ca307446a8411024619e400f842d086a17f409c8567066a183420c83e7070504e63528fa70dbe25ac1a8895e803f048c46a8679108e052400f86a520963e9c36f8fb912d6257c2fe8350803f496433c84d1033a069c09c82cd2322048c11f88d5038a18043108ebb12b6) (ReplayFast.packedGroup 6 0x290a083c01917a9039e2428d4b0101033e02280cf0dcd0376166865124d208fa06cc0190bb5029e31381c5011e139475980c70432029c0cb81990ca610040b584970712034c22b829d07a1022e2018d98803300640068b3a80831e4c020812f0cc9010600888bd001a252c3c9808b117a0bd4020905d070a2cbc06e408b917a0034008894b117a036409980e706fe0ca408d85670cb600fc80b824b05ea0bcc00682cd008200440008641250e055c5e287fd08ba3df49f282290302041c04593b9034600842d38f292732428465140e786fe0ca408d85670cb600fc80b824b001a0044320928702ae2f1422e8f7d27ca075c26e8b1a81b322f406c88bd002200344a540d98cb603ea020c041007a00fc5d780d90082120433240d9802201041768a1f0bf6003400085190a3a1d12020c0110002436475a8041026e003407385190a2621a2020ceb5142d0046020834921b207240dd8011023a0b8c02083490002106406c925b06120c14a1282ed05ea003436d83190d96402400b81ab0015036690580d883930b8c02082ed202a0a220ddc2e300820d2417681c9063643643f0411d8022010417182f505da1b6c80a90db0516005c41880dda7320e32008c0dd0022519437082e3001a2f8a06ec04105c60bb49ad867528e9010617182f101b20104370800d0bb1036632d81f280830c841d882ff06fe0e2417182f505e645fc06e840305e20b3426b8357023a06ec0e4942508323ca41ec835f06ba01041b286b1248240147d6866105a603641e787990f9e510a06cc58f0532036439682ad19490d9617182ed22fe0bd436d8c4505fe10641bf86ea855b15742d58d330c3e0ab21afc40305e60bd416684d70d624e64920411d85fe0b8c17a82f301ba100c16684d70d6249049cc82e305ea45fc17f80dd02660474178835d8db6230a190c2e305fe03741788309a1b2221a06ec03d007e04bc096847d211a067c087851101ba10641f588a085ff038c95782e305ea0bb41c28b2f06f60b8c1c2803d08fa00fc08780dd033e04bc32383f511410bc6350925a817b00fc09780bc8473227c12e823924110b8e332847b0a7e2ed20fcc9bd16062d0c596915116d103165979187018a44540fc8f6c85a70b4c1718da308c63bc2171c44b0892362a169cda51de6115c77741cd99c2073466a42cb8c9608fa108c2110e5d0b167408e7d035a3622105c6d704162a2a157c00325ad0ab62eb808f12450a86396856d28790a6629981dc84eb00fc4d2424d8cca4e64124c64d047d090e0569082847b476474d8286845705cc0404095800a0252111ccbb052633a210ecf9d067d079e7d281dc83c3482c0c041c78f1202020c9c19303ce0c7c0c9c03f13aa088c5b181c703a2254458e82db032620920e3c1e105ea254401f89d5038e05fc046821d16c61b649e6876d0e1a447c5c48243172219e40f086db000208ac11e920b0c2a186c20f929520260d7c1cc8bd725ed08f634b81e0843b071c0f3c03f03ce27520f7c4e503e907864a88193172a00fc4ea8b1d20062d8c16e8fc50101071e0e3831f16c5071e0f081c7163a0b3c41d8b3883c307bc5c7823d172a08743b687d10962078211ec1ef171e254401f89d5037a2c7441d8b39063204645a682af067107be0f7822b85ea323a0f7cb95043a1db45ca86d30fa2254401f89d5037a07bc280822389ca020210ec6d3007e4cbc4ea41f5838a20d20f8c121286507be165895083cf02040f38141062e2d320f3c951039607ac3688275172907864a8819320bd071e5ca82dd1639064e208808080db0c240da400d807e0032007c1f122b500361b6806d0a7a064c10e86dd06ce003410f800f0bbe40041b9400f80da064c1b6853d043a0d9c10f86dd063a165c00783a1002250bc8868001040a0dfc2e9879503ea1b2c80b8cc7162e50ac45086f9089e2832036c06d038e038a0ebc99f09b2268a0e9d0cd21aa0c920e3c36d003225fc29e806d0002064c45d8f77223a14145ed83fd0589067e01f89648327067c0c9806d80da0db20cfc36d03260064985800103ad064e071803f06da14f400c8403033e064c45d81e10d71064e0c9801906da14f4201819f0d3e074c88685c703ce1adc2db8405204e1a8c9cc82a123da071c12441e78806366445441938326100c6dc41c7875a0f0c1268df8832700641b6840312fe49da079c813206d022e26b8f7d034d020604081c703ce08f418c8b49007e01640c98b7d01020b340458b511282070c19c87650eb61db43b187690ea603cc0108b09049609e48b0919f05fe077c15686f50532381a079c03f01e5079e1748b3081e72504584808b16a2070c04082cd038e0814464805906721da43b687650ea61d8c3ad819316fa0ba4598862904f607bc07982ad04462d248cf827903ce334417f822b23ed0ab60e3808105d22cc44a082cd047a09dc7db915916ee407491583b706d20dd45bd8c7916d9088e18c823c83df071c040894103260ba45988b7d059a022c5a881c316120ce43b487530ea208f412582050446004c5d781ef06322d220f7d19f04f2321c0f381ef19a1088e0e380811282064c1748b3116fa0b340458b5103862c2419c87690ea61d4411e824b040a32dc18c8b49233e079c64381ef8c12413a0c9c08105ea071a045c1c705de020611e831f047a071c04080210116))))) (q (q (q (ReplayFast.packedGroup 6 0x64000420b8b8e082a036c06d16f10a8632486fc851f0064178428b803232e2144c0191f4d0a1e00c907c850700642ec425f80324b1204bc053012d00b606f862c801300b4004424985ce0fc2117c217051d040e20a8103071d082626e90bc83f7199411283db0491079e20a930f242d024e0498059152e02344a341dda74638ec66a829b0c2246e40ed41d59dba07360cb81f482674f4409941ada3c6095470041ab9a6e3a04895802f0e221cd471d86ff06fe392c6058ce682a343f40a8415da526199c5778237051503ce09b80410705005e1438289002e493203bc6e100320824176843a8037004c8a5801b00ed039e8f481fe819f00fc00f40899b0e2c846c1406f809225f482740659d1e01ba00fc01f040a0fa4050824b27fe48448f4800d01125094a1f803b00ca039c10f80f3019e384c6c48e7317ba0b148ee8310819f47a490893ff01420fa400f9425287e0194073821f01e60814125800d02ba033c4be92d4819f50fc0329425040a028412593ff0e621fbc0678ccf1bce37bc0d68ba70315033e050824b287e01942b687310fde50941028033019e038c1ee85910b92000a067c03b06fe06b406781ab19a106b601987350dfe07340d68c0b1c8d073601988411c1a075472141ad80661cd437f803b000e302c7258e05035747741888bdc82bb50946b88d7f1b0e057465b82830e6a00a407186ff06fe302c6be415d8142092c6c387ab196d039e102824b001a097c073815d196e35c46c382a10f55062e1bf80e282bb25f401981d90e5a1cd43988f630dfe1fbc8128ccf1bce37bc5d38c0b1bc9039e6f88d891caa25f40198bf48113007c10283e927fe0034044825f212e087c0ae818b1c72060c073418b84be4ffc050824b07d2007c102818b19863a3c1e3939b03561a846f641ab9aae05ec0ec872d1ec6330c1e3856d045e00140d586a11b0906ae7478461209e337a0c5cd5702f6378c66a81d90ada1cb47b1822f000a413a0aec3e90142007c102824b27fe4844916882d188214746cf8fd31d1e3de2079cf3924a1039e6c4815d08c239ca044cb75003d01c66618e38803f007c1c1807101420fa400f93ff01123dbc59782fb073a0e1a044c24b001a25f40378089196e35b431c8d8681133a3c2308cdf10ba3712037ccd510ba370200fc071003e0fa405093ff242247a4a12943f00765194037808901ce092c0798cb71b1635b46c18d870052283a079c00d0496033c1bf80e301b207440798dc51c9e39cc16a8e7081e725f4162885d0b923722073c1fb23da425c51c837f03a2038c75590a8819f339c67181ad19bd0226a1f806f003e00eca32942500e2135c1f480a104964ffc8f482cd070a100c029831f24821064443879f1736425c9d4863918a901c600f83e90142092c9ff921123d201c4044943f0fe240cc037824b0fa61cb43a6939903560a8c15980f281134844050824b07d2007c038939b011233543cf8d0281134e6c067927480e347749c8939924ea310481b807108c240ca038c0cf0336340a00fc3e90142092c9ff9211001a007c0449425287e01c407389cf08ea16f49cc84cf094631040ab90370526095a073c00d01ce058410b8003275d058698d8ce481cf00345de816119c2339465b879f0066039a0b0c00d042e00a45cd8bbd275e16f4073c1dd0e621fbc8f594491bcd022693a85bd01964e4400680cf19ca073465b808901ce0a4c3228cd0819f085c6818b9b273231043fe401f87d2028412580cf019645a4065801f146e04242428a091aae354c42e8e89105a3702067c3e90142092c9ff800d284a50fc01d80710622062c00f8059146e033c23a84cf09ba28ea067c0cf1ce6360c6f5856d006617fa067cbbd019e1e7c6728ccf196e00cc0f340cf977a00a40ec872d0e621fbc0678d8907ba35c2067c8f1037a21b403780650106058406784f701c61ef44fc9097213210620c5c3e900760c44050824b242247a40068d851cf233842998bdd1c1e4ac442e8dc6800300040c541e180020782062c00101890406000810080af000402b42fd80023e6a178c001186508a60008228829700040a542e380021d12169c00113050ab60008b0c853b00048e6429980022c4204dc00101350a2e0009294849f00046404245800245ba0f3c24f03ce0f7210ec5c9057908562c7808083171b8496e410b8a5a085444e40958052030c04a842e81fb1b8400c9269203e41f407e409d800200645e940638dba0c72029c05300321b7483e803f043e47a400c92c51ed60ba411240538dba006483e803f23d2059c02982fb0dba006417e902709ae05dc18f803b007e50948f492110d8e04dc16680e300c6062c11f809d00e20c6483e808300021a3c5e3919502161d647b0821d0a261354412895f145e061461e416780324b140b341f385b60b7411f405383e6089402941f380a61b741228689007e47a400c907d043e0ba47b540538032181401f91e901420a2c18f8299003204c402981f28533006401f91e90516081c01d86050dba000400c81950a7e186496e428b8dba0064122868920fa042a122c0190c0907ce8ca833e80a70064029853b184a3f2a091c0290245075e20180d8839300648ca41b7836e0c920ddd3d123f5068e3508d3682d74b1c0f14133a19a09145f49154823b112c04040358a7213c401a411b8032) (ReplayFast.packedGroup 6 0x1ecc8c44113824200fc915830100b2106c25f8b54817b03dc5638b570daa24d40b681c502962d646fe8df7024200fc02c811306ea02f49158ebd0602140420d838916aa44d43e4414b926a05b40f2814b01ee2b1c5ab86d5126a05b40e280bb03e22d4c2568081024a20ec593811903c214043e6875301d205a430b8696829703dc5638b570daa24d40b681c5039a052c5a9812503ce2d3c01f80bd0a02420c3e681990ea603a4114c83b164d03a6514862b05a203a20f3c1c507b2426c20c82a882972d5c49a816d038a07c4194814b169d05a61028a8316ae24d40b6803f01c61064092893500b2023436a816d038a22fc85e80bd0a06040c3e58197015602a4014871d23ee03be0778168839b022c34b4001926a05b40e2801925d213f45ab84d700020a2409e8679111903de5ab85af126a02b436a8dff038a22fc07b92e903ce4ccc6d09459020608a43e440f796ae16bc49a80ad0daa37fc0e288bf01ee073420c803f017a14040fa9285225a1f2487b8229964a149c7f3875b200e17a42a3814d808e053207bc0f71bfe2d5c49a81c50486426c5a781e1807e02f600c805902ca138c05e8081034637f207bc369007e03dc089c419039903de1ec8935015a2d5c36a8dff038a03dc97481e728b2040c5928025072903de0e68dff16ae006449a81130c8207c45a984ad010203dc26b813c81ef16bc05686d5038a140484181f5250a44b459280f68227016449a80ad065a2d5c36a8dff038a22fc5ac8dfd1bee04841ce8301164e2d540b28fc919ea050c84181f50f921bdc0128049010a044c8fb41cd9bfe038a0a6c56d00ce009402f91f70df63d8c394827d046104a697b8041070d03163208dfd126a05b400c8137021a0414062814d169e0dd48a4922b0d6a4c5a062c1450366081c0948a390189069e3208dd71c4105ce49a8ced0f9e1fd451488bf16ae157c1d4866927c216a42d586070c061c947d0877b049600fc0d980590142138c0468b93100e34920b6c94d00c637fa0aec019129505361ec81e482970da484d413da91e1b92092c14d1606248c092841315f104960ae814d16061b544918af901f7139404781cd03d5029e0a58afb059a029c57f8375229248ac3618bb7026e067c49840a78e3e00fc4cd80fb124600fc4cd81bd029a2c0c36785c3024a12c43e687cb0f9e1ed438e87970e1604f45038af9011e029c1b480fe827b00fc4cd814d1606248c5318ae9027a43ac1b48ebd15f20e2404784e507aa0f442c7858d14ca332c89f933502822bc20a5cafb0e3e00fc4cd80fb212e456c0ef817315fa069c3e68753035e2bfc2589189029605b20d7c375024214320d3c03f1336053458186cf1246049467a8aff1602068e1ba8c7e82e7077c01f899b003212f425987cd0ea620440b681ed15d2462440d8aff0c020dd48a4922b1d7a25cc825416d985205345818923140e157c0b140fb829a2c0c49180fb1559058e94192e90d5e36b20a6c14d0da2027438f414d807e266c491814d00c62be457d808f09ca02bc0fa415d807e266a0acc0cf026d0536491840b082a2bec0318b028297298c57440ff882a12c431384990332040a07dc78915f1035e15f80630809032e6578d33034634bc0038d12817b0b04040408b8d1202f497b80ff01ae006436d80cb017a000404586410296196c0f080fb05da092c62293991a22038c1bf8157178a1174943414b817a04da07fc6db0c36052c114822502ba2cea065c0cb017b000407f865b01f6187432d822903c2004c05e40ff8c3a035c000804101161854647903502e5032e06b80cb0115035e30a861b01ae03fc127838081ef149c1b540d78d0e20bc09b86870db6107c318862f105e185430e803f206a3e6400880d68117022c34486db01ee107c30e882f0c2a00fc3178631002204dc81a8f9901af404c1a988a081171a2436d80f7083e18746358631105e1d3c1618615007e035c09b80ed206a15d40458c23059e0c9a045c14d059e24bc59b89ad21d240b40458192829b1a0449b89b716522d7c5b0816d065604640a1871b0e3a1bdc3e580af1e662d6c18e819281af1874635868901ee1b6c20f8631105e1d3c16186150c02053407690350aea035c5b08b290ebe2cfc18c8b3a81af1a2407b882f0db6107c01f861d0c620394710814d0c2a40d47cc857502b23b347418ecb01ae17ac68081af1d8a3a1418e819328be02020acc03f0c3a1be20a6c689029a03de30d8615049e1a240ac861d18d603dc07f81930042169c01f868107fe1b540b181a7067a09fc8bd88e10eda1d9429380ad234e1c347f380c904c20f3412841a78daa135c26e84e5218e42c486e876d0eca149c3b18fe7058a069c4a4910321fe0e243ae824b03a50b1686387651fce1db438690b1015a4f5c3b886390bd1058e30e86150c3603fc0c9815909ae31ac07b8021049e00fc49b8c2316b6058c7aa8c7907120da41948c8882b3187463586150c3603dc07f81930042093c2d3803f0c82056434083ff210e26040b187890daa4a14864909f217a2d6c7aa8c790a4e2c942b5923315ee16520acc61d18d6185430d80ff0326093c01f88e1136e27340ac81c30dae0cf49e2876d0ec63d541dc8080858718746358afd007e267c000819311160202000c6150c3600020b6cb6102da26da151c11f058506860d083628003)) (q (ReplayFast.packedGroup 6 0x117c3b9877d0dd21cdc0ed8e27074634d41df8e01092206340338e6b00c639f2033c97308e609742524063802a511c72483e70831012671c8539009200e41d18e270426092c0e7816a80a72fe46e5404b808e2f0c0d88e38804b022c4a540158dba005406c806306fe072412f841f0b6e012c0128067059a014c18a911500d2279c75b803f152201dc81884b1012501a60258315002a072412f841f0b6e0a1c06c8403004a019c1668053003203a49d79031077200fc0798d3c802b0364031837f0392097c20f85b30b6e16d4143804b004a019c166805300323cfc6ed8ec922d6089c134934925f600540b381ff062a22945f28ead177204e4414865d0d423bfa031c09d00320094033809900a6380406c840300c601a447889e7047e28d405786d1062a000401f93d700b101a60128383018a4e62033c09d00960c5401280d9007e014c00c825d0806072403382cd01322f1c08f828b0dba0c642cf809702a600540978167027202c406593fc80cf092c02582cd0132014c00c85c7062a00040338ce519b232bc2b580690de214cc2c9871508e21fac0df877f06720e4c3b680af0e1a075c0644067854a0c54029801904ba000402582cd037e0ce43b28fe70632019c36e804b059a018c05e84d709c602041478282817b1b6441280c30816487c5a34067844e018c14580bc8097019c0d98383004a019c02580c5851647b2033c09900ce014c00c80cc80cf026403380c5043203dc083802500ce031410c823f0ca202640628067043221dc06e40c58132006406240f7840e014c01280191a9203f41c840dd80a6009400c87550cca0b2a033c1c900a6026400c822d00a6026400c8d09004a0374029801900cd0266031809881d304e46ee40b18272209486f40999eea0264029801904ba2cea04cc03f062a009400c8f7500a6097407483890b8e036420180990dc220ec1418c5f273202c44f48bef058e279204cc0d908060c5401280191eea014c12e82cd01d2171c08d85b9069e4e6405889dd17de279411f84f9013103a607480530032376a074c0631ee9017627281a8804b014c145805d040a00642e38b7501d2339469a802501fe221472440e981d22dd406c805d01ee1514080811386fe349a080c05d0a8a08142e380ff1c7a0ee442840ff86fe036207bc05d0a4e2dd406c82050b8e15841bf87df0fce1ba437f80f7040a149c5bf856081ef34bc6578d27288e0124696926b033e344a074c063043e089412f86dd0506183c9a88015260903367138d230772386a041c08b02b90176041801900c601740668d331cfa08142e380f71eea03a207bc05d00320972066ce7d00063dd412e405d82ee00fc0eb805d019a081400c85c71cfa34cc074c8511ca503360318225059a0e247ba93c7151a0334881828b14b503363d2876f21160c54000405d81d2038c10280190006342478082af1ad60dfc034830d004a3c8477a85f5019a45ac0248faf253a01745de848d0ace3c62074c28b00c63dd49e3838901d234cc079c0a50382023c47f890b0db213948b1910281d3018c7ba93c7044a34cc1778d3c817b246487f893e8107020c05e40c5800639f205ec0531a6502de0088486814f0ccc94489770975021667287071b95019e6838d0d1965017e38f80a712420b5c0478998809706cc10340018002017c5ac804b00ce03140d3406780be012c5ac8a2900ce37d49c840678096021402f8bc702020006025805f1bae04945ac893502da07140408df70c1600049b087cd16a61ec401f8e2100b2475427180f525a5017e0258a2900ee0212025c04b039a2d62025c0850516017c03382e9007e37dc3688085126a05b40e28ac70096140426b8165051e0d2c19881b680cf017c6fa803f00b237dc82d86d1010a24d40b681b3040e233c832806720ae450c5638b55009633d2033c28b0405017e000808500960a2c5634001926a05b4676800116b1012e042820500c62d3c49a816d038a22fc3e687c90f9e1d4c7f3879d0e1643fc82290f51fea447c03380470a9a0da401291f700be0e0c37d81b30dd23d4416682f52386012c5ac81250c4e09ea042c93502da07940428b59016e02f417a80f2817b02145ac81f116a624d40b68b570daa071405e85030f9a1d4c07b8ac701fe0bb40928b27023203a207fc0b7010a03cc5ac40b7810a2d640f88b53126a05b45ab86d5038a02f428187cd0f6a0da48758228810b24d40b68b570daa071405e85030f9e1fd438587cd0f6a22fc05b836906ea2d4c31380ff092a12640cc8115022e032401f802500b202148fb86f30cd2157c1d493e10b5216ac29785e50e4902de07b8ac70b86044c0b480b7029604dc01f805902ca138c4ed82450101052e089816909ae03dc56385c307b224d40b68b570daa071405e85030f9a20443a987b500320b341748b27024a206c300860b2096020401f914902ca2d4c4ed814a822702f45ab893502da0714089808103c228a42af8163059a05ca0f0c1130102190449a816d16ae1b540e280bd0a061f3440880f7158e078416682e9164e21e409241e19c42298c67c411381ee2b1c75e83890b860f6449a816d16ae1b540e280bd0a061f243dd87cd0ea61ed40898b5302d2052c4ed927a82d3190405e8b57126a05b40e28a290abe375c0b1414b958e081405b8245026e3cc41668b2721d6) (ReplayFast.packedGroup 6 0x1440378e46806701b4035803b06fe065422187930066335c6be864f019e3862019c06d006601c6125817680671624036806b00761e4c0ca8475006625dc0b040338a8a01d49b2942502ea092c1ec8bc919be32dc01980cf19a501b62c4806d1a6634c41da83c11a52038c1bf8d2700e21e4c6898caf206234bc22e89772326092c6ed92631a4101c60368d310782038c1da8d2906fe349c2c48d33195e08042a2943b0d82092c6ed9263092501b62c483c5079a038c32e8e7706fe39144bb8ce080d7033c0fd4069853e012a027c0190073172400d4037807200fc050804f088601a404186db08fa19943208019003600dc1df8ff71c02429c0368c0704822ee201bc01900364b0492d82fd036a15a42498c07006e094c7ac4069802a00fc050806b00d200e400c804f00e201e403b8eff1cfe05fc15f855f00ff06ac0714079802a0064221814f1ce205fc511855f1cde11f492f4077802a006400d803f014219244268f2701be02940bf8a23057e19d473b928f0b4e21ca038c0a10886024c2d18d371a5a34c42f2847d0a6a3492035c019003600e401f80a1009e01ac038809305be099414d8eff00ee288c1a48e7a80ef3fdc4a24071853634da035c0a11a4619340494039802a006401f80a10d6235e401c869b0d1e01ac07182bf117640246ed9157266e2f3a01cc019003600fc0508039090d01ae00a841907b2012c9508d790d6200fc050804f08861a6c035837f1736032c3cf927b1c52192491c80930dd21e8c80a92c11ab22cf49cc406b807e02842448069802a003400d804f007e01ac01c8477092201a4249807121e500e6027803f0072210c14b83cd00e3288c02c84dd011a250a01cd279116a0dd401c406b802a013c23986b100d349e47db88b506ea0e741be404f803201dc219867909d23b6436f818703a601e4034806b00e2013c3414079802a3b6436f81870cf213a40e9904b00ee10cc034806b00e21a0c50f8145024e09141cd8134809f287c09780b500f20914027838280ef19e4274919109a2061c0ce86df068a003476c407189d2067c8c8801900e2061a035c67909d201ac26981d3115e01c636f8ed880d701a401f84e90266498c2c2807f205209945d58317001a11bc0978f37048901a627480690d62498c0a8406980d601a46ef406b802a13a43588d790662054400682b3056e4d9476c8c6f0a3600e436f8187057e056c1b080e3055a0dfc7ab406989d20d5c245403180621ddc3f783cb0a5e5122029c0190035012e73f86b11af2003400d80cf1dfe34dc025805301c5012e006804a80c7151c02385430ac5014e3f881aa809700542e4883702fe08149cc802d9b2e005a015c0cf0055005e1598016805700ac18c832304b60954016804b1af2004c082881d22ba13d42fd92bd05463dbc6a380530d6e05e41c1405384e2039a025c02d04ca00aa016c255005600b418f832304b6188435080e507b6110c125823f00963e54169942514920b740c2925e80971f640258cd2805b022c36d8ea31af200b4132404b80363784711856d005204e42ff402b802a012c04586190c420c7c02983db05ee4e6415d8181049e00aa029c01521de0ac4451404b819e41fc8834039802a0e0201ac015083100ae20c832e80373394739802b044a389c4be8029275e39f401a820d0ca22bac59d8dcb047e392402a8b2f23da4a4c319801a8057018c69a802b12fa4ebc73e8e730096014c740864900721eaca1d87351c921c0c04a818a807339cc73e80531d02192401a804b12fa4ebc0cf8e6b04de39241bf8e7300a63a0401a80631bb639f469a802b0f02084401c405380961e4c01a404b80c600ac9d780351c7201c41258ddb00a63a040258dcb00d20c2c035808500ee1c5a042c30b025e06e203bc4d7006a019c7098ddb049604cc77090771caa4494735406b96661332034c02b1c7239cc9d7803500c601c40298e8100ce384c6ed824b205239543508e7908b2449404084791cd5012e01593af009639f2033d0091871014e0158e3920721dd43768063275e01c46ed8bbf1ce639f401a83030542014a031c02b275e00d403380710496018c59d4067806a00ac1d181b280574ebc01a802b0f26019c1d18225060d019e01a802b0f263a044be8029275e39f469a80671cf20f0c071837f1ce63924324806880cf34d401a802b0f263a044be8029275e39f4739864900ce0dfc7248069a87602442144067802a00d43c98e811cfa39cc324847d207a1e041d88e6b089223d4094895280c7092c29040399b962fe41818924806b39f401c8ce5005600e45e18e391b1233941ad877d0e6e00d4a0f8e80806b4ebc01c8bc31c7236241ad877d0e6e04dc672802719863ecc12581830be6018c0338c410146057c01a8e7280cf362401c8bc31c720d6c3be87010109018e01c813719ca40240258b971b9501268048b968073362401c829f030603947404039a75e39f46c48ce5004e08bc7d98e490e6a403c37f80391d0239cc93580612672117473c91dd06fe1e0201ccce51b1239f40038e72806700cc3288c42805739cc71c853900723624810877d0e6e00ac01a8049230900ae29c802b275e0762024c24b006a057c050403980c63a0403380491c9200e403581e2807300e403a94892916027c0c491e30275019e0318e810d421242031ce39227a))) (q (q (ReplayFast.packedGroup 6 0x19443ff82aa817f02141ec80b1806a038a04ec651055212ea048c09d012200fc4cf4091813a009c00781c7004102062d787490441003e04980a909ae024404e8027010a006409280b101c600fc12b80350cf2003c84b823705c602fc051808106a206bc1aa40bf807e4ffa058c0b1017302e405440b18152027405891e1038a02a409280270e3e02c426b86d5010a006412b83510182139409c80bf01d5030638f80270daa021400c8a0906aa02fe0a483131f7102c619180908157024c09240a9804e024c874812481270c7c048c093007e001438f80270152049480189df0abe05c40484093812602a60138005120243a4002803f263a029204ec005015202740c740a9807e027418f81250152009c87488da81531384152809d813a1c7c63580a8813b0274054c1250382009c04284e326f25052014c1d5015202ac01480f123ed0276013815f000a400c18f817113be157c0af8091814234ca03bc0a10161009e0428027024a001418f809480db023c0f74027817e1c7c36c833700da0714002809501821f3c3ea870b0ede516c19d8097059a02441398077221e0274047802681831b6403681c50a0202742728026817f421c05cc4d70105024e635812480df000c700406781ea31ea019c93d00c2000401f89bf09ca00cc18c90bd151500ce03086d5127a346c5a24011812a001612581770009001e00c803f18d61b6c008846e800b00640038eff1e7e0014324916a800b019c00c80331d5a00fc12580930009019e003824b0032006c0198ff1017e00dc7568eff0c82020c00890751d5d00ce00380191dfe3cfc00d803f006619046358015130a3abc060845f048100ce00380191dfe3cfc00d803f04963c9c3248093170e038c01980bf006e1c7a019c01b1e4e001c77f8f3f08be116c757806f0cb9001e061801900ce001c756801b007e022c35080e501461974060845d0066207c757403385d602e40198d2c80cf006409b901b0d42022c32e80a3007e214c000879300b230ec75784e300cd030e34f8f3e80cf006c12981e906b20a6c69080671dfd03061298d20817f085404c40bd811e3acc09183d6816b053413140b38006078a058c0030922003475f40a380061242020d40b0181005600a8040813f00540fc409d802a09d204cc0150325025e00a81d0812b00540bf4091802a04aa046c0151bfd021600a885a80f300545654077802a2aca03ac01516b901ce00a8ae480e3005449d406d802a24a2032c0151379018e00a8b2c80c300545b5405b802a2d0a02ac01516d1014e00a8ae6809f005448e4049802a2b0a023c0151329011600a8aba808700545b3402f802a2b5a013c015161d00961d180078f260e0c1c38015000e00343508491115600bc0098027004a22c4553402f807e009c006810f01c21a84248822a804f12041c38481005e2064013855700aa4ae40068eeb08f2110c003801b008a081430991ed0e720fb40214045a0863a3c0ec872d0f4e38c4701820f237e38b42468832808704bc140402f8902110c003800d1dd64e640324027801a1204775847f0886001c40c801b0922009c406877d0e6e00bc6938cd70ce6391a017c4811156003477584790886010c4ba92ab005e39a2021c481115611e42218cdd021200be1879399257240da013ce3719aa25d47154007801a3b240068ddb1e7e04b400386b50d86196c09786bb0d4202cc757865d08b20204006916b1e7e001c36186b50cb61aec350812d1bb604bc05987f31d5e40bc3b987a70cba11640338479004d001e096812f000d009e125867f0036094c6908d2d243649146944007801a092c6ed8f17030100166978d33195e001400393991a2e011c07c87011a6e1df41a38d25000600cc0398d2d0036149c017864105d500162308d250006009c00281b2804f34cc2308d25000601cc00d8527195e009c9cc8d17008e291c01786fb009e12bc37480e3238a044a002cd3308c2349400180730036149c2258d2d08ba34c41d88d29195e2f2c41690311a4203441498c35273a1cb439a877f0dfe49ac0308005008601140de941b028602fa003cd33195e001c69690310c9e464c691882d1a41001e0698d2f1a6632bc818810b000e464c6918d370032348401985f30092410a023d3991a2e011c93540339a6600cc6988451195e34bc0698003007e016427b80e306fe349c247944709ba48ba019c47b00060474697402f995e018c68b400380a600542c4803300b6000c293805100da00bc69b820100e2038c81e821d076234b4224819308fa344c657829f057101c6028803300b600bc036800300df016c1008caf1a6e085c00380291a2600f423e833506fe124c9708d26805f01b4028803300b6000c1e283b901c600bc03782170ce61cd439986ff0fb6302c03883b106fe390472585e508922dc2038c37f1c7901be1dc803300de33741d88cd880df0f14071806f06fe335a037c06d00a200cc02d8003034a339a036c0510066016c001806d078a0ee40718e4f1cea0ec41bf834d1cca390c2f28cdf04a61514293867301aa162c396406d806634bc02dd1dd00d5000e00180518d4200ca001cd33057a038c028912b0e5a1e9c0198e710ade000c1d88e691cfe016c2248d87189600f423e83351c2100ce036803301c60f041d58e51007e5092019c06d0b120dfc038803319c6) (ReplayFast.packedGroup 6 0x8605685af1e664a1412187c90a4e156c7f3875b016a401a00ec02100be245c03c80590daa0c8c18c898b01220072010c027005200fc19b86810032003c013802105ba011420a8fc3104a12c426b802f008e00d40198acf013a5232019c021004e011420a8fc5048e263a017c0210066264c44a802f15a5011e8a483750f72412c1758382805f40643b6870d0dae104c05e813f20321db438687210dae104c04780ef0179009e01981cd00b5008600886d9009e0c64191801d008e05040f5802e803b01240298ac5122a105402f8abd001e0b7401388250966008400e898909ca2afa029c049122a006404580530cf23f2c26b84eb21d2262455e90bd00a9014e029803f1311014e48a805300ba015618f8a5680a72af40248055122900a6022803300a6226c0308021007e265c56c84e3082a1b540478b0b005201b2030c05f159a014c00e899711162b6202fc6df0066431402d405d809208245604045808a247c007804f122e0b7401f88d926da246202cc00514b1015e16e800e8067015c019820500b2247a02bc033040a017c80d82f300ae00fc4cb40578066014c36a820500ae104407d4033840a017c0e580570066103c02e80e300c21b7c01f901b062e003c050830d059a0b9403b86a10492124a030c20500c1017602f8045800a0c7c47f4033840a015c027805f007e011c04781cb00661b4420881c509ca01b428081d503321f3407687530e32011431482d902fa495c84080728067081402b8063009e1b44208805d0065018e102805700c2001447f8b0b031d018618f805e80b331ac02f405780be31ac02d8919007e01640de8ad900c60084017855f082a02a492b8ad30242018456792cb00ad018e017855f1232105425980a902c5015e017805b15b2157c02f81cb0daa246420a803f00b206f455b82d90c52495c0558ad30042416c090908103fa04140868061159e0dd48a487b90136015c0aa807d0bc1018648c802f015e319441084dd06d20c0456a405f803e016c02f82db001d017e02f8061005e104400f8fc5006700cc0234061803e1b5c00c805f0386016c01f806100b21054071803500aa2b642af82e124ae05244128ad30c02096202ac41500aa3e340104061803e017c0e1841300c2430c3b687d128860154270802080c3017c209803f003e006402d8c3b115a209401084d700dd017e00f805b009e246401f88d9081e017a02dc8e7012e105402d801f210e04e44fc405b863e00144ee405580320e2c09e4043977a0762019c0050646025200fc0330032001401f801f120e237418c800f1266050402189390ce2023403886d50116019c3878cf7126e03b420d80b724e1010e03886d5058202340338936803f00cc01f806100320014031801f012a019402a83190582020c02d8001011a026426b8141011e12b450a8043015e07c403a401f81161b6c00c8415010a02944dd85d706320b044d78001136e12b44dc883b03e2051c11e89a9006a007c13c8086810b105436a80fb0001018e019803f012600140468063012a029436a80a280c71a0418c800f010a027c032805b09ba00047e7876122c220ec03140a384d6000204fc6d50106523c26b80011e661f24592875b0f3a198c13589af131626d48b085c3152626a2042c00f063212dc3408c23010a2cfc04c8f330f921d6c41d9161165102160078319096e027c79987c90f961d6c38e84df0109027e18c883b013d01860468033007e1a0400c800500c201c448388dd25d20c643e487cb001e24cc3ad871d229e24dc16089391f7a458413b905d12590186019803f0d02001403080b90002136c27e87c90f9e1d6c38580c7011e028c69e40b980c212dc019803f0d0200140cb800102ca13f43e487cb0eb61c748cd80a50147175c18c8085935e458441d89a880c302c4019803f0d0200640498005010a022c051867900023f2c26b84fd0f9a1f3c3a9870b018e023c0308d3c814701545439217063207c441d87cd001e2d045b2947d16550216019803f0d0200640498005032e028c02a89bb0daa0212051c08b0cf200047e584d709fa1f343e587530e3a466c05280618bae0c640f8883b135e26e44d482d1268d01061498cf2806700cc0308041011a024c2af80a3126e12cc05c84fb0f9a20440c884b30abe1b5435780a90cb102e6271803f11b9028e000804101461384272836e81470714030809328861f2c38e80a3011e02a40e280610126157c020808d02c612cc1b740a3812601842af81c50daa010404681f5032e028c0b184b3007e05bc4db40a38152024a020c0330002006402084e90145010600080190082028e01f806f814600ac050404180c2024c2af808d09ae13b434083f30b5e0104015927e8083000400c800500de02e40208a5881730064a05825c80c3001404a803f00ca018436880710632024402d405d838a0172055c4b3256612f2054c2df001d024e049800513c9024e18c803f1442025c47786d512be02460a0808583d6000202fcea9001d009e16e8fc2801f003c01f88db0156009c4458924801f00fc05c80bf004e024c09280910152095c0078b0706a2068c1aa400f804e02140498125001e02e438f80a90186030405685af017e071436a8789079a4f2c6d0922703be03ac16682c900bd030e4c384e5155d030636a85af015a0dc41eb81030e1a)) (q (ReplayFast.packedGroup 5 0x241498cb7001a001400d81571a260dfc14680e280131a8400282051e521bbc39a8001000a383400d8d211aee383c22e80088047000435840178002088a008c0011981001e0008041197d000600080e503f50006000813100d50006072800f00020044003801706820d0c00780050f3e2e6c3d5873505ca1bfc11d870718a9005e80180078002001c01d80170046056200bc06b000f03940fd800f0002001c008c03d066a00dc06f800d04ba365c836915d0a3a0ad4097803f0056054a003c00f002e0014000879f173601a431c82170112315411f8011000d005e112802901ca033c00b40298002089410f82b3269600f406f8029005d005e112800f043e0acc0068205000a3ca4021872d1ec600c40c3801705f200b2018c001044a087c41682b3001a365c493823904ba099c5e7869b090e0e7a016c01b00d235c491b8d128047120419a4017860a23ca000c023002e00048ae8305143e17dc7db8519203a23341c140299fb61332011c03f002e0004014934b1e7a00b42668023006e003a017ca1f0a324d2c101804d099900b601480010032033c11c4029802e000450f8f3d044a14640fe824c800300fc00080290566005c012801900563efc0c39297050a1504776402b8566037c0128019002607dc19a826d1fb604bc35b8ed900f5000601f8029002e0094007812f1f7e00040c38037179a008e1f781a08003005c014812f056a037c33a8025000200640098335063200ac64a80228053000400b814500260cd42218005001e3efc00f802903e6385c1ed8e8e8053005c000814500263a8c19a400185d2086c0f68205002e00a419a8013000100a61028001002e110c10280051d1e039418c881d0bc6077470b40239f3a21cc241401781ca056409b800d005200140118205000a003c006801b00d2012c3cf8d1300623f946b88305002d008e0118e8e8053377c0074027a58639fa011c2a70e223ff2010c7111a250046006802c8003001400e8011007e0294000802711c900060e68029004200140008aa7007e008c798901721b200bc1ba87b9229222d40dd8154805f001406b80b0804700140008aa701ae038c01a83750f72067c1c14001801e00dc00880050032006c01f80a5003a2dd410585af00a2000406b82c51211008601480190036004400280210886003c01b802f1e621e1c7388039004601448a6402f8886120492f4021805200440028019003600fc052801d00420ba4710802f120e015c4894021806602b401782cd082a3f0c0818f3b11022a1427180208067241c4318f1d121900be90b87d1010100a600e831f200600144728097007e0294013c78913cd) (q (ReplayFast.packedGroup 4 0x260008136800f000c003800107b6051409b825d0f2600141c181ad070d0016002800f0002005a001c1fb0003000c000800f001a009408882170035000e0078005059a001c00189e7007e002c03b4003863e033c0018009004a0042004c0cf0011000e0038097059a007c940876d0e1a033c12e8227000a000c47881c322ea029c00e8a350b8602ec010812f0026005406d81f705ed00860038097059a007c067825d044e000c4789175003a0004358853f0041005e6618016801b00040069037042e066a004c0090019008612e8237046a08cc003800101161a2434a82f7053a1fa414c4007800e089200bc0011c060a4470b4007801e001c00b8025003700040134017801e001c006c0010ff90026002817b0dde1cd43bd852d00023a2400d8711004232ba003c0cf000e0094004800d001e0814008c0010036124c3888c06800f033c0028205001205ec37787350ef600340078023002e0044003879b0e2211846554023800a0814004817b0dde1cd43bd800f0a5a0034010c0011d12006c4209021004100260678009004a003c011829519ce00240078023052a009400682050002006c249828d00fd008e004819f004a0034007802300020442011c0050f561ccc3ed80011c2a006c3e18e0d1c16213422491b28013033c0078023001a) (ReplayFast.packedGroup 0 0x3200041ed8003001200fc3c9800724225224002880f0165)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30745 : (runProg 6 (evenMask 217) (s30745,get4 s30745 0) p30745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h94 h100 h102 h108 h116 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z5219,Z967,Z967⟩,⟨Z2029,Z6280,Z2029,Z2029⟩,⟨Z2965,(R (R Z7489 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z244,Z4271,Z244,Z244⟩,⟨(R Z1259 u17 17),Z5360,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2182,Z6616,Z2182,Z2182⟩,⟨(R u127 Z3165 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4785 u72 72) u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5537 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6825 u68 68),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3359,(R Z7815 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z709 94),Z5083,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),(R Z5805 u102 102),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨(R u113 Z2743 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5247,(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2096,(R (R Z6373 u24 24) u88 88),Z2096,Z2096⟩,⟨(R u126 Z3008 126),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4386 u90 90) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1311 u30 30),Z5400,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,⟨(R u126 (R u94 Z3222 94) 126),(R Z7613 u108 108),(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4813 u72 72) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5575 u90 90),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u113 Z2538 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R (R Z7846 u108 108) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R Z5109 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u102 102),(R Z5970 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2794 126),Z7133,(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R Z4026 u72 72),Z88,Z88⟩,⟨Z1070,Z5289,Z1070,Z1070⟩,⟨Z2135,Z6428,Z2135,Z2135⟩,⟨Z3071,(R (R Z7533 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z364,Z4522,Z364,Z364⟩,⟨Z1382,Z5449,Z1382,Z1382⟩,⟨(R Z2318 u47 47),(R Z6746 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3255 127),Z7648,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4869 u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1644 94),Z5658,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6978,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3524⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5157 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1938,(R Z6022 u68 68),Z1938,Z1938⟩,⟨(R u127 Z2850 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4194,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R Z5327 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2151,Z6556,Z2151,Z2151⟩,⟨(R Z3119 u116 116),(R (R Z7550 u24 24) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4761 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5491,Z1412,Z1412⟩,⟨(R u48 Z2359 48),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3295 127),(R Z7754 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z678,(R Z5064 u102 102),Z678,Z678⟩,⟨(R u100 Z1752 100),Z5733,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2670 u36 36),Z7020,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3595⟩,⟨⟨Z922,Z5195,Z922,Z922⟩,⟨(R Z1999 u47 47),(R (R Z6116 u24 24) u88 88),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7399 u24 24) u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z973 18),(R (R Z5226 u90 90) u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u48 Z2038 48),(R (R Z6296 u24 24) u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2980,(R (R Z7494 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨Z256,Z4302,Z256,Z256⟩,⟨(R Z1283 u90 90),Z5370,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2186 u108 108),(R Z6636 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u94 Z3210 94) 126),Z7599,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4790 u72 72) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1480 94),(R (R Z5552 u90 90) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2515 49),(R (R Z6860 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z7825 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u94 Z714 94),Z5090,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨Z2753,(R (R Z7093 u24 24) u88 88),Z2753,Z2753⟩,Z3651⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3886,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1025,(R Z5259 u102 102),Z1025,Z1025⟩,⟨Z2107,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4438,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,Z5409,Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z6712,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),Z7617,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4823 u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5601,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3464⟩,⟨⟨(R u79 Z748 79),Z5116,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1926,(R Z5980 u68 68),Z1926,Z1926⟩,⟨(R u63 Z2808 63),Z7154,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨Z2139,Z6442,Z2139,Z2139⟩,⟨Z3085,(R (R Z7537 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z378 u24 24),(R Z4595 u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2329,(R Z6775 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R Z7670 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4876 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5673 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6996 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3542⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5162 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1942,Z6040,Z1942,Z1942⟩,⟨Z2871,(R (R (R Z7317 u24 24) u88 88) u116 116),Z2871,Z2871⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4210,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R Z5332 u90 90),Z1171,Z1171⟩,⟨Z2155,Z6578,Z2155,Z2155⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7554 u24 24) u88 88) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4770 u72 72) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1428 76),(R Z5510 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u126 Z2380 126),(R Z6808 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3318,Z7764,Z3318,Z3318⟩⟩,⟨⟨(R Z692 u30 30),Z5068,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨Z2700,Z7032,Z2700,Z2700⟩,Z3616⟩,⟨⟨(R Z940 u17 17),Z5200,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2006,Z6148,Z2006,Z2006⟩,⟨(R u49 Z2927 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5230 u90 90),Z980,Z980⟩,⟨(R u48 Z2045 48),Z6344,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2990 u62 62),(R (R (R Z7498 u24 24) u88 88) u116 116),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z263,Z4342,Z263,Z263⟩,⟨(R u18 Z1290 18),(R Z5384 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2197,Z6668,Z2197,Z2197⟩,⟨(R u126 Z3214 126),Z7604,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z512,(R Z4796 u72 72),Z512,Z512⟩,⟨Z1492,(R (R Z5557 u90 90) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3403,(R Z7833 u108 108),Z3403,Z3403⟩⟩,⟨⟨Z719,Z5095,Z719,Z719⟩,⟨Z1886,Z5844,Z1886,Z1886⟩,⟨(R Z2775 u62 62),Z7100,(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u17 17),Z5265,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2113,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4462,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5424 u90 90),Z1366,Z1366⟩,⟨(R u48 Z2248 48),(R Z6721 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7622,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4836 u72 72),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5618 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨(R u79 Z752 79),(R Z5129 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1930,(R Z5996 u68 68),Z1930,Z1930⟩,⟨(R u63 Z2826 63),Z7159,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,Z5310,Z1086,Z1086⟩,⟨Z2143,Z6456,Z2143,Z2143⟩,⟨Z3091,(R (R Z7542 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z414 1),Z4682,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,(R Z5474 u102 102),Z1396,Z1396⟩,⟨Z2344,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7685 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4886 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5718 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7006 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5172,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1946,Z6064,Z1946,Z1946⟩,⟨(R Z2885 u24 24),Z7330,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4230,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R Z5338 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2168,Z6588,Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7558 u24 24) u88 88) u108 108) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z466,(R (R Z4775 u72 72) u102 102),Z466,Z466⟩,⟨Z1438,(R Z5521 u90 90),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6812 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z7786,Z3324,Z3324⟩⟩,⟨⟨(R Z696 u30 30),(R Z5074 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1788 u36 36),(R Z5791 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩,⟨⟨Z950,Z5205,Z950,Z950⟩,⟨Z2013,Z6168,Z2013,Z2013⟩,⟨(R u113 Z2946 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z5238 u102 102),Z990,Z990⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z6362 u24 24) u88 88),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2997 126),(R (R Z7503 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z281,Z4358,Z281,Z281⟩,⟨(R u18 Z1302 18),Z5390,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2214 u47 47),(R (R Z6678 u108 108) u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u126 (R u94 Z3218 94) 126),Z7608,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4804 u72 72) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5566 u90 90),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u113 Z2531 113),Z6919,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7840 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),(R Z5102 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z5950,Z1911,Z1911⟩,⟨Z2783,(R Z7104 u116 116),Z2783,Z2783⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1057,(R Z5279 u102 102),Z1057,Z1057⟩,⟨Z2130,Z6412,Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4486,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5436,Z1375,Z1375⟩,⟨Z2300,(R Z6735 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z7627 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4854 u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5635,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6964,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3498⟩,⟨⟨(R u79 Z757 79),Z5142,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R (R Z6012 u68 68) u108 108),Z1934,Z1934⟩,⟨(R u127 Z2841 127),(R Z7166 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩⟩,⟨⟨⟨Z147,Z4158,Z147,Z147⟩,⟨Z1112,Z5316,Z1112,Z1112⟩,⟨Z2147,Z6540,Z2147,Z2147⟩,⟨Z3096,(R (R Z7546 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z429,(R Z4753 u72 72),Z429,Z429⟩,⟨Z1403,(R Z5479 u102 102),Z1403,Z1403⟩,⟨(R u48 Z2349 48),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7746,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5058,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u36 36),(R Z5723 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2645 u116 116),Z7014,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3579⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z5178,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1977,(R Z6084 u108 108),Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7380 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4258 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,Z5349,Z1236,Z1236⟩,⟨Z2172,Z6600,Z2172,Z2172⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7562 u24 24) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4779 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1447,(R (R Z5533 u90 90) u102 102),Z1447,Z1447⟩,⟨(R u48 Z2466 48),(R Z6816 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3328,(R Z7800 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z705 94),(R Z5079 u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1799 100),(R Z5797 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3637⟩,⟨⟨Z962,(R Z5213 u102 102),Z962,Z962⟩,⟨Z2024,Z6256,Z2024,Z2024⟩,⟨(R u113 Z2955 113),Z7464,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5222 u90 90),Z969,Z969⟩,⟨Z2030,Z6288,Z2030,Z2030⟩,⟨Z2968,(R (R Z7491 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z247,(R Z4278 u102 102),Z247,Z247⟩,⟨Z1273,(R Z5364 u102 102),Z1273,Z1273⟩,⟨(R Z2183 u108 108),Z6622,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3166 127),Z7574,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4786 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1471 u30 30),(R Z5539 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6826 u68 68) u116 116),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3378,(R Z7820 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z711 94),Z5085,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R Z5808 u102 102),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R u113 Z2744 113),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5251,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2099,(R (R Z6376 u24 24) u88 88),Z2099,Z2099⟩,⟨(R Z3015 u90 90),(R (R Z7508 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4410 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6700,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u94 Z3223 94) 126),Z7614,(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4815 u72 72) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5579 u90 90),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u113 Z2540 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R (R Z7847 u108 108) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),(R Z5110 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5974 u24 24) u68 68) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z2797 126),Z7139,(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4030 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1071,Z5292,Z1071,Z1071⟩,⟨Z2136,(R Z6430 u108 108),Z2136,Z2136⟩,⟨Z3079,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z366,Z4534,Z366,Z366⟩,⟨Z1388,Z5451,Z1388,Z1388⟩,⟨(R Z2319 u47 47),(R Z6747 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3257 127),Z7650,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4871 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1645 94),Z5660,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2594,Z6980,Z2594,Z2594⟩,Z3536⟩,⟨⟨(R u15 Z766 15),(R Z5158 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1939,(R Z6024 u68 68),Z1939,Z1939⟩,⟨(R u127 Z2852 127),(R (R Z7313 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4198 u90 90),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R Z5328 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2152,Z6564,Z2152,Z2152⟩,⟨(R Z3120 u108 108),(R (R Z7551 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4766 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,Z5492,Z1425,Z1425⟩,⟨(R u48 Z2361 48),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3297 127),Z7755,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z680,Z5065,Z680,Z680⟩,⟨(R u100 Z1753 100),Z5735,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2671 u36 36),(R Z7027 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3613⟩,⟨⟨Z925,Z5196,Z925,Z925⟩,⟨(R Z2001 u47 47),Z6117,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2912,(R (R Z7401 u24 24) u88 88),Z2912,Z2912⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3849,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z974 18),(R Z5227 u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u48 Z2039 48),Z6298,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2981,(R (R Z7495 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z258,(R Z4314 u90 90),Z258,Z258⟩,⟨(R Z1285 u90 90),Z5371,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2188 u108 108),(R Z6656 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3211 126),(R Z7600 u108 108),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4791 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u94 Z1481 94),(R (R Z5553 u90 90) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2518 49),(R (R Z6866 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z7828,Z3395,Z3395⟩⟩,⟨⟨Z715,Z5091,Z715,Z715⟩,⟨Z1873,Z5826,Z1873,Z1873⟩,⟨Z2756,(R (R Z7094 u24 24) u88 88),Z2756,Z2756⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,Z5261,Z1037,Z1037⟩,⟨Z2108,(R (R Z6386 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4442,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1361,Z5415,Z1361,Z1361⟩,⟨Z2241,(R Z6713 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R Z7618 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4824 u72 72) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5603,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u79 Z749 79),(R Z5118 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1927,(R Z5984 u68 68),Z1927,Z1927⟩,⟨(R u63 Z2811 63),(R Z7155 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z5300,Z1076,Z1076⟩,⟨Z2140,Z6444,Z2140,Z2140⟩,⟨Z3086,(R (R Z7538 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z379 u24 24),(R Z4610 u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1393,Z5461,Z1393,Z1393⟩,⟨Z2330,(R (R Z6776 u68 68) u116 116),Z2330,Z2330⟩,⟨(R u127 Z3261 127),Z7674,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4880 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5675 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6997,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3543⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5163 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1943,(R (R Z6045 u24 24) u88 88),Z1943,Z1943⟩,⟨(R Z2882 u24 24),(R (R Z7318 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4218 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1174,(R Z5333 u90 90),Z1174,Z1174⟩,⟨Z2156,Z6580,Z2156,Z2156⟩,⟨Z3124,(R (R Z7555 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4771 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,(R Z5514 u90 90),Z1429,Z1429⟩,⟨(R u126 Z2384 126),(R Z6809 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,(R Z7766 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z693,Z5070,Z693,Z693⟩,⟨Z1783,Z5750,Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R Z7034 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R Z941 u17 17),Z5201,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2007,(R Z6152 u108 108),Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z984 18),(R Z5232 u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2046,Z6346,Z2046,Z2046⟩,⟨(R Z2991 u62 62),(R (R Z7499 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z267,Z4343,Z267,Z267⟩,⟨(R u18 Z1296 18),(R Z5385 u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2198,Z6670,Z2198,Z2198⟩,⟨(R u126 Z3215 126),Z7605,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4797 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R Z5559 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R (R Z7834 u108 108) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),Z5096,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,Z5845,Z1894,Z1894⟩,⟨Z2776,Z7101,Z2776,Z2776⟩,Z3668⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z3994 u72 72) u90 90),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1051,Z5266,Z1051,Z1051⟩,⟨Z2115,(R (R Z6394 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u127 Z3051 127),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4470,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5428 u90 90),Z1369,Z1369⟩,⟨(R u48 Z2254 48),(R (R Z6726 u68 68) u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3248 127),(R Z7623 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4838 u72 72),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5620 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3493⟩,⟨⟨(R u79 Z753 79),(R Z5139 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,(R Z6006 u68 68),Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z7160 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1095 18),(R Z5313 u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2144,(R Z6476 u108 108),Z2144,Z2144⟩,⟨Z3092,(R (R (R Z7543 u24 24) u88 88) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z415 1),Z4698,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R Z5475 u102 102),Z1398,Z1398⟩,⟨Z2345,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3271 63),Z7687,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4887 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5719 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7011 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u18 Z875 18),Z5173,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1947,Z6068,Z1947,Z1947⟩,⟨Z2888,(R Z7340 u116 116),Z2888,Z2888⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4242,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z5341,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,(R Z6590 u116 116),Z2169,Z2169⟩,⟨(R Z3149 u62 62),(R (R (R Z7559 u24 24) u88 88) u108 108),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z476,(R Z4776 u72 72),Z476,Z476⟩,⟨(R u76 Z1439 76),(R (R Z5523 u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6813 u68 68) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z7790 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z697 u30 30),Z5075,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1789 u36 36),(R Z5793 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z7069,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨Z951,Z5206,Z951,Z951⟩,⟨Z2015,(R (R Z6238 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5240,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2083,(R (R Z6364 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u126 Z3002 126),(R (R Z7504 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z294 u72 72),Z4363,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u18 Z1303 18),Z5394,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2215 u47 47),(R Z6684 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 (R u94 Z3219 94) 126),(R Z7609 u116 116),(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4806 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5567 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u113 Z2533 113),(R Z6929 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7841 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5104 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1912,(R Z5956 u68 68),Z1912,Z1912⟩,⟨(R u126 Z2788 126),(R Z7115 u116 116),(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4014 u72 72) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5280 u102 102),Z1063,Z1063⟩,⟨Z2131,Z6414,Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4494,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5440,Z1376,Z1376⟩,⟨Z2303,(R Z6738 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3252 127),Z7629,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4856 u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R Z1629 u30 30),Z5650,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2572 113),Z6972,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3505⟩,⟨⟨Z758,Z5143,Z758,Z758⟩,⟨Z1935,(R Z6014 u68 68),Z1935,Z1935⟩,⟨(R u127 Z2846 127),(R Z7171 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4178,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u94 Z1122 94),(R Z5318 u102 102),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2148,Z6544,Z2148,Z2148⟩,⟨Z3101,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4754 u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,Z5481,Z1405,Z1405⟩,⟨(R u48 Z2350 48),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7749 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5059 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u36 36),Z5725,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,(R Z7017 u108 108),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5185,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1978,Z6096,Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7392 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4262,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,Z5350,Z1238,Z1238⟩,⟨Z2179,Z6604,Z2179,Z2179⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7563 u24 24) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4781 u72 72),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1464,(R Z5534 u90 90),Z1464,Z1464⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6817 u68 68),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3351,(R Z7810 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z706,Z5080,Z706,Z706⟩,⟨(R u100 Z1800 100),(R Z5799 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩,⟨⟨Z964,Z5214,Z964,Z964⟩,⟨Z2025,Z6260,Z2025,Z2025⟩,⟨(R u113 Z2956 113),Z7470,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z5223 u90 90),Z970,Z970⟩,⟨(R u48 Z2032 48),Z6292,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2969,(R (R Z7492 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨Z249,Z4282,Z249,Z249⟩,⟨Z1274,Z5366,Z1274,Z1274⟩,⟨(R Z2184 u108 108),Z6624,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z3208 126),(R Z7575 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4787 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u94 Z1478 94),(R Z5540 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2509 49),(R Z6857 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R Z7823 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z712,Z5086,Z712,Z712⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R Z5809 u102 102),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5255,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2104,(R (R Z6380 u24 24) u88 88),Z2104,Z2104⟩,⟨Z3018,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4426,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1343,Z5405,Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6706 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3224 126),(R Z7615 u116 116),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5584 u90 90),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2541,(R (R Z6949 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3460,(R Z7848 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R Z5112 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1923,Z1923⟩,⟨(R Z2802 u102 102),(R Z7140 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4038 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1072,Z5295,Z1072,Z1072⟩,⟨Z2137,Z6436,Z2137,Z2137⟩,⟨Z3082,(R (R Z7535 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z376 u24 24),Z4542,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1389,Z5452,Z1389,Z1389⟩,⟨Z2326,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3258 127),Z7656,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4873 u72 72) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1657 u88 88),Z5661,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),Z6993,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3538⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5159 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1940,(R Z6026 u68 68),Z1940,Z1940⟩,⟨Z2855,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2855,Z2855⟩,Z3746⟩⟩,⟨⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1167,(R Z5329 u90 90),Z1167,Z1167⟩,⟨Z2153,Z6568,Z2153,Z2153⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7552 u24 24) u88 88) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4768 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1426 76),Z5496,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2363 48),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3299 127),(R Z7759 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z686,Z5066,Z686,Z686⟩,⟨(R u100 Z1754 100),Z5738,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2672 u36 36),(R Z7029 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3614⟩,⟨⟨Z926,Z5197,Z926,Z926⟩,⟨(R Z2002 u47 47),Z6120,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u49 Z2920 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,(R Z5228 u90 90),Z978,Z978⟩,⟨Z2040,Z6318,Z2040,Z2040⟩,⟨(R Z2986 u62 62),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z261,Z4326,Z261,Z261⟩,⟨(R Z1286 u90 90),(R Z5382 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨(R u126 (R u94 Z3212 94) 126),Z7601,(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4792 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u94 Z1482 94),(R (R Z5554 u90 90) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6876 u68 68) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3397,Z7829,Z3397,Z3397⟩⟩,⟨⟨(R u94 Z716 94),(R Z5093 u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨Z2765,Z7098,Z2765,Z2765⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3982 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨Z2110,(R (R Z6388 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u127 Z3045 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4446,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,(R Z5420 u90 90),Z1363,Z1363⟩,⟨(R u48 Z2243 48),(R Z6715 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3238 63),Z7619,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4827 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5605,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6953 u24 24) u88 88),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3488⟩,⟨⟨(R u79 Z750 79),Z5120,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1928,(R Z5992 u68 68),Z1928,Z1928⟩,⟨(R u63 Z2814 63),Z7157,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1082 18),Z5301,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2141,Z6446,Z2141,Z2141⟩,⟨Z3087,(R (R Z7539 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z406,Z4630,Z406,Z406⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨Z2342,(R Z6777 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R Z7682 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4881 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5690,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6998 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5165,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R (R Z6046 u24 24) u88 88),Z1944,Z1944⟩,⟨(R Z2883 u24 24),(R (R Z7319 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4219 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R Z5335 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2159,(R Z6582 u108 108),Z2159,Z2159⟩,⟨(R u63 Z3136 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z459,(R Z4772 u72 72),Z459,Z459⟩,⟨(R u76 Z1430 76),(R Z5518 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),(R Z6810 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3320,Z7768,Z3320,Z3320⟩⟩,⟨⟨(R Z694 u30 30),Z5071,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1786 u36 36),(R Z5789 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨Z948,Z5202,Z948,Z948⟩,⟨Z2009,Z6156,Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z985 18),(R Z5233 u90 90),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u48 Z2050 48),(R (R Z6350 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u126 Z2992 126),(R (R Z7500 u24 24) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z270,Z4347,Z270,Z270⟩,⟨(R u18 Z1297 18),(R Z5387 u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2210 u47 47),Z6672,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R u94 Z3216 94) 126),Z7606,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4801 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1528 94),(R Z5563 u90 90),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2529 113),(R Z6896 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z7836 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),Z5099,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,Z5850,Z1896,Z1896⟩,⟨(R Z2778 u62 62),(R Z7102 u108 108),(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,(R Z5277 u102 102),Z1052,Z1052⟩,⟨Z2116,(R (R Z6396 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4478 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5429 u90 90),Z1370,Z1370⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6728 u68 68) u116 116),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3249 127),(R (R Z7624 u108 108) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4850 u72 72) u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5623 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u79 Z754 79),Z5140,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R Z6008 u68 68),Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R Z7163 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4154 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1110 94),Z5314,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2145,Z6492,Z2145,Z2145⟩,⟨Z3093,(R (R Z7544 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),(R Z4751 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1399,(R Z5476 u102 102),Z1399,Z1399⟩,⟨Z2347,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7743 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4901 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5720 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7012,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3577⟩,⟨⟨(R u18 (R Z885 u17 17) 18),Z5175,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1948,Z6076,Z1948,Z1948⟩,⟨Z2899,Z7371,Z2899,Z2899⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5344,Z1181,Z1181⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z478,(R Z4777 u72 72),Z478,Z478⟩,⟨(R u76 Z1440 76),(R Z5525 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6814 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z7794 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z702,Z5076,Z702,Z702⟩,⟨(R u100 Z1796 100),(R Z5794 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2727 113),(R Z7079 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3633⟩,⟨⟨Z952,(R Z5208 u90 90),Z952,Z952⟩,⟨Z2016,(R (R Z6240 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7418 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3871,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5244,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2084,(R (R Z6368 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u126 Z3003 126),(R (R Z7505 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4374 u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1304,Z5397,Z1304,Z1304⟩,⟨Z2229,(R Z6686 u108 108),Z2229,Z2229⟩,⟨(R u126 Z3220 126),Z7611,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4810 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1540 94),(R Z5569 u90 90),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2534 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7844 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5106 u90 90) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u102 102),(R Z5960 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u126 Z2790 126),Z7131,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R Z5282 u102 102),Z1064,Z1064⟩,⟨Z2133,Z6416,Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4502,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1377,Z5443,Z1377,Z1377⟩,⟨Z2304,(R Z6741 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3253 127),(R Z7631 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4857 u72 72),Z618,Z618⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5654 u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2573 113),Z6974,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3506⟩,⟨⟨(R u15 Z760 15),Z5145,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1936,(R Z6016 u68 68),Z1936,Z1936⟩,⟨(R u127 Z2847 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4190,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5320,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2149,Z6548,Z2149,Z2149⟩,⟨Z3110,(R (R Z7548 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),(R Z4757 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,Z5488,Z1407,Z1407⟩,⟨(R u48 Z2352 48),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7750,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z669,Z5060,Z669,Z669⟩,⟨(R Z1736 u36 36),Z5729,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2654,Z7018,Z2654,Z2654⟩,Z3591⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5193,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1983,Z6100,Z1983,Z1983⟩,⟨(R Z2909 u88 88),(R Z7395 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4266,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,Z5352,Z1254,Z1254⟩,⟨Z2180,Z6608,Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4782 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1465,(R Z5535 u90 90),Z1465,Z1465⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6822 u68 68),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3352,(R Z7811 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z707 94),Z5081,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1817,(R Z5800 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨Z965,Z5215,Z965,Z965⟩,⟨Z2027,Z6272,Z2027,Z2027⟩,⟨(R u113 Z2958 113),(R Z7471 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z972 18),(R Z5224 u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2033,(R (R Z6294 u24 24) u88 88),Z2033,Z2033⟩,⟨Z2979,(R (R Z7493 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z251,Z4294,Z251,Z251⟩,⟨(R Z1282 u90 90),Z5368,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),Z6628,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),Z7597,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z492,(R Z4788 u72 72),Z492,Z492⟩,⟨(R u94 Z1479 94),(R (R Z5551 u90 90) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2514 49),(R (R Z6858 u68 68) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R (R Z7824 u108 108) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z713 94),(R Z5088 u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R Z5814 u102 102),(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116)⟩,⟨Z2750,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2750,Z2750⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5256,Z1023,Z1023⟩,⟨Z2105,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2105,Z2105⟩,⟨(R u63 Z3024 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,(R Z4434 u102 102),Z300,Z300⟩,⟨Z1355,Z5406,Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6710,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),Z7616,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4819 u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5599 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,(R Z7852 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),(R Z5113 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1925,(R Z5978 u68 68),Z1925,Z1925⟩,⟨Z2806,Z7144,Z2806,Z2806⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1074,Z5296,Z1074,Z1074⟩,⟨Z2138,(R Z6438 u116 116),Z2138,Z2138⟩,⟨Z3083,(R (R (R Z7536 u24 24) u88 88) u116 116),Z3083,Z3083⟩⟩,⟨⟨(R Z377 u24 24),(R Z4590 u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1390,(R Z5455 u102 102),Z1390,Z1390⟩,⟨Z2328,(R Z6767 u68 68),Z2328,Z2328⟩,⟨(R u127 Z3259 127),Z7665,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4874 u72 72) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5672 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6994,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5160 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1941,(R Z6028 u68 68),Z1941,Z1941⟩,⟨Z2859,(R (R Z7316 u24 24) u88 88),Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R (R Z5331 u90 90) u102 102),Z1168,Z1168⟩,⟨Z2154,Z6572,Z2154,Z2154⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7553 u24 24) u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4769 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,Z5506,Z1427,Z1427⟩,⟨(R Z2373 u62 62),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3317,(R Z7761 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z689,Z5067,Z689,Z689⟩,⟨(R Z1763 u102 102),Z5740,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2673 u36 36),(R Z7030 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3615⟩,⟨⟨Z934,(R Z5199 u102 102),Z934,Z934⟩,⟨Z2004,Z6140,Z2004,Z2004⟩,⟨(R u49 Z2921 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R Z5229 u90 90),Z979,Z979⟩,⟨(R u48 Z2044 48),Z6342,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,(R (R Z7497 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z262,(R Z4334 u102 102),Z262,Z262⟩,⟨Z1287,(R Z5383 u102 102),Z1287,Z1287⟩,⟨Z2191,(R Z6662 u116 116),Z2191,Z2191⟩,⟨(R u126 (R u94 Z3213 94) 126),(R Z7602 u116 116),(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4794 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1490,(R (R Z5556 u90 90) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R Z7831 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u94 Z717 94),Z5094,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1885,Z5840,Z1885,Z1885⟩,⟨Z2769,Z7099,Z2769,Z2769⟩,Z3665⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3986 u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1046 u17 17),Z5263,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2112,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4458,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z5422 u90 90) u102 102),Z1364,Z1364⟩,⟨Z2245,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2245,Z2245⟩,⟨(R u63 Z3241 63),(R Z7620 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4831 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5606,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨(R u79 Z751 79),Z5127,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R Z5994 u68 68),Z1929,Z1929⟩,⟨(R u63 Z2815 63),(R Z7158 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4134 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1083 18),Z5304,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2142,Z6448,Z2142,Z2142⟩,⟨Z3088,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z408 1),Z4638,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R Z5473 u102 102),Z1395,Z1395⟩,⟨Z2343,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3269 63),Z7683,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4884 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5717 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6999,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5170,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1945,(R (R Z6048 u24 24) u88 88),Z1945,Z1945⟩,⟨(R Z2884 u24 24),(R Z7329 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4226,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R Z5337 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2167,(R Z6584 u108 108),Z2167,Z2167⟩,⟨(R u63 Z3137 63),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z465,(R Z4773 u72 72),Z465,Z465⟩,⟨(R u76 Z1437 76),(R Z5519 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6811 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3323,(R Z7782 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z695 u30 30),Z5073,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1787 u36 36),(R Z5790 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2712 49),(R Z7065 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3619⟩,⟨⟨Z949,Z5203,Z949,Z949⟩,⟨Z2010,Z6164,Z2010,Z2010⟩,⟨(R u113 Z2943 113),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z986 18),Z5236,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u100 Z2062 100),(R (R Z6354 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2994,(R (R Z7502 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z272,Z4350,Z272,Z272⟩,⟨Z1298,(R Z5388 u102 102),Z1298,Z1298⟩,⟨(R Z2212 u47 47),(R Z6676 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3217 126),(R Z7607 u108 108),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4802 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5564 u90 90),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u113 Z2530 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7839,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),Z5100,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u126 Z2781 126),Z7103,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3672⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4002 u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1053,(R Z5278 u102 102),Z1053,Z1053⟩,⟨Z2121,(R (R Z6400 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R (R (R Z7528 u24 24) u88 88) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4482,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z5434 u102 102),Z1371,Z1371⟩,⟨Z2295,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z7626 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4852 u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6958 u24 24) u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3496⟩,⟨⟨(R u79 Z755 79),Z5141,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,(R (R Z6010 u68 68) u108 108),Z1933,Z1933⟩,⟨(R u127 Z2840 127),(R (R Z7164 u108 108) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4155 u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u94 Z1111 94),Z5315,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2146,Z6536,Z2146,Z2146⟩,⟨Z3094,(R (R Z7545 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z426 1),(R Z4752 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z5478 u102 102),Z1401,Z1401⟩,⟨Z2348,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3273 63),Z7744,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5057,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5722 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z7013 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R u18 (R Z886 u17 17) 18),Z5176,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,⟨(R Z2906 u116 116),(R Z7374 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4254,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z5345,Z1235,Z1235⟩,⟨Z2171,Z6598,Z2171,Z2171⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4778 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1442 u90 90),(R Z5530 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u48 Z2465 48),(R (R Z6815 u68 68) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3327,Z7799,Z3327,Z3327⟩⟩,⟨⟨(R u94 Z703 94),Z5077,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1798 100),(R Z5796 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3635⟩,⟨⟨Z960,Z5211,Z960,Z960⟩,⟨Z2022,Z6244,Z2022,Z2022⟩,⟨(R u113 Z2953 113),Z7419,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5245,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2095,(R (R Z6372 u24 24) u88 88),Z2095,Z2095⟩,⟨Z3005,(R (R Z7506 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4378 u90 90),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u18 Z1308 18),Z5398,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2231,(R Z6688 u108 108),Z2231,Z2231⟩,⟨(R u126 (R u94 Z3221 94) 126),Z7612,(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4811 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5570 u90 90),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u113 Z2536 113),Z6939,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7845 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),(R Z5108 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u102 102),(R Z5968 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2792,(R Z7132 u108 108),Z2792,Z2792⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4022 u72 72),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1069,(R Z5283 u102 102),Z1069,Z1069⟩,⟨Z2134,Z6426,Z2134,Z2134⟩,⟨Z3068,(R (R Z7532 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z354,(R Z4519 u102 102),Z354,Z354⟩,⟨Z1381,(R Z5445 u102 102),Z1381,Z1381⟩,⟨(R Z2317 u47 47),(R (R Z6743 u68 68) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3254 127),Z7644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4868 u72 72) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),Z5656,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6977 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),Z5146,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1937,(R (R Z6018 u68 68) u116 116),Z1937,Z1937⟩,⟨(R u127 Z2849 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4191,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1129,Z5324,Z1129,Z1129⟩,⟨Z2150,(R Z6552 u108 108),Z2150,Z2150⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7549 u24 24) u88 88) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4759 u72 72) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨Z2355,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2355,Z2355⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7752,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z671,Z5062,Z671,Z671⟩,⟨Z1737,Z5732,Z1737,Z1737⟩,⟨Z2665,(R Z7019 u116 116),Z2665,Z2665⟩,Z3593⟩,⟨⟨Z917,(R Z5194 u90 90),Z917,Z917⟩,⟨(R Z1998 u47 47),(R (R Z6114 u24 24) u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7398 u24 24) u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4270,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1256 u17 17),Z5356,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2181,(R Z6612 u108 108),Z2181,Z2181⟩,⟨(R u127 Z3164 127),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z484,(R Z4784 u72 72),Z484,Z484⟩,⟨(R Z1468 u30 30),(R Z5536 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6824 u68 68) u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3357,Z7813,Z3357,Z3357⟩⟩,⟨⟨Z708,Z5082,Z708,Z708⟩,⟨(R u100 Z1845 100),(R Z5802 u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2739 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨Z966,Z5217,Z966,Z966⟩,⟨Z2028,(R Z6276 u108 108),Z2028,Z2028⟩,⟨Z2961,Z7472,Z2961,Z2961⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30745 ok30745)
