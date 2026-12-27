import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s32715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955024183312) (lf 57349) (lf 57349)) (node (lf 1315106069458231330) (lf 11274616856) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102158438020456222074355730) (lf 14362001466) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 6789068428839538032652) (lf 7986896951) (lf 7986896951))) (node (node (lf 92918464454791) (lf 927833893154439208) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943850287122169870) (lf 131949717749784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 16107143280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 114359142055956) (lf 1958079) (lf 1958079))) (node (node (lf 79724190736521) (lf 13825761358) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558553) (lf 819747495453573160) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 120959097602084) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 107763548586026) (lf 3326245) (lf 3326245))) (node (node (lf 10330428896601853558792) (lf 783705503892357136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486466157489704943750) (lf 95665833639982) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 666607514057605128) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 8117504242315940200504) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335435) (lf 92369915805720) (lf 1335435) (lf 1335435)) (node (lf 127004935774343) (lf 1116988373152940056) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327672045651) (lf 15033172032) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 882782497342357516) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403029131) (lf 95662008434734) (lf 10403029131) (lf 10403029131)) (node (lf 35737416572945) (lf 1116988373152940060) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810525) (lf 1117024657305698416) (lf 1810525) (lf 1810525)) (node (lf 141303889133792) (lf 97859890708516) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 3422724115) (lf 1597564) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 1008898681950699560) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 882810542271004722) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 936849882931986480) (lf 3162419) (lf 3162419))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173398212802) (lf 9150539919346505515054) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132188794928) (lf 909801896485879816) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3473761) (lf 129755526299716) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 119859854393368) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 524312) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832804037) (lf 1117012562409111616) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 7748569336651822268428) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206980094371930116) (lf 107214598045750) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133602945163411) (lf 8322023452) (lf 133602945163411) (lf 133602945163411)) (node (lf 15034196186) (lf 12818907144) (lf 15034196186) (lf 15034196186)) (node (lf 3326221) (lf 13288128548) (lf 3326221) (lf 3326221))) (node (node (lf 15944596496403) (lf 1117012567442522202) (lf 15944596496403) (lf 15944596496403)) (node (lf 11806492703664705503264) (lf 9150539916047970631720) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925227) (lf 1098986074036666436) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 990902974870536240) (lf 3522875) (lf 3522875))) (node (node (lf 1564833) (lf 116557896908816) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 12214337590) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 945830694041813000) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 8707809073069113884752) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208302727) (lf 119852807512092) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 1008919572671741976) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 123159530176596) (lf 14430036119) (lf 14430036119)) (node (lf 1007727) (lf 882786895388868628) (lf 1007727) (lf 1007727))) (node (node (lf 13892722831) (lf 117660831105082) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 1080981565829988380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450596896) (lf 105013292859412) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522841) (lf 936839987327270950) (lf 3522841) (lf 3522841))) (node (node (lf 3691175943) (lf 1116971880478343184) (lf 3691175943) (lf 3691175943)) (node (lf 125357547602052) (lf 819750798014988334) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930667) (lf 14966997074) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490121) (lf 1099008059235991600) (lf 3490121) (lf 3490121))) (node (node (lf 2214797329) (lf 92361661317144) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192721) (lf 8855392018564662329398) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187077582389332) (lf 8117459179931387346952) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375485) (lf 134156257230956) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 89619861815312) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 1008898681950502936) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361361107) (lf 1015866) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 81373255860236) (lf 16712130803) (lf 16712130803))) (node (node (lf 756683911430455428) (lf 981877088682983464) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 92363272028188) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 9150666037728258162766) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 120956211920916) (lf 8658067569) (lf 8658067569))) (node (node (lf 114908697043081) (lf 14228676692) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 8264961092519480180776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 105014769352746) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 8117504234619358806058) (lf 3162411) (lf 3162411))) (node (node (lf 1946378259) (lf 7895990169053459496976) (lf 1946378259) (lf 1946378259)) (node (lf 5436383241) (lf 123156980039726) (lf 5436383241) (lf 5436383241)) (node (lf 16040911055) (lf 7305577260705321746440) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 120958627840056) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 107214061027352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 12214255640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 1008919572671742016) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 990868890009862156) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 11215908654132681310224) (lf 963870381587218460) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398294557) (lf 1826879) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260675) (lf 114354578391076) (lf 3260675) (lf 3260675))) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 113260972589096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443613413) (lf 14966734898) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 1062950674377408560) (lf 3309875) (lf 3309875))) (node (node (lf 10478164982626875817996) (lf 963849490866323472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 9150566940944269787182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124990160) (lf 1062924286098178056) (lf 132507124990160) (lf 132507124990160)) (node (lf 3162467) (lf 115462009143366) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 136352529055768) (lf 13221666949) (lf 13221666949)) (node (lf 10920724719606218129416) (lf 123151745286168) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14295802005) (lf 123153624596544) (lf 14295802005) (lf 14295802005)) (node (lf 68727732084845) (lf 120955675049996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 1466517) (lf 14630469660) (lf 1466517) (lf 1466517)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 1062960569982205988) (lf 3490065) (lf 3490065))) (node (node (lf 10182981046451145187346) (lf 1117024659922944112) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 13289119814) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 990906273405468720) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 131951059927056) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125265038) (lf 1008906378532094006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 1098953083654111240) (lf 16443662515) (lf 16443662515)) (node (lf 3178869) (lf 9003002014245277368400) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11208417415) (lf 136352529055772) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 1080980466318344216) (lf 1400973) (lf 1400973)) (node (lf 16711868629) (lf 123159664394326) (lf 16711868629) (lf 16711868629)) (node (lf 115457138689183988937637950) (lf 990873288056373268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706439) (lf 548928) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 1117024657037197340) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345474257) (lf 891817739512496148) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077))) (node (node (lf 14429642899) (lf 9663905808) (lf 14429642899) (lf 14429642899)) (node (lf 5839118407) (lf 954858784151781422) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441399517284) (lf 1062970471157170268) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260747) (lf 115460666966066) (lf 3260747) (lf 3260747))) (node (node (lf 6509830161) (lf 4295196696) (lf 6509830161) (lf 6509830161)) (node (lf 132506252353681) (lf 8855401025763917086774) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905641320661) (lf 111059801817096) (lf 136905641320661) (lf 136905641320661)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 819750793317302296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605092909203) (lf 1080987063388209210) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 891789696731217932) (lf 16577880279) (lf 16577880279))) (node (node (lf 1138699) (lf 1080956280485314600) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1080956277062172700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 1080980467123880020) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 134150351650836) (lf 8658034785) (lf 8658034785))) (node (node (lf 7674566190327676371080) (lf 14631329882) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279021593) (lf 92363272175656) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 105015306240048) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 882803388063301680) (lf 3326251) (lf 3326251))) (node (node (lf 6107389979) (lf 783705508321542160) (lf 6107389979) (lf 6107389979)) (node (lf 180325276221448) (lf 7822347324439237607470) (lf 180325276221448) (lf 180325276221448)) (node (lf 1974385) (lf 8117233999950018412552) (lf 1974385) (lf 1974385)) (node (lf 3440987) (lf 108864805060676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 4496818200) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080963973643681816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 1008922871206674496) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 7674674273965792755724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7453250302387237781643) (lf 1008913530592428078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 475164) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 74771018842120) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326211) (lf 129749620228132) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 113262784905294) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 123156577386536) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1098983324787834936) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 945863679390810160) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 927820693310537744) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 9150666020136072118318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 93467615510536) (lf 1990771) (lf 1990771)) (node (lf 3342691) (lf 7748569370736682729546) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 107214597963804) (lf 4764803079) (lf 4764803079)) (node (lf 11342758024) (lf 13825064984) (lf 11342758024) (lf 11342758024)) (node (lf 1761367) (lf 116562057658446) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 81367081975828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301739535) (lf 1008913531129298998) (lf 5301739535) (lf 5301739535)) (node (lf 16443187349) (lf 1015836) (lf 16443187349) (lf 16443187349)) (node (lf 1843423) (lf 882810539720867852) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 990907372917112868) (lf 3277077) (lf 3277077))) (node (node (lf 14295408787) (lf 819734300642705424) (lf 14295408787) (lf 14295408787)) (node (lf 1663171) (lf 1080956277868068904) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 14966931530) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 990907372917112880) (lf 3547567) (lf 3547567))) (node (node (lf 1564815) (lf 7896161305839299887120) (lf 1564815) (lf 1564815)) (node (lf 7583965263) (lf 116560447045686) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 7748461248061741924360) (lf 16846315699) (lf 16846315699)) (node (lf 3252619) (lf 120960372670546) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 878301994170105896) (lf 1122313) (lf 1122313)) (node (lf 15839084684) (lf 1080981565829988376) (lf 15839084684) (lf 15839084684)) (node (lf 15034138836) (lf 123159932829786) (lf 15034138836) (lf 15034138836)) (node (lf 2105567) (lf 7674674278363839266836) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854093) (lf 116559171977280) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 783718698434543656) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 990896931314827284) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 120957419880486) (lf 3473695) (lf 3473695))) (node (node (lf 963870385950048390) (lf 756683906128085008) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768159698950) (lf 1116988373153038382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 16376389748) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 7305793459875714990136) (lf 3440975) (lf 3440975))) (node (node (lf 303139) (lf 123151744991256) (lf 303139) (lf 303139)) (node (lf 1080987069898670224) (lf 9150666024534118629430) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712114405) (lf 115457848393736) (lf 16712114405) (lf 16712114405)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 1008913528579162128) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 927837185984806936) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206032956583854226) (lf 13825065024) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 91268860657676) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885804043) (lf 878301994572759086) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688745) (lf 927837185984806940) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191345281055680184474) (lf 1080981566635507798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 93461709930532) (lf 8657838145) (lf 8657838145))) (node (node (lf 936836693155217544) (lf 16643981347) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136901614297257) (lf 11274813480) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 115461539381296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 1098976173398310960) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 7822239221555506102288) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691862294538) (lf 9150512897748741242926) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242064) (lf 74770012209160) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3318163) (lf 114362363281476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 548888) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 116553870163992) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916693) (lf 1008923970718318656) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 107761535320076) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 107214597996598) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 117653516058652) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890978005) (lf 828737104602660872) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178765) (lf 12348489764) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 981902379597906006) (lf 14161240211) (lf 14161240211)) (node (lf 35737953509409) (lf 8265069178910537269288) (lf 35737953509409) (lf 35737953509409)) (node (lf 16577781959) (lf 990899682979577924) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 1098986069003108400) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572614215221262) (lf 1080943082922835984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858300559) (lf 12214288438) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 882780298319101960) (lf 7852679219) (lf 7852679219)) (node (lf 3342701) (lf 129755928952906) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4765048839) (lf 1335324) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 15033171992) (lf 1400875) (lf 1400875)) (node (lf 14430134471) (lf 131955220676686) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025498824900700) (lf 1062930883167944724) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5301985295) (lf 100066497888310) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 1117005965339246620) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 990896930777956364) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1062970465587003428) (lf 3408153) (lf 3408153))) (node (node (lf 1677910035) (lf 927820693310210064) (lf 1677910035) (lf 1677910035)) (node (lf 11953940565910645915652) (lf 7822239238048180518958) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 14966980688) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 1062970465587003440) (lf 3342661) (lf 3342661))) (node (node (lf 2214830105) (lf 1008885489690476560) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 136351656640566) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 8117450172732132589576) (lf 68727597867123) (lf 68727597867123)) (node (lf 3506553) (lf 134154512400466) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1677860873) (lf 11274616867) (lf 1677860873) (lf 1677860873)) (node (lf 26941189316623) (lf 1080987063388209176) (lf 26941189316623) (lf 26941189316623)) (node (lf 16644833492) (lf 131956428636256) (lf 16644833492) (lf 16644833492)) (node (lf 2056383) (lf 108861583835156) (lf 2056383) (lf 2056383))) (node (node (lf 44533509398541) (lf 131954482479168) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 8264925063722461151272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 1098983322371915796) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 990885382684278826) (lf 3195173) (lf 3195173))) (node (node (lf 31337759285257) (lf 8264898028930557345808) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575865442498) (lf 963865983540789294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 7231754255613330292744) (lf 7449927727) (lf 7449927727)) (node (lf 3162451) (lf 8707746009480191049784) (lf 3162451) (lf 3162451))) (node (node (lf 1368227) (lf 783718697226534936) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 123151745286202) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543)) (lf 89619861536784))))) (node (node (node (node (node (lf 90117) (lf 878297594512916496) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 927833887449874456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410953392339) (lf 15033172026) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679))) (node (node (lf 92918464454789) (lf 927848736896958504) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943850287122137102) (lf 136347764326424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 16644014200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 8707800032884510294036) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 114908697059469) (lf 13826023502) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023607) (lf 100066832859176) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 1564708) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 108863060230186) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450345598984) (lf 783705504295010320) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5436399685) (lf 113261375242286) (lf 5436399685) (lf 5436399685)) (node (lf 16175194287) (lf 6272559592575707807752) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 114361557975096) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 107213658325016) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 95665833492504) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995624981) (lf 16107044928) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583224) (lf 909804095509233676) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11476770955) (lf 107214061174830) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446953) (lf 100059853537308) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725987057755) (lf 105012756471820) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 101158828245028) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 963883580894396494) (lf 5570207763) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 1080956277062369320) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564549) (lf 909832140035276850) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 945857082320945200) (lf 3195187) (lf 3195187))) (node (node (lf 10477894764999764770828) (lf 819734305340571664) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 981897982089117834) (lf 954858786836348974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 936823494652755976) (lf 132507192107217) (lf 132507192107217)) (node (lf 3490145) (lf 134153572876356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 123156241842200) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 113254932676632) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443482325) (lf 119855089664064) (lf 16443482325) (lf 16443482325)) (node (lf 16846315739) (lf 8117504218126684389388) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940491) (lf 12215148598) (lf 9731940491) (lf 9731940491)) (node (lf 1089971177395601554) (lf 13825064988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832845012) (lf 14966390792) (lf 14832845012) (lf 14832845012)) (node (lf 3375377) (lf 936859778536783908) (lf 3375377) (lf 3375377))) (node (node (lf 46731190509587) (lf 1080987066810892384) (lf 46731190509587) (lf 46731190509587)) (node (lf 96718788228421268019740704) (lf 954855488301465640) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 909835989198389318) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 13556596784) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 117657408552976) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297862) (lf 927841584031465526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 990866690986606600) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 9002956978249003581520) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 119859854393372) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 1080977167783411736) (lf 15772016811) (lf 15772016811)) (node (lf 118211661586583) (lf 131955623329876) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007711) (lf 909808493555744788) (lf 1007711) (lf 1007711))) (node (node (lf 11745222795) (lf 123156241842234) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1080987063388209180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305041) (lf 105013292957716) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 11140464678) (lf 3375389) (lf 3375389))) (node (node (lf 5838659591) (lf 79173158895632) (lf 5838659591) (lf 5838659591)) (node (lf 1026937276495052932) (lf 95661807058990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930661) (lf 1098993770618060882) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539273) (lf 8707746006181656166450) (lf 3539273) (lf 3539273))) (node (node (lf 4362346521) (lf 95660598853656) (lf 4362346521) (lf 4362346521)) (node (lf 132506252353743) (lf 9150539923744552026166) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936103172250681444) (lf 108860778528776) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047859728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 1080956277062172696) (lf 56628003266567) (lf 56628003266567)) (node (lf 120410819158163) (lf 1008922871206674490) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 76969035464716) (lf 16712130791) (lf 16712130791))) (node (node (lf 92368171745412) (lf 1008898681950502947) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 11274616860) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 1117005965608026190) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 8707854076080038838292) (lf 8658067553) (lf 8658067553))) (node (node (lf 114909770817677) (lf 14362632278) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953443865) (lf 8855256902879259574312) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 115460130095146) (lf 3244331) (lf 3244331))) (node (node (lf 1946378251) (lf 8264925050528321617936) (lf 1946378251) (lf 1946378251)) (node (lf 180325276237892) (lf 131953073193006) (lf 180325276237892) (lf 180325276237892)) (node (lf 16040911023) (lf 7453151213295266594824) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 8707854095871248138296) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1089541) (lf 107214597963800) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 954863182198259736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 1080977167783411776) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 9395634188) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (node (lf 11216124835161333678120) (lf 1080963973643681820) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725718605853) (lf 1564767) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 115454224236580) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 1080977171206242382) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 116559507521576) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 882810542673657912) (lf 15906676933) (lf 15906676933)) (node (lf 3326259) (lf 1098979471933243440) (lf 3326259) (lf 3326259))) (node (node (lf 270359) (lf 1008885487811117072) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 8855446057362144362542) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 91268592222216) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3228003) (lf 120959567364166) (lf 3228003) (lf 3228003)))) (node (node (node (lf 882786900221427845) (lf 92369915805724) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 101716168335497) (lf 131948912050200) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443416725) (lf 1117024657037197376) (lf 16443416725) (lf 16443416725)) (node (lf 68727732084829) (lf 9003001976861882023948) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1140973579) (lf 954863187500105782) (lf 1140973579) (lf 1140973579)) (node (lf 2007219) (lf 15033171996) (lf 2007219) (lf 2007219)) (node (lf 778331) (lf 105012756086796) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 945870276460675108) (lf 3522833) (lf 3522833))) (node (node (lf 10182981044251920580612) (lf 136350381604984) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 680003) (lf 9150593959243499175976) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 14966898758) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 13959299120) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 136349106503696) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 1080963973643763766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 7674647250169005228040) (lf 16577880275) (lf 16577880275)) (node (lf 3277173) (lf 129756331606096) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355901063) (lf 783718705078321192) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 1117009263874179096) (lf 1941675) (lf 1941675)) (node (lf 16711950551) (lf 131955757547606) (lf 16711950551) (lf 16711950551)) (node (lf 2105595) (lf 9932505108) (lf 2105595) (lf 2105595))) (node (node (lf 13892968591) (lf 1597504) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 136347764326428) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821457) (lf 909832138022010900) (lf 17248821457) (lf 17248821457)) (node (lf 3522845) (lf 108862791794726) (lf 3522845) (lf 3522845))) (node (node (lf 12282159239) (lf 1008885487810871312) (lf 12282159239) (lf 12282159239)) (node (lf 6912860231) (lf 963865983540740142) (lf 6912860231) (lf 6912860231)) (node (lf 16175177963) (lf 15839256684) (lf 16175177963) (lf 16175177963)) (node (lf 3293515) (lf 120958225186866) (lf 3293515) (lf 3293515))) (node (node (lf 6510092321) (lf 229400) (lf 6510092321) (lf 6510092321)) (node (lf 131956429430990) (lf 8855446061760190873654) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712114419) (lf 8117504215927661133832) (lf 16712114419) (lf 16712114419)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 95661404307480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056162730178) (lf 1117015860944044090) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 936825693676011532) (lf 16577880247) (lf 16577880247))) (node (node (lf 1006739467) (lf 1080971124227833896) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 92367298560028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 8265123247394833252438) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 828753594659684388) (lf 8658034753) (lf 8658034753))) (node (node (lf 936828446616682632) (lf 15033983072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511308769138242404392) (lf 11274764328) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925283) (lf 105015708942384) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 936846584397054000) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 819734300911386640) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 7896134300734210031662) (lf 1663051) (lf 1663051)) (node (lf 62129856946225) (lf 81372987424776) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490139) (lf 111063828348996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 13086752792) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 1116992771199516696) (lf 1384489) (lf 1384489)) (node (lf 14832804051) (lf 1080980466318344256) (lf 14832804051) (lf 14832804051)) (node (lf 16712114361) (lf 101164465455116) (lf 16712114361) (lf 16712114361))) (node (node (lf 1155085) (lf 1080971124630487086) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 136347495383068) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718556701) (lf 105012487553032) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408135) (lf 134148203610148) (lf 3408135) (lf 3408135))) (node (node (lf 12013723795) (lf 963886881576763476) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 131952670539816) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 891820491177246788) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 990899676335603760) (lf 3522871) (lf 3522871))) (node (node (lf 188431) (lf 954842291477413904) (lf 188431) (lf 188431)) (node (lf 100949364644900102929432590) (lf 1080959576402952238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 8707628889501600137224) (lf 7986913395) (lf 7986913395)) (node (lf 3178861) (lf 8117504252211544850506) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617368583) (lf 13086703644) (lf 2617368583) (lf 2617368583)) (node (lf 101166412513416) (lf 14227767320) (lf 101166412513416) (lf 101166412513416)) (node (lf 12617996332616565440534) (lf 117661569302606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020102025499227619436) (lf 882786895388770324) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301723147) (lf 1080971125167358006) (lf 5301723147) (lf 5301723147)) (node (lf 2007189) (lf 981897974504865820) (lf 2007189) (lf 2007189)) (node (lf 1827035) (lf 891817738975625228) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 14093533220) (lf 3293461) (lf 3293461))) (node (node (lf 14295408773) (lf 79168729710608) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 819750793585803310) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 945870283775557712) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 14093533232) (lf 3178821) (lf 3178821))) (node (node (lf 1826959) (lf 8855391997673941401616) (lf 1826959) (lf 1826959)) (node (lf 5436465169) (lf 117659958689846) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 8117396129536604045320) (lf 16309182643) (lf 16309182643)) (node (lf 3375481) (lf 8707854110164899299410) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541129293831) (lf 92369915953192) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 1008926169741606936) (lf 1433647) (lf 1433647)) (node (lf 136354475983060) (lf 131956025983066) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105535) (lf 8117396136133673811988) (lf 2105535) (lf 2105535))) (node (node (lf 26939175854089) (lf 123156241842240) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 95668786282536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 12819005460) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 909820588183650346) (lf 3490079) (lf 3490079))) (node (node (lf 13745439023113) (lf 756683906530738192) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023109831) (lf 11677466670) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 5460866824533992112136) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 7748515317645549535288) (lf 3457359) (lf 3457359))) (node (node (lf 319523) (lf 131948911755288) (lf 319523) (lf 319523)) (node (lf 1080987069898670224) (lf 1080963974449463350) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712114389) (lf 9002956938666584981512) (lf 16712114389) (lf 16712114389)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 1080953530431176720) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 954858784151683096) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056095482002) (lf 14227767360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 765688905688498188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033287691) (lf 107214061125678) (lf 5033287691) (lf 5033287691)) (node (lf 35737416622097) (lf 954858784151683100) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675162) (lf 9150666047623862812768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 936842186350477348) (lf 17249018097) (lf 17249018097))) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 927833887450071080) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 1564720) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 882806686598234160) (lf 3211569) (lf 3211569))) (node (node (lf 51129237069845) (lf 7896026197850478526480) (lf 51129237069845) (lf 51129237069845)) (node (lf 99740291233317385788735498) (lf 927837189072076846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510795824) (lf 801715503818375176) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375457) (lf 115461874925636) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 1597464) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 131948912001048) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510330785989) (lf 1080981565829988416) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 108861046964236) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206973497100812292) (lf 100059853537315) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388627) (lf 123151745286172) (lf 12282388627) (lf 12282388627)) (node (lf 123160135155924) (lf 1004411577682149384) (lf 123160135155924) (lf 123160135155924)) (node (lf 3244301) (lf 1062950674377408548) (lf 3244301) (lf 3244301))) (node (node (lf 14161436819) (lf 1080981571400237142) (lf 14161436819) (lf 14161436819)) (node (lf 70922862534705) (lf 8855364989270316662824) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577781927) (lf 13154902084) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 936857579513495600) (lf 3440955) (lf 3440955))) (node (node (lf 1319067) (lf 1116971880478670864) (lf 1319067) (lf 1319067)) (node (lf 131405666967751) (lf 954863182198292534) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 891787497708060680) (lf 7986896947) (lf 7986896947)) (node (lf 3285391) (lf 134153975529546) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79187223900077411688054791) (lf 1597468) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32438747488267) (lf 16107044888) (lf 32438747488267) (lf 32438747488267)) (node (lf 16577650899) (lf 136353267253326) (lf 16577650899) (lf 16577650899)) (node (lf 1056887) (lf 765693303735009300) (lf 1056887) (lf 1056887))) (node (node (lf 9731956875) (lf 107214598537270) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 1008922871206674460) (lf 65424767508531) (lf 65424767508531)) (node (lf 12986944728738600452128) (lf 12818939916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424537) (lf 15838576676) (lf 3424537) (lf 3424537))) (node (node (lf 1677910023) (lf 963849490866044944) (lf 1677910023) (lf 1677910023)) (node (lf 125908377182341) (lf 7896026214343152943150) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772246187) (lf 1062963874087403600) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1098999263142838320) (lf 3162439) (lf 3162439))) (node (node (lf 2214830097) (lf 9150666003643397701648) (lf 2214830097) (lf 2214830097)) (node (lf 7584096337) (lf 12214829110) (lf 7584096337) (lf 7584096337)) (node (lf 68727329415253) (lf 107761266884616) (lf 68727329415253) (lf 68727329415253)) (node (lf 3539321) (lf 129757136912476) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2751602697) (lf 11275624488) (lf 2751602697) (lf 2751602697)) (node (lf 61026184060967) (lf 1117015860944044056) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 111060607123476) (lf 2023663) (lf 2023663))) (node (node (lf 82209907356971112272592904) (lf 136350381572160) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 8855220874082240544808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 12818186276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 11408900138) (lf 3227941) (lf 3227941))) (node (node (lf 84626873552489231146975240) (lf 8855193839290336739344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 963883583311200390) (lf 1008901980485582894) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 7453115184498247565320) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 7748524324844804292664) (lf 3227987) (lf 3227987))) (node (node (lf 1400995) (lf 819747494782369816) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222141603906) (lf 131948912050234) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 134149546344456) (lf 8121147495) (lf 8121147495)) (lf 107212047581200))))) (node (node (node (node (node (lf 155653) (lf 819744752043212816) (lf 155653) (lf 155653)) (node (lf 1315106069256880132) (lf 954855485616750616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605092925651) (lf 16107044922) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 756683911430455428) (lf 963862690173468712) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 783718697226534940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510733439179) (lf 963883578277150798) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 9002947938064399990804) (lf 2105473) (lf 2105473))) (node (node (lf 114908697059465) (lf 14227767331) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 7600878305864728363048) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 1826852) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 7748542331546732412970) (lf 3211559) (lf 3211559))) (node (node (lf 10330428900450345582600) (lf 95667175669776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4765294601) (lf 116559910174766) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 666607514862911496) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 8117513249515194957880) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 95660598911000) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 100059450884120) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 16643981376) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756623416) (lf 936825693676109836) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 13624254603) (lf 11677319203) (lf 13624254603) (lf 13624254603)) (node (lf 62125695639569) (lf 12214255644) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332555816989) (lf 12818571312) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 107756703318052) (lf 3187075) (lf 3187075))) (node (node (lf 5570224147) (lf 963883583041880142) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957909034) (lf 1116985074618204200) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852564517) (lf 945860937054306354) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 990893079265738800) (lf 3227955) (lf 3227955))) (node (node (lf 85837127537679366701088780) (lf 79169132642320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053955576127045770) (lf 8855401021365870575662) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419347153) (lf 990866690986508296) (lf 141303419347153) (lf 141303419347153)) (node (lf 3514795) (lf 7748569368537659473990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 123158389325848) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 116553870213144) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832803989) (lf 1080987063388209216) (lf 14832803989) (lf 14832803989)) (node (lf 16846250203) (lf 114358605185036) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731940485) (lf 13087719478) (lf 9731940485) (lf 9731940485)) (node (lf 1515699) (lf 14227767324) (lf 1515699) (lf 1515699)) (node (lf 15034196180) (lf 860268902083624972) (lf 15034196180) (lf 15034196180)) (node (lf 3440913) (lf 945866977925742628) (lf 3440913) (lf 3440913))) (node (node (lf 15944596496389) (lf 1080987068958376032) (lf 15944596496389) (lf 15944596496389)) (node (lf 565315) (lf 8265105207707556298792) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 945864786217418822) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1098989367538040880) (lf 3375425) (lf 3375425))) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 8191291231262545068174) (lf 954863182198341686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 9127198728) (lf 16846332147) (lf 16846332147)) (node (lf 3506545) (lf 120960238452816) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208351879) (lf 123158389325852) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 113258019799064) (lf 15771984011) (lf 15771984011)) (node (lf 9076798001593970114710) (lf 136353669906516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 936830091722620948) (lf 974959) (lf 974959))) (node (node (lf 13892706443) (lf 524323) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1117015860944044060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821469) (lf 860288693830090772) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 7674674288259443916838) (lf 3391773) (lf 3391773))) (node (node (lf 5838921751) (lf 756683904920027152) (lf 5838921751) (lf 5838921751)) (node (lf 1026937276495052932) (lf 11677417518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 14765514844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 111062620389426) (lf 3162443) (lf 3162443))) (node (node (lf 6509830169) (lf 100059182235672) (lf 6509830169) (lf 6509830169)) (node (lf 123709085573265) (lf 954863184882860086) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724918087124272316500) (lf 8707754990291166740488) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 89619861864464) (lf 1106053) (lf 1106053)) (node (lf 56628540137479) (lf 1116985074618007576) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361377491) (lf 1080983764853276730) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 828739301008506892) (lf 16712130775) (lf 16712130775))) (node (node (lf 92368641532038) (lf 1008898686447255592) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260774) (lf 954855485616750620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 8855446078252865290324) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067521) (lf 9003001981259928535060) (lf 8658067521) (lf 8658067521))) (node (node (lf 114909770817673) (lf 14362894422) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023593) (lf 9150404808059149271080) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 909832139498405930) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 120957688315946) (lf 3260715) (lf 3260715))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 3959660571) (lf 3959660571)) (node (lf 1477224662940811272) (lf 136351119769646) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040714415) (lf 7674512142180183867400) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 129754720993336) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 4295254040) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 963870381587218456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 1117005965339246656) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 1098955282677366796) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624369291) (lf 954870335063883822) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1116992771199516700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057749) (lf 666607515869544456) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 120952453464100) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 1080977173353726030) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 117659019165736) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 945860937456959544) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 909834881834975280) (lf 3359031) (lf 3359031))) (node (node (lf 270351) (lf 1080943082922786832) (lf 270351) (lf 270351)) (node (lf 61028331806791) (lf 9150593962542034059310) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663541456) (lf 765686706665242632) (lf 140753663541456) (lf 140753663541456)) (node (lf 3260771) (lf 129755660517446) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1105927) (lf 107213658325020) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 136347495432216) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704470204565) (lf 131949717749824) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 129751768203276) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1140973575) (lf 954870335600754742) (lf 1140973575) (lf 1140973575)) (node (lf 1515669) (lf 16107044892) (lf 1515669) (lf 1515669)) (node (lf 778327) (lf 860285394758287372) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 990906273405468708) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046450943836164) (lf 79166716444688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1614019) (lf 1008898683830009896) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 990902981514461258) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 1062963868517138480) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 9664692240) (lf 1237135) (lf 1237135)) (node (lf 1712209) (lf 1116992771199598646) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 7231952413996934955016) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 134154378182736) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 15906201741) (lf 116556554731544) (lf 15906201741) (lf 15906201741)) (node (lf 16711950549) (lf 136353804124246) (lf 16711950549) (lf 16711950549)) (node (lf 2105591) (lf 1098959680723877908) (lf 2105591) (lf 2105591))) (node (node (lf 7600842263877932630150) (lf 113260637044800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 6715398561528040243240) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206689) (lf 936853735786283028) (lf 15101206689) (lf 15101206689)) (node (lf 3359007) (lf 7748569350945473429542) (lf 3359007) (lf 3359007))) (node (node (lf 14429642887) (lf 1080943082922541072) (lf 14429642887) (lf 14429642887)) (node (lf 6912925767) (lf 1008901980485533742) (lf 6912925767) (lf 6912925767)) (node (lf 16175177957) (lf 15839518828) (lf 16175177957) (lf 16175177957)) (node (lf 3342667) (lf 129754318340146) (lf 3342667) (lf 3342667))) (node (node (lf 15100813457) (lf 116553869918232) (lf 15100813457) (lf 15100813457)) (node (lf 123159329751184) (lf 9150593966940080570422) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662549) (lf 114358336749576) (lf 16443662549) (lf 16443662549)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 927831143100301328) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 95661806960664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043744303020015894674) (lf 1117024657037197370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 945832893064970252) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885787659) (lf 92369916493864) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622121) (lf 95661806960668) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003407790235) (lf 8855446079352376918102) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 936839987327189028) (lf 8657969249) (lf 8657969249))) (node (node (lf 936836693155233932) (lf 16107462768) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416639145) (lf 1080956277062320168) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 107764957872176) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 945853783786012720) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 819734301314039824) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 8265069182209072152622) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084186161) (lf 8707529810309797806088) (lf 70926084186161) (lf 70926084186161)) (node (lf 3539291) (lf 7748569367438147846212) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 286744) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 4295442456) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916741) (lf 1117009263874179136) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 7674728317161321299980) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944059559947) (lf 1116988376039227438) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289668611578869858322) (lf 524316) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12839492374438441861204) (lf 74773166325768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3457287) (lf 1062947375842476068) (lf 3457287) (lf 3457287))) (node (node (lf 14161207443) (lf 1008922871206674499) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 136350717116456) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 909834889686761540) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 13153894448) (lf 3277113) (lf 3277113))) (node (node (lf 778263) (lf 963849490866372624) (lf 778263) (lf 778263)) (node (lf 114912858300615) (lf 1116988373421981742) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 801715503818473480) (lf 8255348851) (lf 8255348851)) (node (lf 3244397) (lf 115462277578826) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764852231) (lf 10939269148) (lf 4764852231) (lf 4764852231)) (node (lf 101166412513416) (lf 14362001432) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104422856248672278) (lf 119860592590926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619420) (lf 936830091722522644) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3154239495) (lf 1116992774085738550) (lf 3154239495) (lf 3154239495)) (node (lf 134152768077972) (lf 1008919572671741980) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827031) (lf 909832137485139980) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 1062964968028782628) (lf 3326229) (lf 3326229))) (node (node (lf 116558232961156) (lf 79169132363792) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 819750793988456494) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 990906280049344592) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1098993765584617520) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627507527822) (lf 8855401004873196158992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 123157516910646) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 101164197019656) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424633) (lf 9003002015344788996178) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1677795335) (lf 107213658472488) (lf 1677795335) (lf 1677795335)) (node (lf 26941189349415) (lf 1080983764853276696) (lf 26941189349415) (lf 26941189349415)) (node (lf 16644751572) (lf 136354072559706) (lf 16644751572) (lf 16644751572)) (node (lf 2056439) (lf 8707691946493453205524) (lf 2056439) (lf 2056439))) (node (node (lf 26939175837705) (lf 123158389325888) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925158) (lf 7822203205952626606120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 14966489108) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 936842186350526506) (lf 3522847) (lf 3522847))) (node (node (lf 31337759301653) (lf 92368640737296) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393151111) (lf 927837185984954414) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 630578717038575624) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 8117450199120411656248) (lf 3490127) (lf 3490127))) (node (node (lf 352291) (lf 136347495137304) (lf 352291) (lf 352291)) (node (lf 131956429430928) (lf 524346) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443547861) (lf 120955406614536) (lf 16443547861) (lf 16443547861)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 1080971122617221136) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 1008901980485435416) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 14362001472) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 93467883945996) (lf 2039929) (lf 2039929))) (node (node (lf 5033517067) (lf 95661806960675) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446959) (lf 1008901980485435420) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029609626) (lf 1080987064193646688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018081) (lf 11408850980) (lf 17249018081) (lf 17249018081))) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475176) (lf 954855485616947240) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 778288) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 891813885987192880) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 8264961079325340647440) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314800843) (lf 8265096203806836424750) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 828737101985251336) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408225) (lf 120959433146436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 113262784528408) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 136347495383064) (lf 26940786663433) (lf 26940786663433)) (node (lf 134705007206611) (lf 1117010363385823296) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 8117477196528920117260) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094371930122) (lf 100066497396790) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16308953267) (lf 131948912050204) (lf 16308953267) (lf 16308953267)) (node (lf 123160135155924) (lf 909832137216704520) (lf 123160135155924) (lf 123160135155924)) (node (lf 3260685) (lf 13153894436) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 117660831416406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806208975238511067168) (lf 8265096200508301541416) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15503777959) (lf 14966882372) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 13288128560) (lf 3473723) (lf 3473723))) (node (node (lf 1319063) (lf 79173159223312) (lf 1319063) (lf 1319063)) (node (lf 114912858267791) (lf 1080963973643714614) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332435) (lf 909801896485978120) (lf 8255332435) (lf 8255332435)) (node (lf 3375473) (lf 8117513262709334491216) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597689991) (lf 113262784528412) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 16643981336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134423) (lf 13825441870) (lf 14430134423) (lf 14430134423)) (node (lf 1056879) (lf 93468420816916) (lf 1056879) (lf 1056879))) (node (node (lf 9731956871) (lf 1335354) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 1080980466318344220) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 14966423564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473689) (lf 16375513124) (lf 3473689) (lf 3473689))) (node (node (lf 3691192343) (lf 1008885487810838544) (lf 3691192343) (lf 3691192343)) (node (lf 125358554259650) (lf 8264961095818015064110) (lf 125358554259650) (lf 125358554259650)) (node (lf 9224444023324234301610) (lf 1098992671106433104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424585) (lf 15838576688) (lf 3424585) (lf 3424585))) (node (node (lf 4362346525) (lf 1080943083728535568) (lf 4362346525) (lf 4362346525)) (node (lf 6510223377) (lf 8855364996966898057270) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867109) (lf 7453376393276635529224) (lf 68727597867109) (lf 68727597867109)) (node (lf 3187075) (lf 134155183489116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751668233) (lf 11274838056) (lf 2751668233) (lf 2751668233)) (node (lf 25841409253391) (lf 123153624596504) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 15033401440) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 7748569341049868779540) (lf 2023615) (lf 2023615))) (node (node (lf 82209907429036952849072140) (lf 136352529055808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 111063492804644) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 97867943788586) (lf 3260709) (lf 3260709))) (node (node (lf 10330320810210796666888) (lf 756683910557270032) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035941177349128326) (lf 1080959575597252654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 76974940848136) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 108863999754296) (lf 3277139) (lf 3277139))) (node (node (lf 1466531) (lf 92362869375000) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 136347495432250) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 666609713080860684) (lf 8121147479) (lf 8121147479)) (lf 756694357259911184))))) (node (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 981877083783626776) (lf 1368103) (lf 1368103)) (node (lf 118211795902611) (lf 16643981370) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 8117234002149041668108) (lf 7986667575) (lf 7986667575))) (node (node (lf 79174032212100) (lf 963877533915988008) (lf 79174032212100) (lf 79174032212100)) (node (lf 96218744414351) (lf 819747494782369820) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 8265123242996786741326) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 115458653700116) (lf 8658067577) (lf 8658067577))) (node (node (lf 88520417976457) (lf 14228414548) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 7896026211044618059816) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 12819152934) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 111062083518506) (lf 3424553) (lf 3424553))) (node (node (lf 1269787) (lf 7822203192758487072784) (lf 1269787) (lf 1269787)) (node (lf 5436399625) (lf 117659421818926) (lf 5436399625) (lf 5436399625)) (node (lf 16040943791) (lf 6567707497755597504520) (lf 16040943791) (lf 16040943791)) (node (lf 3473751) (lf 115461069619256) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597587) (lf 95662008287256) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 100059853537304) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734814781461) (lf 1015872) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756607032) (lf 945832893065068556) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446929) (lf 954863182198259740) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605909) (lf 107764958093380) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227907) (lf 111055640854564) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 1008919577168183374) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 92367298756648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 12819251250) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 12348489776) (lf 3277107) (lf 3277107))) (node (node (lf 10478164982626875818004) (lf 9664151568) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173196812426) (lf 9150548926545760272430) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 9127100424) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539297) (lf 114362497499206) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 131954482479128) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 117653516058648) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16443416773) (lf 1117015860944044096) (lf 16443416773) (lf 16443416773)) (node (lf 138004951548122) (lf 115458116829196) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 79174300680324) (lf 927841589735833654) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187379) (lf 14362001436) (lf 16443187379) (lf 16443187379)) (node (lf 1826911) (lf 105012755988492) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 13556596772) (lf 3457297) (lf 3457297))) (node (node (lf 46731190542357) (lf 123158389555296) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 8855401018067335692328) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 990900782491205702) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 945870276460675120) (lf 3408193) (lf 3408193))) (node (node (lf 1269903) (lf 123154966773776) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125297806) (lf 963870381587300406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 1062924286098276360) (lf 16443662547) (lf 16443662547)) (node (lf 3539313) (lf 8707854109065387671632) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355835527) (lf 136350381572124) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 1008922871206674456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101255893) (lf 14228095060) (lf 15101255893) (lf 15101255893)) (node (lf 974943) (lf 945837291111579668) (lf 974943) (lf 974943))) (node (node (lf 11745222791) (lf 1335360) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 123153624596508) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304993) (lf 882810540257738772) (lf 15101304993) (lf 15101304993)) (node (lf 3440925) (lf 101166210285606) (lf 3440925) (lf 3440925))) (node (node (lf 12282159251) (lf 79169132396560) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 927837185984905262) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 14967079004) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244363) (lf 114361155321906) (lf 3244363) (lf 3244363))) (node (node (lf 4362346513) (lf 3892543512) (lf 4362346513) (lf 4362346513)) (node (lf 132505178595473) (lf 8265105215404137693238) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936101522781798484) (lf 8117477194329896861704) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 107212047908880) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 92367298560024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410953375891) (lf 1117012562409111610) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 882782497342259212) (lf 16712130743) (lf 16712130743))) (node (node (lf 92368641532036) (lf 1008913530189774888) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 1008898681950502940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 1008922873085821012) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 129752305074196) (lf 8658034801) (lf 8658034801))) (node (node (lf 720655664502898824) (lf 14631067738) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 819747499480105000) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 12819185706) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 129753781469226) (lf 3309867) (lf 3309867))) (node (node (lf 6107144219) (lf 9150368766067990708240) (lf 6107144219) (lf 6107144219)) (node (lf 180325276237832) (lf 11677958190) (lf 180325276237832) (lf 180325276237832)) (node (lf 8855513644349823500462) (lf 7748299118475156291592) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 134152767569976) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 10939269144) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1008906378532012056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 113258019799104) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 7231952416195958210572) (lf 17249018101) (lf 17249018101))) (node (node (lf 13624500363) (lf 963877534318641198) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333628944) (lf 4295442460) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53332555767837) (lf 666607518017028104) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 393252) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 113260637421646) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 119858042454056) (lf 516155) (lf 516155)) (node (lf 134156258156740) (lf 12819300408) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424567) (lf 936856480001851440) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 9664200720) (lf 221207) (lf 221207)) (node (lf 100949364644900102929465414) (lf 1008901982364893230) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663525072) (lf 8117333079141820743688) (lf 140753663525072) (lf 140753663525072)) (node (lf 3309923) (lf 134153707094086) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 107214061027356) (lf 2617319431) (lf 2617319431)) (node (lf 12349415590) (lf 8322023448) (lf 12349415590) (lf 12349415590)) (node (lf 9003002017000365523092) (lf 136347764326464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366109) (lf 134149814779916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3154255887) (lf 1008906383028650038) (lf 3154255887) (lf 3154255887)) (node (lf 2007225) (lf 16643981340) (lf 2007225) (lf 2007225)) (node (lf 778319) (lf 860288693293219852) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 13959299108) (lf 3227925) (lf 3227925))) (node (node (lf 10182981046451145187332) (lf 783705503086870544) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 13557555274) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 1098992666072973360) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 8265069165716397735952) (lf 1564823) (lf 1564823)) (node (lf 6510223439) (lf 100063880151094) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 7305739390291907379208) (lf 16846315731) (lf 16846315731)) (node (lf 3342709) (lf 9003074071839315427408) (lf 3342709) (lf 3342709)))) (node (node (node (lf 7305658333200028598407) (lf 819747502097350696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 1008923970718318616) (lf 1941645) (lf 1941645)) (node (lf 136354475983060) (lf 14362312790) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105583) (lf 7305739396888977145876) (lf 2105583) (lf 2105583))) (node (node (lf 1187857) (lf 113262784528448) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 783718698031890472) (lf 100617327796375) (lf 100617327796375)) (node (lf 9445746397716005126304) (lf 945860935041040404) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440927) (lf 114360350015526) (lf 3440927) (lf 3440927))) (node (node (lf 14429905047) (lf 6420223621556246741008) (lf 14429905047) (lf 14429905047)) (node (lf 56630687883271) (lf 1080959575597203502) (lf 56630687883271) (lf 56630687883271)) (node (lf 131957302051044) (lf 16376127604) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359055) (lf 134152364916786) (lf 3359055) (lf 3359055))) (node (node (lf 15033704592) (lf 119852807454744) (lf 15033704592) (lf 15033704592)) (node (lf 131955422773392) (lf 1008906380411404342) (lf 131955422773392) (lf 131955422773392)) (node (lf 136905641205973) (lf 8117513223126915891208) (lf 136905641205973) (lf 136905641205973)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1008895936393117712) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 11677319192) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929188018558074372242) (lf 136347764326458) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 9395535884) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033271307) (lf 107213659013160) (lf 5033271307) (lf 5033271307)) (node (lf 26941189333009) (lf 11677319196) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029675210) (lf 9150666042126304673878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 11140382756) (lf 8657969217) (lf 8657969217))) (node (node (lf 936836693155233928) (lf 16107724912) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711622839) (lf 92367298707496) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 111063492804656) (lf 1990819) (lf 1990819)) (node (lf 3522863) (lf 11945787440) (lf 3522863) (lf 3522863))) (node (node (lf 119857170497674) (lf 100065222246416) (lf 119857170497674) (lf 119857170497674)) (node (lf 12175328513094792527882) (lf 8855364992568851546158) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722499121) (lf 765686706262540296) (lf 62129722499121) (lf 62129722499121)) (node (lf 3277149) (lf 8117504248913009967172) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630618117) (lf 1335320) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 475160) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443416787) (lf 116556554731584) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315284664) (lf 8117450174931155845132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944059559941) (lf 107214061666350) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920813158002606098) (lf 113254932676636) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12839492372788973043740) (lf 105012487651336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293449) (lf 936849882931986468) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1080980471888609364) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 11275305000) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1062957271447273520) (lf 3359035) (lf 3359035))) (node (node (lf 516111) (lf 1008885487811166224) (lf 516111) (lf 516111)) (node (lf 131405666967755) (lf 100059853570102) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 828737101985349640) (lf 7852679251) (lf 7852679251)) (node (lf 3309933) (lf 120959835799626) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617434119) (lf 13086752796) (lf 2617434119) (lf 2617434119)) (node (lf 12349415560) (lf 14630469656) (lf 12349415560) (lf 12349415560)) (node (lf 12618104422856248573974) (lf 123159127523406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227553884) (lf 9932406804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5301723143) (lf 1116999922186387510) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1080977167783411740) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 945860934504169484) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 14764703780) (lf 3375385) (lf 3375385))) (node (node (lf 1237015) (lf 9663873040) (lf 1237015) (lf 1237015)) (node (lf 5704818693) (lf 100067235512366) (lf 5704818693) (lf 5704818693)) (node (lf 16846250187) (lf 13960208464) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 14764703792) (lf 3293509) (lf 3293509))) (node (node (lf 1318945) (lf 8855446040869469945872) (lf 1318945) (lf 1318945)) (node (lf 53331750412305) (lf 131953610063926) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 7748515291257270468616) (lf 2007157) (lf 2007157)) (node (lf 3449251) (lf 129756465823826) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 92369916002344) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189349391) (lf 119855089664024) (lf 26941189349391) (lf 26941189349391)) (node (lf 16644833494) (lf 14630748250) (lf 16644833494) (lf 16644833494)) (node (lf 2056431) (lf 107762072190996) (lf 2056431) (lf 2056431))) (node (node (lf 44531361882121) (lf 131952334995520) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 7895990182247599030312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 1062954525352886292) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 945849385739485226) (lf 3178789) (lf 3178789))) (node (node (lf 18143619751945) (lf 7822176171160722800656) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023044231) (lf 954858784151830574) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 630578717843881992) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 107764488110136) (lf 3539279) (lf 3539279))) (node (node (lf 417827) (lf 8321728536) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 113254932676666) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498644) (lf 9003001974662858768392) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 13086457880) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 1080959575597105176) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 14630469696) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 828739301008605196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9597722763) (lf 95668450885678) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 1080959575597105180) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956382669815962) (lf 1117015861212676192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 1062942977795899428) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 963862685005905960) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 134153237332016) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 909828284765110320) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521685) (lf 8855256889685120040976) (lf 51129505521685) (lf 51129505521685)) (node (lf 120410416439435) (lf 8855392014166615818286) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323012656) (lf 891787497707962376) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3440993) (lf 9003002007648207601732) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 116553870237720) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061861) (lf 8321974296) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510330785941) (lf 117656066375744) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255266907) (lf 111060070252556) (lf 8255266907) (lf 8255266907))) (node (node (lf 1206980094170578948) (lf 100060054945846) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308920467) (lf 136347495432220) (lf 16308920467) (lf 16308920467)) (node (lf 123160135155924) (lf 990866690986729480) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293453) (lf 990900775847247908) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 1008926176385433690) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705568800) (lf 8855392010868080934952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1108016365720617126) (lf 1062957277017636932) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506491) (lf 936859778536783920) (lf 3506491) (lf 3506491))) (node (node (lf 1319055) (lf 113259361976336) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 1116992771199549494) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 936823494652854280) (lf 8255332403) (lf 8255332403)) (node (lf 3441009) (lf 115462680232016) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10134560903) (lf 117660831105052) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 1015832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16577650887) (lf 117661971955796) (lf 16577650887) (lf 16577650887)) (node (lf 1007735) (lf 828743699055116308) (lf 1007735) (lf 1007735))) (node (node (lf 11745239183) (lf 1597498) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 981902372551442460) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095471648) (lf 1098983321835044876) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490073) (lf 93469628776486) (lf 3490073) (lf 3490073))) (node (node (lf 5838675991) (lf 1080943082922508304) (lf 5838675991) (lf 5838675991)) (node (lf 116561454579844) (lf 8855256906177794457646) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941613) (lf 14094426194) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 16375513136) (lf 3457353) (lf 3457353))) (node (node (lf 6509830173) (lf 1116971880747565072) (lf 6509830173) (lf 6509830173)) (node (lf 7583965201) (lf 8265096208204882935862) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 7674737322161552801800) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 9003074078436385194076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 13087604776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91277957943850287122169894) (lf 1117024657037197336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 104575551798932480008470554) (lf 136355548954736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958111) (lf 8117504222524730900500) (lf 1958111) (lf 1958111))) (node (node (lf 82209907429036952849072136) (lf 10939760704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953558569) (lf 783718702461075496) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 114362027737124) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 101166478721066) (lf 3309861) (lf 3309861))) (node (node (lf 10330428900450345598996) (lf 6715398548333900709904) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035945575395639430) (lf 1116988373153087534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 9002641686692668473352) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 111063023042616) (lf 3293523) (lf 3293523))) (node (node (lf 1315073083908046852) (lf 92363272028184) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438020455122562727954) (lf 8322023482) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 666609713886167052) (lf 8121147447) (lf 8121147447)) (lf 878294295977984016))))))
set_option maxRecDepth 524288 in
private def p32715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8e1978322864f0cbc1934329865e0ca2240c4cb09011156266845488a713342294457899a115a1d7c4cf075d0ece26783b287330d241cc439586920e521ffc34b07fd438e26484dc89b7132426d4365869a0d92862c1eb21890d8e1a68362a15f07e485750b386a642ca839c53d20e5420e0f49082a0af1a6482b506f86a241ba83ac5d320e941761a8905ca05b0d1481642058a420812870c063207d414e1979052a0cf0d448334361869a0d82808c3372021437e02390028e470124391428d866e0a32149c33705250f2e26b83ca892f134c24b435f869a0d7a1aec34d06b90ea61a883a887470d441d143a186a20e821e2c4d707890f0e26b83c28793135c1e442f5866a0bd217cc33505f10bee19a82fa88270d4c209422f83f208ba115c1f9045508c60fc823088370d4c20d441586a61052114c1f904510dfe1a7837e88cb135423242f3866a0bca17bc33505ed0b0e0fe82c284cf07ec1334381869e0e021bec34f06f90de61a7837886f70d3c1bd43a586a20e921d3c351074d10661a98418893f134c24f449b89a6126a24cc4d309311276269849c89df13442775035866a40d2226c049089943762c185aca1b7045c032822ca1b305fc86bc79f0db71f5c36d428f845208bc29b828e810b0a2c07380df0109435624481d48e0f1f5c38350d38e621e263d287888e5f1f5c39750d180ca0752867c7cd0bc943362c185a68f9b1d5c3e650cb8da61f32864c53b0c6d0d962958364a18f039c0718028a18b132434c84dca1871a6425781471d1a41b485f441786a6105a860c33701be404285fc1dd217b06340d34f9b886210a47cd50bb81b6075285cc1df0f4e069c375c7510dd52c360f58b0ca16f064432083f90901138626484e086c7010c1b14fd58afe15f428c4f9f8f3e1f563eb87d49d1b13240ef84af09b927ee7468f9f13fe0c0c4fd4f9f861e0c245804e8d86220c1c1868a2694673a347cf84271fa9105e2e98416941b28cc50650b59e7239b42138f54882f04ec20b4b0d89921a6426e905906811c462a3809509f609743d887430e2128ce519830b06022c32519cb25060a2f32506ca33141a0bfc52650b382621062858c4d509a211ca857c061045d42b629d85370d050ade0fb82b6a1570a7c5bf50a986a604c420b50a786a6105a35bc7990d6d23be441883d061623ba852c83b061623aa851c0410115428617c816b0115427e067828285230cdc148509d851a426e2c585870a31097e0fa809504bd42666398c81094631e284bc6890ca9425601b90938a3e0d623abc7990ead42460918039085240a4810814a8da71e64369508f86221792846c7590dab1d0c36a4df3a11a10bc2118df2a11b37bc2148df6a117141c2848646a11313fc28086469fef14f47fb43c789a20f9407083c6a10f037c08a50858d1a0cfa841c4c90d2a0f8426f50818a42151c0fa8095040a097483fc7090ded41f60f6906aa0f7027412e472184c2098c1d341198fba1c82089c119037e044a83cc2990546260a83bc0e1022141d609d841a85c70cc41715057865a415a839c2e71fed41c60148ffd05820bda837c0a507451c4e3f78712a0db1e74372c7e50dc941ae06f8116a0d33aa477082391b7d08b60fc822ca0cf02941d24ff783f23fda832c557074a0e8401086430a31418e0d880fca0c3063c241505f8aee0a642cf500d89ae03ac806505d814a0e9a82dc4c903d6415c26f90598e9a1e8e3d287a2a0af07ac1a15055808a403c01450538c820644193436180920d82828c43102420532827c30b060a2f02826c0ab0a1a141c133504b8b0616aa824c7b50df5411e3c187ef0dad411628184ff074d410e3278568a08300b407b80baa07f140c27e837ca07b193c21785e6840b07c401a8204a07715142b3503983e2081281bc5470acd1ed63e887b48d571aac3e585e6a06b18640b782f68ecb1d943ee8752a06716441f750318eca1f7437b502f8212021a816c523007610c41ac502b8852048c0a650298a4a0812813c1df0372137437687ef0f3540961a585b702460ffa811c14d20431bf4368c7bb0da1407e0d080c0a03b057c2fe901b8306406631290178dbe1e943ec50158b0216aa809c1bf037a0a4433d82f8a023160c148408f866205742ff82e50c4a1cb43f787d2811b023c006808c8b5f0d4480845a98b5219bc2d750118ab602bc1d2500f825a04ac0ea500d8b1a0f1a805c337051d402626b858d0795401e26b83c68eb71f743b246a58d4a1d6a226c34d08991c263ee87088efb1aac3be47278d561c9a391c34d08920d7a382c7050fbe1c8a357c6af0e1d1dae2b487650fba1eca226c52d089a0d8a145c33705151abe357876aa00b0d341b147038fba1c0a801c34d06c11c96392870b8fa21c2a800c7a10d8f1f0c3634fff82d205b40144ffd82d6059c0144ffb89a6038406e80290816126c24c855707493fe6067829b01fd3fde036822e9feb1cdc3f787e086830cb41a04ff38102020c0144ff18b2e3e3247cc1f9003a142c118420383e2080a451cfeb11f2203c14f88a29fd73fac459829b10393fa67f488ea9fdb3fb47f7c3db07a2315a7f6cc7907ba27227f5c29d054e200a7f4c8ab053a245a7f3c06500d207524c7c29d054e263a7f2cfe51fce00b40188dfc9fcf3f946c080351ae53f960178033007235d27f1c1eb067d) (ReplayFast.packedGroup 6 0x6bc19451c7a38e069a8f2cc7b09622b3a8f1c041010d47860b382f2a3bf1dcc3d051dd83620c9a8edc4ad03ca43b687190ed0ca943be34590eea3b3431c14851d786a60d4424c51d58ae245ca8e9c0eb052147460d980fea39f181c1715109a212068a8bbd1770ee140f681e86e6a39b064c0ea51cb80e203fa8e4d0ff01fd46ee336866f2375471e374873ea27f063431e913f0351471636d86b4a3871fac32a51c184c2402a8dfc32f0e6e1acc193815705620bda8dec1c7093946e610b828d051619ec8dc51bb842e0a448dcc1cd05f143ee07590faa36f1b043ac51b58d5a1c3a8d0c0712341412e136904aa36743b487151b1838e045a8d7c04306bd46b636d87490685466e03584610a720dfa0d2c1d9028e061488481a49d1b077c0a3919b1d19444e0f59112a3571e143cf51a9828e06928d3c34103524696374874c9b87138c6e1472782b6056415b87270d51468e0388182a343081c12a519f82ba060a3b1c6cb0ec543d603d90f4a33b13848cdd0d7030946663088682a32f15ec1d845cd8b9a1a0a8cac57b0501464e0318086a3231bdc81c518f831a06a28c6c68d0681462e3ae838ea313076c8a4918789621a2c26f5185831a18f4194518383d61a6427051818d1a0d048bfc65722fb1f2c3a3517b8ebe1e828bcc21705f2073480851778f0a115a8bac07901fd45ce06481b10b4145c60f4807922df138486b8182a2db011c1af516b80e245a61038250a2cf1b6c3625165831a06a4372879d09b5458e80084e0a2c3020c0628112a2bf0cfc8838182a2bb3ff417c515b81b20eca8acc20705c9455e2d4826f022545562b68518a2a703140618028a2a3127c24e84030989453e1b4914d8c0e452e0b28456a29318f40c6832f09621a2c0ef84c90f361e7439b86e50f960ca419381a70352195c32a9029012a151c2dc81210ace1ecc38481190dea097415b86050af21eaa8a3c3e1054e444a8a2c1190dea0adc30285730f55450e26780d90d6545062bb829d224a442c2ce513f8cae1fae37587eaa27b06443208328a277099c138513984b209c289bc061045943be87784dea0c7418c0d451358a560d72899c15f030544c603d80fea25f14f41bf4111838e0442896c18f095644ae31d8482a25314841028569a09215a2841c1df21054406880859ca24f051c0d345a186520964805459b8b4219742cd512583ba448288dd11b22471d343d184e0a2431a5c1a0511f8d921d3288ec0df2015446e34c8340a23306847355083a106445e83681a8a22b037c87e51138d320d04888d05909bd443e3e0859ea2071a64881510d8aea0da41d9510b8e9e1f1a884c6e50db1440688084e0a20f1b7c3a6510586d20e3a881c30b0ea10fe60c7863b07f21202880c7a30f89427e84f80fea1ff1dbc36150fd8b06402a87dc58d201543e62bd8282a1ef0964059855f04e143d607f909f0b3d43ce31d8480a1e3438c877c65721db1f2c3ce50eb8e9a1e8c86246f18eae1bc2874c7ab0f35439e359879aa1cb017402f81d4a16f1ab437850a183721eb284fc6cb0f8d42762c083c8a127034407f50919d4a148c75950858d1641ee25890e2a0f3109473050718e7e1a2c25887a321c54196071828aa0c3160c146505b865241463a087a6a0870964194503d8db6060a814c6550a3a195a7fdc0db1ff51c460fa8710a04f0cd4838501f8992409a147c1f9051d404e19a90a09ff30cdc84e44dd8d2213727f1c033203d283628e903c93f7147482147f7865a416a047c309011d1fd626590b68fe70ccc84f47f193f628323f7c2a520f11fb619690848fcb07c484847e3868a424a3efc54920f51c861a887208fbb132c83047d78382404a3e8c03920511f0e29290388f4b0d4483247998076414215ac1f7056907fe0f881fe86870cb41a1428186660a0212ec1f504b90e6e1a4839a8f27079c7fc44df8992137a172c33105c908560f98214842307cc108421383e6084a107c1f3041d0a0e1998282872f0d241cb42e186620b82192c32f06490a16199828484ff0ccc13f420183e2080215cc1f705711d461968fe2867f0cb419f433d865a0cf21acc34506b10ff61a583fc86e30d1c1b843fb86960fea200c34b080111fe265847e8907132c24143b1899e0ec2376c7510dd91d3e3a8874e8e831d443a047338ea21cca38bc7510e2d1b863a886e08d971d4436541b98f4a06e2374c7a50dd11dd63d287748ec31e943c946c98f4a1b223a1c7a50ec11b7e3d286de80171d0c00547018e861c02360c7430d811cae3a1872a8d5b1e6435646bf8f321afa3bfc7990efd1ac63e186b08f831f0c3e047738f861dca3afc7c30ebd1e163eb87848ebb1f5c3ae47cb8fca1f8a3c7c7e50f1d1ce63f287388f571fbc3d546b38fde1aca3c6c7ef0f191e0e3f787828edf1fbc3b747378fde1cda396c7ef0e591eee3dd87ca8f2f1eec3cb47358f761cd23b3c7d10ecd1c763e8871c8d771f4435d471b8fbe1c6a37ac7dd0de91a8e3ee86a28ef31f743bc46698fe619a23d8c7f70cd11ebe3f886688f5b1fd433447ab8fda19a227dc7ad09f51ea63d584fa8deb1ea427d46f38f6213ea378c7af09f506e637981b88ddf1bc40dc46ed8dea06e235ac6ef03711ace37681b880b71acc02d46b18d6a016a005c6b100151ab6356800a8d531aa400546a78d4e002a351c6a30015)) (q (ReplayFast.packedGroup 6 0x32961b0823519c60d8411a8ca51a3e0b1c6894ca586c208d401e813b207234646529300a60708d468a53018b6e10a4091834b06c207cc19586f70dfe1bf43bc86d30f760ff41ff902b029617942f385fd02be18ec255818f03b21a1c312901d0fb2013c3b081b90d46026c24152ff86ce0f2297ec2371a914bee2128d2ca05f00fc81752f99a164bde13a8d14a5eb11f41cc52f3a092159a978d28304051ede97287b6a5df01848f152e58d7e4b4a95fc29f054e285294cc5c7214d359630e85e49aaf00f46a4c2031a0f4a6437f47e38dfe080a1b0c3610fc6330669d85271a051f8e1b08d07257e1f8c6818d3b1a9233046ab92e4998334bc6b28233048649946604d65a57e35246b292e5870a33026b2c03d04061bfc3ab8335066e018411884fd0a0e14246b287570d7e00f4137826b19b6343c04a92e51ade40b405d8cf301de478a976c46508ed359634086730cfa18dc2f9856f0b5a0d641698cf3085a49ec6b252eb8ee61e1a974c23125cf13f4283856ea5c74b8c3e752e58bee10741ac52e38e020802970c5290bee143c2b752dfa02e05fa96ec2a7053e2dda96dc309061e2f0296cc7550b724b563dd85e49aaf092c93247e39a76340c3f18cc1257e0e146a447e3807a35ac340867324ca08cc2d382030dfe1afc3ab87e3083a4afc6a483831aae4b542718d65085a107c6798d5f00824b5e0988154a5ab1a040e883eb07ea0f2c0778109259a336c68792d3812a02ea968c4e307e94b3e2838230a59b0cdc965c55b015e099a3c4c7890f594a2e67e83fc86c3341c1b0851b0a5a0cdc19a84fd0462140400c82c3001a0d7c6818d6f1a4e10d42248d5f251633ca964d26b14190d861b0900300863302963c2a7053e2dca819ca5d1a8f4b245ec4d45935e261414e89c8997b141c1d24361a58e01c468392bf0d02074419a833706c2437c801835d001a003c008802b086a11049608229046208cc283850904ce0e9c1618cdb079632f49658d471a8a40cc23e8ac8a5970da462a8d5f08fa3592963d2c706b94b26180830918494b1e0388d07257e073c0e881c10cfa10d42328a5521be01e408789c2a067334c67481a11a8d350e26780d90371348e4a8830312a934361d580ef206533f63bf86fe997b33ac6a18d0d197a33f4691834703ea0254028812124aa4b1635686fea587110427752c18cf2072421a844109354afe19a8337257b14f40368230a577021c95cc017018d4ade01e8527256b0d643ac870120714ace37b86ff0df61d6c35f87b5072e02ec1ec8566a56346940d352af88b211c2956c45906fd4aae04b9296a5530ed42d752a7890a4172952c4592547018c1bf52a1813a15241cc529f812e02fa94ec52d06b94a6e2718470a5331d5c1ac502f80c640ba94bc6ff0d7e02fa94ac44106c94a4e37e87bb0bc54a462598c26a51f138c25e528d84ee1aca945c5b9007240e437b811902420adc37e87bb08521f942f385e50d0e023a09dc3350276174c16152898a9e15ba943c0b322714a160ff92838d7602ea940cc4b06122f2a93fc7bd0b3d423e2dc8121211e0adc39481190da61f240a5830f0bc9423e181830124fd0c1e2dc8121060e0adc39481190da61f24847814a860f0c14183927f8296432c2f2527d812a02fa93dc4e3098949e62a3825e8d771aec37d50d3a1a648f293bc52b06c549d60d0814ca4e700e40a59021040542a622c90a8a4e3170409483fca4df14b42238362a4db40e42f2926b8f761bf2934c0432005499e2dc85e4a4cb0cd419b926380c208a2930c3e72139497e197863d0f5549763968744882314241be8410a4b707ec0fc828c8823104423245d18d36169a2e6c5d10b99496631e8656a4af138c1f651c18052431c8e05255807207fa929c52d21bd494634f81ed07d213ba927d00b0522098c10d8518a32f03648cb524d8cda19ec2d3524b8bfa057c22b50ed8d1643b2924c0db01ba00a288fd11f0685491e0c6863d064d491630b82faa4871a6491f524183b61e6c3d086b30d8e066407d523f83d20f74270523d8c0e0594172523b896206a291cc15f0bfa115291bc7390f5d48d679e83851e6948ce7ae8df904823b6a918c2431d5d48be6ea8eb904823c9a915c79f0f421f543e0922b0c4948b6258918520a2438a915c6650b311cce270921f0e661e9a914cffd00520aec17b5227886e119282ac0a303f64152912c3db079e2b5a911c1df031e129488bd11721c5488653e808f17dd48561849214a0b718f482d521f861205742ff82e4a43b0cbc31e85750f55486e0b7846493ef128c4fb521983ca060a90bc5fd0c4148560ae9202826b04e409a81d4a427102c2605211880611da907c0430115483652f84b113d5482e1e583eaa4132cdc58991851515481e0ae815f17a5481600780170115480e348916f83ca45ba606c63d0c763032900c66b0b5947fe03c919ea3fb163407583c8a39f05948e751fb865247e639c8746a3ef31ec1ed8c7ea0c7076c36486e920c51c862c690fb01d60a44390821904360dfc1e551f582ca181c0dc873105c547ce07382230521458e0f4916301fd439e264815f21ce1382079c18d065e076c07981a301e203d435a86db02f503ce37386e30db61acc079817aa3e319dc24d51d38b1a474a8f7c26b21f60fba8f6c28b039a0bea8f5c079030547a61f784eea3cf) (ReplayFast.packedGroup 6 0xffa2dec5bd0b820c9a666c0970a8a4aca368c6d10d791bbe35886ee9993048c0d0847d24fa0ffc3bc86b8994f408c1024ca3885216dc09181a108fa40ac1ff87790d992dde1bf8d888e531dfc39440f781ee0d7254dc54f074913ce283822c8803156c1d340f7808e010c024802b001e0034296852b06b603dc2008423085213ca3e9c31b08f11dae27183ea8e0b151423789051a1a159a279c02b07ee3f747f08edd1c9e37ec10286f70dfe1d6c35b86bf09e63d7c07a87050ed61f4c7dd8905812e02ea3e9c4e31ade35c427f802b001e0e9c1d2848b06560edc7d7805100fe05e423c84e71f1e18d4341476b9c9e37ec7af80f5022616a44e447059ebe393c2c885971f9a138c1fa83eb01c2043c1d581bd08de11c42738fbb06561192279c2411ebd100627f8e8f1d22395c6c98e090842081474486f70dfe1d6c35f84f31cf60e9c23d8e0908423a243bc85b709fa100493d8e808a9311e4273869b0d051006820800908020e1c228837f1cf113ce04b846f208202ec1d58e8101de495a273c4790c1a11c2237c0970a8a0e5a209c2c504ad03de28d84fd001a104c07b8fe11dba393c6fd820519fa048c015800d040a1bfc369814b029a05e40d08f8f1fba11bc22883fd0b820b147b7446f86fe11c47d784e3070e3f3207bc4ff0a3613f4015800f001a03dc76d8df91c9a07c427985b7024600ac007800d07fa0ffc228847b06fe0e9c7d68fb900a2025c27340f78b6e048c27f851b09fa0d2c07b8e171afa07c42a483fd07fe114423d837f074e38ec71f847d1c920e1c1b68e4509c611bc30e854525aa13ea2a4c1f109e71e04278c7010fa1139e0f885b702460d2c351800b0f921e0427940f78a92369c2db812309e20ff43bc87c9141a3b5c26284e309ce3b3c07b838713823b0483b837c89e315242db8123069611441bf8ec100a224141b684f107fe11ec1d38ec7012e151485b44f18ef21f2427885e48e071b540a545498b6e048c0f887d10dee1bf43bc87bb09e70ff42f2845109e3187423a44139d1e3a4472b8d931c1216dc10286fd0f76179c2f284130c9e18742288e8906fe39e423784e3070e3a02209c5b7040a1bdc37f86fd0ef21afc3dd83fd07f6179c004847b0c9e4104744928f1d010e6e30c921a865713fc27e83b506fa005c1d242b3812e15143b5839684f300d40188d78842b08d41014057890a42ca003cd0300ae084400342138fa61892108c527007a107495a4057800e1074681813b06c234846688ce700ae0b6416e82df1a5608441378d3f042600e409d8d21024233441348d0b20721bfc369814d0296076437d871d0dfa1eec37b81190a8e329c1b081f306560cdc2dc82b90bce283418f83210c9a4c340d48d1504f222843718235228a0aaa108c5250425015e1b09303007204841b08215041d001e681813b06c2015c6908cd119ce09a401c81211a16001c10892f7041d09f629285b90406096e15b81190ded08469818360841f083c37b820309e613c415b87050421083e38181191abd001e681820f19a204ec690836105b234ac12d800704270b3c6a0400786c209a468581f3085210bc69b8d3904de1f4469f8d150dee151c11a87090e061f7c12e8d35000e4a9c24282130a1e104c29984591a65096e1b08cd1042b09a497c420f99a2085409d8d2106c2334410782d91a5609a4685812103e60cdc5b48b77059e0acc6a0826f0fa234fc54d8ba30dee07743278119261908561348d0b25ee0d82107c2691a160d8419a833725ee2d6202bcd0302760d8401e8527041e3334662812100ae332412d8ccf05b208dc10186f70e06046415b84f70b62170410a8cd7009a0164669833708b20dfc8538507003e099a12dc25b08620b3c66f425b8a4e00f41b08d071a92080a02bc1211946149c01e83450736015c66782cf2616337a02bc36103e60cac19a833705b208dc5dd8b59178a080c18f827504fa096c37f86ad154e2f9402b81dd231a14c6359874487370484293803d084e10b42188cd719b2337c2e3839b059e333a1cdc36105b208dc10186f70e0604643ad82b7056a13e427b8211042a096c026805919a611641bd8413075611ec242839b19a9083e69392b7041e10b467944f58ad2080a107d2b7261e083c218930f09ea35bc1b08207066a0cdc1678d1b04ea34bc12782d915d913d61b08235046e347c1678d12841f0d84678820f19f213d411a8ce289eb10946778527007a0d8410185490dee13d429885330eb633a422c837906fe0eac00c841508f61214675809d0735083e293803d06c20b3c137903919ca33dc67186f705b208dc2a382750e121c0c107825c8a93149c01e834506c207cc2dc8425040633bc37b86f50a8215249538ceaa34f07748d3530f84d2343a986c2b705720b6418f81a9234a1fb2985c527007a0d840f98d070fa14c1e0949306a613149c01e9038a60f17041ff53059a861eb2980c03d25694bf63a787da84f30d84195827904f6428204cc6930685014e0f9809900a6002a6afc21109ee0ada660c703042504ee6818cc10275352611a8cca9a5b00fc95d42c78022007c063420f800e083a09dc2c919e60b1c69d813b1a5a109c6af4d2d86c200f497e4d1988ee329623a844309dd0b1e69d82c9194a33cc01e813b058e34b42138d48858f00f409d82c71956357c6b793010405))) (q (q (ReplayFast.packedGroup 6 0xd920cec47d260d00b6016819d09a213542f9847681a716dc377902a805b034c69e802d098e359c0ce84351ac2070c6ac84d309ae41bc6a8847d0975070e33f867109a2135c1f681c307d512ee26984d718aa13441e78c70805b034c69e802d0fd2352c66e84d109aa134c26b8471088210d42248d671ac233d40d084bb1aa211f4569836915bd12ee26984d707420ea627f9268805b034c69e802d1aa21c142208d6719ba112467a81a109aa135c5618ac707520da46a5402d99ba330c01680d31a7a12ec6b886f309a60d2404b85bf1ace067421a84491ac233d42db847d0246068443083ff00ea17963be86a88b7f034c69e84c789a213542208470897710740cec4d109aa11c2069cd7101a610743bd40d381a600f4682419b8c6e11da069cd710a460d643aa87bb033616dc2f2819b01a604fc1fb83550c3a42c422784d109a61302069cd71033616dc069852306b21d543dd8cf5097618742f3819d14e6359a02ac0550d4512ee6b8819b0b6e034c29183590eaa1eec2f0819d19ea359c26884d3088a12ea0cec47d0c9e16fc6a8419b81a635c429183590eaa1eec3a981190eb21bcc65484d5098e134c6b0835320ea34a40cd860319e9066e2dc86d50a460d143cc81210bce17940ec818f033a0ae415b84ab090205743c887950e5e1d04376921f00a64612069cd710a460d643aa87bb0eb21b543a98119068a1bcc65484d509a61c946b0835320ea34a40fb85b90e16359c3018cf50f3204842f281d903360adc06984b10bcd034e26884d5098e134c26b8c93190e059491c80d314ef1e1435a470b88661c2a539c44521611c963928d7093ef0c4480e47258a460d642db87550f76134426a87248c0710e4301477b886210943bd8cf493df151423e83948fd3135426b84f08fcf14ac86f47e588820d723e1c43506c51c0e38187588eff30dc648829d174516fe2df8d6c8ef7180c6b046f389a61bcc26884c08e4b359423b470b89a2134c25e470589a6135c1d183a1001e13fc80240d787aa296a069c0d301ae1a8a329d17d0ca51bce6b384d109a604421d4c4d509a6135c1bc837b0a0e005c1d446efa196179a367c21f0a31044608886cf14e612c453b46cf894a12ac53e41d381b246520e1c5a703a6070c295926921be043a358c3430d4f443c3a5466986f60de432cc00d09fa400a301c4d509a604c420a45bf89a6135c2bcc54f074113c6031837a89071a2c32c436f8bfa1a4c187834304bf1d24105c7d50c4906762df863d0571058e0fc824e824f01b4897411193de27dc4f840d58376044202dc0f719a6016c06a80430092360409185b7083a00ac00781631b420e9c23d83ff0f021b540934163808601246c0841d0056058a093d02b03421b3a06ac05b19a603dc06a8127033a14942db841d008600ac0078205194e1bdc37f86fb03421d6c3bc86bf0f6a0ffc23d83a70882379c3828ccd1bd5067601580d519a6149407b841d024e07c42db804306961f443f286f70dfe1bf43bc86d30f760ffc1fe902b0bce1794265815f033a06640d086870c7617f432b87e70fd21e143b084570906025c35680550372110465f412781aa334c292805b0b6e03dc20e8043009200ac00790390dee1de41ff847b074e362c23e812681ab012402181231b25016e66980f700860124015854100b603540918d811b161f0c37b875b06da049e2208d9081ab03dc669805b0b6e107402180490056003406a8d811b1607c429280972322141c2a0834b0ef21bd435183fd08a20dbc5bb40d599a603dc02180d50416097c278825f0a4a010c06a820b00b615042db841d00560d2c3c086f307fa049c1b787d10dee1a8c04b8de8824f0034283845106fe016c20e804300563774668812684bf010c02d85410b6e368412f877b0ece1b3c1b6c09725e9097e20e804307fe11f4367420b83e207d46d485511b2d035602d841d008600ac06a81f10415035628e85410b6e0d2c12f80d50de9097e015805b083a010c37b87d1041736840b1ccd10d9d0356015805b0a0e16dc20e8043001a0d2c3bc83fd08a20dfc06a86a306de377465181278882378206ac09706da377202dc5410b6e10740218049005600341a5854f0ab619a415881271b0236a46cb81230a3a07d404a870b04be097406a805b0de9035602187b30ddd016e1a587790d460ffc1fe816301aa082c1b790530e72016a093c669056200ac0248043083a156c2a785410b6e0d2c0f885250c0640e409181270dee1bf46578cad1b2a360c38486f50f76420412f85e70bca15e431e86870bf61ebc39c83268cd3010c02486a70c0604a40918d868c071074292800d0056010c2db854f0ab640e437e87bb0bca179c34386fb0f6a07c42a0834b0dee1bd43bc850707fe0ff426584510c760dfc39289fb0c0611046d746038c0607c404a90810d460ccc2bc816301aa082c1b786b10cd11c966d98de5012a0dbc35146a7801a00ac0248043083a156c2a785410b6e32d46c08cb11b52365c6cd81230a3a07d404a8725063e1c2c12e86a70f6a1bbe4fd86cf88823692353c1230b6e0d2c3bd86cf0f521a9c1fe902b02c60354105836f033a1bba385c5070a820d2c387870b0efe1ab43d483fd08a20dbc66a472585721c9493c4cd586fe367a669c0431bf5334604b8123034211f40a686cd0eb61de41cc8ccf89f2) (ReplayFast.packedGroup 6 0xc928d9d1b324b14d3e1e78b289bcb0c3c6f2517786d2181c8bb534d8866127a99fc477267e11e2654cca91dd14d2e11a8daaa6931a2c8b7534782ba46529a2d0211ace09429a1c43508c932d665a8fa2a68319ec810823100d2119299fc40307353bbe76782351ddd436e89b90da9d2f08f41208e969ff732b47fd8250a67b01840434f8f86363e3a96fd2df0c414cee31e91bea67316041f6533785fa095a99ac69109c14cce00f801901d9436686c84daa66305bc17d532f893e10cc2624483a366120a996c18d03714cae8b59214a17342e426f4b0782ba057c5835329842e093a993d06d21c54c9616182d49b2f16646cb8626a6470e0c75e532187b636228bbd17707654c7e187830117e144160af93191a3f411c0c14787896236923a1c3d10d1e16643a191048ee70c0c06041ad82ba0da430384570f0e1e2c3b986e11a3e06b40c1531d842e4c6e18a824ea633057c98753179d7a09046ed53159d9e09046f651118d3244443a853139896292c62293118d224c32987c3690bfa115a986c1e50e654c2e34a84e0a2130764884817ea6070da4377530183660eca0b6c16d04614be68078170a5ef311c6cd8bc8a5eb0f4461452d58bfe0c243124d898d2a362427052b58bea14ba959c68d22bd4a9e34c916ea4f3040404180810a0a140c27f84fd0d0219fc33d858f046249e47f98ffd05ee4a3e09b81d4a4f3038493c501b8bfe057480d527d8d2a0f6c8b752798142029426b926ba1d60f12908d21108f1498634890178306405c310525d82de0be292bc68f011d493e01e82029983330437b523b8032021a3a1c7430f8940061ee8691200148de6fc8fa1070a3eb2800c1e909c2400407d523183ba1fb2859c10f2166044a3c7c78f0e8d40f601a92d30d76080a818d0310731180e81e81a8830b13243018d3e830306140d58180a44706bc0d3521ba30a18f491b5201831a18f48544cef8e5e33ba8ffc431256d47d61be80e70515476e8b1806d0b1a33528e6c45108ed470623c8477086611928cec23b1d2d4656349915e9fe33fc47c151918622292a8c6ca0b16460c04585518b94e20da4531515f83c6457a8c3c2cf0a5e45f6220835ea2f7010c043517180be11928b1c06d0459451e61583cf188941060349040a03317fc80c8d389f331a4c0f18f98a28b078c6f3514198663694646512f9496369453c510f82be05745f4510da3be1382875c06b08c20dfa873cfff08ed432e8658e80a1a739dc6578e90a197165c74750b383da0faa858c2cb0a5d42a62ff815d214136860f183cf1b414256030805f05f54206348907583ca1382837c15d22dd414e2c683eea0830bac11750279db6165c7675023888245b2810c3bb1ff701b41be4d81801e36027d3d18b0ee13e6690f925d067d3e4621a839a9f1f19bc33d85f10c6d39ee8bd84e09bcf097c19f4de583c636826f1c36908ad37860f583cd1b4137760f58da09b671c243ef4daf839a043a6d2d0c520b21d426d0c69922461d426cfc1350835082e2218478817b02f427040c18bfe189205ec79f0bfe082a001c0c1000602f2378c6f12059366e34785ff0b3218946cbc7d50f7d365606f828a9b131e843e085989b0f0a242c74d83812e06726c0c017010d35c60dd81c7021d35b61db90669acf018c1be42b98b72048415c40bf829a002405f4d6582421c926b0c1c71ff52dde1ef8b76833b07dc0ce4d5fa4b647026acd09b249d354626691f49a9707948ce4d498cee48026a1c1e521cd350628a90268ddf059437745e18a3a178269fc1df247534f634591da9a7307848ff4d378d2e450269ac3dd22e1324e0ef8c928f2312943c84d33806a080a695c039040534a601b83589a430ccc6a14d1f87a24432254c1e9228d0fe625483f889bb132426e4cc382d6330a13cc03d04f1345621c90a89a1b07748c64d0b83be461a683c34521291f7e0fa87de8fa307c43e847518d321d42682c0e124c133f60dd81c7022933e6293842d2601034e21480d299ef48bc11f8da699eb02542a3825c99e312141d34cef8bfe0b8a675c4df23be0eca674c07d060a4862673c67b0cee17547ea4ce59f520e1c6f84cdd80d60dea208c01902d2104266ac53506f9334e03381d499a333444e383d318ad33461ee83cf137d333e66783dd07b62722667c9c707be31e2661c21d05f132c61229230995f10ac2188e88995b32bc6568dda995f32c46574cbf9d9e0e1c7604caf995e3e62658c389196132d67d783831f9932c61c28fa6995f0e1c7c84cad9bda0e0c6f14ca9870a3baa653c361047208d465b44d789ae03840ea4ca383c605fa649c4a521c5321e0ee81e703c625325bbc5750d4d2b7e2c2851895a719dc80347f78d321fda539c0d107b215d41d94861815a12341d344d389a647323d8c1ed07d204522d0c187038e16823c8c18f0f211e660ef81a68f23077c0d4477b83ba463a3acc303060229ea3a0d0c505461e9c3a7905681a700e406947258b720ada385c0392046080a382c69124450db623e8ccf06d91bce0f887d120fe1f7a377d0d308a51aa681086a88dd72d241e78b3a8977010c25d46d5a4d6080a354c039029519c62f984708c071bac3d845e18c9e17822f2c75b08dd16fe0f5869921d60d0a25ec4410979131e1eb80d122c506761a4819d0252179225dc24b06cb018404541c38092)) (q (ReplayFast.packedGroup 6 0x37743488733179544be9f7920d225d36be0ef81e513d10ce619c8daea213330c914431395420c4c9d793f69b5f0cec18793ef14e22a0451d84c909c217f49da4c3d98420a745c44bf18aaa099a5d3d3d915752e6662281e514952bae29a8378944306f46d7416b81ba05ac0374a11944229fa377c4fd27b5188657581ed0c42045c06e93668c432bac0f693450d0219fc2b883cd07ca4e3c9a083f725ea094412b85130aaa081c17e82710166040c09a915300d208740ea81870c42119c37793f327f62f64508829d174e4c0c5cc4a11987a4c0c6164789944e0a7450846ef8dde44243c48bf1191203645d847899f321e245f9510998562df406c93d28ddf29c48c586ef1461188631093fd154228845d0814722124ffe0ae8bd8974330d414e8ba0a7fb4fcc9fdd25727f32d5c14e8bc08c4331fc31093f9157a3e6455553f997ae05747cc9109028e30ca310ca4b14d22a04518862113e54d069a28aeb07ca138c97a825104ae141c27f8555062a09c49a090df059e0b34227847495432a8455f4a21949a0a7451053f3a7e629027fdc1dd03c627cc14e89e295d719ec23b847915d6030c7fd858501c24fe49fd9397078a119420183a6a7f74fe47fd858915d6030c23c84770d02042c9fd845d080e100c0cb84d6a7f70e6c9a08250a7f33fec23b837526cf094412b831527953fee575934525ea0fac28384ff21be3fea575c47908ee4d1433d811327be09c42aa92f501c20eec9b3810f037a2bac23284350a5d4fde14e8b70a7eb296c9f9c29d142d4fbe53c93ef14914fc60608bc0a6cf044c33d80e10776043c0de846526ce0d4c56f53ef853a28729b8ccc31a814d169a29370a7db0c3c48f53b391d620ec48f88d98d264ecc492825f1261232e349833f0e921f5406086231196177c46c53eb83fa14641609152a7d34f9c23b5397837a4e5a9f3c67b08ca4d9c1a98fd4a68b030c06285a907d211dc9a2825104ae07e49f381f908ee0bac1cd835327c14f9e47c8fff27c14d162d4857f0b024d129f1ca4903b22aea9b8d3df02260fa433d847727c6043c0de937127be15fc2c0934527c14f9654a915b156d4f8623c84770cf64d9c57593e108c94f8e23c84770afe160433d81cd00ce4d9c575846506a64f8621a852f1fa94f7e0fd8270a5eb163c29b8250a28f451c97a83d518312a86550829d15d14f669ec8ae2a7bb4bdc62253db89fe163a621c68d193d1c166248ac10e0a310a9ecc29d15394f5e39b8322981f063c0c68c0ea7ab127c9e746218bfe18829c7c50b271d4f2e34086770cfe19bc9e55177993637746254c978aa60e925f8cc89192e45dc5f853d3985630ec8bb8bca9aa306346a853d19936311c14e8baca79f130422753cd8142027c0ea406780ce0df2980c5fd06d24c0422b53cba15a08c2913c5fd271146c60dd91b095d7489c23b4ad995b22bac5568ae502ba0f3c9a453c998420f3c60c53c7803e05529c3c1ed0afe160433d87b119fa044c0e680db1ace11941a985810d0219fc33d8fd51ffe10449c353c5888610cc67353c386124b7a9e0d38d11794efe1878786a717051c259868b27154e560de9394a77b0c3c12f53bb861e4e729dccff524b14ede252818f203d4ed692f879aa64f12c49938d3e97bb12ac60f4bbd80be05c23c4c68717ba2ef45f484cf065e1e2296fc68725bd4ece109890ca5bf07640a385df25bd4ec6267925ea75f077c0c6930b20a20c8a9b3d36708c92306184830f179520ce4198309118147b60fd81f903fa47b29d6c1f903fa0bea3b8c67b198640d40b78cd50ba61192229c36902be456c3b886db0eba1e140be838d084e114a810c53520414eae1e7836909c2477c8ad53a980360df29d3c0d9079e45da9d2c1f90499103620685d4a74707a41eb84e08c4307743f692fd0c411e2698c85fd0c7a1e229d0c5090a1e163a12fc5fd03c61a4c12f87eca4470764911833ea73f06f4277539d828e078c25987ed24471d243a686db0dd2488a96fc15d0bfe4b7a690c74d031a3482823d04724714e6e92f8744a7330bdc17a816b045933be67786b4a72f073408b5395839a04529c9c2b126f14e460ab8464a71f14442c74d3d8c7a34f29c6c1f903fa0bd27cfcf9f0c454e2e0ec90e30f3e1e7436d86e52447488c0bf5389a4be18f43f08654a70f49240ea538586fa0e6a739d247031a471a738ce7309c639c256fc58915bd188634385df0c414e0e1e99176a1af12bc0a384db21ae05f29c0c6810cfe403c0aa537f88223fca9bec1651bc5084e1099318a6f70c549bd46278faa189c2eb9216a6f7085c9b953798cee19ec20285ed0ba910262048496a6ef01140aa5375842e0c6412a5373857a0bd29b8c353069e11929b5c66f0cf60c6c9b545d383fa0d4c2e98518a6df0af417b536d807e022a9b5c5eb0c6d189e30381650cee19ec3c2872f0c4d4da676083851d79084e2fe878304254d9e202847899ef07ec0fc8d948c4f11548e783f705621752311c6270cb6188a122ccf7048a48ba9b2c63d26c7177c32a5361a67216a29afc0ed03a94d761e78c5ca6b7127c9acc1c508c933a60ae8ce8a1b307940ae90d8a6af03648bbc16522ed1fae3f581a6a6ab17f49824c7582be457a53bc33318b62f646368acf18ea133c06c815d0c0e378c0ec818f14ed4d4e1e78a50a6a3081c12743258c7a) (q (ReplayFast.packedGroup 6 0x312c5d881d9031a1fb419784cf01b214c2649c6810cfe2fc419c90ba981b09c42aa858e97d307b407083e502292d6e05e81ed030a188403886810cfe09c412c855517e20ce406d81d5022a055c1f2858f05fa0c549f98b5b232a2ad434781d903061b7c3ec93f096b72a840ec81830dae1b6c39b874914ea313c8c28bfc94eb1a5c19f48ff82ae0be2433c2f704960bea19cc0ab17e10c4e89c8284817b061431080810cee09c412c855517e24b2c06d80ab062602f443382fd0b1e162419c83c506fe4f648a88c23061e4fbc4f98a3b14ea2a040c6863d065241446494339a5021a0433f8571079a04340ea816f06724f646228b7d17322fec6268c3b09921384199863d0bfa43a2433c621030a02f4189827117e202ac06d80710cf644bc433811503ae23fc0d981af036a05745f98315129231146088c9d25ea18f4538d1bf0e8925266408c230f0e2b3247fd1951845219e9ec80710d0219fc1e6810d03aa055c8b78855a32a311205ec621030a09c42aa80bd05fa163c2c48bf10156036c04892cb010203bc119867710aa04541e281bd06fe4544260902717860b24865803924aa1bfc35f8c3d1c8a02e40d089051f65215605e8621062606141388bf10156036c340867f021a07549f9878927b51c16901919515762dec6248bf9179230a40ec8333031a180e31e85ff099e4c1205ec8551fe206141388bf110aa0c4c05592cb0c4201c41198677062a0b3416782c508ee454426080bd0222180a05ec705187a02f242ac313030a09c45f880ab01b6188403886810cfe0f3408681d502ae02f43c4c16f08ed02f6347873527de1e246d780bc8e6b480c8ca8c208627061413882590c4201c49e88aa11b5e21541898c4b182a328419d922c8b1f163c29b824e862718849e88071030a09c412c885505fa36bc5508bf10156036c01193df010208cc4338115037a093c8138bc327960ac416482d72196495437e8735187a0c4a478ce7b071d219e31093d10d2a284403886810cfe0f3408683eb09c207543cf81570db6435c0be8ba1027e093c9d782ef05aa17d42f68ade90ab4f446d78aa114224d0434a918b24fa0f6c6278bfd035e416c27046039f8a165c7ed41858c4204248bb81070186020c040866f0cf6219c0e288cb17860bf4125818505f613bc16791870c06009445a819709722152301c66f0c42042408384ef0942030c8bb88cb020202cc03886810cee19fc2b8867b1fe604d40c985d509862b7c2338603129229c47fd869311fe4bd447881b50e8a2fa451d925f150125264a481ab221e057c3478b5b183925268ca8c1d12922ad2301ca1127fe180a5e1c67b05ee210e9e5824e830b1884061810922ee219c46581c5020e04040598071046619ec17e824b05f60b34167847708f24de45e181850a0a009493481970806113c2508c0d108620ba606cc0d0e0b05640ae8704981b46549ee88f6830b10748bb88cb038a061c03882330d0219fc2b8867b1fe6046c09a819308ca13041b385351ace113c56f83550a361c140c2912f204e49cc865418582ba0612382cbf3204e432c61e838d80723f3413e8f66830b46543828687071a2fcc6228abd181a0cc42ff8184871b409c865870b03b2060c36e875f187a0e325e1d31f2681232e0fe81371fe5219e31080c3020e0404084917701061a0433f81d524d6219c33786210212041c27784a105fa1a04080867f03aa055c8bb80c30166020c0388677062a232c64b93131fe63ffc09a849f0c0623fc60e8ab5129229c69f98a4a929307640c191050dbe30ac5e187d90d1e030247fcffb232a4bd43a4878511e2298c5188be926fa29c2478c6931ff62d6a301ca11154207646078602919716242c290eb23ca0f1482e84b9116a215646588ff117a20bc42a92df11e1232e7fd88ca916b252447d829d1169219e3108083018604248bb8681020219fc08381d524d6219c87393138a1a144c2c7526b82c6093c7fe93ae90cf16142c486810c42040433f810703aa055c061810922ee020c038867705fa49ac82e84771ffe117424d84a110ce4c4c47b882f27bb49f44795313a32a210e6d2884290cf219c4a452f58d260cfa8f2cfff21d611d41e284b920b945de1a793fca27f311c64f8c1315ca45dc346913ea2ef479464f4733a3ca320a310c6210a964c4c08985a30e660f9497a4d978d1e365a399c6212626044c2d183cd144235c42a5855f0d0215c497a825704a2135c10381d705fa0c548bb93210e654c4e1378620a2ef4f74a0091768e6736bc9a08bf327b24c4c39989f30f0e2a02170c15d05c1501e14e8b8ca80b312414e8baea7a74f4c24f4bf397962fcc555878717d5500e6f685971bf14c7e9e88daf263d500614e8ddd143a2eb47cc8b5ca7f30a745c68de70bfe4fe298fd3d115421a548c58c4f263e2ff29fec351271e4fee07083c4a7b70c249fc5341a682312a9ecc6910d2631126f3c6931bcd2d6e14e833f0e921d343ea86e916b62a843bd8b70a7a7127420584c496b71dcc31285fd16b54ed606e806ea63f06349934867a7a223ec8c58866a5034a045088a310606292a940d31f250145163499144a75f01a49e55345990212c45664c3d87b630f25f4c5fd0bfe2fa29a0d3d115421e1c650518b853a1e1c5da4daf83d636ba8bbd177225e4c0c0f2918aa60731147cc8beaa317) (ReplayFast.packedGroup 6 0x175212fc00d257106ae9b38271002e2fc205ec25f017a06ac3108411106e020c1f48843270e030c41d89228823097c41b8621017a06ac12f883b24a211d404183e9108607b404093c51faa1e2438293c484bf02f40d583e91086494431085810afa15fc33d825f11ea11d420882fd271a24bc3d880db11b124be33d825f0c4202f40d5841105fa4e342c0857d24a215fc1f4884311ea11d406188d99296247c18788ea882324bc2c0857d24a215fc1f4884311ea11d433d84110f624e5406d89e511b223aa497c5810afa49442bf83e9108623d423a867b125e1ec49ca80db123e27969d6894ba78a3f541608ff2925f16042be92510afe02041f4884311ea11d42218433123e4fac48d8ce6882309bc2d4425f817a06ac1f488430c42020c33d841104be24bc17e830f061220cc9e093870186248a497c0bd0356097c23384110c42494404183e9108607b4040858119aa15f403884c3125e4e1c473919502ba230a497c6810cfe0404833892f08ba4352497c6770cf64d6a491c5810cf64dfc7ea425f88224b6c12f48fd86122f0212fc0bd0356188412f84108c970cc46a8425f8b0202049e5807104be093c2c084752766192a12fc8e704be078c882890a8e0b04040c2915284bf248c12f892e8c970fa44219251058a4f12208c705017a06ac1f488430b02188404180810cf623f43258735270e3f54208915291fb06ac3828467159e3194612939d19051e2615f92490f611c1605e81ab24a211d425c858114ee2e320d5c0bd035616042be857f11fa188408680bd03561c143c48c9291fb210c23b88f5862a1dc2421c56d0b5106ae0d582fd0c42020442148d593d20c0c4f248c7946a0c0c51248b590660c0c41547058212168c13841ab8356296431080bd035602042c08cd526a61c142d4856d04de4e549f48ddd105d1c1652e81090b4616049a98daf0d2213843cd873704e209646ee858f946a27a48c28a4e8357188404093cb116a188405e858f0ada168c040858119aa020c0388705118e4e5446a847727d200840d548d580e2160446a92151bca22f49f448c784de163a0d5c581118e4f9c0d58157232a23d2463c8c711e523569e4935d079e1e1c56147058ada168c2c08cd500e22b6448f88d5272a31ec382802127d123560ec856d0b02335406187050166157c89f470588ee06ac47d87871295163e3108081279622d431080bd0b1e16a403885810a6223541e6810d0ae209c4649815724061c1446bc6871891235629880710b5204341388c9302ae4652463d19502ba233c6d088c68b1f188404093cb017a163c45ac2fd049d1cd647e830111ad192e47d830111a9163e2c7810d0b51163e298858100e216a41e6827115b2324c0ab81d903061b5c36d864b0e9237743f68c9e8a6304242d441ab9ffe4f9a05ec621017a152c39a81ab116a14c41258a1083571cd40d580bd0a9609bc5f4858f154229fc5188a630bfe133c2b88a4b1ff61a4c97a8a81273628ea550c1ab27e5163e17e858e8e6b06ac52d81ab017a157c2b8873527dd28460b181ed0106020433d83e517d214c48bb80c324f2350456f45318a9614c44a4c5050add14c60f6854b010619bc2c480e107ca2fa48bb84ef0186479429848b5862a163a42ac6ef0e7b152c2b741ab817a152c0d5826f17d21bbc2b7464b979a2dfc5fe8c2d066206348a145318d0219fc33d82fb119607520d5c5310356188405e808100e2192c12793cb27b2157c39e830f157a31346228b99071a2fea39ec67b1292311464e8ffb0fda46543a28c11036606bc0da933a8c9714c431081ab00e215c417e831527b22fcc0ae885502ba17fc19884c903ca486493086d70db61eac3cf90e30c9646546264531835631fa1c6c4b1236506ae31085310d1e02f42a5855f010602042b8826f0356163c1c6830f116a075c0de8bc305624c84a028abb17f230f439e48b5861e093c9e580e102c61a3c2a5855f0ae219ec08a83cd076e15bc281922904d602c40e28bc305621cd4a028abb17f21cf692385990f821cf21c6c62103560e340868c3d1f050e363108081017a06ac12793cb0a96163c0b1826f010603bc11986810cf615bc28d8503245211dc0b784d7015638cc77f903d1d7106ae31085310d1e02f42af808300e208cc2b882fd062a1cd40d581d7071a406c5e4438d853a4d1c5ae41ab859a15c4038855f05fa1cd413781ab020a03848bb93132492046c16282cf071a0f44614829d17290e367678d9b071a3a0239acdaf264106ae2b8855f05fa04541e68735035636249fc92f68c0714a42b745318c42020405e93d1154209bc6d788b50a9601c429886030b1e093c5e180e127960ac415e82bb142206ec08691771fe62b7c295852905921a5413580b107260e7c2608733181e438c3cd879d0f1a1b943cc81471742113c1fb847f18820a745d44a1181c24f4408a83cd26161e6c39b8c25053a2ed49238b708c070bf418a918b24fa05745e645318d2a152c0ab9395079a4c2c8b7879f05fa1b6c127817d275e0bbc09f856f0a520b520c2c6810cfe04cc94740bd830a02f45f4853105fa3032298cb5b030a02f45f481ed0c4201c42b88271181a0c5464981570a62180c52589f3143e28ec5318ffb1a424bd2301d19516fa2fec55e8c4d18562f2c19981d9031a1a1c301453194222a846508c151912))))) (q (q (q (ReplayFast.packedGroup 6 0x17f438ccb8708ce2e12313c57f0afa14643ea878516d2119c5b58bb30c4e0af45a946f98d0e16045c88b6708ce491c5c982b11765174e613829b171d0ec60d58842836f276c0ec80f30b0215fc2be80bd0ae219ec1d883cd10861c6434381b7101a260c4d8880f066603642678519134a063431e90a9132a0c5437c41b7817a03cc4ed83b1079a210c38c868703b20c4c2bf857d0cf60c3c9dd87ed0e921d143c287d5104e133c0db88010ba6146438d8315057a40d45d98a1113a11c6e0ec830f0fda1d1439b93bb0d0e02f42b8898f100e264a38cc0bd13990ec64ed81d901e615fc2be8b7f017a15c433d89cd0d0e209c26781ab108606dc1d882fd13760c3c18493c11306203c4d285190666063431e86f9a6de055c0b781b9136a17f43d643b1817a03cc1198b7f03b2210c0db84cf0d0e16442b883b113060abc4d283330e36063431e86f92152265418a8e311d6e00d40ff43b1817a03cc11981d9036e133c343857f0afa16442b8867b065a1fb43a4874d0e8a1e143ea87750e6e0ec42e988010a321c644028315057a4dbc81a8bb302ae4cb44d448058e6e4eec3438571100a2f74403d25f248e26642fe82b126f2266a402c98f13251c6615689810e3236cc8c2480183f220044048bdd263620122e9c1d91006202c0c6863d17ba174c40341b7899e1a1c0ec8571036e03644c188031002260418793bb0fda3f5431e89870e8a1eac39b85fd248e4e4c4c448278b0226fa412d035142211d20d5c57d0b4606ac1388d8104cd0c4e4ae831312462574189896b01e616044ed867b184207845d8832d061e0a6c54e8b6d172a063431e84cf0fda1d343a281b902ba2d742e9c315237d0c4e07989db12ba16042c886911b5e0c4c5da85d30536290c4f48a35106220b41eb91888ba7278c412882714262864258914907ae137a189cdaf13b61a442648b7f01e625742c0857f0afa16442b8898b06262274067885705fa0c24450931b16b6081c45f9335155e1e6c92f87130ede17f414293e5157209641b3903504e20e6c2b685d291432a8c45088a290af03cc2c88daf113a16042bf857d16fe15c433d88bb062a4e3498d8b5b04ae081c038920302ae4dbc45f88570a3215b487093e0917f033c34888a30f361c4c142825904e2157c1c68bf491770ccc34884c911762abc5518ab70c7a17fc87493a29177228c3cd88a117ba2fdc1eb8ad8914322fc45d9149176d227654a889d114223645b14313899216042bf857d0ae219ec6178bff15822e0406883d727460cbc0c68d430f3630fc389876f0d660ecc0ab815d06ce259c2328315206a49742e982070ada0c4a4c5c30f053626743c3898b153126765cd898b87ae37924b5cc4905362eba4b3cbcf05362d824aec9db01e6160405e85710cf6259c4db895d131627644b589ab139e321c187899d031a18f426780d90fda0c54538496793b603cc2c080bd0cf61a446d7896712aa25344a7895312c6256406c863d031a12c42648bf30f0d259e348859104662734606896713060abc4d889a5114612c4199871901b2063431e879b203e0464876873717ba05643929246981b0c3c3c3896893b7298c4ed4bf3a1c60bf44d091bf0f352e9603c818096df111423c49918a021cf246cd149114503ce05e878911b22e9405e862116fe4b1c5cc80f3184525b6259912691471a1c83d40f3862a0784451867b061e0a6c54f8b6f27762e7c3f687450e6e491c5f982b1027e40d417b88f502ae133407948d9817a1e245d2894b017a2e843108991062a23644dc896d131a26b418787ed23f2063431e832f0ae219ec9239185056209dc81a82f711ea055c2668bf98bfa428246cc0bd11b12fce33d8315271a491c8c282b104b20bd416a8271043e17d42f6854b0a312e965d292c712bd2f763968737243e09d48c24bc3a77246125d2c0bd0f122e844bf80bd0c422644047c309011d263e0ae8309174925fe4c7897e976b288c14d8a4e933b235c4db89cf13b226744d581e3099e17fc92f874525e92ece91c921707ee175c67348d78d26235a5d8c0d1019e2e525d4c03f018d27765ee8c268fb30a6c5c440c184ae0bac128408f82ba023c06082070fb2277412848d991b226125d2cf9922d646524e9d2dd13a630ca5d0c1e303b2259a5ccc9e505362eca4e9c29b173d26ce4e989b296ff02f45bf49d393a60a744c34b7f84be34b49b34b7183d24cd25afc07104ad2d6e1eb8b83053630624a5c94b1379275e3e58650931f275c153898e95b31a44995930c957706140144aa18d0219fc9d790d1046129de127803f2679298e6128a2585362e32508c67b271a19bc17b93c5273d275e4eb8bca93cb313414f8b8093bb1b7c8d149db817a272a4cfc03f010d25fe4ca897f133d26864d08d2313770c3c1848994934326ec4b083011341275e14f8b5493ab0b142ea49918d261a3c4dc498f85362d7a4bfc29d12fd257e5c5829b1845252e4c8829d13b924be13a86f291eb23d4497898891b30a744d7470591b21c1247ac94b053e0a6c61d48d991ea0a9c46c494b96f20a9c5d247058e0a275a497c9b5053a2752491ca490536287247acc4505362eaa310c62111ea312c14d8bb091eb263c85546218c42276a3c4c789257e255414e894e91b30a7c5bd47899496257c14d8a1e8e0b262c14e89b68c43263c4dd4411857a) (ReplayFast.packedGroup 6 0x445434f83e920962bea81ec7c50cca1892813c60b0c12146280dc34303661d2436d8ee6a027079c18091ad1a713fee363874b06813e8618d82569ec3079c88f80fe9e3b0a9c4504eff87c61604778c69f0b5934d634c8d349dcf07848f54e97873e0f2a73dc30f20ad39b6059800697e7118c035837e95f7037c3d849d38aee033c5f9496f92de2bec4bd829b164526ce4e989b297972f2c7934e3b86f22bac4b9c5390d0525be4b982a7053a25ba4b9caf1053e25ca718c127052216345754db3a4b600a4863806105212da65b48f9b21a536ae11a823f1dcd366e0fc82929b0f079c1a04b7783ce1a5c5bb83408f8b1a3c2cf47bf8aea1a3c2cf87bf0f8a1e146c340fda23e03f26c3c77526012da65b48fa29b0b14349d447438aea1d0a033c50900cd2d8e5b18f331eb610c47344d6d885a3cc2044c08900ba018c1e44a33894e177c5194d519ea63cd42138e6a9a833ccc7a884271cd1348e024835e9a43155c1d04849854615d41e8859e8e2b19dc33585a684731a4c0e9c1eb1091053e0e991970eea1c520a4c69b0b5900160a780050291013e0f88239009e339e96281fe950b2a14548829d1511339688c8e2a99270a244d84c898d2a1a2c626499593322652592cf831eee0e0c7be4aaf95fa0a7459245558aaa2aba4dbc527136d235e34888d6974307845d04c418d1e4f6261dc61326dd30b6309937a985715ec8ad4c0f8a4234ca606c61924b92ffe29e916297f3154c6b64bf387be43d2393c15d0e4d2fb6031917097bb2efc3f84bcb9dc608dc7574bc78a6e476a5dfd01305f200fc9ca43bb877633525dac30b061a29aa5d8c2a3053a2bca4edc9db176a2ec46124bb5861a0c445204bb383da13ba5d8c30b14b92eae008801901152e7e021917c9737091c383874897333bbc7a54a6394c63fbc1e78c58972b02ac09b81969727004c00d808a9723018c66a4b7fa4fa4a9c5914a639fde31e24c5c923187a262c37549a19342298c5b44b7980864a525bac04127012db62959268867b060c883833c96d714d41df8d66936301844d84b699fb2109c7484b67a10e26c2531c42508623a1a4d0ce771f363e8a44ec9a1113a42d2375ca630dd52d8e5b18e6d085639825b1c42f085a3ce25b0cc1b052a0a8c5cf4b5d99ca3efa5adc5a3022529ee1868a7a96ab07742ce4b5383da0f9483b4b3f81be043a57acdf51dae08e47784ad98a6e08aa560c15f178d27965e58305149526664cc829505462eaa4d2c9e5134926564ca8b209577282c4ff829d13f12ae65808aed053a2c2a2cec59d11412ade21a9004955f14dc6c34aad80fa292a54cca0116320c045814a71828e488a531cb3107aa2ca250cc59d2241284603e818293e30e147d7436f83c60dba2ced10b0b39279674b934b1b4d278e57a8b1d053a2cfa291c5231db9276e5008b35061e2c62386c7bb0e1927666de86f31b0927462928f60939f375411b8daa937708e477349b78a3e3b6a4dac5210a4e3e824d8c537045926ae21c92d69353424429285271e7126966e28eaf04723b8a4d0d0b5085210c4798499d8b6e179a4cdc29914292666622829916f526565a4829d15f1264e599898b852a2e2a4c4cf35256e3aba4c3cf4b1b8a0e2479a498388ca11c24c0d2351b8925ae18e82c52661259e2c2905d27f5258659983d1165125761ed8b3292b718cc23c419d813a06724acc1fd1575254e04a92848d771aec0ff49519e363c741c28db691773d2c79a83831e79201e40388ba929f0c3c52c492398460f6c61048ed83be4592353c6970d4e449246ccacd07a22b0a46ac18d234d1fe623c934308ed1d663ac87f8917f318c2578acc917736bc9f148338d2606ac1a14759861e235239ac7590e6a0c3c517467f906619fa45ac79b031a4f5a069c5250342034a450c6970685227e181830f145120ce45a830f1065167634b859c913b41e4733485783c605f2424d12320ad04be097815490630e1471d482d8d2a4402413c1d9235120960f5880f8d32446a406d10b2241202e96b85d48d9f0c549c6816f24ba4dbc367480984c2030c13848079b5e078c0ee89f0900b11e42038476900318f40c686568fd718ec0c784ab0901195e3f586568ff32ab418089f48ee3342c82891848e6b1d645f6471b947a0c045df46f983264f4a33fc7351091189e53189ca86731a0433f855504ce0ce405381d487632e6415389e483574bf431140bd835602f4079ca410536285a05ec0bd035625344b18955190e25840798b7f0c4e16044ac84cf0d0e253c19987f90ff615fc2be85710cf60ec418a851926de1dc44a9815712b6063431e93548c4f02f44aa80f30b02256426789610d0e15c44a889a10bfe4bd43a2925f12a50c4e0438250835706ac1898ab505362a5a189c0bd035625a20dbc4b9093906ae0db89db062603cc5bf80bd0ba6189c37c88eb03551be62c0857103f223b444f80d106664c6c37c41ab96fe03cc18989db036e02f41d885d30c4e15fc2be8519100203cc2c0871b019e0ccc05e8b7f03560ec42b886f9062a0af441246f9899e1a1c0ec86f8900303cc2c08c188e371a1c0ec85710cf62d8c5ba832f031a18f426780d121522d5418a82bd206a0bdc5bc815717f11be65fa92011781189e0ec830f05364eec3f687490e8a22ac45387370faa1e1434383b10ae21be4267862724be)) (q (ReplayFast.packedGroup 6 0x2ffc0388fa715f22bf44fc8af117d21a4c18784f11de23034576815d22bd3e9e031936d07022ffc4d08ef109e22fa423b4ef1863a18644b54e1987a23e9c6154dab87d23bc2675cb2915e644346154aaf955e2d3a5dfc0e107ce04525d1c295173b2d5c6748a1696ff12c40ef90ee87030e044c94b598ab2099a50dc063241d224670c82351c2d0e061c083e707d20f34278846917fe01c41b3889116322bcc5948b2b14022cdc59880d90af6078c34684ad19d522461b3889116e6306c5208c27184230640f284ad0d1603642bd8cea91230a544488b8f1712285c256830b023d224614a8a1b17462e741859349261a057418b8b5887030e0434d93570b590e061c080e100c6428c3f4808b26da4814021811503822dfc31986350c5a2244234837f0a0e14d48038683074e4afc4c5c48f089d22465bf86330702018c9b68be90116010c851847108b2262c1c0806326da2fa43168807132a0c5c5ff889096ff0e04031936d17d2201c4ca8bff13422efc2348b7e977f2aec5ff806300e20d9c1bf93310a72057c5df8ab91a3e181c8c683db19dd2dfe5ff806313420e049b68be9100e265423884e7181a22424d0cdab233a4c324c5c9a116c122460388abb15722a14448815d24fa0f6c18090d716390e060318bff06ce0e04278846b00e226544c58b99157607949ad8bbf157205745bf8301231a2bc458d930b23be30aa9adcabb05fa2dfc0ae831715714d5e2c08b9091232a149ab8b230f0e0bf45df918c90d72244435829d10ed4d5e57f8b51053a2c9a9aac54b0a9a1a0a9a9c15d061248629a5cb1905362bca9a1d3cd26bd32462c8914b054e25d2646d09b0a3215448054add95ba30cc646878719214d062a5855122394cf62f8852e936f474c64b89b6a6430a8c15089c8a29726bc9908b189a3f181c0af8d1f229526de2d7828c936b26d44db8ebca67707b408a5335a3a616ba998cb4715ee0a7458f495f92be27221c0c5390c1a0e02996c69b2315484e90984c4a6571be42605295806e3ba607c92d296fb3af411a8ee8931b143c94a47ef8fde2df44c65321854a308a98fc2a1052a26125bec297052a26e24c6c98d05422df2989c45107f94be61a781f90a7a4be47fb530d9b563ae2980c58301794bf6336867b0b594be661d8518a5ef057c68f924aa5bf037c14840f781ee0d7a96ec0e10b020f9c803438f87b64c2c3cf875d07b60e3a96dc61926614a561318ff8887b10f494a52c583aa043404644f3874e348427952bf8aae122c1d352b9876a42d2690c40121f60e8a65ec48b1a410cae19583b5200600340078cbd06f94a562e3928f890a1062942c2170521467e2fe8624a3330c0414e859c9a7f16041ba83c88e4b003c01f913a841b0c048cf41f3823207cc2dc81210dea1a8c106872489ab13548cc47118b9a0b0a302c5010add180639b84b10c7a06348c2925f24b240a469f86010c0a1c42940c68f0e921d2c3ea87c120794726198815d0dd9035e52c80d714a132ce1b08cb3047a33ea8d3c68d031e12ac8d34a7383ce0a9c06891c914e547ee3099125857a0bea7bcd125031a47ea73ac65f064d18fe56c85ac88ff120423f863f072d38be73a84271ef1380670084271c5d33362908ccca4f323ac4738028907720ec41b8028a35b40d423a51018302078c8d6412982524402939c54f074d2ec697c81d49327264c58c8b730532308a4c9cbb1132549b64a493dea4d7149c7bb5191861a464253fca7f0616312a666c035199925262898948a4c313f41bf4d9b83f6366a92ecbff181948e619b869f0b061a0a91ac33502ce4a3c916c60f05ed485e15d82f2a4033f542d351eb8af64d5a8f2cac518ce12c463051db83ea025435146d18da2052a36ac5250daa2672241c68b0905471e0918429238716dc1ff51bd8a564a228d9c047018d33066608202a3572ffc07590b4a35312c40ef90eca34701e40be45ef96321a3459b45e98bde17a428c518b9faa16b288bc1df222d45c60ca9170a21f00fc8875187859640d28aad1550791187e97e861ea2ff107423c5145861e45128bbc4b3238625b28b8c19300512b4e0e281cd15a6127a8b5c1c70782127a80cc309203145968bf833ea2c7469419f515ba4d2044a8aac1cd08c9450e0e3849ea27f0f0c1e28677237933366668204a27327041ef8c628c87190c3228518a2631604803512fa80e31fa893c0e10791448e05683a6a23f003c9e3511b808e02940634657828e195a88cc01902a910fe380820480af10fc02b5111820e135a887c0a50051442e04f80a5200d0e5626784cb0a8a0e52883c41d235d070e22481c2a203170415b50f98a8a0e6210ac527042933be98591ab08ad12a625884a8823f07ac888411d823e04740908ceea1eb0cd43078682a1d317e433d82e5040e0a42873c56b22a927de0f0807713ed43862c18148880302bc20050d587ce037c80890b580da42d2868c60d0c6d432e34f858109de06fc1e44fe79fce08c285dd3691b4d42d629e837ca0ff369c6f48d7d1b62149401a87df20fe40e2855c52524d942460c691c7230941ee073822e8b97173c2e58682a0f3184434185cf08c93fd6295900281c72a6c2d780e320151716343863d230a3fd432a45c38b8a170c341507784960232394c5b902521c9439483fca0b70a840f383d32261412e06c90f895f7) (q (ReplayFast.packedGroup 6 0x18e42eb85b3053a22ec2dac1090c0609c22d9c1e3113622dc456884f0b5706348bb44558b42477c18084550a2b0eb41a783530bae17cc2388451073616ac46888db1a7a233222ac6970b22005400e808b03c60cb445884c900e203bc1a8835310ea13843cf879b0db61d743c2839111c223bc984803d0dfe1afc4758515004e0d3c1a985b90b6a16cc2db8f690f560b0c2b885750cfe0e6c434881f08a923be76985b71db923861d6861d06a623847678ed31dba148c0848425219e385a470c07101de0d44984803d0dfe1afc47088eb9f9a3eec08489051c9d23861d6861d069a0d3c1a990ab083a3e6c23884e7272205f2458c3ad0c3a0d341a7835311a20e6c98e8471116210747a98eaf1e6a3d7c2db803d215521d61a78351079a0f441ed93fb1251200e86884708de315dc37845a1a3be1684470801d002a021c1a6834f100626022d0c8e1003a005404383ad0a2a14441a7886d11d60cb418081e3061623bc4388875260a1ffc26780d107a60da40af8079197629cc6ef88930d36160c87a8dbb067621343238897031a06e46a1873f111e168427191d691c3007400a8087266d22e621290aa90b70d3c1a8920e9027021c12b46f1840e0a0a2fbc60f05f1177634590e2875b0eb446f45d98bba176437845ab869e0d4c470839b11710eb61d6885a8a07133c87643ad8a2a140c1d685f7123e009c1a6801506a616ac2618921122224240aa8a328b5716ac31e89208b5724941a7835106a624e448685f90cea19ec24f8497038e128440983cb09c633f42d5891f075a24844848903122e1a1c2ef84cf25f24e2249cc35106a619ac2728496921b0cbc48f83ad069e0d441a98a7123ae127c2508677102621a4490890912061a1c2ef84cf0b8a195412c87cb223a22ac2bd890d0f5e0e6c49c45ab84de16aa409c18d075a247c013801d00460054490890910261a1c2ef81db22ee20ea486c91f075a2484484890d0d0e177c266922694e30d3c1a981c508ca0eb423a49f78d1e40624a0c15d0612471469c48998d260c3c538467f8aea15dc33f886d113124e62ff88c4924b0eb423c48c9879e0f6c49648afa602169a434c34f06a24d6a432c25905620c92429c57b275521461868786907b081c82544cb899a132c49c481f907a057c49243ad92420eb440f891290830c3c918481f88ce009c00e8023002a247c41d890d277a477a1d6d34712420eb48ef93ed0f0d19fe1a7835311920e6c49243ad804e007401180151076247c0f289210d161364264834f06a20d4c33f86d70db61e0c3cf908121c60f3425089f710ca475c24b913f10a6071433a885d24be11941d6924b10bd19fe490881f069e0d4c33f839b108119fe33f81e50d160d341a98851089e1284871879f0faa21a2428c13f02fe057442848698d1627dc312484189b211da40fc9210bae110c475886910b60d441a987870962207c18786390c76125c420486986a20d4c43484b1103e18e431d8497128122661a7835311320e6c4575305869e0d4c443839b10e127de1a783530bfa17fc4fb50ed8af64c124ebc9d70f39207e8d490ed03ca207a3fbc2a30fed251e34c868d128d22c6458829d12894d761f583f526b703841e5535786d230aa9a7c697053a167a9a5c5750aee24a443688b0a5634ac46c35347804e0074011801510754cc60ee818f034d433e8678d288397072c341524f8a4e493a3b2c60f05e9026e3b2846e80ab026c02a4d578a4e355a993c59107560fca98fc68b264d4c36443836911054be62bb8575115621b448150a5a14a21fa97bc21704992f2e4d08bcaa58b0d3c1a891aaa4f30d3c1a8858107c60f0a907c3e527f547e623884e708c9477e013801d0046005493c4e4b8166463a4fbc8510736217a49fc68f13ed219643284ab096224fa432c8650946218a6fbce4b1bee03d47ad486d8b1a0d3c1a880eb0795200e43682a1052a200a436c7ff053621b28d5c581078524ce1a7835302ba057c499500981d64022499c8cd073624ca8cec4fd0a1248028c6c60f05ea43249cc4aaf955e2cc22d0c63d0b4144368d5900a9f0f08fc7c350ef938e0a8461050b189662b2a279c311061a293a1c0c38109e642c48d590fd011a42d41358af8a1630e0427990c101191fa68c291f9246113ce1c083370fd2018c1a7808d01164db49028bab1726037c0218e3119aa42d429e8bc71fee43ec5f48aed02de42c418b826b059e1a8429786830c86065c96284f3200d42c61c0808d01be38c40318cd51fee05bc85a90fb0116010c81a826325f209ac8584c9199222cca66ad1d319aa0a427d3c683091e2ae2778c5291919386618b922c99d73ae45eed2b71eed0e061c0808c968b0ed454d4297a63e2dcc14b89ae9573172c20c495da69625d2478caed05f10e0655c8fa707024d3c58c81eb0d320d9c675438195720e047d38bff11e24d5c1f385ad0cda257458c8aaf95161e1c59b495d85fa2f72478cab907023e9c5578abb00e20d9c4ae869103ca23c257cc3e70b512bc622c844e95db14e430c92a29573018c5c9936d07022ffc0388367069e2bb47d38af109e20df477884fd0a1230343f88af9168a2aec5578ab9268e2c6c70c8b22968b0fa434f918a95f31fc45a58b2114124d1c5844af197d22d2c5908a09061e078c97b8b451de24654606815d16112bb6031936d0702) (ReplayFast.packedGroup 6 0x34e216fc3011f310b7607090068037006c0fc8013062505960128295053223da027c031009d021634584e0804b229c0fc81fb1b2a02144538165004a0f841f84085914e0b740428cf707aa0b7c1eb83e110350216453808519ee2042042c31f010a21dc0fc80ef0f56094218fc2dd03d2229c18f82a7101d0c7e1f0891485bf05940fc81fb20c224aa16ec025114e059449383e1128615d426781f903f633dc92d828b102e0f5433d80c923da233c47188f3066207f40fc81fb054e1a5c0f38f131dea3b8418f832105ba0b7c85043e183f207ec8304085914e07e40fd9061114e059467b808507c20f5440d83d712550f860fc8b98810b229c67b8233004a07e40fd80131286205c15283d5010a41a21eac025114e05941f083d5102d0f8601288a702ca0f841ec892687ab0f5440a47f58aea078c185801c8f2b41fc6fd46ed861a00720b2c0eb0b1a366a012c8a703f200844db88a719ee496c0fc91d303f6418414581bf0cde47a44538cf724b607e48e981fb20c20a2c064867b23da1ff40e386770942009400d80210026240442c88dd1022245446184cf031a076c0b2890b08d6246c4fb883a82cb237419789070a2e00942288165214e1bb424f87950fea243a3fec571003607e40098467010e2694128888511021ff49c1886e85c739d417148138d263d823ffc01501c20cd40b7861910ce135c46580a102291fbe0ec9071248d1e0e1b4876f0f060ecc3328de28f57004c00d80868d63163464b467f88b2049a288c6290c5e1a0a285c5a30b4a170a22ac42d084e3e121f9c5271d5d0eb6305853e86a744d42d343518b0205221a7c7ef12dd0d3659e8a8d163a1e1c5a1402782de18648e04023a2964c84648401d8d2e1ac200ac01500460074013883b0a16244c1a683ad08da24221a6c027075a11b400a81550a22216c23591df06a20fcc1518455069a0d3c1a9867f10be21744268369063639bc7bd84271ee119fe8ef8455273a051c288885b075a11ac8ef835107e60a8c22a834f126224f444b8369063639ba1f9c027003a008c00a883b06a211548ef81e311421d2436d83ad07e611b423586970cfe44040c1815f1266051c42f467f88aa0d341a7807100fa25441d6831b10fd0fce1a891df0d2e142c22a83f3269621140f186b08a23477c1a883ad003a005428882a705461ffc18d88128a23007400a8087069a0d3c4c0450ba3be13641f984551bb90fce1a883db07be21d440c43518a160eb418d835107e6093c47c85110cb71a6c86645118a160eb41f983510636093c47c82570a2216d613591148a23007400a808687e711541a7834d075a142c18d8b25079a477c28885b5128a0fcc4368feb0f5516d6288865b075a142c18d867f08aa0d3c1a68b25003a0054271846d010e374c49b841f0b6914461a888d308aa0d3c1a683ad0a160c6c59283cd0cb619fc12b91df108e0574953851108d6251232dc455069a0eb4285831b1eed142e00e801501160d4432d801d0a1608bc4d2465b8cb60d444498871103e1ffc40e83cd07a64b14441481d88aa0eb4411815d03c22074447846b24f2221c9868d1e903b115440e481f869e00741a680150116207c1f48cac903f208c0ae834f1a0a220c22a888f079e20769a488968ff715ec9d347ab88aa074a32dc65b003a0d44285822f069a0d3c3d590c1195221fc03e8829041220aa3d5c84700fa224a1a8c3ad062e0d4232dc7ab0cb6208a3d5c07d00f21ffa0e9c69903a5196e03d87fa86a30d4400a801d01161154917887e86a3477c1a7835307361eac423881d0a220d4440f892c86a3196c4a291df08aa0d3c1a88de127f5207e3d5884723be0d3c1a9839b12762074288865b128a1a640f1885325ee22ca32dc34f06a60e6c49d8455075a009c1a6801508da216c49b892d0b6a0da46e78f710712109c20f881e8a2324ec0af81e308aa01c40c186d70f0614444a2885b125a378c32d915e8a2311541a783510a224a9a40ec7ab003a005440e80870f56211c1a78353073624ec0af91df08aa213c69a8944909f211c1a78455075a009c1a6801508da24dc2da80791b9a373c213841f0706207e0aa8e708f57007400a8257010e0eb41a783530736183c2658455069a17cc23883e9164919fe22a834f0ca30e147be45b588aa0d341a783531ef63dcc1c28dd08b6716dc01e88b88b43376c6f8841f1be914461e693fb119111569a390a505fa115412b44cb8d3618da22ac5a105fa0eb48ef8301003a0054045824f08aa132c288931d11a61a6c28ad11504d64332288c1e3075a0074285834f06a608c41cd860f128e145431b866f0d3621a449d892d1166214c4a244cb88aa005400e808b0b42477c18084cb263a2bec46944cb875a168434e82fd002a0074045824f004614441a6850b069e099c118860f0c6e132c2da8fe91175132e2d082fd075a477c00a801d0116093c28582310c1e1a7431b85d7069a0d3c1f49251029216a445d84a10cee157c19d88ab075a11ac49088df0c7a078c1a883530ca21f8426581870322063424f886289970eb4307835106a61cdc1938329056209dc91691bf038a127c265445585fa005400e808b0b42477c18084550b664c7446245b3875a11b442d869d09a2477c34b8591002a0074045824f040e0d840118511069a142c1a7826704624e3c30786830c6e)))) (q (q (ReplayFast.packedGroup 6 0x3fa64e58957135e0b7c4cb4f0397923c0c6234fe78baa04d420281709ed313b427184671ed13f562e5844e9f4f24ac6d24c33831a445a206c643081923f62e58135214d1f763ee88fc8c37172c30d4be1986629a41808be09cf3238c1be43859cee364c1c28e788c2f185c30985189f37233424e4a2d8bfe28b27ccc5570d053e162f882d49efb201409e4f7b803e05c27b8c98d05a93da60ea8475159205c409a844e9e3b18b431a86829e070c245244ef5981a11da778c37b1ace118482681d49dcb21fc45680b09d6f19cc34085a695e32bc423b437786ee11da74acf011e060e146d84e7b900a4bb273ac69b0be239c646286369cdf42d46564e3b815a2a6a70bc8f70ba1378e307863685e3081c1b085cd05e22ddc28c4ddf89821314321934c9ba7081c1b081d5110e28ca6e8c0191191373e22f86829b9b19d4335863699ab018c85a8cd49b77272c4e085df139936ce0b881d49b3f092c89b4d9b8086464a6b0c3152579357e2f888f69ab326ec1184d3f9c2e148472648179d3a3b1c70b8ed3102e3b5a354c6a924a934f67538ead1d561ea47054d359e9a3aa47a48e25181e02fe0d080bf0dfd347e05681d499cf233424d4cd38382074408a4cc98c86125a05fc0330da61afc05f4cbf82d20b0a65dd29703fd0f3e1e781f6996714946954cb18c9e1b52654c54520612e5e151829917012cee75b8f21046a3b9259cd2d323b61ae211fc23b047e3a521e7d147132a0a5415183cf172d2b561e88ad49273124c0e549058c86127240bc033102d1ea609181a100660db4366814c8ecf025c4a844fb8a3a15141a4847d0b6e1ea427d87670efa24e2368c0330da224124bdc11519fa04f445647dd86020c3c5ec479991762e444c347918fce14ac8ad478b82ce04f2395c3db230519161ee81d28b7b453c181878b0e9e4bd226ed08120b239ea1c7c1e500fa0e3a1cecf9d235e37d2193c3d10f0649fa044d127011107de0fb83db07a225e48938b3883ef2d244bd83cf224e2cea094c39d0c8a450c1e540538c82077c26e879b0f1a1f741a4818f09021e7437287370f3e1cbc19786910f221e6419483270b7a025c0a2814103ee49c480f878100a61cac90f8128994f3d7c1208dfa992316949ca406980d201940ea4c8d978e44345ff4c89925616fa61cc0ab03a930a631e91a8916f0c5445b4bb1874a0e8c2ab849a80d70a245f8402d805a01aa471c02d11c5142e016850a8a2300b42884b7b805a4d0a5bbc02d26a92b7e0168fa6957300b455c4ac9805a2ec2388c02d0e212a860169234951b00b483c4a73805a4f322e5c02d0b95170e01685c294e300b471d4a33805a3f9a4fdc02d21e9152601685488b9b00b42e648a3805a228a09ac02d0269273e01690e4937700b4856498d805a403a341c02d0d05075601681d493170bf465882451b8925ce343936292df07748b190be92db00b42e58d9e92cf00b4035837c872f13e41cb4959a36e40b24a9d04920752546102803525051bd629986f4928f098c28c4945863211da1b6c75b0ef20db24a1c2d9025124f62839136927700d48554939a1f200248e1493780621b52499c5b914191c0e816803b0e0524c61808bd489472cdc2518b2e925b24ac63e8c7109562b2a495c92b15a2128c564492b894a12c463b49298c16182433d88c10ba1249e1af835d001a40fa492c0d10af60a6c14049218916262a48fc2cf230d17c62f885eb0a31246e0a4936b112521ee127808c803721bc00d887a922f057419e49138c66093a3c7c4ab0f1d24460a39100921f17cc16a490d8aee0072035c06b19a5242e07480288f1f063c879878f246124265ff900d2169240e3218196920312cc63e48f998522dec5e491eb187123de33d866f0c6d23ce0f88ce691df078403c88eba13e1f12471c53512e5005600a932c91c3005464648df802a3bc246ec0152339236e00a91d891a700544c645e9802a17a2468c015221d190e00a8642919f005490048cd802a45c2465c0152315232600a8db2918b005481348c3802a4572460c01521cd22e600a89588d9f005436748b7802a4422459c01515bd22c600a8d5e915b005492448ab802a3562453c0152451228e00a90549137005484d4897802a454a449c0151fa9223e00a8ff8910f00547fe4885802a3582441c0151ffd21fe00a8ff2805300540144519802a1462171c7490e8a1cbc39b82e290eb33f4058487182be4a9a243c5cf090e106a360c28904e11af67f1864f0d7a1b043dd87b90bce13e44fd486f83f226941198b9290db00e4435c5b92155096e09085b904b521a665f8da690c707f40fc83170ec90cf60f1833c839707240e5438d83be0e3242fc1df263d21761538b7690b71a346c348538aee4d3a0b2c16510d5213e347919e842b00f410a484d81a2416a1eac3d5139d1eae28b87aa87e310141f84847994e32ca422c0e91a7d149e2c192848a47149c291483b888e4a72415c1e71e39134626892389053059c90b482387c6432a40fc6991911207600a8273004a431a40dc33121512066460930288a715ec22948178846332240ac1df21710e36345838c8e4f076486b41f783ee1c9a408c03512a5203e4b391268ffb07644b647ab8c264dc23b9c6930ee50fc6284938487c31a349b243d7861e46521eac24313750c860ec88a2863f14dc55043138612) (ReplayFast.packedGroup 6 0x7540ab82fd1bba13646d78b9d093a24ac26d879f0f361b6c39b92190b1d20be041887f110604d4232402184d610245b6855f09b2368423c807105fa0b3416782c51b5e00841e6882f094224ac45ed211089d20be6ee84db0f3e1e7436d87cb105e060c0ae8bcd179e2edc3489258905f293c51a868b24b100866d784d908ee01c497e8d4919a633f49ca8f7d17ee00844178a9b22a23e9c473482f804235242b592dd1a0a16041d384590b5a126c34284a121c636943cf882f117a290c47d4bf78ad6157c26c84770106020477283931d1a0e84908846509360d9c73c84a10d0a369487193c9184e1e6c878876f0cc218f41d78bf69d1b34148ca84590baa2302736c4af1b49368618d8408974702ac13344af89b212ba440c135112d1fee5e08b73183a47ac60c4409863a1fec2048b9303f20f9c17e89a5104322044108da110ed2e7699784c08ff71fec20483cd0d36136417e90cd174648345ce918b171e39b46134ba38ff61a6c8668daf08120f345d14ce9826a2ae23fdc5b50ff512be25791e4973b13648c5807d173912be25684af15a107ae6d781ea97470bf40f5c4db0f3e1b6c26c918b03d62f046748a40944f090476b47fb8ad615b446284090b461fec1f383cd0d3609bc83c86830c72157c17e8ddd144e36bc26c8ba3241a01f48c54ba389b2475c878807d149d2e7634584b120de2a923fdc409240a042434d87fb0b4e4334560c57d22751fee20483cd0ff611a417e80711bba1a62557c68b155d1fee2da8409079a0f9c03882fd1bba1fea557c9d709bd102620491568ff7136417e93c90ff510261a884090d3643740388a2789b20bf49e487fb08d21a623fdc4d90ff6289c345934920de2b0234ccc2714822ad460d868b1d19102617e84090d36136486e863f134a2aba204c35105fa10220f5c69903d6438c2df879f052a1b6c5ce4409a40a1a6c26c90dd0b5235242d68c97081209bc67e91511f4d102690285a9192e15b45c988931a921a640f584d908e2102487185bf0f3e1b6c5d1918a88131284204892aa15343742d690a92795492610b90c0a38b0ac49235177821a04140ea49bb840e0d840fc869b0c7e16a46a492fd238a26ec31b85c92731135626a8682a153081c1b08061236201a215fc2bf1ef93a4e85482fa87ab220c09e423d87aa3a8c6ce823d1d2539b614a81d292a726d485d8981070a48dc12080391bd2254c81c4b3b9cda334a1d1c0ad074508fe59d823f22ed4916034822ca47310cc222878aa45316dc0919228a46b0574959522f83ba0d0a914d28b0fa1489e0af81830f061b5a81bc68d0bae194c1a047b78f6e40da487c2d30596243c91648f197fe23c290bc4770c321fe2907c041175605526afc57d0afe357a900c361137547a666e91e8a3db141c82e51e997fe49141bc425b84b640e289fc68315be172c490913ea3bf233424c47a988461ea28ebd1d71641476e0e280b1110d429690884988c5718ac8524195832a191a7bdcf7b03a930fe46691229703183c5bb903e860b2c9c1828bce8ff730bc5e78c3f0ff62e028eccaf523af43c45934be7922e2f9a878c68b21e1289e5138a48a32b0dcc6824be7945e46545f351c58d364bf400a85290c6d18361bc90f90c1a42928e1ca0916420c0458451b7931a05526d9c9cf1b6546a660d882518c10826104904aa33f2a2c2578b2a91ab1a4c46a498b931648ba8cec03b1bf9185630a853e8bdf055c2f78b1922be28028cac15f0679464e59b8b19166a2804596868718e946360af83d69363160c4d8518b955e2c628c3cc67069a306c5628c6510a231828c1cb3514022c0c90a8b30a2ef3aa477082371e41281e4f08a0f13fe469c5034f839f0645c66ea83891eed458e443831ca2870d948a1515d870e369a8adcfcb1f5a0e1c6fc5153863a1574816514b86220c2c55f5143a40a221c816513f8aae191a88bc3350a32185c2e6939894f729ec524510f862e218c8864671862e19c48c6510d8d36237492685a70c6e15f42f8452d8a5a400a884cb31104a2c6287ccdcd21a229c232cc22b0cb208a287aca0116622cd426e8b1894df34f47284a61945e298450e91eb14dd315e5ea8c69171247ac62b50f394ba31ec9a48c82a1db2904612924b183940ce01d8e5093a314844e84d47a0661f7444f8a408fbb1f746a350c9820e4322873c61705ed43962a68646a1af422c90884648e0710c43814fd58b863f52867c873112a22341c6884aa1971a3c31250c98202263443f50c7814a0f2a85fc289049942e616282cd027942b630c88b682a30544014455d8cea1572854c2bb115942965bb85f0948f0c6c2654a438db64d4a513ca27148e28543fd8a42921f05bc177890f08e1428686486370c1e08c22aec55d0c2d32fe5b791c1197e0b5284fcecf26463b0284dcb251a5e39e27bdc0171ef541fe2e590a6a0f307040e8810ea0e324ac5c4506980d208a282dc80520b341545398196a0ab042c08181d4a093185c341503f862e17c431b4dd1802e3742418ce39106235f2818c46b005a0dea816c2f9058a0bea813c509214d403e1398025066e1a0c14886170a7608ba7ffc58304e6009419b869b118a1a0a7feca8b0ee22c4a7fcc301161d3fce87d83ec9ba300346e844d589aa185428c4803900611e2405c2d31015139e273844f08b611da7f5c4ed08ed)) (q (ReplayFast.packedGroup 6 0x169417c9117093b2ffc24e48c394f60c2c1888c4690cf2c845a5830f14111eae1359115058a15b40ca81fd0ad6185c09b82bd11261eac323847724ba4cfa3d5c13716da09ac88a8195066a1a0c64885a511e2276c59247a5934a462a09bc195062a04da2f5cc211596300c46a8c7a8b6b4e5497e88668a6343cc46b853114b20f5c61045319bba237a1f8c47707e211e20f5c477100a0e6a09bc13704de04dc2b6856b032a0cd40f5808302c6185c98d821f11821eac06d8c3b037a4e545df85a50b461a0c3d2826b23b507ae2b6856b274a044c5108b5b0c2e169487382f9043e0bc209bc1eb0a6204da157d38d118504de0f58195018a030c9d28887066a16a412a924d20aa087417b8137112d07ae9ef910d04ae020c04093df032a492413892cb25ba11dc23c8c0d0c3205bc48f83f1043e42d445b87f90a5e07aa132c49f087624120f5c2650a3106560f58015032a0abc2988256855f07ac00a8257032a16a49268eb703d600540b182af021a04142da911504c243542f545b5832a16a4082810d03d6020403883cd0e2a3adc00a82af0b69237e8b78a408b6b093c1388d5904620964342904d03aa055c6a3838322de2f320cac5b503d600540b182af032a030c1278257040e4af4084810702020d8497e85eb905e11da0cac1eb002a065412b4407a2be0f5c6214195880e041408685a5079a07ac04080710ad600540b182af049e081c95e823106c2142429d8d5908ee20bc0ca81d502ae17ac10588de8bd707ac00a82af0bd6237e6a388de8e6b1cd478148df9f122f346ee920d2692309a2f5ccbf08ed101e2f581eb010602040f58015049e4af415781eb25fa4e54682801502c611dc2328407242222b4014857904d621d22f5c479055f07ac00a869b02c624a426582af066e037c86090e1219a142c10d88de855f07ac00a82af04ae1a6c00a8109020e120e854824e855f00540f58163221a07ac00a8257055e07ac00a81631252132c2b6856b179e1a6c48d8d5f0be617ac12783cd021a04142388207216a0d84341882f032a157c2eb826b0162201c1c98483111b30844988a5889b70c045ef4483895e120c26d879b0ede2e3c8cb8c5c855f07ac00a81631252132c41d856d0abe175c119859101de246c6af85f3049e0f3410383610a9218e44038f271d7249ac10086fb0e3a0abc3298ddd18f92086410888c91bb09941384891826e0752439c8b905a918fe7fe8b368707296451b8a5f0ee227aa11dca4105fe28a211bc361046e08ec67d43059662377458c41eb870607ac00a8304870707ac3f881eb070642bc27e9269002a11e4306c41d19d50e0e0f58382893b11dc26a867521ad0c164c58304870700545e583058fe2462a0f5c0150d3607ac2d390cd15b20c1429880b30d36493431b85a9079a44342f98a43179612bc43988ed10950c169ef910c83d709bc0f5422b860a293a0f5c383002a262c83c822b0b460f342b6856b0abe1a6c40381eb03f2231473886830bae17cc31c8351233e2abc5078b1715262d0c8618b2683d7005411585a3100e0e0c4c5907907ce0f342b6856b0abe1a6c860849d1b0a183487c88e30bae17cc31c84c506a2467c0f5848323b214567fc8a0e870708ac2d183cd070512761d68bcb219e39d21c1c0150d3615ac2b68b931cea145493183ad17960e04884422b8abe1a6c00a90dd0c7e08ac2d64351a3860d42115cd5f1796433a00ac01507d222442d44021a13e2e6411a8b7d07063baa00ac891002a008418d8531093900860108015112214c45218269222a0c7434d822a912309bc00a45e394b22f9c6104015802a0fa42d4801524a20fa40898be915f62de42f18dab063602f43cc45e3802a49441f4811316f22fa43d8856d04d60b3c06e8cfd19a62bec0f682fd0b2203bc18e90690c3a11ac6d5808b172613c4449802b0b621e6465a909f0a4a42ac81c86ff0dfa1bec35f87bb0e3a178c46e82af173208d45be8891252a3b7a46ec8dd273a280414a8a1691bb2a2c14a8a96802b005418d801500422f3200ac31d0d36008428a801511f24f7c115c8dd0456269459848f9863a1a6c28a801502260f9c1e6907900422d6c78e86390abe18cc17e82cd100e24ec23488f914c2287459889a51fee19644188981070a068454e4a1d97de2ebc03e8b4c9277131489a8351134a3fdc4c090bb143a09046538c31195e376a1a8cb4d14122cf4590939d151d0056902831d0d360084560856d16da2fdc2348015079a0f9c62b4015863a11a420e9263172618cc34d861d0042352466985ad06a2005453885b1213e1e6465a893b11222cc25fbc69b240a2b043198bf695832b042d34bf7859a0bf45b68c21143b131450e8be798fa2b2c9ce8c60975f078c5f38baf17df1a348b24a1d94122874533829516c52a7654e8295151d2f3e1f383508fdb2fbc4c78c9e8ca71a3432987ec979b2f5452c8c21131e31ea5d7cbaf052a2d32521c1f9134a223247dcbf1002e4f2a2c7c4d90942429449544099d9a355c7cb40219b421024010826f0a62136424ec477018a030c2d48af9249a3adc128810b03f242d444184652422416a010cda10042044c1e6840905fa37741288207148230949888bc08043368420484d900e2092c04090c108ee00849ef85a915f21c549268eb704e20f34082810d04b216bc778882f0156) (q (ReplayFast.packedGroup 6 0x2eac9028671119219ec8a1425b811a2eac9028931046e14bc12d827104c61a6427189b08d3319c430b909501be0cdc23b86a125b605bc1128c9322ee240c807425b85ae023406f8671267611dc23c84510c3210748a1802b1176116412d92b71d663a843948eaa8a531a64610425b93523ce47528f1104b63982147ca03160a0c0458d4237846e0234498828f0a522d02147c9310e86023411b828f04d62d9a314c629164d2c2625889ec943b23244c949599bba2c245a69235141118a614e8afe890f2c7c59189ff163606b458044178042462a147c743062e08dc0468931051d08de04680ef090e09ac11b84170a521d0c49886290c5e2ddc2b743638a5611241b14417882e483c2248a1c882f2db424382d50e86262420e889d16c6105c23584c4890f0b3c5bc927716f21d0c0468bab01de0b341358f3512b222745b1863524f6334c45d92a511c611642434ad5a44a2b545714b79883a1d0c04680ef0c3a0b14166826b12b22db411d4959a56e382c7598e991ca200dc4ac92d2901723dc96f8992825f04bc4054b6791ee44744c944279e36397c2138f2282cb19c40b24b5b98f20a8c6104b519b4a451a11bcccb1a2633ec6848237102118c65c28c6318362f4424e8a528c5718c43154b158a12106a548ca9116a22d241c68b14969722cc1e44b479c4200cc7304b43806e382a5a0c99315f74d042b7428f84d60a3c57d49bb861e2d3a3a1c26b137602342af89db0e852cf621c8bec963b47cc45849bb93762c5e4ed8f2695f736544c949bb84d626ec17e808d0abe1d0a530ca85052a2a7a3a1c93100e2264c530911d21f60f341f58571152a2abc6128c191b2e1d0c57cc2bb1583119c60e4aaf85462cd45008a8b23262cdc54ec46727762caa54acacd18b231fc52d8c231902077488293bb152731ac2338c6285332a1414c8a9494f73e8c538c42f1f3929864c980df223a43ec08a933b0ae2075c2f78a4f0546451c6c48c20949f2b346118c790f0e32024ddc2c5063a26ec96d8b6d148711d450ec41d1311274e845863e937712ec16682cf126209ac64692e7226e43ec45d876b13632d8c4c4495d89622a0246dc69311b62d1a147d26500c2498c06f828e92a7089428c46058a1e181249dcc8118461e3c6394931802a02322e6c5cd05811abe3ef86af2541238626c909891b70c3c63a487581b621d202ac34700a9234e33888e0893b078c24e48aba4b6236a453c4ff11a5212634b88488f7f0f443df46cf8c321b3a447c67111552086338888e8f63077c84241298b0a04a2338ccf700351066242843b09fe0e9c00f8501083118fe10392008b6b076c95845038666140a2bec68f245512762bb9198823b0cc408e4483802a42ca152c2a513a50fa69c688a6858315b400a801b1182224c29f42bb984a309c2ef8c1a852f0a5c4ae423b9e723c44752886d1cc1065631f8b3080a74db45d58197139d005602983e922ae014c1f485a904de014c1f481ed0d3e065411d8015090508ee02987b101b60fa42d4856d0d3e16d40fe88cb058221fa0cac05307d216a46d5857d0ada15fc97e869f032a2e4c81f80151ce9065602983e903da36ac3d8805d16ce16a49ca856d25fa1a7c5c988cb032a449400a419580a60fa40f68dab16ce16a49ca87910b02352497e869f05f21fc484d41379532413c11d4053832a014c30782bb026e03140618317104104de0298195026e0aec5108e18826f12740ca80530c1e0aec09b909526da2e4c49881050d360cd45c0831711aa40d43384931832a014c307869b057604dc2d6939513620bea24ec195221e014e029826f0939230e7a48deb04823b32433cc2709622ad224ec05304d2445415d8137032a16a4085833508ee05bc96d8bff03d61272410c2f7271a221a24ed33f20b10f9e461886680a712742b5819500a6288415d856d05e60bf408983e7026e24c40fc89a5104124c624e856b032a014c51082bb0ada044c2d28b5b07ce0cd430b82fb0d0642d446fc3350b9311dc99f8a8d0c8d0bce87381f905e51276029811307ce09c42d7819514420aec92682fb216a0bdc09b8591059a485c4a985ee87e300a4456887480a70aec0ca88df0ad604dc5c9856d0c2e425402985a5066a168c1f385c908ee0fc40b792db093a230246fc1950576014c2e4847704e20cd481a816f25b6367c826917680a704dc2e482bb032a16a49ca92fd16da0bdc17d82fd17fe341423b8479267e114420e85ef11be4f245208c2500a6308246fcfa717120a5445d45c9832a04dc2e490d5079a2eac88a826100e20cd44ed853102ae237a2e4d11504d616a2029cddd12562fd460f805315690aee2e482bb221e06522e4c5c905762be248dcf1b256e3a8a47ccc3317e9172616281370b92262c2f7c9db231517262e48137032a0cd45d592050bde0bbc85a88dfa2ee4cfc0cb45ef832a04dc15d82c5249a01c417c8bcb13b617ba3d5c5af04e1172615d85a886ef2d0458e830f14090aee15d8377032a15ac34d87ab04da445406181fd018a221c2b68617026e0be473889bb0b92042c08188c11542089c44b4377832a0c5c15dc7ab032a07f42b6856b0c2e0aec15e88971182224c11383770a7d1eae2b6819503fa15ac30b82c50f560b2c26548d5844a40423d5c2c50ada06540fe856b0c2e04dc19a826b222a1eac0898a2116b6) (ReplayFast.packedGroup 6 0x4db402f8063020e0424077803f06ca2eac49e90df2046494c28089531796260c277866d04b64c924c1c7f9242e19ec3f881f71e41254e0468003020e042401f8b93063a24c44a3c4ef0cda450a49ec00326da018c0468109117512360468003020e4db44e79205091a014a498c00326da018c0468107240a0c7499f8052893f233424f491b866a04cc8f0455d8cf6157214acabb1236287c14a8a4a912300a4099c13311210ea65cc83a892370a8c4cd47438e8627fa481c67d0ce618da470c2250759237e0c9849891b7398420f8e6690e333c4287928e902324e4674480b8aa60e9a3a1cddd14110e06869838114f5154e2a98f988d7b2ccc1ed8b30890b12145b14699932647f4531462f885e1af2242c4851139105624284148c172d1c01d80371bfd14ce4da8b31163221c459644f189e24a8c2c482dc8a530cd43078b768a2b26a43a144bba3a644ea244cb11053a2bba213c03d11bd0a6614c8a0b11b62d3a1c0d0d3195e10b47ee4299853a2bf44fc8af7277a2bfa147c661230108ee19a9048846f4b2c13841658d320a641518a8481174afc3414003847624c40b2808d0006022c021926f06ca202a0d6ca611835022e001808d02ca08ec11b893100e2022c147827104b206b44d08137070211ac5f489b5160a2a521c0c3cd032906b60458137035908ae28a822a835b24c411d81651756000c04590af00c2428c28493250be601c40d6817108d614a20d6c931047605940468bab0006022c11b90af24ca09c46498061214614249928511211618bc305828f01de01c4244917708d62fa424a8939136a06b475c8b051f0e380471787671efd0a3e0458003070208ec0a7c1371649022e11b8165267a000c5c9808d047624c419a860f04b60104045810d04e223840e284bb1325022e9ca88e104e1000e001804306ca08ec0b2808b00be17dc50d926f11ee01345d58b93011a22b411b89311796053c1e6890304e2096448d8f26829f2f2c0778f272676449c14781f71d5e3cec7a68e251dc2148401a88110a661d9c0a78cc08007000c21381369237470c412822b151223c63b88b1089132eac902808d24ca01847fb90af192645dc85185090c16065c992862f0be624e44c14427811a109c086823702ca4cf41389205172608ec19a860f04b6010447081c509762fc45ac851109122622470c5f7187610f449e8724887b098c4a94427846e059499e827100062e4c046823b272a22ec2138ff717962a62213c5f7187642d4478812706e6251a001c23b046e3c6c70f80371e52147c04680ef1756246c751841d20721d9c37f8f1f0d7e000c9078e5f084e10c40d08f2b087a3c923dac60f07d112ee3da81cd09761d9414882cb11ed12ee17784bb05a91ed60ea82870bed05964ed87b502ca010c1b2823b134201c48d7918b08ce464a0b2c071046e08ec3da816511c23ae44dd84e3155e309c55a8f771f1212cc95b49bb88f210745ee48e184761ed449888e087530ea45a748e1936a3ae44f18bdc82cb02340778931175605941c08cfd272a3fc45928043011622b499d84790ff2110421a86750cf6126c6e89127132a0f3c4708f808f6b08ec58b45678ace282c4dd8b228acf464453f44bb84c608942f8425ba40a0d94157423b846e24c417e825b062e08ec0b2862d0c6a159c02184bb011a48145d588ad0f6a01c48d7841d15291ed617e933b0f6a264c8c58a4f0b1a3fbc77747b599a628741384567859a096c319823b062e0bf449880710ace1ed45218993136a16341f5876b08d6278c58282a321a6051c55a4b05890e2cdc9ce8a8a948702343da8bab0ace1074498825b047618cc18b82fd00e2264c96f90af0a1214a423584e3214e2da23dac567083a24c411d808d05fa01c44c980df267614a68c58a4f054614a22b3c2371262096c11d827102ca0c5c17e8071011a159c3da8c93175622b45218a959326474c0d64a43a6760e0417e84168f6b24c43da823a8acf24c412d823b046e09c4162863307020c5c30e82fd00e2003c0158a4319262fc48e98567035b26d41f5846b08da317c5e88c63035a3142521c931011a00ac31983810c3a159c08286330702264c19b92df1e3a42bc8458a4318362cac530c2a318c5290e23689212415159e65a909f10d6159c95b8f62943b1a0c96f8b5893c7308c640939d159926d652d8a41054628024d8cb6113c51ed69028bab1439159e29090390df61ed4855886b09f23d9c2cb8566927700dc8ce48df806a00e4701423b846e0b1412d861d059e0b3411d910711bd240e23691ae91bf1874757886d9cd63d7c4368f16847702344da88df1176346c244823b0e864adc5a14489883a2d8c44e84e308e2122425f48df9756018c045802b0e86107444e92a508b2409a3a1c23b256e0d6475992d91d41122622e848922ed0eee03183ba8e5324ec566469994c22af21d4cb0b16924854505425b875224c412d89928753481412d82370752481412d82c5046e0c7489d85071b3e4b6c52143a9875244ea12dc2cd058a0b3c17e8237126201c4046920517560c74394800d008614bc12d83810e8609c4131869917d213ac54a88df155e1b046128c1914822ad496d81d9220a307246fc0df0ce20cdc96f900f05d6089448191768e870b3c297831d01be19c49ca933b04e2098c3508617205a1b0446f900e8e53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47bc1e6855f05fa2ed45ff8aa2976b47bc4a54b61a5b647a2551c9a5069e2d84551494b94fa09421d8c3b11295019e87d806681cf38c407380eb06f52ebe18d834e80cf019c85a84fd23e9013e090804e89df06fc2774baba66a4b2a5cccca71db92e4e5198250970308640144b5996b239a25bec06717fd2de67a48e4301ea37aa5b3c4e316d12d86599857715e52d666c880f51c0d2d5664392f4969f0a9c60d4b4983da2cfa272cf311e721084799408b89ca022a5a3d1d325be0fba5a1c5af20c92d066a084231ad92c8e1288319257905b610383610a1205b45464a7d9ac22ffa3f6c7ed14f92c7e5c4829d18f1208687d80df0905019e87d90b51042019c1454b1b840e0d82585d0711a6e4262244c38d09112c1698a8f4a903b20748054aff97fe08a456c806507952a0e466896c93eb2a0c25889f48b3b0ea40e9859d18f12bf6620868b0d2a3282485c0e51215101620285d495ef0f24072927295df22cc1f743a998462dcc1d48c2095bf0dcc30a49cf90c2273a55fd3c319012aee63189c107be18c2557c0b111052a8e5458b1916aa2cca1a5c34506963e5254cc5230a4a3e8a54ad35909312a1656789eb159a25a44fb8aa4938b315463983d91389274e4e9822c94ff2a2c2598b3694f7003488c4a738cea19ec33e84d494c3153c89145578aae419a121c2431dad27c66fd89f11f45290e00a801b2219287e4ba83dd1661232e25790b118f917368a68b1e875b029c61c426d8a8a44a211ec01500360eb434f823d04da15ac12a856d0b9a39c446288cb07c6168c09b83350a72170c16048cb802a006c2e683ad0d3e357c2d645cd84da15b412a856b047a0eb434f80150036232c1f185a30fe20cd430b82f50a721732465c26d0ada095411e83ad0d3e005400d92fd11964dcc3f84a1d86122eda50dc1370a722602136c25504d9251e235837a84db005400d910d249a0eb411e869f002a006c3f88a1b05ea0af44a3423d875a005413682551f06194471983e30a7208f47938b0316322cdc4ba8a0101ea48d2136ca1f002a095413690611439287e12a83ad0d3e433400a8a1d852e3c9a328cf770ca2375250dc7f1181a11d2505cbe3060230d2504c309061e2f124fcc45b15bd278e07a8dd893072cd458c8a0106de2cb21d6c0150036260c34d89e30ada15ac738869b002a006c6af85f10be60eb42d649e39306275e34d801508e34d842d343ad875a11c41f649cf87720752238c37308e126ee6138bdb0602297a4dac68b13ae17724d8c015052d268622c8aea930709344c18ef50fe1266e04f90c69307260c12a823d1e4e45c423b8c0d04de38cc4cd80f52305266e12a823d132300544ba497992f225944be838d12e1260e00a82550b523c9c1f691d3052d1d663ac8aa313d20c2455f495996622cdc545838d162502a605481d4929f30844a78c7a929b07a40ef894c92a729446158a16928f4ad4467493d94e6031a498c52125e640e21bbc377176a29141888c348c9728dc52a8a290c9627aa464c583163921b603682ae90bf00640cb4539a16a14e2416c01507d91ec68a487b0902320440ea46998c2e0be229ccc0d06f2337429c82f88a6716340758292891b48348894197802e065c0344487931a4dda0a9c1e3114105460a98150882f01f46db43a98aee20b21d1c44309890d963888991058508fe45083431882326a115cc5318b629441b78c18804300841bf41f78bda17d444d41878bbe194a02fc05f1d79053e4d783d91831022646683a280bf3e8c7c98f010de639da029c4272071008684588e2800702340018337002a264c68d80038042483c2248089127a0084001808d26da483c02f803f00c6042400a836500e2014c23485f708da1a6411f813707510226166802180060224010936d00be00fc1b28bab029e17dc86f92530a024c920a7c14f00060234083808900424db44e782fd00060234084810705324db40318187002a00fc1b280b300e21a645cc831712b22a24590885f164d053e001808d0212041c044802105324db403187e700be0054077803f06ca053c2fb8bcb24de23dc0fb8f2120463d347a78f490c9e08aa14cc69d204613ba0a7c0030042022493790df22da140420e814e834b00e4658414f9d5e18745d5886d062e0b0a010c003011a4db4084808900be018c01f8365029e0224046800302120a6417e810726da273c34e84ef094211b40c38063002a00fc1b280b300e224f401081a4879f0f14893858510c106964da8b2b034a2a2a14cc08d000602249b6805f00c6042401f83650532053e2fb814e87531a64299429980064db4031808d021224f417e803f06ca105a12dc165028e26c2044c08d002a000c9b68063020e042401f836517564814038898300a645b424689a10752408c23384ef0cda19bc12d808911921fc414c84868753000c01f8365011a00543f3936d00be018c08480ef1756481403892170ff21fc433d8ff1011223241e783a8891b000c029902312a5014e046800326da018c084848d128e24c4001808d0212041c01f8365240a096c606866d08ea13bc25c8052928f0234001936d00c6042401f836508ee3034498c7f116491236001808d0212041c498831d007e2e4c4a3899b00064db402f803f06ca0c745c9848d228609a4167867b0a5e454a4cdc26f0005260e0468003002a) (ReplayFast.packedGroup 6 0x33ec6888349013a013a1ddc0e3062e0c6c00d80590a560d3c2b792e70c0a229c83d88d2827b007c09e840b074d067e7fb900915fd038e2c780b100b214ac0718003063a46f42b792e70aa21f9c801800d058a067c1f7837d0046110421a83bb11b209766728f56833f400c00690fb069e08b44d292db1305038e071819f00b1038e071831500b214ac801800d25d1038e02c80e3042e067a071c05901c6067e5b682508223044401980391c25044672a80351c09038e02c87e70222092c02c852b04e608cc2c7841d01623f9413590fb0ade1cf40718541088210d412e819f0e121bdc0ff8a6e84bb396c7798e1b1dee1ea477c419f84ba1f7c04a8e228223086c1258059046604443f382730b1e107405880590a560bf47f2826b058a18142b790fb237a234c2a080c900ce0fbc22084670a9a1674394870f0e121b4c35f86f703fe21540cf864b1c264574708464b812a068405c814d11b201e40908dca833f00140a5819f0242192a42ace551dd237f2394c25d0fbe025471f459d9c3a39740d08a848a9b3c342a687090dee07fc766915d1d7d153612e87df012a38f2088c21b0496081c02c852b066e163c00d87e707ea333c302856f237a1a84469854d16ee071c2fc8265098204447e287331256426492b914517910446260811116f2255a2c7d13500b1148e2078fbd085239fa273cfb31d9a3c247e486f31cfd12267a88e6908523d6a207ce851f86108c7e443d5854e2ad21ddc3bb07a9102610c88b087ab36fc7548f3b1e923c4c79f8e251e8e00c40288d8287773d3c7a484211e8d02c60e180598162000c167805886730ce41e5434b802248ea02fca990a463af202cc2cd04d609bc02c831501620dd4125823307760bf41ea834b04e6365446888bb150a427c65a8409083a355c02f44099b760aec1538c6317ae296c55f8c7e87ab15c42af83cd07aa02f442a840907ca201c2ce440984660fd42718b63163d0fc65db8abb15210f566ca9052869702f445d428d953e2aac57091eb15ad0166166831501620dd412582330776157c17e828d01064b7c1ea912704de09ac162840f083a0164219909f1aae0d2c46c8f9d1cee068471c434ba13e355c2048e810912068471a405985fa0dd4041840f083a33f49ca80811292092c119897b027a07b443f83f108ee024494484510a36427c65a8a63084e08041a58e811ece1bdc2dc81210ef20ff44798fa500b23bb2207d395129211e423a81ed267625ec45683f7081e1ca445d8cb505760a745c68b850bbe2e3a1eac0b1051a020412592df01062524166831506ea08cc1dd855f079a043408282c50b1e10741ea84e71a76001c6ab8489102334040d08ce089cf113c09a881109ce0fac350913f0795204623384eb15063da21eac105010625243b584e308660f2c23b84c10a9e0e7c43083d510fd163e1e6855f24f6163a310c45d08b62042146c2cd062a02c41ba824b04660eec17e88f504d60a3445d897f07621e243108ba10d0e023a47acd2d00e2157c1fa8b4709c626cc20e844f08ce0fdc47a8b1f9eae2a145db8abb8342382c6ab8e2091eb1e2431088f51742411c89949b393662d8c55d48d1a3a62342475cc6514a6306c4c78bd08c63102c85c454b92160f221ddc6310a96180c31888eb0162000c18d83bb172214d49528b6b0cee0b341378be919fa4f5423c48eb8c62152c30180b100c6021c02086311722163429a92a507520eec00182331616227455188eb08ce44e2585c31b017923ae44e8b0a8c630b3c05888eb00c64b9c1be863104de2fa2318c0b100c64b9c1be894900060c6c318846108b2117c04184790d420b342278b1f05ba13042458b3b0d052c7e03183b5098223348a8867922ed2a467568d571e6523ae0588003063602c403192e706fe000c125837d23a64a944758087008201c42af82cf1522119c17e83151366227455d49b3936618843c4897f07621a1c2ff815d0bbe2e8480b4a9188f21074119831515222c2e6678aa39e5e355c7544a918e0a18843c4897f199e48524b3cd571e6923ae1e680b100c6021c0208003049601c497383f5168e4a941bf84e308ce11ac9708b691366294c4e08b8518ca318c0f080cf0aee23aa468cb430d6118c697392a286f316e41bc458f870218c21d4c53525450de6949820086eb0c6c001427980360b1c46840b184f22a8c4c0898701620dd41f2846b25ce0de21bac279130209ac03380b116462ffc4c383cd134a4422058c26f04f226044c38aa301620f940f690791ae24b9c4b340b184de09e4551826b1302019c6b889870abe02c47ab880708ee11641e683eb076a163c24c83a916162b2a058cd7108ee11642308b6f0ed6252402580e1076a0dd405890b9005109e613c8aa3063609ac13788211325127658f8c2089132a9455a89eb159a127454b427984d609bc55180ef091220c485d8e9504f20b34167838513e21f4497286fe89132a8c137826b0abe019c5d7831d17fe0b144d28b6102ca2fa459b899509122a425d7c26b175d01fe018807e978b019c95e4a9588ee484454a4bbf8856355a5dbce51256e39825dac4cf24392a8e1358aa3195a019c4c3834f04d62a8c6568baf80ce252a551cbb523de2a8c5d7898090bf217c1164bb5954626048f7834f154626048f78251040e0c54310897f0f120b7c92b8c229547)) (q (ReplayFast.packedGroup 6 0xc6c0c58129033a4844407419d85fa005406b9147086a39b45f3412984a246c4089826f018604f40c5812914fa02cc18d82fd033a449c8f8880e833b00548a38a9f191224b42f5412994fa081c18d831505fa005405e912701ae451c0948a9f086a178c7368fdb174e1fb42cb939d228104a600a914701ae24b4094418b9e9629f47e2892d06360bf405e91270bc610d454f417384a229f400081f9272e46c48b0831503da2e0408b84fd115a42e455b8cac827b044c13480c304de09440fc93972362458418d831505fa09cc83e821911f6447487d80290b0e325c09e86f9125a139c0b98f5b1cd23ab477c86f31e8105ce83e8015228e035c496820702533e9c7ed8c7b0b2e206202ac29d171d0006000826f002a016413588210a5635c412880550e7a29f48de81bf0796120a02ac31525ce28ca026c92708ce19a2000c31504ca042c081825103f208cc17e812907ca42d402682730432225c08d8135026609a447d911d0cf62fe42ea889b0a3614bc1aa916d083a0f941e684e308ce000402a884a80ff193c4ce40559cd63d5c7578f5306d600bc38584ab0daa2a62000c0b301de01440cb81f5040200c437b86ff0dfa1bec35b87bb0e3a0ab415480010b2a0cb403f81e3067e1d243a686db0eba1ba41c5834711e601540d7817302be05740d18aa880ab1ba40f8817f0e16062c0d480551f7624cc7b240558eb601541ca81b8832f3b6c7878fe11d1e1bcc7dc40519b62369c6f48d930de637ea000c00100a23eb47d48fab1d8232c47d7404d8252099418d8315058a13ac271825107ca42d40858103046609a41e7804d003201a4110819708f6067444489811cd645b420e843506d73abc10086f70ef23d4c98390251e31067623d84eb09c60f941198015017a13dc0ce846722da017c91b90bb13e20e145b482010efe1bdc3278779204a3f420cec475083a113c86f851b09fe2b5c0ce82010dee1de43ad836b260e3d949508efc86d73ed49508f0a833b06740faced71d3a3b4c7638ec11dba07d427d836b0c9e317227bc93908b613da0cecda91db239647648e9f1daa3ad4017819c89ef186c49c43cf83f2225c1188d59026a422c2ab88de8253099400a83eb02520dc613490fa8253094453e801504ca0fac18d831502160f3411982fd0fa610741628bcd003201340fc80c5018611dc44184510756081c0cb847b242204a4232867b09de0f3c28d88d104021bdc37e86a50ef21eec5e78a0d09ee0dc47d485b71f5d28361fd8fd11fb228347434bcf9eda49c47eb48d1802a3b5c76d8edd0e66277432788d0979b07e406280c308ee220c44b82310a7639ea546cfdd1ed637d47448ed7005e09f247dc67707b309a488e426591f609441628a8d2572094410d8271167e07b418d8a211ae207e407787d31efa0f64025835b0882099443bc92d10ed2a3647d8b3f03da0c6c00a86a104e2037c1628a211ae20944144831b03f21f4c23b8f7d151a0f64447835b00952bfe2e590b891f7094453e83151ae209c496588fb26b62bfc0f6810f1466036c283913a979711646ef844e975f00545314ba389c62d8a5c9d24714752e4600a876a970346c45c94b7981b644ea5a5c4ff169515a62908569181d205e40b8e5696d70a8c55a4b598dd60c12440c67105ce088c44085d4968f4c5c79a4b4393262c8a59dc993130112561db80ac83970f2c056c0ad092a072a591cb3516662cb43df8b28864f03641934b1f959a0a7454b4aff802a0faa57ec1f900da00a2575c4b1154d2b869b58f8f11652b7e97d8d3095af02b41d2424384863e2224ac495074d2afe200827093b3260485d92b7262d27469668270939f24b47a4489580b209c2149c127052614cc575488993a23aba43bce491dae3f6c3b38fb690df225c510462f8a3a18ba425cdad1b3227646e443cf89ae03841e789cf07951e3e437884b10ee22243c7889492db25b4999841a957726bc2df89c6945b17f451643f387e63cd2557c21723a52aae82587f3137d2a7e5d8849895333d147ad847d1ea92a16215841f1ea9257e4af8d4493d3321c4f447d998421f644e34a8388463dca4afd2c712bd16ae0ec85aa827b131409e932a94e712c44e64a618c7e08c24f1ca4114b60a9c4ab40fb83c203ea113c22707d127766ee88669367081c1b085a50b46260c388458f9bee2d64218858e814f099c5d180a71ef5178e25785e28a7f1a0c29f86429307087c178497b9ea210947ad494d918a132a121c2431be91ca6431872884f3097c13c473d802a1cf2470c58b11c11ed618b87b49257162456f491789b22bf2453c671114d245618a8002921f006c00a891491eb07347f346018d161802477c317121d234e0318ef0864f15d419348d19882488242ac10b20b117661a285d884cb190c13247298c1e40fa387c1f91ba513ee21084fa85e307f4178464b87be23ba2cec301122d15362a684e08b3307140e68aae8b1f278c71b4551806a32ea2a6c1e5129902a653080a924e5150610b8c0c89df19b4539440f94fe47921ecc26117010f0e347859887770f0c1e2866f09dd0d2664083d918b9053e0a78c228587277455a40e3a00e0f142c4837e8163273461382a719010276207842f084239f2027c0e306ea0c5c05880590a560eec31a862d200600448de856f0c0a15445bb82c306c2342465b8d1719c6) (q (ReplayFast.packedGroup 6 0x2db4295835d04a22694016895880a7014c0028361040e0f3417e80f30006269418240f380a60fb402c800506c2081c33c867d00360c6c3e9847712560b1416784051181014e00280531a3603b619b829680a701641f1856b000a0d84103833704a236041338a9b059a0b3c68d83611a1e33cc6b78d03125e353a002c053000a2db400d805907da16942d1856b0ada0dd483b847708f20b3449584d51182190c2608fd480a709bc167800516da01641f1907706ea168c2d28915079a0bf400d82cd058a09ac02985cb118203cc23a841d01d903ce22c861481db418404680710ff6080402d829b019e182c409851480b7265c4ab898f1395014e04684e316ce113c4754051952e25a414d8ab4800b0b3c1378004805b11b418e4005800a0b34027856d0ad6168c2d2801b005a014418a831b0096014c1f6847908ee13bc26a826b178a43ec0b6805b117a191a02dc47709824704245859880a70b34002805100960c6c18a804f0b4a168c016801b04d6014c10d90fd103a23040e381cd15fd014e1f190b509c613b40258233040e15b42b585a30b4a006c079847509aa05b432388c108f60884466805b091e2d9c4c0805f13e20e1441890bb00a61bdc37f87790eae40947f480f51a52375a02dc05f0096006c2cc81d501da024402d89f1070a10c453840f3a16a017c0258233003610742338fd5089e25b4460840b044200a4048805b870a20c485d80530dfe1d5c02d81a10aa1016e4188d291f39014602785a50ad600b402883170c5a016c1f6819f0772125418b81ef20d209ac87e405b859a0144016805b000a138c236898101e62cac4ba8a7f0b1d03ce1c089d880a3006c027802d00b616942d1856b0ada0c7411d82eb00a2172202dc26b1919014601682cd009e16942d18005063a0b9c1f190b50036012c1358139052e2602016c2cd000a013c12882fd00360144016862d134a462c2d185a507c611b42358b2b16ce172c83f82c10032251a016c56d0ad6094418e86170b4a168c11d802d12d611d2016c56b0b4616942278fd50582191c22c92111fd60f8c2b5844f1faa119c160864706f6124c016405185fa138c3d24005859a013c2b687e5226a10d420e8ff50056003c2b582fd039601441198315063609ac0029135086a3fd4007856d0fca15ac00d81f507da2a6c23382650482016c70e80f304e6086c66482c3190e0bb46bd8d751ae61bcc6bf42ed80f229745168de681e735f403c80f280b703d402d8df084cb081c7f441f5978a081c3f283cd00360f8c23b84ef08ca055c7f4824113ba1ccc0fa8a2f179201e420342419c9203d402d8dee800b2f1410383cd04820f8c54d8a6f03fe1bfc3698f571cd63fa400280791b7a37043d48d76800b1aa400281230342389a120c01b08ee13bc23281571eae27743998fe917aa07d62ff82e50e621cb436f87451a722d54524405183960b34027856d0fca44d421a841d1fea003c00685a500360b141358c8d04ca0b5c18b82eb242e0f8c54d82ed04e6089446085b103ea0904500897500f20142120c7950482205a156c2ad14010bb64e9847b052e39ac7af8d3d0fa21bdc08c87791aca409478a4265863a19642368ff28397013c2b6913506aa15ac1e6855f003609444d282c503960c5c30b82fb02ae2cd45008265055b01e44ba426587ae2c620e5c2fd063a11b4234880712f21d0c583807903061b743af83908273232411290fd1182071c09c41978b9a2c020b5ca8911e22c9a09cc5cb0f15042e7568f591e821d9c714406b80d6042c00080ef04e24b2c27d8e2b1d5e3d0c3b38f5c80d7042c000831d058a00543388b49101209c46b88a210d42098c09c804b0a5e185c17d806b087a2bfc58e4139821609c4131801516921a845108d710ce2000418e82ad23a6163417682250d0605ac26084c50272190a0b5cb4908f2000418e827104c60ab48e982ed002a2d24350858d0d0608945108d71101219c407781390c86348443b413986b642243188b1c8217000418e82c5018a040c08580c3027214bc0b5819700022e441b58477004e2ffc96d4197800200540cb8b3b17fe072c96d836b08e5072e5ff8b60832f042c081800105fa113c1fb8135032e484420183e523d2005459d416b84d219c447d8d95223a0bb4440889a8273030c0628001063a0b1409c916d088205aa0cbc8550f1e221a0b5c3cd00020bf40b58bff134a2d841b5830482d7000486f850522c6415427f84fd020600540cb84f7119a05ac176826506d61a840e54265802a0fac23384fb1ebe3d5c132864f1eb913ee00a899289ef042c00a905d10be4d6c96d89a51685065e00a867b0dde0dac3fc413984d2030c0628001063a0b5c16286711b2a458c1119055112e233408d8139223a2fe487d827300ce408c0cb81f59ebe3d0c7358eaf0de63bea0cbc19700a207d41208a8d15162cbc2558b36879f138c3e94395a25e3092000c2cd00010e2e2df892286d707b407083e5022d0ab6089801507d6120c5a48b788553306c631829d1709099662e8c8119061efc6374201971a2d5c4c78a1683472b341ed8aca833b4984801418b802a1e4402c4001858a00020b9c52b00b104f67d783871bf5027604e852282530c6c57887d280030004128813d14fa05cc09484c5088232b2094c251027a29f46568251027a29f408980c32362) (ReplayFast.packedGroup 6 0xcd40e784ff01da02040218215033a19f43fc83e5074207441618015079a0cdc68d913b0402024414e895110220a3210ac007041e046c0e0810908822db496081cf01de19f4233877f125a0cac6b481d19a9a34043b38cd8838303b48b483608237001c0e881c1041e08d410a81150fce046c07682330d024b041328baf200e442c82290de84cb083c0038435088e110420e8cff1ab635546ae8ced034a354a11ac0070ce6070496142159a360cdc34080ed0ce616b43c4833512fe05740038361040e0744382824f04a20bf40388d9b07920ec47f6934881db346c076833709f6346a107cd1b000e0cdc1078215069e000c8b69078842b001c1b08207235e0942107c0070d0219cc1a94007800e0b4c0038361040e0b341278d2f12060992003c3611a76346c68182150dee04646798007006e083c8ff8d6e841f0d8468d8d03046a32ac10383350bae0b2c1678d27049e34bc09082d9056a083c15b8a8716022c3c13d85bb03420cec9c4400799b6046c00341f38b8e34520ccc697245d053606d800302c621fa049c07b00fa255a01dc43100760d142dc81210dea341c381814d0c9a19243a9875503b2066408c87bb1aca0ae4933815d230a17fc39d873f0e721cbc0dc87af05ca024c2a181f2905b0dac063482b806600bc01d8d789043245c26f47cd8542269a37ac51d0bce1f346834347868e1bd23e1c2eb20d11d7e3af8e55005e368a1adc35b26310a0e2bb82828bef0c5c2fb443b883a22745d192ae88331f0c27e92a4825b106421d9005001e0044438412ba6ee04b409582c68c97005457d46138236432228bc64b21b511ce2908472878f078c1e3429381d60a4a208c6130821103628b840c8bbb046c45144ad895a17721e0c69f078109061aa8240903b039474b41738ada05ca40cc1cf11e918062648600847f415c11f452593f241fa1bcc52506f11036284840c887b07ec21e481794ee095a409c18d0d120ccc1c6901f0b2e09dc3b8480f8be208c43da80c311b914a697386030a5208c2402c4b10ff7342c2ab87710f3a157c12c86e51c9609c23f6c5ad000a169a3e9c31b1abd17760f285dc8f6f0fac2d447a9802a33423d2c1d903b607744aa413d827a3f323ccc4211b1d184662684b1157913be27786108f2b07ec96591de8f2343ec12c8f788f1f20ec02c477f88d21fe23b5c0df111d1d7e01880391b191d0e3a186970d1a32023a1cc230d12309a12ac87b04a91cf61da80528ad308cc0014473812e303c654854508e612ac2b4471d8a3e1eda37dc5d313991be60e8868107951bce34f88ae8ddf1104352c015000a00b433986a48dbb30641e987fa8d6f272c4ab89af06de270a352c6810b591846462847681e703cc2d6440d8c221032178d03505e230320b6cbe5060230da0aac127130104ee222911e8237340c391813b1a761a9402286b7249e1bdc08c8d5706c2107496b8155059a2b7c08d816d1ede250c6b1416d807a0d84212816d1a491aee004827c8d6f08cc00188468d53124c11e46a58d4a0b4469746a5866a04dc168935106c119e696782668cd345dc58d84928cb311248d7414d8076053484683588caf267c03084928c97037c14b46318d3e4372251c4a31661186e00082568c2b07f496680af1121182e0fc813305de347c01445eb8bd60c2c1888bfc8bd728f41868a348b9b18f40ec818d0966195a2e4c30f13d516c603e81e30d2e2e6c1e344bfa3a630621ccc2050dee1d6c2a28097073211ec25f457995ee15e22d1c127206a2f122ccc24b0005163e0d084728aaf18f45bf454b8a8e15147824531869e3d2a291cf9f210114564e083dd18c113de5298c6318ca27042038c1a877326bc5b98c2518460ee4520429385264022272d0090a6616346e7812689ab1394542897a8927093c001412b82564152239c035255634ca232c035006235da205c2330006262a203c2a707be0bb21f5c82d07d51016172820723a5100e153928110550fb610392de871f0d9c1c743c785460c2c1a143c187c64052010c69d13f60cd41f283c71766449c245802085330f940f68b5305323e0a1dcc0cf0aee0a7c3254381a61e0f441add2eb26ad0c160af8a1085f701c41b542ed83c201e4349830f20363d82160c0d121261e0c36142bf8006044a14bc003022d099619a87f08483109c49d4221853a203442941f596ae0c0450b41cb8862355a0dac301027105b616c827c82733c6c6ab8ea2817300d435d80b88253005499c405389c620b43b5402d84de016400292fd0ad60c6c00d802d04a204a423b8e6f0b02014c1668845009630fc09c854b100a455209cc31b08ee09444a5853d08c222c415f88c082534bf46a484d1129632b2029d1ab201a252a016c059000a4bf42b5831b0466006c6c0824b00a604e423c8477005a05b454d92730b0224ac90888c122aa07bc2f6846107820754430812882db001402c92fd005a10746a4801b1546334449591ab22622304952916b0bda4f3a09cd2fd1a921a7c34180f38b021e62029c24b1b0201c402c800525fa3524421831b062a0bf400d93010b5a1a1434f854908ee00b416282cf04d641840298a9b24e624ac20688c080a711dc00d805319a224ac8d59131038e2f2a029c8070a621f640d981af036a13846ee87a7148247245e0402d967a478a002c00506c2081c19a855f00a6)))) (q (q (ReplayFast.packedGroup 6 0x39c470813680ab008c001800b0d3601462c187ed131500662338b2c8017014400c800b00aa3202028c019184d007e3ff836a8033002c00c801f093a056461182851481007e0058175072a014400f80db277a31ac14e8b8681b705d4005839500a2007c58f93bb08ce0aa2028cab50016257c0288a41079a2dcc0ba839507ca30641ad8c1d08ce002c52081d902ea0e5415b82a909664f0c0a38bc1062a40d41588e7317e90146003800b12be07b40ba8395056e02f48b0805111ce2dcc6118a41156a053415493c3178211d430c816f062a42b460690351986030c06d83ad0c1621d20a6ca4103b2239c3438467183a057c0a683810fba30641b58be9224e442c57688b6829b2904109901d05f6306200fc00b27e90066005815918462dcc2bb895f148225242af8175072a1a1c15b8ab503b2063c24e826f17ea2fa42e6818d0c7a306426780d910362f0418a8019003e053412b401f80160aa44af8be9183229045b98175072a4cec1e6829a80330c54008801f00320fa485685f9183a057c281418f85722ad20acc00b02ea0e54028849d02b20a7452d830f149d056650b93bf152d01460058b1f001605d41ca8051053a285c9dd93bd0e31014652d93bb277a2a4a005c01500a2005415d82d90fb21a440e489af247e1e7c36d83dd148201e426481e116e6033c199800b183a057c920817c80170724181800b183e306400a82bb05b21f643488175135e48fc3cd873714820f7403c92151782164448782b702de4cfc37d886706e60c5461d88c1041d002e00a81c9135e0b643ec8b73019e0aec5208079200202dc05a8691247e1e6c3c683dd066623a447281ab083a063c9db84a51a8605640ad800b0eda1e0423f86fb07fa0e5c8964303802a0aec16c87d90d2207240ba89af247e1e6c3c6876f14820f7403c921517822dcc1ad8c2b183a0d9c1cd933f0df60fdc3f58c1e85b300540e48b73148206ac15d82b702ea02f434f85ad079a0f8c60c829b86b62b02146c1e1128107260d5801505760adc0ba80bd051a0b643ec869f1dfe16b43f683cd04ae01c4233918d03920a6c5c342d9802a0aec14686fb061e1e1c02842bb82ea189a0d5c1ab148206ac00a828d942e0a6c4ab41ab835600541468175184a174c34382bb18362fd4028863d0b550a362e9817505360a345c293bb152d06ae00a81751b7600544d7817513960c3c0d58015139626bc15ac693061e078c19f4285984e2ad40ec83db10ce4c2c828820f956a2fd447681f5a50e46120bac175056e083c4af8c23063607d412b824f01060ad434e849d187a0a1215cc38d17e90a164338a41184e081c0388ab501de0a142348c1d02be204c5fa4285956a0764985879d0dca1e6c38988670aee23a460d835f098a1c9c7ce81b3035e05640ad8357050a2ce441342b5856e083c4af81750636095c041808100e2093c5208ab503b2239c8508743184e14a42eb85f3101e306c31f821f028e12cc31c8bc102ba05f436c87cb0ca9083e00382b702ea239c18d80150d3624a410787d3135e169c1278b770ba6175c2f885110be6157c10f8639183601440ed84b3136a308477f846b0db905d60fa829b053a05d413bcacd04eb00544b4417583ea0a6c14e817514b600544ab4175800e07d414d82b503ba0adc14e890f063605d46a2869b1252083c3e985a7049e2ddc2eb85f10a22157c10f8639132e0c04329417583ea0ad40ee82b7053a00540ba92310e921d343a2872f0e6e0ae45eb815d180a0ccc0c6918504ea09dc172866703710ae618d860f057230120bac1f5053a0adc00a82b503ba0c6c1808bd70c1e05d424e846d18c6051c2598c05217a1b8c15cc737031a4614923863d04ee0ac48df9035099a31aa0bac29d03ba0ccc26484b1218a1e6c3ce87370dca0ae40ba8c05031a4a348c242b98962077485e8c04856b07d414e829b0403273400a8c8083eb0adc5b981f512be2e2c34b8a1706362a5c15a8b89187a1cac6ee879b0f3a1cdc3728b8f03c612c415c8145028e2e145b285f3040230a4923851d211d0ad654b8a1703c607d45c58b8f08da2e140a384b305721b9c37186db0e6e1dbc3c682b5142e051c0af885707f201c41b58b8316ca0f442ba8369230a1abc1d742b9a17a2d9215bc9b1132507d601282b9056e1f4c003802512520bf4265869b0ba2170c46081f5043e4c6a15cc015130a0f341e981490b022e0a15bc015130a079c6ee87d91dfe285c5c1807901a2489c15ac46b170d0a3651289ca84f74b2c19c42658466000c4d242358bca1bda10ac46924f5083e4948a468403496440087e1027e1cdc8e282d483a30a9c68641a9895618ec0c781dd0e9a1ba43b09331035244ac24081230da107264e1898506b626fa0d2c007008e24f2094c129141228ac1818a448253282c535411b8a423d72076c12907e9001e0d2811b01da001c1b0820703922db4002824c839303b41b08207039209420e7c7a5174227a20e4c1a51a5a001c0d28d9b02361a0433989d10df207062d383ee834b001c0e081c9034a49a20e4c1c9023607040e78669063603b20d2c1c1000e2db46b58007041e070496084ff023603b40408043042a067433e81cf0ff20f941d084350892111c220810901de08cc20e81d10402337c6628cc7034a335a100c11b03820424003820f088211249608b6d01de) (ReplayFast.packedGroup 6 0x8642f88f8f08da192c1388809018a121c439417b800e032c0058019004607b40ba80df0ce20984131817b10fe2634099824f0016351c00c867102ff086c7c2417b801609a459f417581be19c48dc82171236098496f887f217d032e005802301be006433880cb23722abc10b87d7123609841f5887f20d5032e065802300161f74446817506022f5c5dc8aa521860f6c5e8817b223a09640ca417b8be623da0bac88d1846248c34a90750f361e7437287cb00162f044748ab5111a09cc5fa8175223a15c430089ba82eb09640d640cb94b2296c1ed8023001605d40658d9482eb296452d83db13d6008c00c800b042e351c065911d0b0e3e3c906856f0d8228dc05988ec819709641c1405198462f0492b8c2480470064005931d0392008c4d3818d139226bc34b89e303ae073c4cb8301067e1d2417186db056201440bf89e3027e051c16a85f302e901464d7805b0031008e4f180231846014407d83010195014600c931d0015008e00c800b263a07241538bf5031a278c07d80cb00a21f7437480b10ffa0f7c0ba846d004503ee5e082a717ad01460e4818d065e278c39f80cb00160c0461180510e8602c431e9185248e096416d90fb0f5a15d460c40cb8392032c6118bd701f61d349188c8081f71b7c07d4145931e31fa07dcd3913c5032e4f182a7178201e44f1815d06620a9c47481c9003208cc07d8d9d19720514398820f0195051600c824d040e278c0ae82a7247a487c60e8c2524fa11ac61040cb83c21b7c0dc817b019603340a2814111e503ee4f1815d066223a40e481e1003208cc005821302f605140a08bf5031a03ec12c8261175208ec122873b0e7e1cbc11281b8848b4614613423b81e2032c06688f31c19089600584cf0cce101460c40fb831a078400590fb029e306426780d10d661b0c3f080fb01660684138855f0e864964058421393c6057419881c903c2002c36b86db0e5a1cdc109815d0662002c5fa818d00a21ad406491730522197c8ac40518016133c33180511831084e2c68c19099e034435a820f831a2fd20ebc019001605740af89970a82270a0e4cacd07aa25a20d6cbf5156a30843b88c26832b2ee45528bd50ee22f6a06dc9cb01b631ea0c8cc031596461463e418f8de61eda0bacc63169e27020acc3df07a226fa02ac4091155014682190fa804730846138bf5156a05340c687710aae43dc841401980460f3400181590032262c58c401980aa18744ed8051003237740ba4187a1f60faa011c05100460afc001800b00aa187400c815904d243ec12289db16b1006602881590046002c0f680550c3a000c1b580df021e276c134826f048a019c7c68b3314022ca43288595042600648b64159800e014402a861d001619c40c3802301be000c18e815920fa07b45a482650446225c4c682cf04de01aa0acc05100aa187417e8175100e063c1e68159032a20846ee879b18461cdc2be855f041d063e028800b00460afc1b880510016008c001819500aa187418e818f044619c415f889723620bac0ba818705fa42e49098b511185063e132818785fa462c02880030046063c58c805514022ccc34782fd06d62ca41098b2d166e2a7402a4051830e014402a8015035a064461388e911ca005487785910f622ad20d6c01521de0a844e6885112d1061e02880550c3a17ba028ceff0006005400581870d3e01420c8c7cd17e9061e5898b2903222cbc0c3801500161a7c2c18671219a15b42b586170476190c46a8225039a1fb417c4187802a25d40058b1903ce1a7c02a861d0fe22c0c866855f166e18f40c385bd00322caa0c8c01512ea2ca406884cf16320cb402a8191035a2c0c1468a00835b0644320847b002a25d459480d1099e002c58c81e70d3e160c02a861d0ce243342b6856b0c2e08ec32387ed187646fc0ab8a0113b61b5c77341ab89be1e743e586e50f361cdc5fa863d031a155c3b89247231e40a484b87fd19ea1c34933415982b2309a0cac175031e05342588158831f0654545417596b62cc20accc8105462cda0a6c8671841036e5678c071906247448c918880ab015459a80db13960a8461240db80aa2cd400a8c7f0546309202ac055002a036c0a68159031e05d409f8b5b100e12bc0ca81ab1836309c256879d0dca42f45fa41ab832a0a8c1858c812716318a0bac01502ea06565b58acc82eb13140ba8e8923ca12bc480418f802a06520a6c00700aa036c13280030016037c00a81ed06d611b45a490b5090e45b4061814d192e0a240c7819594b60a8c520418f801609cc03e83851d2a37a4357847b098605d45688ac5094e37d20bac015028e06b20acc0db00aa000c00a800b08d205640a6858d07d6298c98a415980aa000c06d800b01be005415f810f09060f340eb874316b643ec27082590f3e1e9c1c186db0e9e262c88182fd060a30720a6c3d90015036e02a80db08da001c001800b169207b406f8a8b14022cac243916d028e0e1423580e681b70154500800b1516076459b8015166212c40a6858d01b61bac5958d0b028e1e7437290bd1625053659b800b15162cc4258801516661a2488e8259162606542cb8bc281b7002c338858b0b0e17a447b82fd2315015602a8b370046002c2c18149079a2c644ba81e70cb615ac2b68fff0c7219c42af8a8b16fe2cc42368b2b14fe2fbc17e8e7508d6)) (q (ReplayFast.packedGroup 6 0x14402d8067025e063419182b1062a0bd2097c7430032002c5668ab515a22a945678ac703c62abc18792f5099a17f4561921d0e89036e033805b0046006400580db042e365496f8bf5180e30048c68071062a42fa06dc0511771019e02880670032002c0c78bb880cf04bc02d806700a2008c00a87430032002c06d8ab503c60cfc5528745042e4b6c39b88651b29047612c832481b704bc02d806700a2008c06d811c825f014400c800b031e2f6a08ec0510032002c0c78bc081b7063400c800b24621d343a287a30dd21cdc3fe918504b2365410b8bd917a20c842338bd480cf006400582fd0a821f7202dc051004600543a18019001627ac52d8a411452297c1968aaf042e06045288d9514ba133c2ba8259146e18f48c287370e721d143d792310bfa0bf42a08a5480a3008c02889eb0322297c41c8a41002a296c3a18019001609cc51b806714ba0c6c0658a750e9a1d143a386e90e6e016c3e591850cca096430080b103da2962033c01514b60b5c2ff889f00b61d1453a405b8e6e002c8c2825921f6447452885712761014619882d7004600543a1800b00b62ad4613806700a2309410385ff23a6365496f8c1904b215c4267921b17e9019e55a81d9184e008c00a8c230e86006400582730c3a0c6c03381ed1842053449181aa80b7002c06d82630032008c18080150e86078c19f87490e5e1b6c02d815d0ce20c6c07d92df040e086c17085f105620b5409f8ca281f700542c68555049d036e00580190046016c88e8d9501b63e3c32586c081b70c0401180150e86078c19f87490e5e002c6ca820705c20ac400c8219223a161c2c5867701be0574874805b0ce20314061831b1f1e3e143b58151025d02c618d817a80b70c040f18023002a1d0c005833f0e921d143ea873700b6365412c8773159e320c8c28c0680b70c04011815d002a1d0c0f1833f0e921cbc3a387cb0e9a1ba43a2820705be0b945678c830cca001c48e82d70016005400c8273180e063430087fd18f631940f6818500ce092c000405185ae0054028402381b6016c3a180b10392008c00c800b0636278c07d8997139626bc42082df0e8a081c8e9811c81f7016c00c802313c60c6c06d80fb02960514611414b8032008c4f1831b054e27dc612411d932e269c4e589c9137e17fc5da40f1984a26bc80c8bc081b7016c01183150031016e00c800b263a036c34f800b0b061fb4003801903ae036c078805b001619c4379824f04ae15ac10c821b069614648f189b30a160b52078c56d0de5036e0eb81f700b60f340e781d70032002c06d83e302b6047410b852720c2032412c814b01e2058455a8bf5135e30646138079244e2be42e241618016006410b906104b24bd43a2873702c225a45588ad100f218f48f383d682c34bd43a287370016006410b906104b2149c0e38bab1132058460493bd1802063e18a854082c3063489e8329230a31dc31c81b718cd052e0058019042e418412c89eb148228dc52f86931786157c0c7411d82b6016c06d83e3039e075c6a381dd13d6255c5208835107228a451b8a51065a1a4c97a818d099e03444b7874d0e8e06e408e86e90f9605843bd80b5016e1a8c3668a3714be0f840a541dd82b6016c06d83e303ba2ad45fa89af18322f04197818d099e034414641dd83ae351c0ad80db0d3e002c00c81cf0d264bd43a387cb131e2ee45ed90cd0abe49620adc05b01b60f8c1e681cf03ae30946038acf1396297462d832d031a01e426780d101e2489c636815b17b205740dc874d2462320a0adc0190016186411d40f18032002c17e93290fb9036e02d83cd03ae164406d859100b60f3407880190016056c52c898f17aa2abc1f5415b80b60f342c882251bca20d441c8a370f62297a078c1cf003208cc005827314822ad447288e917ea26bc61082ab065e063447684c90d22438c38f8815016a03d407880b702821ab40ad924080b7075c00585830b2200642d686850cda1a7c0ee820f0476351c0fb805b0426308211dc31522f1084e0e790e3044a084c4e68c2714be0f746f2422593d62ad41878da484271e9c3a781f517ea210451b41f58f3a1b943cd873703ea463a107c919123a301c6418acf0f6231ea0eec0190016160c2d6869f03ae157c98e8d4703ee07746d2805b18f5077655a8bf5184e0e34610405b80322d546d2805b0e921b6c0ee41f79a8e073c00c8733029a4bd402d87490e9a1b6c3d1924303bb29641898bd483af0064005831b035b001c33889290cb61a6c2c186370b86230410d824e832b001c78e419183ba29020c0c01900160c6410b860f0fae45e40ba802280cf001c065800b0046037c00c867100ce0964131805500222634099813505aa09a408a810f0e860f34038824f040e086c7c2805103c60cfc3a4874d0e8a1b6c3d1873720ea06441f2818506be014c475818108aa2a0c7ba41858bda17d43b5405584c219c443f8b3f217e031402a4067800e0064011800b0196037c338911d051608640338185131a225c087827116da18345ba40678016008c88e858700ce0064065867103ee180c94e825704e204245924185800e19bc16a818506ca225c138417b800e037c1458219223a161c2c586711f1e17c432582711012031444b88b91ee1032e003800b0046037c00c8671019607b40ba8d4702f64474145858b0b0e) (q (ReplayFast.packedGroup 6 0x2c11c864504ea068a00fc01f0d3e00544b48021156a27ac00582ed07a62b0c2c083cd0b59007e0058ab5004227ac187869303c60d0c14c8aa5159a101c9408969079a23640f6801f00422b3455a89eb061e0a64552861902de002c54585b1040e40b2160c07d06890a664f5802106120a64566800b0bfe432c3ed874f02a62ad214cc02105321a4c55a4299802a25a4005901315690086010800b156a209414c802109b2068a14cc021156a00544b4800b07ba209208ec00b104900865678acb0042002c00a896913d6078403c846b158e057c0178eff158500be1e982c080432b3c5658acd00422ad434b89eb078e1d2436d830b03c60c141b04021959e2b2c4f58acd156a078c34b800b1516047401082fd0632054c55287490e96057436d87850f8211ac563914d229e060c1b383871586167c1f280e1005d00861b08021056227ac5668ab503c6002c14c8aa50602054c1b88749003a1cbc2b88577247a0fb454b429993d6057c2288ab50d2e1a74005922d0eca073410b821f024e2a5c1938ac307ca0f242c28728804327ac5668ab505320c04552846b158e11b4562931d152e0db40f1885900422b0c46c8b5f08a50a66566836d13d62ad40f1800b02a61d243a686db0eea0d94552846b158e057c0c1807106e24dd414c8a9726ae2b0a1b8c9eb159a2ad40f1800b02a61d2436d815f030601c414c88d886cb27ac55a800b06ca054a1b6c9eb156a002c17e831902a62a941b2c7490e5e473c1b0411d959e2a2c566896913d601e41ef8ab503c61a5c0059013154a2b4408e8a970f261b1c3a59120823b0c6455a800b042e1d941588ab110b621743a28ac30e6e0474299436188d62b1a1add0ff26ad0d5e349910086a709ac88e43458006371219fc0f51fc508be117826481771b0405e409781de025c05d433b802e21b219cc26f14850cde11187b480bb01741e54335802a0952144c1850c860a22199c8d70c490cc637e84f90d550a3601c833085170db435c929e83cb0a3414581e5120a116c49c433199661bfc36986f70ef21b548e384ab20550cbe8e683fc865325a453989c683973c6c7518f2b0396397a192c479083a0c82191c4251aad0c86005813885071c4c39b91dd05050ade15b83ee83df13b40f74313802a006c449417d849e095c0308a60807705f401d430382fa497a01ec03d20663a9201ec03d0072398217fc24f25de095a17dcb4111b635020fbd003047901a621b9298800f001c03481f685eb266c1f542eb8d3603ce00580f284f7042432b42258a4240e20bdc3b500c605ea0fac44500a105fe237843f0ed902fe05f87d082fb002c68e417b87d632f4274822482db01e4071916702f9025e04a80971e0d03f600a89e5002a0c2c17f8a3081f732b407b8b5c81bf079c07e4075a01209ea02ac69f0b4d00be2b883c8804b2e1460d802f004a0154630801500ea29a41858adc80eb4794529802f18360c2c3a040558006005483e836b079a002c6318a530fea3142017cb2b004b2e1498e8015004a01540178be115b900be60d8b85004a0154403931d005e01d406f80fb06022bac0b640fb961229b206fcc1b0d2e438c586879b0f3a1b943e580df107e29b451589ed147218042c9925881bf1e743e5830102da2a9c5dd81f524b101d626d8a66805f201c98e80ef14ea1d243a687450db61ba439b91e51b4a24d45338adb191e302c5ef90bd230a1dec097802f028201d459c4055a63a23ac06f81ed063605ec131805501f604cc0c7817f25bd07d62af81f485cb148427a42df89120b7c73384211d210b8e69a8e6485c337cc74887991b210b7e2448423085e3d52003c0070f850b6e00391b685b3001c30d42bb800e0eb215cc00720610ade00384e48003001c00042ab800e121a016c007005901ae003806a8553001c92242a1800e14fa054c0070151029e00380a68537001c310408b800e022a146c0070a490a2e003907e8513001c4054133800e04ca142c0070aa5099e003882e849b001c8bb4245800e18aa11dc0071b65089e0039054844b001c73c4069800e01a2109c00711a5083e00388e2841b001c28841f7800e2dea0f2c007157107760038ac883af001c38841d5800e44420e4c0070b8506e600384d6836f001c26941ab800e152209ac0070269063e003898c830b001c3414181800e07520bac00711f9058625881df1a1641b48c7415ba14e052e00393a10b95051600383ad04cd038e0f09174804311ac307846d0d3a07b466180e107ca00840718aa1176619dc2c285891f1e10542f88411116504be0f1820c825714ec11340db972e18a2065ca4100ee2c62033c7a914c5016e309800280a3001c095402383ca0764565401994ea1d4463c400b80a2002c0c08aa517822f6c01180192461008e011801505fa032a00cc051001606043a68bb90dd21e8c028800b03022f6c011801517ae2f04552805b031a1ff45e8872b08da2f52005c05b00a2008c00a87430016019c06d832f025e07640c6801917822f6c5ec920717a618f442084cd0bfa1d343a281b924be1cdc8ea401980b6008c00a805100ce036c09781d90e8600640058aaf042e4b7c2b881450e6e1ce43a2814b184a0cfc17e87d702e9052e197814b184e306460e863d099e17f43d7414b861e4bd20a2c0230016006410b92df0cf6365412c80db002a) (ReplayFast.packedGroup 6 0x417e804d06aa46c406984352316178c7ab8a270739034e24d84990cee02948938bb0818309948c5409f813e12f449680b8813f011c2968007000202fc03f9397063a07b414b80472046437c5d984fd0a0a19b428b8e9280ff001c023852d0e463fd40354007800e408c03f804d2366027c0608319242d027e8b6809f014a028c050801704a2011c29684350892126486f84fd046209cc87e83f5199e24b4273407f808e45f403f40bf88da45b203fc0070036011c29680b3009a446c16380c704be09bc050809f059a45b420e843508ce477c03f81ef018205c203fc2330b5201b61dd800b00da053c7a4406d96ba21a409e828d1cd5001e8b6806d08da119c86f851b09fa10d420e87e720461c8c00d80470a5a02cc02682692236031c12f80a1013e477c003807f04ca410411681ef0526053c582407f818e028404f801b04be477c0038269017e09cc14983ef12c2139c3af834922b62d7403f813c817f001c17e80b3017e0f140f7815712ea0d3c5038f5700f20cf416140bf87de258429840078e2a49342d483c109a20f34276800704ca264404ec00b166a28041768b1880db45b421a87e72046006c023804d2236031c12f91df00da11c42d4866f05e901b61fa8ccf160a128c7e2404d809a0e0c86f84fd21d614143f39023008e01b40318d9b020e359c0dc88cd125a0272036c3830fce01b4919883b00da0e0c3f3804d017e3b6c2d4902306da333c16c86bc817f0e0c3f3806d1db620ec03683830fce1c8c86f84fd21d645b420e8381071a0ef41458fe102463a3a026c04d0706437c27e916d08ce0dfc00b819d008e20b205cc00b1ead0026385800901710276036883b1fbe3b648d786590832067420e8e8b1fa61144914406d813a49a42828003235e366c0ce846101a6043441d855f00da19645cf84ff09fa018c1be846708d202fc138814523a62abc2cc8d4704f5034e04e8659173e46bc6cd806324d21414036819d09fe13f41be846108ce11a405f800304661074005855f05c502fe0018063008640bc0ea8c3f119a403416e80bd139d027641d806d01a645b407b892707560d7427e835f001a0dfc22c8fd90a36027470a8ecb06563b1493d8ed10c9e0aca04ec83b00da034c8b680f7124e0eac1ae84fd06be00341bf845908be003c69181251c8205fc7d883bf06e2390404e80bf1f790496069916d01ee249c1d5835d09fa0d7c006837f08b20cac723817f1f69034e41d81a501a6002c75940d381a611040d28ed681a7069403680d306563b3a069c1a500da034c0058ea881a7034c86f8435034a06ec28d841d00da0d9c1c683ab024a3b1a0ddc00b1d55069606990df09fa43ac2208449086a1074036883b03be0cac1c683bd051606ec0d2826905b2323419783851fa2152c132864f00160b940188dc0870b002c7aa432f81a6437c27e883b00da107421a8449088243ac0ef838d077a0a2c13481bb034a0b64646826507560cac28d832f070a3a4469586f70eb627bc7dd4385865e034c86f84fd107601b420e84350892110487581df071a0ef414582690376069416c8c8d04ca0eac195851b06ce193c0918125126e362a197c83b00da107421a84490882034c86f84fd21d6077c1c683bd05163f740918e88851743ac0f741238072048c2db81bb034a0f943e890ab0dee18743bc832e83df089c0f7818083bf3efc7e68fc51d022c1414640d388821124036883b070a077c7e28e4500163d3c754864f0016034c73241df870a11247f28441083a01b441d832b071a0eac1ca81df072e3a4409181a10516002c7a24397801610741b3851d0c9e049475380d31cc5077e0058e2d0abe34fc1b38e3f024b193c2db854508fa27bc3b4875b0f761df43cb87b30bc20ffc1fd84b5096e15942fe812503be33ba1cace491dae081437b875b08de3eda1c2c83b070902fe73e8ecb017e3f0a1c6c04d07d501b60368383870611042248387803e002c12e419da4d213f4951406d8706011c86f84fd00da119c02692a3033a0dac12f406d879a0e0c2af85a9071a437c27e850509fe011c2208449086a20ec0338ccf00da0b64951838708d2163405e8f5680db333c1e680030d7a46c457a824300da2ffc7fb8bc720e61e2c458436f88ce11b46358c2314b60dbc63f438da1be146c1c083830892107441d800b1d5e39ac7af828d0246193c2db899d04ca1f24093877926250e1e87583cd00c64a8c6b38467199e075461f82dc87030e0c21a8380870b107421a844908823b4c7238e871fa202fc7ec438381ee0d7c006835d09fa0dfc22c838180163d4a1b8c08b09890db641d8fcf1f8e0db420e843508923f041468e8286db0d741af80f709fa00349568fc082cf059c437423984ea08e21a4c7c90f9e1c2438090391d861f7c74d414f8016007c0a789c5234e0d244e6436586ca0f445408c4d19420dbc64c436594ca30bc645836f19090d8675992b71e710d161a2926f064d0d165cf85d704f72db413d91af086a0d1420e8043064e0c24249840b00c2021c07783611f160a3475d436188163e24146862f1c190d160058f22864f002c79543098016397a14cc4311e6909d6463830f143908e638d8bfc834748b409b402f89e6283c1878b268043057c0f08079005d007e55a89eb0042007c563800b06dd007e0108ab50b92008400f8acb156a))))) (q (q (q (ReplayFast.packedGroup 6 0x183c12984cb1806081c10b8c790c7a0a0c5c44189814a06243278fd70b6e42ac75d8da902f239620c4c3551d220c9c0bc83908303002c41282d50562201c61380850f361cdc00f924717e901be1e6806f00cd02c641d88f702a20134401869b03020f3405880668303002c8d484c51196090c12b910882a311b41af801106ba140441d869d0c6e183c39193248163449c66740a58a561f940e18007070d02260058f4b0a5601b41ae403f8006046c17e8163011200fc061861281130bf40b18107010204040998896807f030c134800302360bf40b1803f010200a412780890b46029444382f7000e09bc33682fd02c6157417e9035020e040455081090a5e32940f540a58212000c08d82fd049e168c052803f010208c427e900301410296001811b05fa058c127810702120404044900d216a09a4805867b0cde099c17e82d501623462044c03f014a09e408080810212041c05f8163049e184c13485a301121ac4805408982a2141c287870f169602220a8c029074a30fc893878b063d046e001803f02a2029413c810101020424083817f049626dc05f8181059a046a0c0c0a5026a225c28685130a0a0e9c1d29003092206045f99127161622ea05fc10703fa02fa08dc15104f2000c0bf824b0212062c11982690016046c0f88f5d1df63b8c78b8f531cd649542a385c10dee0d1c3bc8f3d031210748d78d50831349c4983845108f647b4951417f80163c9a0a8cd2d000e04240a884f1020e000c0808233007e002c79a84591aae107416d8d5082a3001c08480a1801622ea024c0cf0d2e361c3a287130de2094a022cae9061e27ca017cc2307be26ba009c2cd002500ae1fa8f4a8027010412b804113160114024827104b2002c020802b0026003c006813f02a20b241698f27005e02848d687f0814328840d1402f839e0624017817f06ee25dc502861d00f20282017ca0f12fa00bc03c8d991b6a0de46e4418993c22a244b28079060235dc6cc8db51b921aec2a8417f82fe12cc4b88b1113fa0c0434680790b6a36646da8dc9031209f204bc5390fe101260058eaf001a004c0078151012e00ac02280490082002c4c5825707e6080c37f87571c56261c0c98f5714fe34a204bc0450016012471080411b72003c015898b04ae261c4c08b45012e024a0c9c4e3253608545b7409787e609ac04b86bf0fc63aba0bfc4b3212105c634e8de2829f0edc144409b86c22edc04d8eb1256e3cda04dc09b256e1f4479682351c41026e7058ea71d4a026c683414585fe000a088c69b1dfe11c2019c02b048200cc8be824100663f948d7824100663f94937814f08da23dc0a2811082b30414086849302662e5433482ef0475044612080331fca013408883eb26b601748bd414588da09040198fe5028a49bc0a78dcd11ee10d401592690a0a044400181570ba20fd20abc08119ce2afa088c241006601b4088414f86ea3f920a2cfe504822db4019c4271c1e00cc729413d801636da092cb3114b20c2c610412382b231641e989c8821f063c2ee887f021d040e33283c281f72ffc56c83c881ef0f3403640d5811a45ec030824e80bb018c02e40d3888a29ea063caaf16e502fe43f81010265028e00581ca8127024c15640a19b3237244358db4813b4b24659407f80da46bc026883b06be03ec1ae9135027a004428090a70b52333c235807f2272177c6dd83df18fd01fe6dd83df190101b6005806d002a01bc033846708da1adc1e9822a80df01b42208435009a011c036804d235616042bc85a880db01bc0368cce80df01b400384350882013403393fb224e19dc1c9800b088e01bc23488f705fa1d0c00f88071246293c1a183db0e921d3463e8a5918d21b6c3b09133225a01c463880d5093501be33d8007009a4e543fc406d80161104026846708da01b45d9866f224e0dbc1b283d114a2316c60c93bd18a501b6236846700160dbc1ef86b6808f16a46a484970936071c84e8e3a800f001c0378109235e01340238b9f086a437c27f850500da4fec001808123be027c0338467017e005446c80b300160dbc7ab836507a20b0c8d38c5480df001c02392ba80db09e482e80030212034c04088cc800f001c03f898b04ae02fc3f3806d0b5226441e6809c80db01fc8b690df00de446c02380c70142408c21a849908921074051800704ae02fc29680b3009a422403684eb056e0d3c58b406d931601b203fd02300fd030600590f480ff01bc00380470a5a01348b6843500fe030433a8dcd22362a52060d11b092d01fe02680470a5a001c03787e704ae262c86f84ff20ba128c03f8e170b52493407683eb079607343fc407f999e0fd47e2406f800e01fc12b898b00de408c00a86bd166227747c4406f80fe001c12b801513161af486f85050a0245b421a90230e46011c296804d0186027c1f5806f002a262c35e80c11b9a126c67381c503264ed4992833713264422060d33f0fe101be86f84ff20ba4d6c47b806e813f002c7a5407f800e262c023852d05b202fc1b5801522da119c0058b2280df0b644ed4007800e01bc0f680bf013e011c811916d21be1414442807f022d01be81180470a5a001c07b90df07d613f4060800702060714026804721be141404f88cd00de13fc296800100fe18b431a8317092a067a060c00105fa089c82080c081ef027c023852d000e) (ReplayFast.packedGroup 6 0x1412b4173913a041a02cc723253a0b82027c00504e1011e5d18106800b0164027800516da1a92002c173009e016400a80051a920c5412880470d3e18c4530417380b205cc027800d20061a92023c04f00b2011c02686a4808f016400a8005009e1a9489a86ef086a03dc023892d1f89017e10d91d2807b00f402f82d7173209945a382e706b23c5c3a981191aca39aa027c04f03aa1e3a027c1d50302013a0eac0fb030200120dac477009a3e420c0c01500b3029402c4157943e005435e41518006260208ac6330001041e0a8811509ee052418d80890066306c08a89c102a2318c1ef81490466002c0838157036a2f42083cc1b022a27040a88c6307be007c0a48b85020e319a08acc1b0112078c0a88c630d2e002c08a82fd06861d243ea814906360c54632877317a104560a88c6303aa0f4462880e1079a306c04481e3004a15dc0c081ed0292002c89087450e264584127811506d60d7c10380c3014209fc05f82590b45075660d808903c600940a8822118c506264fb8088830305446318c6107b606020a8c0151382054428a83d31dfe31420a8c0151382306c044800b05da319434d81e10292241c0a882fd06022f4463387d3221e183c4fd855f099618e481b4151802a270460d808900160bb46328189001631840e981510b7d067603e808883130624628802108d6317a0a4cb2b00160b0404440fb83aa052400180fb009a08f20a4c5a90ada4bf46a48015003606740a485810afe0c4c0ea831d048a26844ea419d833a07562d480a5014106762d48015003603ec0ea819d1181075607d8265062e352400a81d5041d05260a4831c83ab1a7c50f80c0833b43ac8fd40fb8b5215b45ff8ff716fa049c484863104c210f40b78d21057a30ec0ce85ed12b50196114806501f5073e057855b0975041e14f80cf03b63434024c74d00921b248e541018c12175200bc00d002e088c15740d381a6478a01fc101020e225c09a803e8397366c3fc41c396da0b620ded1d1240506ee18686ed0686199430f41b9849a117494d41ad9ebe0a6473541a980f2038c3b1839080ff0f3403f41a58d1e417a01bc0370e3902b614280ac817f02fc00141a3801a0cea0c8c1d903210676280840c832706f440c418b82022de20c0c00b235105d614d8174805b05140018363005905e62b5856d1299003e2a780150036003c1d38179047a0d7421a8441088e0134411894d0b02005400d84ef08ee0a842d2915482f3005443d400f802a003c6c081f682ab000418e411d823a00541ed934482a3047400a83db117d04761ee84d9065103ce1478a1881bf1a2c91f408b9a1a46943fe40898016022452c8a41241a2c32044c01f0112022c0058a5b12ae0f7c7a583ef148203cc5298a5f0966054406f80931b85037e0058a5f0966022452d8d0d0e8e1f2c08e815512e6285c52e831b01bd047608e8a5e82a3002c52f8d0d0e9a1b240388793142e055408ec63d146d022e52080f314a6297c41b800b03da047407083e517d20dac14b80b301860aac8b6801f234e21fc45d8a57026a06dc230919b15a60bec1d4808a823b29040448a5b001629442ba83d10d4e007a079c0f312ae29040f3811d0112296c005815108da276c6a381570442285a0abcaaf07de3d2a0aac08914b6002c3c88a3682a311b407989570112296c520811d08062972079c08914b605441f28a51001611b452e87bf01e5054604f811d9482007c1e6808914b60f7c4ab846d14ba0f4452880e1083a297c0058d0d0e9206a43c287d514ae12e45d9866d0cde119c1e4877314aa0d9c0938a290bfa213c22b82fd11fd03ce2338a5481bf0f7c3a287130e9a1b242bb87f323421e4a044c01512ae022452c83dd023a2902044c01512ae29040f3800b01e6297406f8a0113b602643a686c9109a29441f183c1011205e206fc0df1dfe294206fca4101e62974349869f002a255c0f3800b075603440aa80a5010a0bf404c87450e260f4c06f80b314820054866827104b205420aac01512ae29040798a5d0d2605541b383d303ce002c4c080711ff6424a0aac01512ae0f4c06883ab148203cc52e869303ce002c0aa807121263d843618d470ede4c744a941558016260485a825081e700540aa83e314a20f340798a4102ae0c6c4ab80d100162804049884d1ec21b0c32e876f07660da42358a5482af03cc0bf415582ae16a2079c15503120bf42358a550066290407981ad14a20da400a895707a6002c50b895303021ddc0388717107a08f2079c2fd00661a7c079418987c6055c1e04181802a255c1e683e30f260d6c528415585fa11ac0198015001602340aa823c82f30054046800b130d055e04482ea82a3255c50b892514a104960058aaa8163002c036cf4b00da46ba042c7230016102c042825714023c9c73581791b8902160058007173e097400f406f91964792019c15110761c8c0268007014a0d540198071235e2e7c21a806f024a055c1a28003016226ec40380850f3e1d741c8415782a200cc8d7806f013d049601991af02a201bc0058f4b006646bc21a8b9f02a220ec391804d000e02941a28003111a02c693485051b9a010c47b860f09960fd40ab935c806720ec0a880070e4600cc30e800b0162107421a844100de0b54158818118fa29644038c210d1a0d043a487450eba06247c4888d024a)) (q (ReplayFast.packedGroup 6 0x34004864f0abe1584911813f0bb201ac7bb401d80220f9c40383cd003a004440383e7114219842b8857701322eb488e8c1304b23de4572409980220f9c1e69280812f00441f383cd169a2b9c6248c9f05464a040cc4051812a01440088233001a253c19240518012014201fc00900a200fa04ac0091f41020e0088009002a31140418257002a29e418d83151936263c5f540838022005464e8c4515c629e44038b33061648c43a2873701062664008801515c630448c28259030d020e00a801115c6327453c8b33061648c43a287370e921b6c041807d060a32540978beb062e40d48e28c108107004400a8a79166601f41858ae303b2002464d883306ae01d66ea85d7027e01d2028c2cf0001011e004800d00be00247d0804700a205fc09b88630c1e20a42fb81a310dd0146028836700123e8400a804704ca2ccc0088807079a0bf418b808301b605944ca82950d1212c427087870f3e2c043c290d9032e11a412d408380220f341328807002a020c40f84e103a61e7c59389ff15121e149c5819708d20d32041c01116610146023826500123e8400883cd0ce24b7c6ca88a701ce19bc29a82590be211a439490d106a2103c17e811f02d5011e0048fa1001a07e40239021024e14f45ff8c8d1fee11841a98263062e30ec02885f10a5d011e0058009001a2602012c015155900360128011001220ec0068479036a0552006c025001220ec000800d05fa00448c5400d804a0c5c004883b0002011c05c917d0fca003427e822e808f009418b82fd002201bc234800b01120534903807d0679009601980090022095c1e6840b018100460048047004a0f9400483cd002a004404489db08d6138c2368107010601f4185801f252237d2041c74300162c645948af3165a078c06c815f0f061d141a04011802200941f28009079a005400580890106105c58c40838016078c0418b331716316403e80d9244e31ac04a87130e8a02642358c7e812b002c8258209040e30345eb408383c6002c0a9874b0f82020c4298af28107002c48688491705011e12b801181061a7401283e5002a138c235846d0c66011c391835f0022056c00582df020d011e041863308da0b34005804681070b341678082804b00940f68009167d020e0048075800a01aa028c43d25bd009600580090122020c17e807507ca005485a82651666025402889e1140600940cc409587ca01d485a8265163101461f28075002a42d41328b3301060bf40a98b29004b1d2c3e0874d0eea0f341f2807506ce42d41328015166615d461587c5166a11b4041916d00a20094319843a8123001c4c04083810601d41f2800900163c9c0198a1a8107001c03a83e50012002c4c080971e4d01d6004825107ca00fc0048001216a01d2040c00b05f501d6929800900bf002c4c0403f8012095a01ac095236a33d2014c08102c600fa004c00b020a00a40ed800900060c6c47b900b1b9a058c040808302120434138824f0386428434e861d002a4b9c30283eb04622a843da80350cfe26ac9ae881d03e202a201ac035073e127a01ac4c1125a3d6c7568f330b663d42004c1db00be002c0018109005209c40e189a90b3208cc07780a700ea0f9402980351d5e38ac7ab8e6b0342002201ac0030466002c0ed8109005209c40e18015021a04144d4926d01de063c43f80911d5e38ac01a81de80eb000c014805f0b3204340828109010602040ed800b04e2070c00a92e700ea49b423b816f049a233449684c11ead029e0ed8003010604140868015083a0b6c5d186a1100501d6119823104e643ec1f58075004a0b6c5d14075883a351c09c405f8052042402784928053076c014807500be1c8c271800b09aa262203ac10d020a000c041802907ca07ac2d784eb09c607ec0ed8081002a04d443f82bb08ba2ef403a841b185a052a03ac26b03f63e6c33a86770ab2173c0ba84350a5e146410f82a080bf00a427181fb0006020404183e50b5e076c082810d23be01d4233805f02662e540ac823b05d2093202fc1db0052000c041805f00eb0d7c0fe405f8052138c1f285af0006020c0fd808123be11b4233805f05fa0c5403a9207011101d603880750016022419e8c2480eb00a4271810907ca16bc135807101de002c044810b07ae0b0a02fc1db05a900a60fd81db000602040418105021a017c30a80af0802156c61f8029036e04d40b4847700ea45f424581010006041413581db0a5e223c9654075820a07ec0018083010200a408681b702d204d43ca849b0cd6066a02fc3eb03f6076c00180810106041408681b900be071446680ab00ea1304087804d16d2113c083405f802a017c9ae83eb03f6000c570800301020fac00a805f26ba402405381fb010606e433b849f017a24b47ab40a7802a017c9ae86771739017e12683eb0006043487584610a0e14f402f80a7128a124a0dcc1fb03b6000c0408083020a043400a813510fe02ac15d81b908ba08ec23b894511ee37349ae8f9b03ed07f65b3810683ef2fcc2318b1483e30b54177932483d7335410941b9886606e20cdc1db020a19d433b82910b32066a0edc2cf03d6076c1658475206a002c6a38f2683df0bec08341eb8016000c0418105021a17cc16d8107003e02240a38e6a83bf38ac9788eae83b7110c00182d3083a49bc119810903ab002c1f8801e8303) (q (ReplayFast.packedGroup 6 0x3ac392409f8cee247c829817c805b00140088657005a003c9378041011a08cc97084e3083a0752020c01108d60d2c034846d09c6027c02180410147002c0f74055801e015204fc011011a021c0308912813311cc7a14097801e174204ac127049d020e00492d080fb42043d086c70379018e007924c8057333c015405b80120fd2022cf5d1ebe193c7ab4029800e005e00880168033002c0088009130d004600c80050006018c014804f049600440e785ae80330064001801d01ee011200cc493000608cc00c800b001222ec33f8f351d5e3d4c1918f5e8053000c06180bf003200a40b1805b05a900a6005807c8033002c00c802900fb0bf408d8eae80530064001800b00523aba00cc2cf003a002c00a808900fa05fc24990b517d2248c1878301003247dc4778bd480fb49bc036c0090141018e005800900d9014e0da8478804b147c3b687b90049012e007865a804f0054046807d001e005400d910d002a02340098053001e009c8178d9b00c605ec19a91e3216a0eac00584790416107404d402780a60054046800f249a093c32b80d500c2478c01391c1001e4334342804b00260f349268715002a09c4127828704b208cc23c820b0a5e223c0c982b101461cd43ac8239116a1532013c015011a003c12780610cae09c46c0805308ee009c33c407d802a003c06a80530b520f34119807d22fe002c09c8a91129e20940a6406780ce0fac04f407d80a601d600789d680d7171c17d85ed020d014e00a808d0d3e014c00790cd0e2a05f2029c053002a003c34f90cd1b022fc42d34053802a01ac4cf805280d70054046821d049d014e00782708093079c0678049068101362718f4a809746ec866403f879a004e2d4800f814a003c1e6804d0141003e0298581009a003c1e581cd013e0f8c2d28015003600142b6856b09de00fc009890b026239ec8fc844b1ce100fe029809f002a00142c0804d001e0f2c074804b04aa402400d85a5039a00fc118850907c615ac2b684ef030a01ac8e08a9521c901ae029809f000a005400d83e302f217cc1d180748097014c2c0826f014a0014026800f079606fc07281c72012000c11e82a9033e012c095400f80d6001412b8053013e15b42a783e30b4a160400a801b1b0213bc0c292bf001e01d603780b8801f001404f85a500a60f8c0528015005a006c2a7806b1b020e9c2c0856d09de061403e8817001e053c10f92bf00ea002c7358e2b1eae06842f9875880fb24844014075800a05fa035c04d014a002c0a840659cd638ac7ab8f2d07e6163c7524053814a014c005804d1301014e04f8b6d002a002c757802d00a639ac7ab8cf91e6901360028065216a0134354406580d6000c03a81270ada15ac367806480eb01ac0018005049d01ae0c0800500d62ffc052823c80d7160400280e723a60dcc7fb80fb0b4a15b41784065800a093c1358bc480a347f4032404780ce0072022d1af04ad00fe002856b0ada0bcc4c18698804b0024237932720750076004809e803304745864011801202240058015002200647a582bf27be248c0338f27061e03848038ae123ed0066008800b17d20024050853903da00240508cfd1e4e0ae46a34011801202840088be903da002484380171ace4cec283818a80230024005801100ce038480690070ae200440048113002a0bf4403892300321d1438987490db6022403881830b3a22540d98259050224545ab40178012044a008c0091e950036406859a80130044403803f003a0f340068009008e009400b8044807f00940238009003a0f3401f8051141d01160358045182e379451f406b93fa01466f28b34808b01145598ddd096208e4889931d27ed01166f289e71bba12c413a9113263a0a74509402597ea309c0088807003a0f3400bc805003d0036004801d002a2ccc00680950022201c1e68015002e01140128805002a28ec6f28c14804b00545408de51941005e1e68051023e379404b400d803a00540088807079a313455e86110ff62fea004c01d079a00540068009189a2af45fd85570ee243dc0b04009801a007400a8025103e00444038009079a01ac26f811f0f361cdc3388233002a0bf407e85670616183c00b89f31502059c70c82b1172501ae006801d002a01ac6f0801c801b002c00e83cd001a074c006802500220fac8e982070016007400a881f100e0f3443384df0f3e1c1c0ce8246801b0044005801d100e003400483cd00ea01f4613407586161232012c01d00220f3400a80250d2a011c03a880701060a8c11f87f70e961f0404b84dd0376166c0d2864f1445025e008873281071a5400883cd100e219c26f879f0f421f543e0800b079a004461283330cca1f1203ac047004a00741e6808310ce0f3400e8025008e020c00888070d2a003400484df0f421f0404b914b0622313c03a85ea812f28540d28a4c81070a8c186830b13ea444a03ecbf5003e022403acd0b0f3a1f2c37284b10aae058431e818d0fde42f484b856301661ff4415830680d70c2c4ae89f2804b011c00a8233003a245c00483cd0ace01446ee8c4b004a148c03a8d4a80a300546ee8a4a803b011c0448051003a0044590800d001201f46ed84790422369a00ec08300a2025c00883e7079a00741518a8f11162cd491887490e961f543e086232196040c91887490faa432c2fd85d70d12) (ReplayFast.packedGroup 6 0xdc02f80850086160404b804300963bfc00480530639012e0218013076a00dc02f4043804e003c3d5403f819a03fa01bc0090005009e015833900163c9c4ed800980160024013801f007e3d5c3918036807f0024009802708820f3a01bc02b19c900260098009007e164401382fd0466002c0448dc513023cd403c80431eae00ac71580371df63abc95480988087002c00984a109c601b2004c233001e004c05380630096019c040809308ee06ac20e80090016259c757400980c2010c00480a28097004c01f823300aa3bfc2718061192e002c7ab8eaf1e8611cc0348e2a807f003c0058f5c804f009c12b4033861210b47c440298052002c78d4029827a00a405840218c9e0082014c13d0e460d12010c42f003500560448015005e2c640f0803f0096308c3a182a516e6039c00a800b007e30740108c1903c2012c611802f163200cc6128743054a2dcc2c680eb00521a740018077079211b427184ed02ea041c02c85a080970054014800b007e3074010807480670054005803f183a008460c802f163200a449f8eff184500be01f8c1d00520054005802f1dfe30640108088805f309c611800b0066309401f8c1d005e1a1c2fe804b0f8a015c3de404b801600cc612803f183a1efc60c857716e62abc043808880670054613803f183a00a400580890042306477f8c23005e1d0c0258bc10c0e00cc5b980cf0aee038c361805786062fd2019c04b00520054005803f183a02240108c1900ae00cc09390090d3a163433a80ad23fa0864075800b0e42123c245846d09da041c0ee82df253a0bea019c015001600fc60e80890042306402b8127201216340148721001611b40ca820d011a041c019848480af0054005803f183a022401084be80970054005803f183a02240108c19018e0054014800b007e3074044802118323bfc017815f019e015c2368107028e007a01fc02908d6012c00f8191007e05bc30c8029002a002c044807900fa1a7c77f80a918322dcc1e9809e80fb012c0178090809702240558c23005e01f461289db009502be2368106815700a42358029002a2c6461280750112276c03d800b01a20f4c07180ab03521b143ed86db0e0e188c5d291ff049102466118c25011200fc00a800b012202bc17e8540813f15ec84986c30e26027c103831505f101d677f8c188097005400580ae807f012c083803f003e005403a8b73019e2f0400580b8807f02cc01f8c22817302240ae814700ad01d60148075184602ce5e0801500fa0624612407d88d600a203ac69f0151012e23380298016000403a8015184230941ee8b710f421b1c3cf87850d2207a40058089005201e403e80e3098e0bf43ee80c9019e30645b985270a82163402d92ff21d900a60448015184207a4005802900960f7461289db00f9012e0148b190112005461081e900160f74613868b01be131c3d08c190d8e03fc0678b7300963084611805b071e47f2057c68f01561f1c3ed903c81571b2c37080e303663b9a03fc07f130d02a600790cc814f003c38a405783c205b201dc51d007500a606580148037148410283312251006602b850f027633c2008c0a70fb6006c00c801100521a4c96a40a780321d3c00882b5005100ae0058007059a0b3c0d689888003000401540a58002034a017c001005d028e00081ca813f0004092409380020442048c001077101fe000807e811b000417f4087800203c2040c00101d901be000812280db000455d406b80020d2a032c001012501860008d80801300244414051800225d2023c001135900f60008984805300044b14023800226e200ec0011395006e00089a2803300044ef401780020fba00ac001135d004600089bc8013006c000c01500ca002c04480230022006400480010bae0bf400b8c7b1066308200bc01900220454004401580ca006417e801d002a002c08e838a8013006402382cf059a0c7403080110052002420e800b0079002600c8047059a0b3c00b8009005209a4032801d002a01ac0368b6300a243ec8a38ad501ae22648fb406d808e019400c82fd230d002600b8009002246c406180c50032011c162831d00c201942628265000e01b491c8afc80a3011c03080170166019400c82fd002a26640b289171b4a23e2023c01900c20c5c032800904ca3fdc028804680d70194037406180c20196004806b03da00441b5811701ba0194233837b0016002400880910225019600c8065059e0024008811300320004005800716c60522035c00b002e00440049023130d0196166801880c3055c00e401980c200cc00c406180c2007400a892300220194044830f08f203dc8b84065803a00548fb406180c2004412b4061881600441b5801512c2007202ec011028900b6167805d00d20184016926f00820044046802709260bfc29b80bb09c6006c1f780a30b0a01ac2fa851880bb01a4030802d09c613ac9378011011a08cc2d3808107de002c02e91e305f629bc6ab806481030044275802d010e37448f181c900c2138c9378041011a08cc04f91d301d62abc2cc888f256a02040948320813f0044275802d0381021e034802d046d01a60088d2c80c300b427184eb00220d2c00d84370b8e018428384ff03ca233c57740618022023403082cf049d0186008834b086e13b4034802d09d602342cc8061004e021c04f817507de)))) (q (q (ReplayFast.packedGroup 5 0x2d8c04d400d849601c40058f4b00320eac8e9802b000a0bf413882cf2596010c00a8089003e244404d4009810a01342b48027001200346a38028801b01342b48003004e0024994800d0016006a013c04d0ad200242b48003009a002c0508f27012a11646a38467123e05ca00dc3cd0ad2000c0218015011200a4187801b00920072004c06b0012010401340298ad201c40148d5709c600ca004c00905a9009e235804b0005002647b869d02e2075a001cb37001201441ef80530006007c028800b0012005404481e322421d3483180b710fa21e43a287370d9200dc139869700ca00bc01f81b10b6a050401a92088007000c01e802680a7005404481e30006002c004802701e600f653f80ae806f0024044800b00a20034067801503c644843a686c9005f0f7c07140038112005459a830f03c6002400588a10006016c9404027802a00245988051166e12a400f400d801a2bcc0178089007a00dc0138407171900de0298b89003e11b45c28089004e00f415381e7171e07440a3808b0e9206bc36d91a2801b08cc0138af3007a013400a81e700160f7c4528b8f1152007c6868749001a1c1c02b8b8508da2bcc01e807b002a002c01b8b8c80af0f7c03d81e70d2e34342b1856109661d343a386a720c61ba436487cb0cc215cc05a80b700ae03fc32a81b10bb601640d3403784ca081c02f402384ee00dc10087e9004501760058063059a0172031c0631eae3abc166898b00ce113479a8d571302107c0f98f5280cf02147af8bbf1e69018e05280018002138c022405f861a091a02dc3cd0089011e1e6804680b3050c85b405780e600fa02ac00b00323d2a01cc64f0072027427c82e480a71364026c00b0001012e04a80a0808f002c022c07f1e95003e022800e80130024599404380121d0a01bc009008d008e0048022802f002400b402780122e2a00dc00918fd003e75780071c563d7c04280051eba003c73580270042006c7ab8429025a3d4a013c26d1e850096004805a800300240004019801201ba007c00f1c563d7c168844d130e3d744c58c0f0e023cd46ab898103e63d4c20f8f5709c61cf40128f42801f1c8c00740138012020a007cf35004e003c0fa8986801f002401380131eba4adc2128e2b006e00641c4800f1e9500666e080191b7900de1cc8ccd0099009e009810708563d5a009c41d0892111421c8013256e3d7428e8db91e663cc4018864f0b6e179c3e787010449004e21c8445089210747ae851d000608cc6ab8f331e62193c2db92e30bcd003e2718000801300dc005800f001201946e380131b7a151401385911b32119449840138096010c1da80128097) (ReplayFast.packedGroup 3 0x461678233006207fc37b811900120c5418d8005002e003c0138f6b1c923f747448d6501ea02240bb80110c9a023c00e402780120014167800f046600c40ff86ff0d7e009c19f80391c9d009e1678315063638247488e6b01ea193c00840259d1e39347e58fe10242004c7ed842f24e9005e0128009058a005a012c0090825007e00c801b8012095a00cc009002f262c001400d80124adc5d180448013017400485690006092c002800d0032005c934806109fe01a425d4019801a00242b4800304960014030926909fe001c25d8054801b00242b48003049600140068025002e138c1d591d3005a00ac13892cb0016)) (q (ReplayFast.packedGroup 2 0x3a003c01b00ba0b3c0088233000e0c6c6ab841d08f2002c0064011800e002c79a400780ba002400880051bf200440048d93000e00246be8dc5000a0bf4167804f1bf609640108df50026500c6f680f9004500460038233006207fc37f86d30012001400b8011059e3db4023802480230044004800b0001) (q (ReplayFast.packedGroup 1 0x400380050031000600f800b000601747ae82fd00560b3c1388001002a0964196801700122e6478b8e2b1cd600ec5a34003800e000a000c0090002) (ReplayFast.packedGroup 0 0xb1d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32715 : (runProg 6 (evenMask 217) (s32715,get4 s32715 0) p32715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h52 h76 h82 h86 h88 h90 h94 h100 h102 h108 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4928 u38 38) u76 76) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2109,(R (R (R Z5674 u38 38) u93 93) u102 102),Z2109,Z2109⟩,⟨(R u63 Z3031 63),Z6889,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z173,Z4222,Z173,Z173⟩,⟨Z1153,(R (R Z5055 u76 76) u126 126),Z1153,Z1153⟩,⟨Z2318,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R (R Z7155 u52 52) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z380,(R (R Z4590 u38 38) u102 102),Z380,Z380⟩,⟨Z1400,(R Z5236 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R Z6218 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R (R Z7450 u52 52) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z589 u44 44),(R Z4801 u93 93),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1817,(R (R Z5463 u96 96) u126 126),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6731 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,Z7669,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4054 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z953,(R Z4964 u76 76),Z953,Z953⟩,⟨Z2142,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2142,Z2142⟩,⟨(R Z3094 u44 44),(R Z6949 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4327 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1199,(R Z5100 u78 78),Z1199,Z1199⟩,⟨Z2348,(R Z5872 u126 126),Z2348,Z2348⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R Z7202 u82 82) u88 88),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z5264 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2548 49),Z6410,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R Z7505 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨(R Z1918 u102 102),Z5492,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2885 u52 52),(R Z6756 u82 82),(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3761,(R (R Z7766 u52 52) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4104 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z982,Z982⟩,⟨(R u108 Z2173 108),(R Z5745 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3140 63),Z7016,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4428 u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1277,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1277,Z1277⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z6018 u52 52) u116 116),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3380,(R (R (R Z7262 u52 52) u82 82) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z460,Z4704,Z460,Z460⟩,⟨(R Z1630 u30 30),Z5296,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2700,Z6566,Z2700,Z2700⟩,⟨Z3596,(R Z7542 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4869 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6800 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,Z7821,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4169 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R Z5032 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),(R (R Z5798 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3238 63),(R Z7085 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4492 u93 93),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,(R Z5180 u78 78),Z1362,Z1362⟩,⟨(R Z2479 u44 44),(R Z6102 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3439,(R Z7313 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z529 15),(R Z4749 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5442 u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2755,(R (R Z6664 u52 52) u116 116),Z2755,Z2755⟩,⟨Z3658,(R Z7566 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4904 u76 76) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2050,Z5635,Z2050,Z2050⟩,⟨Z2986,Z6852,Z2986,Z2986⟩,⟨Z3873,(R (R Z7852 u52 52) u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R Z4933 u76 76),Z922,Z922⟩,⟨Z2115,(R (R (R (R Z5679 u38 38) u93 93) u102 102) u126 126),Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R (R Z6898 u52 52) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4234,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1168,(R (R Z5062 u78 78) u96 96),Z1168,Z1168⟩,⟨Z2328,Z5835,Z2328,Z2328⟩,⟨(R u63 Z3266 63),(R (R Z7167 u52 52) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z392,(R (R Z4596 u38 38) u102 102),Z392,Z392⟩,⟨Z1404,Z5243,Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6294 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,Z7470,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z619 15),Z4807,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1831 36),(R (R Z5477 u38 38) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2849 127),Z6739,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,(R (R Z7682 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R (R Z4982 u38 38) u76 76) u102 102),Z964,Z964⟩,⟨Z2146,(R Z5728 u96 96),Z2146,Z2146⟩,⟨(R u108 Z3100 108),(R Z6955 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4335 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1203 u22 22),(R Z5121 u78 78),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2355,(R (R Z5942 u52 52) u116 116),Z2355,Z2355⟩,⟨Z3323,(R (R Z7208 u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),(R (R Z5277 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2572 113),(R (R Z6440 u52 52) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3560,(R Z7510 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R Z695 u30 30),(R Z4843 u93 93),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,Z5501,Z1923,Z1923⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6762 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3765,(R (R Z7784 u52 52) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4116 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z996 u52 52),(R (R Z5008 u76 76) u96 96),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u108 Z2177 108),(R (R Z5749 u96 96) u126 126),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3182,(R (R Z7031 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z300,Z4440,Z300,Z300⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5160 u38 38) u78 78) u102 102),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,(R Z7270 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z482 u26 26),Z4722,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6590 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z7548 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4873 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2028,(R Z5604 u96 96),Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R Z6805 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3842,Z7829,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4184 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5039 u76 76),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u108 Z2271 108),(R (R Z5803 u38 38) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3247 63),(R Z7091 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R Z5190 u78 78),Z1370,Z1370⟩,⟨Z2494,Z6134,Z2494,Z2494⟩,⟨Z3456,(R (R Z7359 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1770 36),(R Z5447 u93 93),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6694,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3666,(R (R Z7620 u52 52) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2076,Z5640,Z2076,Z2076⟩,⟨Z2994,(R (R Z6860 u52 52) u116 116),Z2994,Z2994⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4014 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,(R Z4953 u76 76),Z939,Z939⟩,⟨Z2125,(R Z5702 u93 93),Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R Z6908 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z194,Z4242,Z194,Z194⟩,⟨(R Z1180 u88 88),(R Z5070 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,(R Z5851 u126 126),Z2339,Z2339⟩,⟨(R u63 Z3270 63),(R (R Z7171 u52 52) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z401,(R (R Z4604 u38 38) u102 102),Z401,Z401⟩,⟨Z1414,(R (R Z5247 u93 93) u96 96),Z1414,Z1414⟩,⟨(R u113 Z2535 113),(R Z6350 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3525,(R Z7491 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z634 15),(R Z4812 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5481,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩,⟨Z3737,(R (R Z7738 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4079 u76 76) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z4988 u76 76),Z969,Z969⟩,⟨Z2156,(R Z5734 u96 96),Z2156,Z2156⟩,⟨Z3110,Z6975,Z3110,Z3110⟩⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨Z1235,(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),Z1235,Z1235⟩,⟨Z2364,(R Z5961 u82 82),Z2364,Z2364⟩,⟨Z3327,(R (R Z7213 u82 82) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z441 65),(R Z4648 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5281 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6490,Z2594,Z2594⟩,⟨Z3578,(R Z7525 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),(R Z4851 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,Z5506,Z2001,Z2001⟩,⟨Z2912,(R (R Z6790 u52 52) u116 116),Z2912,Z2912⟩,⟨Z3774,Z7797,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4140 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2189,(R (R Z5789 u38 38) u102 102),Z2189,Z2189⟩,⟨Z3198,(R (R Z7039 u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z309 15),Z4456,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1330 90),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z7279 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z495 90),(R Z4738 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5311 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6620 u52 52) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R Z7553 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z754 79),Z4883,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z2036 36),(R (R Z5618 u38 38) u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2956 113),Z6823,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3854,(R (R Z7837 u52 52) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4204,Z141,Z141⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5044 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5807 u38 38) u102 102),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3251 127),Z7111,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z356,(R Z4526 u96 96),Z356,Z356⟩,⟨Z1382,(R Z5211 u96 96),Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6154,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3464,(R (R Z7392 u52 52) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R Z562 u76 76),(R Z4772 u93 93),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1791,(R Z5452 u93 93),Z1791,Z1791⟩,⟨Z2806,(R (R Z6708 u52 52) u116 116),Z2806,Z2806⟩,⟨Z3683,Z7643,Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4917 u76 76) u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2080 u102 102),Z5650,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u90 Z3006 90),(R (R Z6871 u52 52) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,(R Z4958 u76 76),Z949,Z949⟩,⟨Z2134,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R (R Z6929 u52 52) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4320,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1189,(R Z5094 u78 78),Z1189,Z1189⟩,⟨Z2343,(R Z5861 u126 126),Z2343,Z2343⟩,⟨(R u63 Z3274 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4613 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1429,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2540 113),(R Z6378 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3545,(R Z7500 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z676,Z4831,Z676,Z676⟩,⟨(R Z1896 u38 38),Z5486,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2880 u52 52),(R (R Z6750 u82 82) u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3756,(R (R Z7751 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z4995 u76 76) u93 93),Z973,Z973⟩,⟨(R u108 Z2166 108),(R Z5739 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,(R (R Z6998 u52 52) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z268 u22 22),(R Z4424 u93 93),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R Z5142 u78 78) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2375,Z5983,Z2375,Z2375⟩,⟨Z3372,(R (R (R Z7235 u52 52) u82 82) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z450 65),Z4676,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1623,Z5288,Z1623,Z1623⟩,⟨(R u113 Z2634 113),Z6554,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R Z7530 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z741 15),(R Z4856 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2007,(R (R (R Z5589 u38 38) u93 93) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2921 49),(R Z6796 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3817,(R (R Z7815 u52 52) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4154 u38 38) u78 78) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨(R u108 Z2217 108),(R (R Z5793 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3203 u30 30),(R Z7051 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4466 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5170 u78 78),Z1343,Z1343⟩,⟨Z2454,Z6086,Z2454,Z2454⟩,⟨Z3433,(R Z7288 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z513 15),(R Z4743 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1737 u38 38),Z5436,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z6644 u52 52) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7562 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z759 15),(R Z4900 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,(R (R Z5623 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2966,Z6844,Z2966,Z2966⟩,⟨Z3863,(R (R Z7841 u52 52) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4217 u38 38) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1135,(R Z5051 u76 76),Z1135,Z1135⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5811 u38 38) u102 102),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3256 127),(R (R Z7142 u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z369,(R Z4544 u96 96),Z369,Z369⟩,⟨Z1392,Z5218,Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6166,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z7407 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z579,Z4780,Z579,Z579⟩,⟨(R Z1812 u100 100),(R Z5458 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),Z6721,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3697,Z7650,Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R (R Z5659 u93 93) u96 96),Z2084,Z2084⟩,⟨Z3018,(R (R Z6881 u52 52) u116 116),Z3018,Z3018⟩,(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R Z4929 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2110,(R (R (R Z5676 u38 38) u93 93) u102 102),Z2110,Z2110⟩,⟨(R u63 Z3035 63),Z6891,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z179,Z4224,Z179,Z179⟩,⟨Z1154,(R (R Z5056 u76 76) u126 126),Z1154,Z1154⟩,⟨Z2319,(R (R (R Z5816 u38 38) u102 102) u126 126),Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z7156,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z383,(R (R Z4592 u38 38) u102 102),Z383,Z383⟩,⟨Z1401,(R (R Z5238 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R (R (R Z6222 u52 52) u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R (R Z7458 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z590 u44 44),(R Z4802 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1819 36),(R (R Z5473 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2841 127),Z6733,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,(R (R Z7670 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4056 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z4965 u76 76) u126 126),Z960,Z960⟩,⟨Z2143,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2143,Z2143⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6951 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4328 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R (R Z5116 u78 78) u96 96),Z1200,Z1200⟩,⟨Z2351,Z5879,Z2351,Z2351⟩,⟨Z3317,(R (R Z7203 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z415 1),Z4626,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1468 u30 30),(R Z5265 u96 96),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2549 49),Z6418,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,(R Z7506 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R Z692 u30 30),(R Z4837 u126 126),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1919 u102 102),(R Z5493 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2888,(R Z6757 u82 82),Z2888,Z2888⟩,⟨Z3762,(R (R Z7767 u52 52) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,(R (R Z5004 u76 76) u96 96),Z984,Z984⟩,⟨(R u108 Z2174 108),(R (R Z5746 u96 96) u126 126),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3162 127),Z7018,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4434 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1287 u93 93),(R (R (R Z5157 u38 38) u78 78) u102 102),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R Z6020 u52 52) u116 116),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3392,(R Z7265 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z466,Z4710,Z466,Z466⟩,⟨Z1631,(R Z5297 u126 126),Z1631,Z1631⟩,⟨(R u49 Z2701 49),Z6570,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R (R (R Z7543 u52 52) u88 88) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4870 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2024,(R Z5600 u96 96),Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R Z6802 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,Z7822,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4172 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R Z5033 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2230,(R (R Z5799 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u63 Z3239 63),(R Z7087 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4498 u93 93),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5187 u78 78),Z1364,Z1364⟩,⟨(R u108 Z2491 108),(R Z6114 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3451,(R (R (R Z7317 u52 52) u88 88) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4750 u76 76) u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1762 u100 100),(R (R Z5443 u93 93) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,Z6670,Z2764,Z2764⟩,⟨Z3660,Z7595,Z3660,Z3660⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4906 u76 76) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2064,Z5636,Z2064,Z2064⟩,⟨(R Z2987 u26 26),(R (R Z6853 u52 52) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4004 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z4934 u76 76),Z936,Z936⟩,⟨Z2116,(R Z5689 u93 93),Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4237,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R (R Z5064 u38 38) u78 78) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,(R Z5837 u126 126),Z2329,Z2329⟩,⟨(R u63 Z3267 63),Z7168,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z394,(R (R Z4598 u38 38) u102 102),Z394,Z394⟩,⟨Z1411,Z5244,Z1411,Z1411⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R (R Z7476 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z620 15),Z4809,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z5478 u38 38) u102 102),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u127 Z2850 127),Z6740,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,Z7683,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z35,(R Z4072 u76 76),Z35,Z35⟩,⟨Z965,(R Z4984 u76 76),Z965,Z965⟩,⟨Z2153,(R Z5729 u96 96),Z2153,Z2153⟩,⟨Z3101,(R (R (R Z6956 u52 52) u88 88) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4336 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1204 u22 22),(R Z5124 u78 78),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2358,(R (R Z5943 u52 52) u116 116),Z2358,Z2358⟩,⟨Z3324,(R (R Z7209 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z434 65),Z4638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R (R Z5278 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6454,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3561,(R Z7511 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z727 15),(R Z4845 u93 93),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,Z5503,Z1977,Z1977⟩,⟨(R Z2909 u88 88),(R (R Z6776 u52 52) u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3769,(R (R Z7791 u52 52) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4122 u78 78),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1004,(R (R Z5009 u76 76) u96 96),Z1004,Z1004⟩,⟨(R u108 Z2178 108),(R Z5750 u96 96),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3183,Z7033,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z302 15),Z4442,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z7272 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R Z483 u26 26),(R Z4730 u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z6592 u52 52) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,(R (R (R Z7549 u52 52) u88 88) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4874 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,(R Z5605 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6811,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3847,(R (R Z7830 u52 52) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5040 u76 76),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u108 Z2274 108),(R (R Z5804 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7092 u52 52) u88 88) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R (R Z5192 u78 78) u126 126),Z1375,Z1375⟩,⟨(R u108 Z2497 108),Z6138,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3458,(R (R Z7367 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z555 79),(R Z4764 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1771 36),(R Z5448 u93 93),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u86 Z2783 86),(R (R Z6702 u52 52) u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3668,(R (R Z7627 u52 52) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5647,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),Z6865,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4954 u76 76) u93 93),Z940,Z940⟩,⟨Z2130,(R Z5703 u93 93),Z2130,Z2130⟩,⟨(R u127 Z3057 127),(R Z6910 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4244,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R (R Z5072 u78 78) u126 126),Z1181,Z1181⟩,⟨Z2340,Z5853,Z2340,Z2340⟩,⟨(R u63 Z3271 63),(R Z7176 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4608 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1416 u26 26),(R (R (R Z5249 u38 38) u93 93) u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2536 113),(R Z6354 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7494 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R Z4826 u93 93),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z5482,Z1871,Z1871⟩,⟨Z2863,(R (R Z6745 u52 52) u116 116),Z2863,Z2863⟩,⟨Z3739,(R (R Z7745 u52 52) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4080 u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R Z4989 u76 76),Z970,Z970⟩,⟨(R u108 Z2163 108),(R Z5735 u96 96),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3113 108),(R (R Z6979 u52 52) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z247,Z4360,Z247,Z247⟩,⟨Z1248,(R (R Z5136 u78 78) u93 93),Z1248,Z1248⟩,⟨Z2367,(R Z5962 u82 82),Z2367,Z2367⟩,⟨Z3342,(R (R Z7214 u82 82) u88 88),Z3342,Z3342⟩⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5282 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6534,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7527 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z735 15),(R Z4852 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2002,(R Z5507 u126 126),Z2002,Z2002⟩,⟨(R u49 Z2914 49),Z6791,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3810,Z7799,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4144 u78 78) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z5022 u38 38) u76 76) u102 102),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R Z2211 u44 44),(R (R Z5790 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3199 u30 30),(R Z7043 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z315 15),Z4460,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5167 u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6066,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R (R (R Z7280 u52 52) u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4739 u76 76) u93 93),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5431 u93 93),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6630,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R (R (R Z7554 u52 52) u88 88) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z755 79),Z4886,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z2037 36),(R (R Z5619 u38 38) u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2958 113),Z6825,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3858,Z7838,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z147,(R Z4206 u93 93),Z147,Z147⟩,⟨Z1129,(R Z5047 u76 76),Z1129,Z1129⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5808 u38 38) u102 102),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3252 127),Z7114,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z359,(R Z4538 u96 96),Z359,Z359⟩,⟨Z1388,(R (R Z5213 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R (R Z6158 u52 52) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7403 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z567,(R Z4773 u96 96),Z567,Z567⟩,⟨Z1808,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6713,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,Z7646,Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4918 u76 76) u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2081 u100 100),(R Z5651 u126 126),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u90 Z3007 90),Z6873,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,(R Z4959 u76 76),Z950,Z950⟩,⟨Z2135,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2135,Z2135⟩,⟨Z3068,(R Z6932 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z207 1),(R Z4324 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1190,(R Z5095 u78 78),Z1190,Z1190⟩,⟨Z2344,Z5869,Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z7195 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z406,(R (R Z4614 u38 38) u102 102),Z406,Z406⟩,⟨(R u90 Z1435 90),(R Z5260 u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2541,(R (R (R Z6390 u52 52) u88 88) u116 116),Z2541,Z2541⟩,⟨Z3546,(R Z7502 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z678,Z4832,Z678,Z678⟩,⟨Z1897,(R Z5487 u126 126),Z1897,Z1897⟩,⟨(R Z2882 u52 52),(R Z6751 u82 82),(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3758,(R (R Z7756 u52 52) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,(R (R Z4999 u76 76) u93 93),Z975,Z975⟩,⟨Z2167,(R Z5740 u96 96),Z2167,Z2167⟩,⟨(R u63 Z3127 63),(R (R Z7006 u52 52) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4425 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R (R Z5144 u78 78) u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2395 u102 102) u126 126),Z5996,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3375,(R Z7236 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z452 65),Z4684,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1624,Z5289,Z1624,Z1624⟩,⟨(R u113 Z2635 113),(R (R Z6558 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R Z7532 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z742 79),(R Z4857 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2009,(R Z5591 u93 93),Z2009,Z2009⟩,⟨(R u49 Z2927 49),(R Z6797 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3823,(R (R Z7816 u52 52) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z113,(R (R (R Z4156 u38 38) u78 78) u102 102),Z113,Z113⟩,⟨Z1037,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1037,Z1037⟩,⟨(R u108 Z2218 108),(R (R Z5794 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3233 63),(R Z7068 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4468 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1345,(R Z5174 u78 78),Z1345,Z1345⟩,⟨(R Z2476 u44 44),(R (R Z6090 u52 52) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3434,(R (R (R Z7290 u52 52) u82 82) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z517 15),(R Z4745 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1758,Z5437,Z1758,Z1758⟩,⟨(R u113 Z2745 113),Z6646,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7563 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z760 15),Z4901,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z2047 36),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2971,(R (R Z6845 u52 52) u116 116),Z2971,Z2971⟩,⟨Z3864,(R (R Z7849 u52 52) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4218 u38 38) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1136,(R Z5052 u76 76),Z1136,Z1136⟩,⟨Z2295,(R (R Z5812 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R (R Z7149 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z375,(R Z4546 u96 96),Z375,Z375⟩,⟨Z1393,Z5219,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R (R Z7408 u52 52) u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z586,Z4781,Z586,Z586⟩,⟨(R Z1813 u100 100),(R Z5460 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6723,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,Z7654,Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2104,(R (R Z5660 u93 93) u96 96),Z2104,Z2104⟩,⟨(R u63 Z3023 63),(R (R Z6882 u52 52) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4930 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2112,(R (R (R Z5677 u38 38) u93 93) u102 102),Z2112,Z2112⟩,⟨(R u63 Z3036 63),Z6894,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z188 u76 76),Z4230,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1155,(R Z5058 u78 78),Z1155,Z1155⟩,⟨Z2326,(R Z5827 u126 126),Z2326,Z2326⟩,⟨Z3264,Z7157,Z3264,Z3264⟩⟩,⟨⟨Z386,(R (R Z4593 u38 38) u102 102),Z386,Z386⟩,⟨Z1402,Z5239,Z1402,Z1402⟩,⟨(R u113 Z2529 113),(R (R (R Z6224 u52 52) u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,Z7462,Z3500,Z3500⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4804 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u36 Z1822 36),(R (R Z5474 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),(R Z6734 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,Z7674,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4061 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R Z4979 u76 76) u93 93),Z961,Z961⟩,⟨Z2144,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2144,Z2144⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6952 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4333 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,(R (R (R Z5118 u38 38) u78 78) u102 102),Z1201,Z1201⟩,⟨Z2352,(R Z5899 u88 88),Z2352,Z2352⟩,⟨Z3318,(R (R Z7205 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z421 1),Z4628,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1469 u30 30),(R Z5266 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2550 49),Z6426,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,(R Z7508 u88 88),Z3557,Z3557⟩⟩,⟨⟨Z693,(R (R Z4838 u93 93) u96 96),Z693,Z693⟩,⟨(R Z1920 u102 102),Z5496,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2899,(R Z6760 u82 82),Z2899,Z2899⟩,⟨Z3763,Z7776,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z987,(R (R Z5005 u76 76) u96 96),Z987,Z987⟩,⟨(R u108 Z2175 108),(R Z5747 u96 96),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3164 127),(R (R Z7019 u52 52) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4436 u38 38) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5158 u38 38) u78 78) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6030,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3394,(R Z7266 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z470,Z4712,Z470,Z470⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5299,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6578,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7545 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4871 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2025,(R Z5601 u96 96),Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R (R (R Z6803 u52 52) u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3831,(R (R Z7827 u52 52) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4176 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R (R Z5035 u76 76) u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2241,(R (R Z5800 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u63 Z3241 63),(R Z7088 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5188 u78 78),Z1366,Z1366⟩,⟨(R u108 Z2492 108),Z6122,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3452,Z7336,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z531 15),(R Z4751 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z5445 u38 38) u93 93) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2774 u38 38),(R (R Z6690 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,(R (R Z7609 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4908 u76 76) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2065,(R Z5637 u126 126),Z2065,Z2065⟩,⟨(R Z2989 u26 26),Z6854,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z937,(R Z4935 u76 76),Z937,Z937⟩,⟨Z2121,(R Z5699 u93 93),Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z6905 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4238,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z5066 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z5847,Z2330,Z2330⟩,⟨(R u63 Z3268 63),Z7169,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z397,(R (R Z4600 u38 38) u102 102),Z397,Z397⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨(R u113 Z2533 113),Z6318,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3522,(R (R Z7483 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z621 15),Z4810,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5479 u38 38) u102 102),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z2852 127),Z6741,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R (R Z7685 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4077 u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,(R Z4985 u76 76),Z966,Z966⟩,⟨Z2154,(R Z5730 u96 96),Z2154,Z2154⟩,⟨(R u108 Z3107 108),(R Z6958 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z238 65),Z4344,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1205 u22 22),(R Z5125 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2360,Z5957,Z2360,Z2360⟩,⟨Z3325,(R (R Z7211 u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z437 65),Z4640,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5279 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6470,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7523 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z728 15),(R Z4846 u93 93),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1983,Z5504,Z1983,Z1983⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6779 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3771,(R (R Z7794 u52 52) u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),Z88,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5010 u76 76) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2182,(R (R Z5751 u96 96) u126 126),Z2182,Z2182⟩,⟨Z3188,(R (R Z7034 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z305 15),Z4444,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6050,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,(R Z7274 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4733 u76 76) u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5309 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6614,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R Z7550 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4875 u38 38) u102 102) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2030,(R Z5606 u96 96),Z2030,Z2030⟩,⟨(R u113 Z2953 113),Z6819,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3848,(R (R Z7831 u52 52) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),(R (R Z5041 u76 76) u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2280 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3249 127),(R Z7094 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z349,(R Z4522 u96 96),Z349,Z349⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨(R u108 Z2498 108),Z6142,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3460,Z7377,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z556 79),(R Z4765 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1773 36),(R Z5450 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u86 Z2792 86),(R (R Z6704 u52 52) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3670,(R (R Z7630 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4914 u76 76) u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5648,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u90 Z3001 90),(R (R Z6866 u52 52) u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4955 u76 76) u96 96),Z941,Z941⟩,⟨Z2131,(R Z5705 u93 93),Z2131,Z2131⟩,⟨(R u127 Z3061 127),(R Z6911 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4250 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1187,(R (R Z5091 u78 78) u96 96),Z1187,Z1187⟩,⟨Z2341,Z5857,Z2341,Z2341⟩,⟨(R u63 Z3272 63),(R Z7181 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4610 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1422 90),(R Z5255 u93 93),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2537 113),(R Z6362 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,(R Z7495 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),(R Z4827 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),Z5484,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2874,Z6746,Z2874,Z2874⟩,⟨Z3741,Z7748,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R (R (R Z4991 u76 76) u93 93) u96 96),Z971,Z971⟩,⟨(R u108 Z2164 108),(R Z5736 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3116 108),Z6994,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z249,Z4362,Z249,Z249⟩,⟨(R Z1256 u26 26),(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2369 u38 38),(R Z5963 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3345,(R Z7225 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u65 Z447 65),Z4659,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5283 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6538,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R (R (R Z7528 u52 52) u88 88) u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z737 15),(R Z4853 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2004,(R Z5508 u126 126),Z2004,Z2004⟩,⟨(R u49 Z2917 49),(R Z6793 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3813,(R (R Z7805 u52 52) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4146 u78 78) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5023 u38 38) u76 76) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2212 u44 44),(R (R Z5791 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3200 u30 30),(R Z7046 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z317 15),Z4462,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5168 u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6070,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7281 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4740 u76 76) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1712,(R Z5432 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6638,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7556 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z757 79),Z4891,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,(R (R Z5621 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2961,(R (R Z6826 u52 52) u116 116),Z2961,Z2961⟩,⟨Z3860,Z7839,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4208 u93 93),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1130,(R Z5048 u76 76),Z1130,Z1130⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5809 u38 38) u102 102),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3253 127),Z7116,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z365,(R Z4540 u96 96),Z365,Z365⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨(R u49 Z2514 49),(R (R Z6160 u52 52) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R Z7404 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z568,(R (R Z4775 u38 38) u102 102),Z568,Z568⟩,⟨Z1809,(R Z5456 u96 96),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z6714 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,Z7648,Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4919 u76 76) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u90 Z3011 90),(R (R Z6878 u52 52) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,(R Z4962 u76 76),Z951,Z951⟩,⟨Z2136,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2136,Z2136⟩,⟨Z3071,(R (R Z6943 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z213 1),(R Z4325 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1191,(R Z5098 u78 78),Z1191,Z1191⟩,⟨Z2345,(R Z5870 u126 126),Z2345,Z2345⟩,⟨(R u127 Z3296 127),(R (R (R Z7199 u52 52) u82 82) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4615 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5261 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2546 49),(R (R (R Z6391 u52 52) u88 88) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R Z7503 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z682,Z4834,Z682,Z682⟩,⟨Z1911,Z5490,Z1911,Z1911⟩,⟨Z2883,(R Z6752 u82 82),Z2883,Z2883⟩,⟨Z3759,(R (R Z7763 u52 52) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R (R Z5000 u76 76) u93 93),Z976,Z976⟩,⟨Z2168,(R Z5741 u96 96),Z2168,Z2168⟩,⟨(R u63 Z3128 63),Z7012,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4426 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R (R Z5145 u78 78) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5998,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3376,(R (R (R Z7254 u52 52) u82 82) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z455,(R Z4692 u126 126),Z455,Z455⟩,⟨(R Z1627 u30 30),Z5294,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2636 113),(R (R Z6560 u52 52) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R (R (R Z7536 u52 52) u88 88) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4858 u96 96) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2010,(R Z5595 u93 93),Z2010,Z2010⟩,⟨(R u49 Z2929 49),(R Z6798 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3826,Z7819,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4160 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2219 108),(R (R (R Z5795 u38 38) u102 102) u126 126),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3234 63),(R (R Z7079 u52 52) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4478 u38 38) u93 93) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R Z5175 u78 78),Z1355,Z1355⟩,⟨(R Z2477 u44 44),(R (R Z6092 u52 52) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3436,(R (R (R Z7291 u52 52) u82 82) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z518 15),(R Z4747 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5439,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2750,Z6650,Z2750,Z2750⟩,⟨Z3654,(R (R (R Z7564 u52 52) u88 88) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z761 15),(R Z4902 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z2048 36),Z5629,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2976,Z6848,Z2976,Z2976⟩,⟨Z3866,(R (R Z7850 u52 52) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4219 u38 38) u102 102),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1141,(R (R Z5053 u76 76) u126 126),Z1141,Z1141⟩,⟨Z2300,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z7152,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z377,(R Z4548 u96 96),Z377,Z377⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6202 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,(R (R Z7420 u52 52) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R Z587 u44 44),(R Z4783 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1814 u100 100),(R Z5461 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),(R (R Z6728 u52 52) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R (R Z7657 u52 52) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4925 u76 76) u93 93),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R (R Z5661 u93 93) u96 96),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6884 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4000,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z4932 u76 76),Z917,Z917⟩,⟨Z2113,(R (R (R Z5678 u38 38) u93 93) u102 102),Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z6897,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4232,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1167,(R Z5060 u78 78),Z1167,Z1167⟩,⟨Z2327,Z5828,Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R (R Z7160 u52 52) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z390,(R (R Z4594 u38 38) u102 102),Z390,Z390⟩,⟨Z1403,Z5241,Z1403,Z1403⟩,⟨(R u113 Z2530 113),(R (R Z6282 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,(R (R Z7465 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z618,Z4806,Z618,Z618⟩,⟨(R u36 Z1825 36),(R (R Z5475 u38 38) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2847 127),Z6735,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3721,(R (R Z7675 u52 52) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4063 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,(R (R Z4980 u76 76) u96 96),Z963,Z963⟩,⟨Z2145,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z2145,Z2145⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6953 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4334 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1202,(R Z5120 u78 78),Z1202,Z1202⟩,⟨Z2354,Z5915,Z2354,Z2354⟩,⟨Z3321,(R (R Z7207 u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z424 1),Z4634,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1470 u30 30),(R (R Z5267 u96 96) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),(R (R Z6438 u52 52) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,(R (R (R Z7509 u52 52) u88 88) u116 116),Z3559,Z3559⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4840 u38 38) u93 93) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1922 u102 102),Z5497,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z6761 u52 52) u82 82) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3764,(R (R Z7779 u52 52) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4112 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z995 u52 52),(R (R Z5006 u76 76) u96 96),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u108 Z2176 108),(R Z5748 u96 96),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7024 u52 52) u116 116),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4438,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1318 90),(R (R (R Z5159 u38 38) u78 78) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2401,(R Z6034 u82 82),Z2401,Z2401⟩,⟨Z3395,(R (R (R Z7269 u52 52) u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z472,(R Z4720 u126 126),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5300,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6586,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7546 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4872 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2027,(R Z5602 u96 96),Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z6804 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3832,Z7828,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4182 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u93 93),(R Z5038 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z2269 108),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3242 63),(R Z7089 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5189 u78 78) u126 126),Z1369,Z1369⟩,⟨(R u108 Z2493 108),Z6130,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3454,(R (R Z7340 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4757 u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R Z5446 u93 93),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6692 u52 52) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3665,(R (R Z7615 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2066,Z5639,Z2066,Z2066⟩,⟨(R Z2990 u26 26),Z6859,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R (R Z4936 u76 76) u126 126),Z938,Z938⟩,⟨Z2122,(R Z5700 u93 93),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z6907 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4240,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z5069 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,(R Z5849 u126 126),Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R (R Z7170 u52 52) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4602 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1413,(R Z5246 u126 126),Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R (R Z6338 u52 52) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R (R Z7486 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z622 15),Z4811,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R Z5480 u38 38) u102 102) u126 126),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2855,Z6742,Z2855,Z2855⟩,⟨Z3735,(R (R Z7686 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4078 u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R Z4987 u76 76),Z967,Z967⟩,⟨Z2155,(R (R Z5731 u96 96) u126 126),Z2155,Z2155⟩,⟨(R u108 Z3109 108),Z6972,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4348,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1208 u22 22),(R (R (R Z5127 u78 78) u93 93) u96 96),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2361,Z5959,Z2361,Z2361⟩,⟨Z3326,(R (R (R (R Z7212 u52 52) u82 82) u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z440 65),(R Z4646 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5280 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6482 u52 52) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3575,(R Z7524 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1998,(R Z5505 u126 126),Z1998,Z1998⟩,⟨(R (R Z2911 u88 88) u116 116),Z6789,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3773,(R (R Z7795 u52 52) u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4132 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5011 u76 76) u96 96) u126 126),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2187,(R (R Z5752 u96 96) u126 126),Z2187,Z2187⟩,⟨Z3194,(R (R Z7035 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z308 15),Z4454,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6054,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3415,(R (R (R Z7275 u52 52) u82 82) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z485 u26 26),(R Z4736 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z6618 u52 52) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,(R Z7551 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),Z4879,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z2035 36),(R (R Z5607 u96 96) u126 126),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2955 113),Z6820,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3849,Z7832,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z139,Z4202,Z139,Z139⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5043 u76 76),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3250 127),Z7109,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z353,(R Z4524 u96 96),Z353,Z353⟩,⟨Z1381,(R Z5210 u93 93),Z1381,Z1381⟩,⟨Z2504,Z6146,Z2504,Z2504⟩,⟨Z3463,(R (R Z7380 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z557 79),Z4769,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1785,(R Z5451 u93 93),Z1785,Z1785⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6706 u52 52) u116 116),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3680,(R (R Z7631 u52 52) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z4916 u76 76) u78 78),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5649 u126 126),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3005,Z6870,Z3005,Z3005⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z948,(R (R (R Z4957 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨Z2133,(R (R Z5707 u93 93) u126 126),Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R (R (R Z6914 u52 52) u82 82) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4252 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1188,(R (R (R Z5093 u38 38) u78 78) u102 102),Z1188,Z1188⟩,⟨Z2342,Z5860,Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R (R (R Z7185 u52 52) u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4612 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1424 90),(R (R Z5257 u93 93) u126 126),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2538 113),(R Z6370 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3543,(R (R (R Z7498 u52 52) u88 88) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z4829 u38 38) u102 102),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1894 u38 38),Z5485,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2875,(R Z6749 u82 82),Z2875,Z2875⟩,⟨Z3746,Z7750,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),Z972,Z972⟩,⟨(R u108 Z2165 108),(R (R Z5737 u96 96) u126 126),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3119 u116 116),Z6997,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z258,(R Z4368 u126 126),Z258,Z258⟩,⟨(R Z1259 u26 26),(R (R Z5140 u78 78) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2373 u38 38),(R Z5974 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3357,(R Z7231 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z449 65),Z4664,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5284 u38 38) u102 102) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7529 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z738 15),(R Z4855 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2006,(R (R Z5587 u93 93) u96 96),Z2006,Z2006⟩,⟨(R u49 Z2920 49),(R Z6794 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3816,(R (R Z7812 u52 52) u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4148 u78 78) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2214 u44 44),(R (R Z5792 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3201 u30 30),(R (R (R Z7050 u52 52) u82 82) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z318 15),Z4464,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R Z5169 u78 78),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6078,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R (R (R Z7287 u52 52) u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z512,(R (R (R Z4742 u38 38) u76 76) u102 102),Z512,Z512⟩,⟨(R u36 Z1727 36),(R (R Z5434 u38 38) u102 102),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2743 113),(R (R Z6642 u52 52) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R (R Z7561 u52 52) u88 88) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z758,Z4898,Z758,Z758⟩,⟨Z2039,(R (R Z5622 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2965,Z6842,Z2965,Z2965⟩,⟨Z3861,(R (R Z7840 u52 52) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z158,(R Z4210 u96 96),Z158,Z158⟩,⟨Z1132,(R (R Z5050 u76 76) u126 126),Z1132,Z1132⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3254 127),(R (R Z7134 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z366,(R Z4542 u96 96),Z366,Z366⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6162,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z7405 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z576,Z4777,Z576,Z576⟩,⟨Z1811,(R Z5457 u96 96),Z1811,Z1811⟩,⟨(R u63 Z2815 63),(R Z6717 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R (R Z7649 u52 52) u116 116),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R (R Z5655 u93 93) u96 96),Z2083,Z2083⟩,⟨(R Z3012 u126 126),Z6880,(R Z3012 u126 126),(R Z3012 u126 126)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4052 u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R Z4963 u76 76),Z952,Z952⟩,⟨Z2141,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2141,Z2141⟩,⟨(R Z3093 u52 52),(R Z6947 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4326 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R Z5099 u78 78),Z1192,Z1192⟩,⟨Z2347,(R Z5871 u126 126),Z2347,Z2347⟩,⟨(R u127 Z3298 127),(R Z7200 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4616 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1464,(R Z5262 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2547 49),(R Z6398 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3550,(R Z7504 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z684,Z4835,Z684,Z684⟩,⟨Z1912,Z5491,Z1912,Z1912⟩,⟨(R Z2884 u52 52),(R Z6755 u82 82),(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3760,Z7765,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4095 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,(R (R (R Z5001 u76 76) u93 93) u126 126),Z981,Z981⟩,⟨Z2169,(R (R Z5742 u96 96) u126 126),Z2169,Z2169⟩,⟨(R u63 Z3138 63),(R (R Z7013 u52 52) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4427 u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1271 90),(R (R Z5146 u78 78) u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2397 u78 78) u126 126),Z6013,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3378,(R Z7261 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨(R Z1629 u30 30),Z5295,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2645 u116 116),Z6562,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3595,(R Z7539 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4868 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R Z5596 u93 93),Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R Z6799 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3828,(R (R Z7820 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4168 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2223 108),(R (R Z5796 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3237 63),(R Z7083 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4480 u38 38) u93 93) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R Z5178 u78 78),Z1356,Z1356⟩,⟨Z2478,Z6098,Z2478,Z2478⟩,⟨Z3437,(R (R Z7304 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z519 15),(R Z4748 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5440,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2753,(R (R Z6662 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3656,(R (R (R Z7565 u52 52) u88 88) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z762 15),(R Z4903 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z2049 36),Z5634,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2977,Z6849,Z2977,Z2977⟩,⟨Z3868,Z7851,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4220 u38 38) u102 102),Z162,Z162⟩,⟨Z1151,(R Z5054 u76 76),Z1151,Z1151⟩,⟨Z2317,(R (R Z5814 u38 38) u102 102),Z2317,Z2317⟩,⟨(R u127 Z3260 127),Z7154,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z378,(R (R Z4550 u96 96) u126 126),Z378,Z378⟩,⟨Z1399,(R Z5221 u126 126),Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R Z6206 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R (R Z7431 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z588 u44 44),Z4800,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1815 u100 100),(R Z5462 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),Z6730,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R (R Z7664 u52 52) u116 116),Z3704,Z3704⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z4926 u76 76) u96 96),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2108,(R (R (R Z5662 u93 93) u96 96) u126 126),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6887 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32715 ok32715)
