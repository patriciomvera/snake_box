import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s30429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 990902975675990090) (lf 57349)) (node (lf 819747502366670982) (lf 138546787385390) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 981897982089117834) (lf 1004413780731969604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 801722104512135188) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 702640714760290320) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 122606687084582) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728709) (lf 134148203315208) (lf 1728709) (lf 1728709)) (node (lf 2072701) (lf 936838887815741476) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 11274616856) (lf 10537312389) (lf 10537312389)) (node (lf 64325255864357) (lf 860278798225293332) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695200) (lf 1062957271447273480) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 936842187961401386) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 819747496929968168) (lf 270363) (lf 270363)) (node (lf 102816351084699) (lf 1099000915765919782) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 882806686598234124) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 8707854095871248138296) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 286744) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 12214599734) (lf 3825541157) (lf 3825541157)) (node (lf 5436383245) (lf 1004418178912763974) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867109) (lf 1098959680723976212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892722831) (lf 774698307187736592) (lf 13892722831) (lf 13892722831)) (node (lf 3154485289) (lf 6375833608) (lf 3154485289) (lf 3154485289)) (node (lf 16443285653) (lf 909817289648668680) (lf 16443285653) (lf 16443285653)) (node (lf 141304224719069) (lf 990882084955062308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143619751945) (lf 786456) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702322458773) (lf 1062972117538930708) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 738671705165299724) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 882803390479368242) (lf 3408153) (lf 3408153))) (node (node (lf 1564815) (lf 1080956277599633448) (lf 1564815) (lf 1564815)) (node (lf 68723570810925) (lf 105015306321970) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389533805) (lf 909834881834975244) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 1062958370958917692) (lf 3457359) (lf 3457359)))) (node (node (node (lf 107763146588293) (lf 13087703092) (lf 107763146588293) (lf 107763146588293)) (node (lf 12349415588) (lf 131955220676686) (lf 12349415588) (lf 12349415588)) (node (lf 8781650092566125297862) (lf 990906280049344592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 8117504222524730900500) (lf 8121147479) (lf 8121147479))) (node (node (lf 114359947894926) (lf 819734303461523472) (lf 114359947894926) (lf 114359947894926)) (node (lf 63225878437907) (lf 134153237331976) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855819) (lf 93462515236872) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 990883183661121574) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 94568469331996) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669479) (lf 936853736860024868) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 90163980304396) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 8707854092572713254962) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 819749695953223724) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 105015708975160) (lf 1630403) (lf 1630403)) (node (lf 1135039063399366828) (lf 114356189265932) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3408225) (lf 129749620686908) (lf 3408225) (lf 3408225)))) (node (node (node (lf 22541666230281) (lf 16913031292) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1099008066416705644) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 7231925407792333471780) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1134986279256768528) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 108864469516300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 990893079265738760) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 828755793951522858) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 10469965852) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524279119897) (lf 122606687060006) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911047) (lf 91266444738572) (lf 16040911047) (lf 16040911047)) (node (lf 3309873) (lf 8117450199120411656248) (lf 3309873) (lf 3309873))) (node (node (lf 125906229502117) (lf 1080958476622889004) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382981) (lf 122608834625596) (lf 14027382981) (lf 14027382981)) (node (lf 7584211049) (lf 7453223277486374420500) (lf 7584211049) (lf 7584211049)) (node (lf 3211631) (lf 9002947964452679057476) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 9003074068540780544074) (lf 155655)) (node (lf 1035927981061849222) (lf 12080300084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432453) (lf 990899682979577924) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 7305739396888977145876) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946296333) (lf 7600815242275805528080) (lf 1946296333) (lf 1946296333)) (node (lf 11611226276) (lf 14965374984) (lf 11611226276) (lf 11611226276)) (node (lf 16443482323) (lf 81367887151112) (lf 16443482323) (lf 16443482323)) (node (lf 70926889558077) (lf 1098968476816998436) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1237015) (lf 1134999473395925016) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 860288693830090772) (lf 64325524299797) (lf 64325524299797)) (node (lf 942181) (lf 1062960569982205960) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 882803388063383602) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 837761897721184296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 855786745484361882) (lf 122606955495466) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846266603) (lf 101162049536012) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 891820483057057852) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 113262180548666) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628101) (lf 1062972120894373958) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101522781798452) (lf 8117450179329202356244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 9664053264) (lf 1187857) (lf 1187857)) (node (lf 7583686697) (lf 108864469516296) (lf 7583686697) (lf 7583686697)) (node (lf 12618104422856248573974) (lf 1098968476816801800) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975724) (lf 765703200144965670) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 119853210615832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9002839869819446395028) (lf 1004393987374891044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925315) (lf 828743699054886924) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 9002902918560800620594) (lf 3375389) (lf 3375389))) (node (node (lf 2214830105) (lf 837764092583591980) (lf 2214830105) (lf 2214830105)) (node (lf 11658900734476825231388) (lf 891817741525762098) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 139104396091627) (lf 107759119400972) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195219) (lf 111057654333500) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617319431) (lf 13087752250) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 786518) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 1099000918584492112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 990873288862040084) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 837748701971038224) (lf 1812111379) (lf 1812111379)) (node (lf 100617462112403) (lf 122606552645644) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 97860561813512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 7453367402570055188518) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 810733698323693596) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 105014367158308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443613413) (lf 936838887815544844) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 9003074055346641010738) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 11543429164) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 891817741928415288) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 120953259130892) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 9663873040) (lf 1138699) (lf 1138699)) (node (lf 7315234859) (lf 1080977167783559246) (lf 7315234859) (lf 7315234859)) (node (lf 131955422773392) (lf 93461307031560) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615675) (lf 801730900605157412) (lf 8389615675) (lf 8389615675))) (node (node (lf 29138736029715) (lf 1080943082923098128) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638579221) (lf 122609505796108) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766813) (lf 107756703416328) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249042672) (lf 891806189405831210) (lf 17249042672) (lf 17249042672))) (node (node (lf 85837127663781805736280084) (lf 85769960816668) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416630964) (lf 909832139229970470) (lf 12416630964) (lf 12416630964)) (node (lf 15503777959) (lf 882798990016725004) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 8117459206319666413624) (lf 3227955) (lf 3227955))) (node (node (lf 8412526037914533249156) (lf 12214255662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13960265924) (lf 122609640030268) (lf 13960265924) (lf 13960265924)) (node (lf 8657969257) (lf 747678906030800916) (lf 8657969257) (lf 8657969257)) (node (lf 3178869) (lf 990899677141106756) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1098992666073170000) (lf 1138821)) (node (lf 22542605918217) (lf 12080578612) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738821) (lf 1062957271447273535) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 774698303832293392) (lf 1171471) (lf 1171471)) (node (lf 15839109284) (lf 122606552645640) (lf 15839109284) (lf 15839109284)) (node (lf 2007261) (lf 81370839941128) (lf 2007261) (lf 2007261)) (node (lf 68726792364093) (lf 8707745998485074772004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 376856) (lf 5838675991) (lf 5838675991)) (node (lf 101716973740181) (lf 1004410478975811604) (lf 101716973740181) (lf 101716973740181)) (node (lf 843843) (lf 990907372917112840) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 990889780730888242) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 11275075624) (lf 1564833) (lf 1564833)) (node (lf 9224227823600260169882) (lf 1004411579963850794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 108856349261836) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 990899676335603772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 94568939110444) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 131953878499386) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285802479628) (lf 1004417079669555274) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980549861) (lf 8707754996888236507156) (lf 16980549861) (lf 16980549861))) (node (node (lf 44531361882121) (lf 98965710602256) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583670289) (lf 122609505796104) (lf 7583670289) (lf 7583670289)) (node (lf 50033349713947) (lf 891803990382395400) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204256988) (lf 7748434242956652068902) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330428900450345582600) (lf 131949449314328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772796967) (lf 860288694903832612) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929278100447367282850) (lf 909808493555515404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 8117504239017405317170) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 6862999537914772619308) (lf 6509830169) (lf 6509830169)) (node (lf 516143) (lf 1004423675128807474) (lf 516143) (lf 516143)) (node (lf 132507057823917) (lf 1062958370958917644) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490135) (lf 114356189265980) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208351879) (lf 786467) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 14630518874) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465169) (lf 1099000918718709842) (lf 5436465169) (lf 5436465169)) (node (lf 70926621122665) (lf 9003074038853966594068) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82814444134824463330082835) (lf 9664462864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816619585683) (lf 105015708942348) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321755) (lf 990889780730806280) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 7674755353052736733222) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 100066027552796) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 1099000915631702052) (lf 1515577) (lf 1515577)) (node (lf 15369543845) (lf 1062939679260966924) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 936849882932019256) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414891845003001860) (lf 11543707692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 1004418177973239864) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 134148204068876) (lf 16175194347) (lf 16175194347)) (node (lf 3309923) (lf 8117477227315245695044) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5033287691) (lf 6198808649475800924176) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723179) (lf 1135026961187029078) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972421186) (lf 107756703023112) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599003) (lf 7453313358275015016484) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931263069331474) (lf 9298239956233342550032) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524299827) (lf 122610311200780) (lf 64325524299827) (lf 64325524299827)) (node (lf 794719) (lf 6979813384) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 1062942977796046890) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 11274666024) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 1004418176765280294) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 1098971775351734284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 8117477220718175928376) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 14630469678) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 129749620351036) (lf 50033081278475) (lf 50033081278475)) (node (lf 141303419347153) (lf 7231889370199221420052) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309941) (lf 1098986069003403332) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 9003074072938827055186) (lf 1335431)) (node (lf 7046766631) (lf 1135006070466150452) (lf 7046766631) (lf 7046766631)) (node (lf 6241738765) (lf 1099000917779185732) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 936830091722719252) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 94567664025616) (lf 5301723143) (lf 5301723143)) (node (lf 3154436111) (lf 122607492284424) (lf 3154436111) (lf 3154436111)) (node (lf 2007189) (lf 801730896981164040) (lf 2007189) (lf 2007189)) (node (lf 114852675792886373586534460) (lf 8707773020082839044132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 12482723864) (lf 12282159239) (lf 12282159239)) (node (lf 134702322573461) (lf 1004417076045676564) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925349) (lf 1098999263142838280) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 7305793456577180106802) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 927833888658145320) (lf 1564827) (lf 1564827)) (node (lf 33539064438813) (lf 1062972119015325738) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224444023324234301610) (lf 6979813388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 909835981346619452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513444) (lf 102262635233338) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929432590) (lf 122609103339594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513980596) (lf 909808495569223700) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 82209907356971112272592904) (lf 810727104206766096) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1369155862324903952) (lf 122610311200776) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 121510733439179) (lf 91266444738568) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 828753597881057318) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 756690505747988508) (lf 3959644179) (lf 3959644179)) (node (lf 101717107957927) (lf 1004410480049553444) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258181) (lf 1098959680723648524) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8117513246216660074546) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 8043591158634331406380) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1098976173398417458) (lf 581699) (lf 581699)) (node (lf 9298240007368016167084) (lf 111057654333452) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440987) (lf 1062964968028782652) (lf 3440987) (lf 3440987)))) (node (node (node (lf 891803995751956615) (lf 16107462768) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1053944578930204834) (lf 16107044960) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7584096337) (lf 129755190755432) (lf 7584096337) (lf 7584096337)) (node (lf 13872528070710259515448) (lf 765702100633337892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 927820694518611984) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 107756703440908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869853) (lf 101159096745992) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 1098969576328986662) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477269) (lf 10469687324) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524279136297) (lf 1004400584578973734) (lf 66524279136297) (lf 66524279136297)) (node (lf 7986815079) (lf 91263491948556) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 1098979471933276216) (lf 3326251) (lf 3326251))) (node (node (lf 125905692598437) (lf 981879283209945132) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 1099000916973879352) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 6789140490831622602772) (lf 16040911055) (lf 16040911055)) (node (lf 3260777) (lf 7748569367438147846212) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11476787339) (lf 6862891436130552741904) (lf 11476787339) (lf 11476787339)) (node (lf 4094009357) (lf 131949449314400) (lf 4094009357) (lf 4094009357)) (node (lf 14698569875) (lf 115454223941640) (lf 14698569875) (lf 14698569875)) (node (lf 16846250203) (lf 9002839860469435924516) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626131) (lf 10469212184) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538930286629) (lf 134153237331980) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827035) (lf 936856480001851400) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 8707746001783609655338) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 98967321215016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 67624059232299) (lf 122606687420454) (lf 67624059232299) (lf 67624059232299)) (node (lf 13282196222757368004648) (lf 97863514603532) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 936849884542795832) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 16912449582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 134155384815676) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541456) (lf 801722101559345172) (lf 140753663541456) (lf 140753663541456)) (node (lf 3449251) (lf 936859780147445834) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 8707854105766852788298) (lf 90117)) (node (lf 1035927981128999074) (lf 100067638165556) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1053955576127045770) (lf 936856487451033668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 9002812830075578630164) (lf 7986896947) (lf 7986896947))) (node (node (lf 909820593553129611) (lf 9297861653864642740240) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59926403915789) (lf 107764958093380) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007251) (lf 738671705165299720) (lf 2007251) (lf 2007251)) (node (lf 68727732084845) (lf 990882084149493796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147990677) (lf 981877083783626776) (lf 12147990677) (lf 12147990677)) (node (lf 64325255864341) (lf 1004393986301149204) (lf 64325255864341) (lf 64325255864341)) (node (lf 106390194929471084095471648) (lf 1098986069003108360) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227913) (lf 828760191998033970) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 102265856147496) (lf 270359) (lf 270359)) (node (lf 138001260109995) (lf 860285396771553322) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 909828284765110284) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 9003002001051137835064) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 1335320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 131953610063926) (lf 2751766537) (lf 2751766537)) (node (lf 7315628113) (lf 1004423676470984774) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867061) (lf 7305793440084505690132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 8855211853688846254096) (lf 13892706443) (lf 13892706443)) (node (lf 3154485265) (lf 14965768200) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269451923604) (lf 936838887815544840) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224653533) (lf 8707854084876131860516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 16107044888) (lf 31337759285257) (lf 31337759285257)) (node (lf 828761849185206420) (lf 1098983322371915796) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990887) (lf 747678904554258444) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 8707746006181656166450) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 9298239969427482083368) (lf 1826959) (lf 1826959)) (node (lf 68723570810909) (lf 122607492366386) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930605) (lf 936856480001851404) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 1098987168514752572) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 13825409102) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1004423677142073424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 936830093333495828) (lf 8121147447) (lf 8121147447))) (node (node (lf 13959954577) (lf 819734305072136208) (lf 13959954577) (lf 13959954577)) (node (lf 92487031301390908245950482) (lf 134155384815624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 990885382684229640) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 91266444918822) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 774704904257503260) (lf 10537361547) (lf 10537361547)) (node (lf 100617327796375) (lf 945860936114782244) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564549) (lf 882795691481792524) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 9003001997752602951730) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 819749696624312364) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 122607895019576) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 1062963868517138444) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 134148204068924) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061023700435124228) (lf 774698303697911824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020251173) (lf 16912449656) (lf 3020251173) (lf 3020251173)) (node (lf 14027448465) (lf 81365202731016) (lf 14027448465) (lf 14027448465)) (node (lf 8389615731) (lf 7305712384087305895972) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 981863890047156240) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 122608834625548) (lf 1482805) (lf 1482805)) (node (lf 8389369885) (lf 101162049536008) (lf 8389369885) (lf 8389369885)) (node (lf 8658034785) (lf 7231952432688632627242) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 138548935098396) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524279021593) (lf 882810541465698342) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911015) (lf 1062940778772611084) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 882806689014251576) (lf 3326257) (lf 3326257))) (node (node (lf 6641602578041397330052) (lf 9298239971626505338924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630405) (lf 122609103093820) (lf 1630405) (lf 1630405)) (node (lf 70926084186217) (lf 7674584206371291693076) (lf 70926084186217) (lf 70926084186217)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 990906274210873424) (lf 155659)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (node (lf 6241787979) (lf 1004423676336767044) (lf 6241787979) (lf 6241787979)) (node (lf 16577896691) (lf 7674674278363839266836) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020038157) (lf 756683908678221840) (lf 3020038157) (lf 3020038157)) (node (lf 129753983303844) (lf 105013292728328) (lf 129753983303844) (lf 129753983303844)) (node (lf 14832787605) (lf 882786895388639240) (lf 14832787605) (lf 14832787605)) (node (lf 68727329366109) (lf 7453367401470543560740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 810742494416699416) (lf 1677910035) (lf 1677910035)) (node (lf 64324987297813) (lf 1004403881905946644) (lf 64324987297813) (lf 64324987297813)) (node (lf 827459) (lf 1098989367538040840) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 891810587452342322) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 113260972589096) (lf 1319067) (lf 1319067)) (node (lf 1126004372998078634) (lf 882810541734133802) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906726091) (lf 1062950674377408524) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 909834881834975292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 11274616867) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 12482953274) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241689613) (lf 1098987173548294214) (lf 6241689613) (lf 6241689613)) (node (lf 16980549875) (lf 882786897804951572) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 1080943082922688528) (lf 1140973581) (lf 1140973581)) (node (lf 7583686673) (lf 122608834625544) (lf 7583686673) (lf 7583686673)) (node (lf 1794139) (lf 828753594659684360) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 801731997163995174) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345598996) (lf 1135026961187029016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098977826827436180) (lf 860280998322323492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925283) (lf 81367887151116) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 7748542335944778924082) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 11543101484) (lf 2214830097) (lf 2214830097)) (node (lf 1564735) (lf 1004411580500721714) (lf 1564735) (lf 1564735)) (node (lf 132507057873069) (lf 1062957271447273484) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277139) (lf 1062960569982206012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764803079) (lf 13826023502) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 16107044950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1004423677276291154) (lf 1712209) (lf 1712209)) (node (lf 135805928259766) (lf 9003001981259928535060) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3422724115) (lf 113259361976336) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 105014500835340) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 882803388063301640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 7674728331454972461094) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 10469359644) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 1062954526426628132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676933) (lf 945846087204503564) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 882806686598266936) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1876165) (lf 1004411580903374904) (lf 1876165) (lf 1876165)) (node (lf 7584210991) (lf 1062970465587003404) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 8707755023276515573828) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2885787659) (lf 1080943082922508304) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 113257751511118) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 97859890413576) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 9002812838871671652388) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004497941) (lf 79172891050000) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 122609640030220) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353181) (lf 108856349261832) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 909820588183748650) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1134992876326813724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717040857256) (lf 1004413778718703654) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108016365720617126) (lf 990885382684229644) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309875) (lf 891813888269008952) (lf 3309875) (lf 3309875))) (node (node (lf 8412526040113556504708) (lf 12482723886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 120952655151164) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 7674593213570546450452) (lf 7584161873) (lf 7584161873)) (node (lf 3195253) (lf 8707854102468317904964) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 9003074071839315427408) (lf 1204357)) (node (lf 57727112241189) (lf 138550545711156) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 1062957277017636932) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 882786895388966932) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 6641602564839673528336) (lf 3154255887) (lf 3154255887)) (node (lf 3154468903) (lf 122606686879752) (lf 3154468903) (lf 3154468903)) (node (lf 1810581) (lf 1062930883167813640) (lf 1810581) (lf 1810581)) (node (lf 114852675792889672658419804) (lf 9002893903664964468772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659603) (lf 8053440536) (lf 5838659603) (lf 5838659603)) (node (lf 134702591025331) (lf 891817739512496148) (lf 134702591025331) (lf 134702591025331)) (node (lf 843811) (lf 1098993765584617480) (lf 843811) (lf 843811)) (node (lf 3424531) (lf 97863514685490) (lf 3424531) (lf 3424531))) (node (node (lf 1826977) (lf 131952670539816) (lf 1826977) (lf 1826977)) (node (lf 33539064504365) (lf 1004413778987139114) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846250187) (lf 111055640952844) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 107759119401020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 11543085091) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 12483231802) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 990902981514461258) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 9002902902068126203924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957261) (lf 7600869285471334072336) (lf 5435957261) (lf 5435957261)) (node (lf 7583637521) (lf 115461539381256) (lf 7583637521) (lf 7583637521)) (node (lf 67626072694811) (lf 909818389160312840) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 9002812839971183280166) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 6641584557038233780252) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 105014366797860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876069) (lf 936830091722391564) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 936846586007912498) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 98967589650476) (lf 6509830161) (lf 6509830161)) (node (lf 1564859) (lf 105015306682418) (lf 1564859) (lf 1564859)) (node (lf 139104396091565) (lf 1098987168514752524) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539287) (lf 1062963868517138492) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 1335392) (lf 13355835527) (lf 13355835527)) (node (lf 129204227498123) (lf 131956025983066) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192783) (lf 120959097700444) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306077753) (lf 6789149506826970382372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 122607894986764) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 97863514603528) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 9002947947960004640806) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 819740900531290140) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 860280998456541222) (lf 31339772813337) (lf 31339772813337)) (node (lf 1099008066820014244) (lf 1098968476816801804) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195179) (lf 990893079265771576) (lf 3195179) (lf 3195179))) (node (node (lf 88255274414894044026257412) (lf 138550008840236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736546106338197510) (lf 1004423675531460664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 1099008059235991564) (lf 16175194343) (lf 16175194343)) (node (lf 3342691) (lf 909834883848290372) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885902347) (lf 702640709794234384) (lf 2885902347) (lf 2885902347)) (node (lf 4094009381) (lf 119854821277786) (lf 4094009381) (lf 4094009381)) (node (lf 12470512451469747699730) (lf 108856348868616) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980598971) (lf 8117396144929766834212) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836929063844724740) (lf 1134986279257047056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 12818645004) (lf 29140480991253) (lf 29140480991253)) (node (lf 778331) (lf 129749620326408) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 1098971775351881770) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 927833887449923624) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064487979) (lf 990896932522786854) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196226605860044900) (lf 828760191729549324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 8707773031077955321912) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 786478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174300683) (lf 129749620613180) (lf 58829174300683) (lf 58829174300683)) (node (lf 140753663541484) (lf 7674611227969055965204) (lf 140753663541484) (lf 140753663541484)) (node (lf 3252619) (lf 9003074065242245660740) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1062970465587101788) (lf 1597575)) (node (lf 31338833174537) (lf 102266795671606) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480589) (lf 909835989198389318) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 990873288056471572) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 7600833256674315042832) (lf 5301985295) (lf 5301985295)) (node (lf 7449468943) (lf 105015708942344) (lf 7449468943) (lf 7449468943)) (node (lf 16443482309) (lf 828752495148040200) (lf 16443482309) (lf 16443482309)) (node (lf 139105067245805) (lf 8117504231320823922724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100065692762246) (lf 13825064984) (lf 100065692762246) (lf 100065692762246)) (node (lf 101716973625493) (lf 1004423673115541524) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990885) (lf 129749620686856) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 7674728338052042227762) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 981877084186689576) (lf 1826971) (lf 1826971)) (node (lf 68723570860077) (lf 1098983323848310826) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941613) (lf 129749620326412) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 936857579513495612) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 1080958476085649452) (lf 11074183301) (lf 11074183301)) (node (lf 11342758052) (lf 1135009369001033786) (lf 11342758052) (lf 11342758052)) (node (lf 114912858300615) (lf 1062960575552520266) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 8707773011286746021908) (lf 2023543) (lf 2023543))) (node (node (lf 10738606222) (lf 8855247882485865283600) (lf 10738606222) (lf 10738606222)) (node (lf 1466419) (lf 12818645000) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1062940778772611080) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 882796790993616934) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127819) (lf 8855193845887406506012) (lf 6107127819) (lf 6107127819)) (node (lf 101717107957911) (lf 891817740586237988) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258149) (lf 765702099425329164) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 945853785262669874) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 810742497369554988) (lf 319523) (lf 319523)) (node (lf 614467) (lf 1098983324385181746) (lf 614467) (lf 614467)) (node (lf 1080994218402152620) (lf 1062960569982205964) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539291) (lf 120953259130940) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13745036271623) (lf 16107724912) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053936882281627786) (lf 983136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223377) (lf 129757338239080) (lf 6510223377) (lf 6510223377)) (node (lf 13872496543863466164280) (lf 8117333094534983532580) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 8855364976076177129488) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 107764957872140) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605853) (lf 882806686598234120) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 801734196187250730) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129505521685) (lf 119857237147676) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524279136281) (lf 860288695038050342) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274567) (lf 882796790993436684) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 7305793459875714990136) (lf 3359023) (lf 3359023))) (node (node (lf 99517145063557) (lf 8855419034664868462636) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 107764957872188) (lf 15503777927) (lf 15503777927)) (node (lf 1080995317913796814) (lf 738671706776043540) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3309929) (lf 8117504248913009967172) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (node (lf 7315365933) (lf 1135039055815114848) (lf 7315365933) (lf 7315365933)) (node (lf 16309182611) (lf 120952453169160) (lf 16309182611) (lf 16309182611)) (node (lf 16846250171) (lf 882795691481989156) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 981870486713761816) (lf 10537312403) (lf 10537312403)) (node (lf 33538930286613) (lf 134155384815628) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827023) (lf 945863679390810120) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 9002893906963499352106) (lf 3326211) (lf 3326211))) (node (node (lf 120957017759898) (lf 810740298346299432) (lf 120957017759898) (lf 120957017759898)) (node (lf 94905178124558541550665754) (lf 1062954526560845862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860028456) (lf 1062947375842476044) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391803) (lf 8707800052675719594040) (lf 3391803) (lf 3391803))) (node (node (lf 100616656707719) (lf 113256140750894) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509461643) (lf 891820491177246788) (lf 129206509461643) (lf 129206509461643)) (node (lf 140753663525072) (lf 7231925398996240449556) (lf 140753663525072) (lf 140753663525072)) (node (lf 3506553) (lf 8707800062571324244042) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 1062960569982451786) (lf 155653)) (node (lf 1035920284480454790) (lf 102266661453876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053962173196812426) (lf 945863686705791044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 828743699323617300) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946263563) (lf 6862945479326081286160) (lf 1946263563) (lf 1946263563)) (node (lf 59927477723149) (lf 122608834625599) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728661) (lf 801722100888010760) (lf 1728661) (lf 1728661)) (node (lf 68727732084797) (lf 90166933291044) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12147925125) (lf 92365419511832) (lf 12147925125) (lf 12147925125)) (node (lf 33538661720085) (lf 860280997248581652) (lf 33538661720085) (lf 33538661720085)) (node (lf 12987084341976450596896) (lf 990902974870536200) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260681) (lf 7231952437086679138354) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 837761896110571560) (lf 221207) (lf 221207)) (node (lf 138001260109979) (lf 860288695306485802) (lf 138001260109979) (lf 138001260109979)) (node (lf 7181262891) (lf 936849882931986444) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 1062950674377801784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 548888) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 12214796342) (lf 7046766629) (lf 7046766629)) (node (lf 6241787917) (lf 108864469794886) (lf 6241787917) (lf 6241787917)) (node (lf 13724936103172250681444) (lf 7453367392674450538516) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 774698308798349328) (lf 13892706439) (lf 13892706439)) (node (lf 7583686701) (lf 107764957872136) (lf 7583686701) (lf 7583686701)) (node (lf 65426781003847) (lf 990882084149297160) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664527069) (lf 9003001990056021557284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338296188937) (lf 983064) (lf 31338296188937) (lf 31338296188937)) (node (lf 1098979476296319140) (lf 1099000914557960212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892547) (lf 765693303332175884) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 9002893911361545863218) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627507527822) (lf 810742494416715820) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570745373) (lf 882810542271004722) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389500973) (lf 945863679390810124) (lf 8389500973) (lf 8389500973)) (node (lf 3539279) (lf 936859778536783932) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1006706695) (lf 12482723875) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 138552290541646) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 122609505992784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986667575) (lf 8707800032884510294036) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 102264245534736) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 105013292728332) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 93465468026888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1062940778772791334) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 8855211860285916020764) (lf 12550643867) (lf 12550643867)) (node (lf 135801968418983) (lf 1004418176631062564) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564517) (lf 891802890870751244) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 1062947375842918450) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 102266124582956) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 882810542673657912) (lf 1728707) (lf 1728707)) (node (lf 7584211051) (lf 1098992666072973324) (lf 7584211051) (lf 7584211051)) (node (lf 3473761) (lf 1099008059235991612) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740061028098481635332) (lf 810727101253746704) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009387) (lf 113256140816462) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595473) (lf 90162369495048) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389615723) (lf 7674647265562168016932) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 8855419019271705673744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 122609103093772) (lf 33538930286643) (lf 33538930286643)) (node (lf 16980353243) (lf 1062950674377408520) (lf 16980353243) (lf 16980353243)) (node (lf 8657969249) (lf 828755796904312874) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 8855419025868775440412) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 101717107974313) (lf 1004410480183771174) (lf 101717107974313) (lf 101717107974313)) (node (lf 16577781959) (lf 828755793682972684) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 8707746009480191049784) (lf 3162419) (lf 3162419))) (node (node (lf 8412526040113757855906) (lf 837768490630152238) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712327) (lf 122609505796156) (lf 1712327) (lf 1712327)) (node (lf 7584194665) (lf 738671709728833556) (lf 7584194665) (lf 7584194665)) (node (lf 3457393) (lf 945863680867319876) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 8707854109065387671632) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 12080382004) (lf 2751782949) (lf 2751782949)) (node (lf 7315529803) (lf 107764958167108) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 8117396136133673811988) (lf 16846332147) (lf 16846332147))) (node (node (lf 3020136461) (lf 8855193839290336739344) (lf 3020136461) (lf 3020136461)) (node (lf 129753983303844) (lf 122605478772744) (lf 129753983303844) (lf 129753983303844)) (node (lf 16443400341) (lf 936830091722391560) (lf 16443400341) (lf 16443400341)) (node (lf 68727329366077) (lf 8117450188125295378468) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910023) (lf 11543085080) (lf 1677910023) (lf 1677910023)) (node (lf 93091568007182266614972436) (lf 122605479100436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 876647) (lf 990906273405468680) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 909824986230259762) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 11274993704) (lf 1319063) (lf 1319063)) (node (lf 1126004372998078618) (lf 1004410480452206634) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726059) (lf 1098979471933243404) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 936856480001851452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (node (lf 3825541129) (lf 119859250413626) (lf 3825541129) (lf 3825541129)) (node (lf 7315431437) (lf 1099000917913403462) (lf 7315431437) (lf 7315431437)) (node (lf 139104664576181) (lf 8707745989688981749780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973577) (lf 6715425569931664982032) (lf 1140973577) (lf 1140973577)) (node (lf 3020234769) (lf 111063492804616) (lf 3020234769) (lf 3020234769)) (node (lf 51133398278219) (lf 91263491948552) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 7231925408891845099558) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428896601853558792) (lf 8053850136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098979476296204436) (lf 860285396368900132) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990851) (lf 882786895388639244) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 9002920932959310135346) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 94564442816556) (lf 6509830173) (lf 6509830173)) (node (lf 516155) (lf 909832140035276850) (lf 516155) (lf 516155)) (node (lf 139104127639725) (lf 1098986069003108364) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359063) (lf 1098989367538040892) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 1597526) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 983126) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223439) (lf 1062972121699680338) (lf 6510223439) (lf 6510223439)) (node (lf 66528440393833) (lf 1062930883168501780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 9664380944) (lf 5570207763) (lf 5570207763)) (node (lf 102816485367955) (lf 122606686879756) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 936846584397053960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 882796793409601574) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 98966515908636) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 1062972118612672548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676901) (lf 990882084149297164) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 891813885987225656) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044227608610) (lf 11543511084) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613957) (lf 909832140437930040) (lf 1613957) (lf 1613957)) (node (lf 7449731119) (lf 1098999263142838284) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5033271307) (lf 79172890460176) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964965) (lf 1135020364117311566) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618214931) (lf 101158827950088) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599027) (lf 828752495416639524) (lf 16980599027) (lf 16980599027))) (node (node (lf 29138736029701) (lf 1134986279256850448) (lf 29138736029701) (lf 29138736029701)) (node (lf 33538661834789) (lf 120952453586956) (lf 33538661834789) (lf 33538661834789)) (node (lf 138553297944732) (lf 114354578489352) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 990885382684377130) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 94569274638376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416630952) (lf 1004417077253636134) (lf 12416630952) (lf 12416630952)) (node (lf 66527500754985) (lf 93465468026892) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326259) (lf 8707755016679445807160) (lf 3326259) (lf 3326259))) (node (node (lf 1368103) (lf 13825065006) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 122610311200828) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991999184976) (lf 9002758786880050085908) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3228021) (lf 9003002007648207601732) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 990907373722501202) (lf 1138823)) (node (lf 3825541159) (lf 927840485727911988) (lf 3825541159) (lf 3825541159)) (node (lf 5033730061) (lf 1062972120760156228) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 891794094777925652) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 6715389541134645952528) (lf 5301739535) (lf 5301739535)) (node (lf 3154468879) (lf 105014769303560) (lf 3154468879) (lf 3154468879)) (node (lf 2007237) (lf 1098959680723648520) (lf 2007237) (lf 2007237)) (node (lf 114852675792889672658288700) (lf 9002902910864219226148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 12080021528) (lf 5838921751) (lf 5838921751)) (node (lf 99517816152213) (lf 1004411578487455764) (lf 99517816152213) (lf 99517816152213)) (node (lf 106994141370981130044981282) (lf 120953259130888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 1062947375842558002) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 11275272232) (lf 1269911) (lf 1269911)) (node (lf 33539064504349) (lf 1004423674591936554) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846250155) (lf 114354578489356) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 1062957271447273532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 11544059948) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 138550948364346) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523139655) (lf 1004423676739420234) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549813) (lf 7674755343157132083220) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731785) (lf 810727103535677456) (lf 2214731785) (lf 2214731785)) (node (lf 1369119578441187344) (lf 122609640030216) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 104576584825608357357961242) (lf 936839987327189000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 7231952430489609371686) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 92369446043676) (lf 3959660571) (lf 3959660571)) (node (lf 93696104730989123407855638) (lf 122606552842276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 81370839941132) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8707800049377184710706) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 7600869300864496861228) (lf 10805813393) (lf 10805813393)) (node (lf 1564855) (lf 1062954527366152242) (lf 1564855) (lf 1564855)) (node (lf 139104127590573) (lf 936859778536783884) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359067) (lf 1098992666072973372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 786499) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 14630715482) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 1062972122370768988) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259515496) (lf 747687702123823140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 9664659472) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 12818284556) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 1062947375842476040) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 990883184466690086) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025429) (lf 102265050841116) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279136309) (lf 1004396186532397094) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 765703198936973324) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 101162049568824) (lf 3244331) (lf 3244331))) (node (node (lf 99517413531813) (lf 8855364991469339918380) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 105015709335608) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 6272631656766815633428) (lf 16175194319) (lf 16175194319)) (node (lf 3178857) (lf 8707773037675025088580) (lf 3178857) (lf 3178857)))) (node (node (node (lf 5033385995) (lf 6641530507245635469328) (lf 5033385995) (lf 5033385995)) (node (lf 3020201997) (lf 1135026961187078234) (lf 3020201997) (lf 3020201997)) (node (lf 12470512453668770955282) (lf 111055640559624) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315739) (lf 828752498369429540) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 774704900767711256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 14966128652) (lf 64324987412517) (lf 64324987412517)) (node (lf 778327) (lf 134148203708424) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 7674728333653995716650) (lf 3260675) (lf 3260675))) (node (node (lf 87971467575444) (lf 92365419561000) (lf 87971467575444) (lf 87971467575444)) (node (lf 67624059232307) (lf 1004423674323501094) (lf 67624059232307) (lf 67624059232307)) (node (lf 108807751488355205487820840) (lf 97860561813516) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 9002920936257845018680) (lf 3506487) (lf 3506487))) (node (node (lf 88859811120685952419553314) (lf 16107044910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979607051) (lf 129757338239036) (lf 58829979607051) (lf 58829979607051)) (node (lf 132507124990160) (lf 9002776801278559600660) (lf 132507124990160) (lf 132507124990160)) (node (lf 3375481) (lf 8707854103567829532742) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204363) (lf 1080943082922598416) (lf 9003074078436385194076) (lf 1204363)) (node (lf 57728185999399) (lf 113261912113206) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241787973) (lf 1004413780866187334) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 81370840268820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 774698306516647952) (lf 9731956875) (lf 9731956875)) (node (lf 61026049777679) (lf 122607894986760) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832672917) (lf 90163980304392) (lf 14832672917) (lf 14832672917)) (node (lf 139105067180253) (lf 9002947946860493013028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13745439023113) (lf 704536) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025317) (lf 105013293416468) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876163) (lf 134148204068872) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 7748515314347014651954) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 1080956277062631464) (lf 1237135) (lf 1237135)) (node (lf 68723570860061) (lf 1099000916034355242) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712109) (lf 134148203708428) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359055) (lf 990900775847247932) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 1335342) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 13825130574) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405666967755) (lf 1099000918181838922) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147507) (lf 9002920916466635718676) (lf 8121147507) (lf 8121147507))) (node (node (lf 114359947894926) (lf 9297969740255699828752) (lf 114359947894926) (lf 114359947894926)) (node (lf 32439284441139) (lf 129755190755336) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 1098969576328445960) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 891803990382575654) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 6641602571436743295004) (lf 6107389979) (lf 6107389979)) (node (lf 135802102669491) (lf 1004411579561197604) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 801730896981164044) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 8707809056576439468082) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 100067101294636) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1098976173398679602) (lf 680003) (lf 680003)) (node (lf 1135039063399415980) (lf 1098989367538040844) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3318163) (lf 1062970465587003452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666164743) (lf 1335416) (lf 22541666164743) (lf 22541666164743)) (node (lf 8633913990596238000266) (lf 16912449632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965201) (lf 134153237332072) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259417144) (lf 6789203550022498926628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 1080943082923016208) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 107758515421196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389402717) (lf 891813885987192840) (lf 8389402717) (lf 8389402717)) (node (lf 8658067569) (lf 801734199140040746) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 10469769244) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339638497305) (lf 1004403883113906214) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047274535) (lf 891803990382395404) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 7453367412465659838520) (lf 3178801) (lf 3178801))) (node (node (lf 125906229469349) (lf 1080958476085887020) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486173319) (lf 122608700391484) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 936856481612562500) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11476885643) (lf 702640713149677584) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 138546787582048) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 6979420168) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846119099) (lf 891802890870947876) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925139) (lf 85768349646872) (lf 12147925139) (lf 12147925139)) (node (lf 64325524332597) (lf 860277698713649172) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450695248) (lf 990899676335603720) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408724) (lf 8855247895680004816936) (lf 120956816408724) (lf 120956816408724)) (node (lf 94905178124558541550600218) (lf 1062972118746890278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925227) (lf 1098976173398310924) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 9002947957855609290808) (lf 3440955) (lf 3440955))) (node (node (lf 127005875314855) (lf 113257751363630) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 1004411581708681284) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771)) (node (lf 3539321) (lf 9002947967751213940810) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 1098989367538286666) (lf 286725)) (node (lf 8486322021408760414342) (lf 113261777895476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 1004418178778546244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 7231952420594004721684) (lf 8255332403) (lf 8255332403))) (node (node (lf 3020005387) (lf 92368640737296) (lf 3020005387) (lf 3020005387)) (node (lf 130303739125925) (lf 12817891336) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832787653) (lf 828743699054886920) (lf 14832787653) (lf 14832787653)) (node (lf 70926889558125) (lf 1062939679261163556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 810733704834072708) (lf 92367030124568) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64325524299813) (lf 1004400583371014164) (lf 64325524299813) (lf 64325524299813)) (node (lf 843877) (lf 111057654333448) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 9002839868166017318962) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 8855274917277769089064) (lf 188431) (lf 188431)) (node (lf 138001260044443) (lf 105014769451050) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040960235) (lf 990893079265738764) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 9003074058645175894072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 1597464) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 138550679928886) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529741) (lf 1062958376529264710) (lf 7315529741) (lf 7315529741)) (node (lf 13724918087124272316468) (lf 7674728321559367811092) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 927820697673220230) (lf 810727101253926928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3154452497) (lf 122608700391432) (lf 3154452497) (lf 3154452497)) (node (lf 12618104422856248672278) (lf 90166933094408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345131228) (lf 1098968476817358884) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84626873552489231146975240) (lf 16912449560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1098979476296319124) (lf 860278799299035172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990891) (lf 801722100888010764) (lf 1990891) (lf 1990891)) (node (lf 3244315) (lf 8117459203021131530290) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 819749693805674540) (lf 1318945) (lf 1318945)) (node (lf 11658617006051033448476) (lf 1004410480989077554) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 110016824881924623630630956) (lf 990899676335603724) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162451) (lf 990902974870536252) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1543577607) (lf 12482797626) (lf 1543577607) (lf 1543577607)) (node (lf 90067113590792198824411146) (lf 14630469718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125265038) (lf 1062972121565462608) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 9002947938064399990804) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 8043618164838932889616) (lf 1543675923) (lf 1543675923)) (node (lf 102816619602099) (lf 122605478772748) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 1098971775351734280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1098969576328626214) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 774704905868115996) (lf 14698127515) (lf 14698127515)) (node (lf 7010591510958326464662) (lf 990896932388569124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778560549) (lf 909817289648668684) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 1098976173398753330) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 113261241024556) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1004410481391730744) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 115455700910092) (lf 7584211047) (lf 7584211047)) (node (lf 3490145) (lf 7453376426261984362564) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061028098951421956) (lf 819734300642705424) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3020251149) (lf 981897974907617358) (lf 3020251149) (lf 3020251149)) (node (lf 16174948497) (lf 91262015340552) (lf 16174948497) (lf 16174948497)) (node (lf 8389615707) (lf 8117369123332002562084) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 9298140877041540218896) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 114362027737100) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832853149) (lf 1098979471933243400) (lf 14832853149) (lf 14832853149)) (node (lf 17249050865) (lf 882798990016872490) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 9298140883638609985564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 101717040857256) (lf 1004411579695415334) (lf 101717040857256) (lf 101717040857256)) (node (lf 16577781927) (lf 93462515236876) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 9002893914660080746552) (lf 3195187) (lf 3195187))) (node (node (lf 8412490009117514285188) (lf 12080021550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712325) (lf 115455096930364) (lf 1712325) (lf 1712325)) (node (lf 7584194641) (lf 9002749779680795328532) (lf 7584194641) (lf 7584194641)) (node (lf 3482023) (lf 9002956971651933814852) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 9003002014245277368400) (lf 1106053)) (node (lf 31338833174565) (lf 131953475846196) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432397) (lf 122608700686404) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 828743702276407316) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 9297915697060171284496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15839109290) (lf 105014366601224) (lf 15839109290) (lf 15839109290)) (node (lf 1810629) (lf 990873288056143880) (lf 1810629) (lf 1810629)) (node (lf 68727329235005) (lf 882795693897973796) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 94563771711512) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740197) (lf 882810540257738772) (lf 101716973740197) (lf 101716973740197)) (node (lf 942183) (lf 1098992666072973320) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 936846584397135922) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 119858042454056) (lf 1319055) (lf 1319055)) (node (lf 1126004372998013082) (lf 891817740988891178) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040943819) (lf 107756703416332) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 945863679390810172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (node (lf 7046897705) (lf 12483035194) (lf 7046897705) (lf 7046897705)) (node (lf 7315628045) (lf 936859785985917002) (lf 7315628045) (lf 7315628045)) (node (lf 16443662517) (lf 9002893894868871446548) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957193) (lf 6862999522521609830416) (lf 1140957193) (lf 1140957193)) (node (lf 7583670313) (lf 122609103093768) (lf 7583670313) (lf 7583670313)) (node (lf 51133398278171) (lf 882796790993436680) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054703836) (lf 7674647266661679644710) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330428900450345598984) (lf 138546787385368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1499191) (lf 1004400584444756004) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 891794094777597964) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 7748569357542543196210) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 1135001672419229740) (lf 2214797329) (lf 2214797329)) (node (lf 516151) (lf 945860937054306354) (lf 516151) (lf 516151)) (node (lf 139104396091621) (lf 990900775847247884) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424599) (lf 990906273405468732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 14631329882) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 16912449622) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965263) (lf 1098993770618060882) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393785) (lf 1098959680724336660) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570453523) (lf 119856431841296) (lf 5570453523) (lf 5570453523)) (node (lf 133603213615283) (lf 122607492284428) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 945853783786012680) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 8707745999584586399782) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 810733701276532764) (lf 14698111115) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 1098983323445657636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547813) (lf 90166933094412) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 909828284765143096) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 945860937456959544) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 129749620686860) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195235) (lf 7674755369545411149892) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2885804043) (lf 1134986279256260624) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 119853210615894) (lf 33538124898317) (lf 33538124898317)) (node (lf 63227757748243) (lf 4026630152) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599019) (lf 7231952429390097743908) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182728842672787832836) (lf 1080943083460100112) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661834773) (lf 120959097602060) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826911) (lf 120952453562376) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 93465468174378) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 8855211866882985787432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12416614568) (lf 945860936248999974) (lf 12416614568) (lf 12416614568)) (node (lf 66528037642341) (lf 1062942977795899404) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 7674755362948341383224) (lf 3424565) (lf 3424565))) (node (node (lf 30239724199943) (lf 704558) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 12818645052) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107217) (lf 765693304540315668) (lf 132507192107217) (lf 132507192107217)) (node (lf 3277173) (lf 1062957271447568452) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1062964968028962898) (lf 1204359)) (node (lf 2751782921) (lf 981883681256456244) (lf 2751782921) (lf 2751782921)) (node (lf 7315628107) (lf 1098986074036666436) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 909808493555843092) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 6862963493724590800912) (lf 5301723147) (lf 5301723147)) (node (lf 7449468971) (lf 105015306240008) (lf 7449468971) (lf 7449468971)) (node (lf 1613973) (lf 747687700647411720) (lf 1613973) (lf 1613973)) (node (lf 114852675792889672121417788) (lf 8117477209723059650596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 12214255640) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573477) (lf 1004413777510744084) (lf 134702322573477) (lf 134702322573477)) (node (lf 1892581) (lf 1062970465587003400) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 1098976173398392882) (lf 3195157) (lf 3195157))) (node (node (lf 1269903) (lf 138549740404776) (lf 1269903) (lf 1269903)) (node (lf 68723570860085) (lf 105014769811498) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772246187) (lf 120952453562380) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 1098986069003108412) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 11543273516) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513444) (lf 981886981401952314) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929465358) (lf 111063493050442) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443547829) (lf 8117477200926966628372) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957257) (lf 8043591143241168617488) (lf 5435957257) (lf 5435957257)) (node (lf 11216124825265393434640) (lf 120959097602056) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 104576584825608357357895706) (lf 990883183660941320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 7305739406784581795878) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 8043537106642709839900) (lf 6107144219) (lf 6107144219)) (node (lf 93696104730989123407757334) (lf 882810541331480612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852597349) (lf 1062930883167813644) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 9002947954557074407474) (lf 3490079) (lf 3490079))) (node (node (lf 10805805200) (lf 810742496698466348) (lf 10805805200) (lf 10805805200)) (node (lf 565315) (lf 1062972119552196658) (lf 565315) (lf 565315)) (node (lf 1135039063399416036) (lf 990902974870536204) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391835) (lf 115455700910140) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 1597536) (lf 13356032135) (lf 13356032135)) (node (lf 837764100167843978) (lf 138553095848026) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843434513) (lf 1099000919389798492) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445950943288) (lf 747687705076613156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 14965768204) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 1098976173398310920) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 1062940778773151782) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237069845) (lf 113260167282716) (lf 51129237069845) (lf 51129237069845)) (node (lf 31339772715033) (lf 860285396503117862) (lf 31339772715033) (lf 31339772715033)) (node (lf 7449944167) (lf 828753594659684364) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 1062950674377441336) (lf 3309867) (lf 3309867))) (node (node (lf 95119098552453) (lf 1080958476085805100) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 1098983324787834936) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 6567779561946705330196) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 9002920942854914785348) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033517067) (lf 6715317483540607893520) (lf 5033517067) (lf 5033517067)) (node (lf 7315234853) (lf 1135026961187274842) (lf 7315234853) (lf 7315234853)) (node (lf 16309248211) (lf 114354578096136) (lf 16309248211) (lf 16309248211)) (node (lf 16846315707) (lf 8707691955289546227748) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931263069331460) (lf 837755296490422296) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64324987412501) (lf 129757338238988) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 909834881834975240) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 8117450191423830261802) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 6715425583125804515368) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064422427) (lf 105014501376038) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282160193960349040680) (lf 882803388063301644) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522871) (lf 8117504242315940200504) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 983086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 134153237332028) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837136) (lf 6789203541226405904404) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3424633) (lf 8117504252211544850506) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335435) (lf 1080943082922860560) (lf 1099008059235991656) (lf 1335435)) (node (lf 57727112241161) (lf 119858981978166) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529797) (lf 945864786217418822) (lf 7315529797) (lf 7315529797)) (node (lf 2007157) (lf 1062930883168141332) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 8043555114444149587984) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 12818284552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443482261) (lf 882795691481792520) (lf 16443482261) (lf 16443482261)) (node (lf 141304224719085) (lf 8117513238520078680100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301641) (lf 14630469656) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702591025301) (lf 1062954525352886292) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876131) (lf 1099008059235991560) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8117450195821876772914) (lf 3375385) (lf 3375385))) (node (node (lf 1826967) (lf 92367030583336) (lf 1826967) (lf 1826967)) (node (lf 33538661785629) (lf 860288695843356722) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389501035) (lf 891820483057057804) (lf 8389501035) (lf 8389501035)) (node (lf 3408207) (lf 108858631045180) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 1597486) (lf 13221798021) (lf 13221798021)) (node (lf 12349415590) (lf 13825212494) (lf 12349415590) (lf 12349415590)) (node (lf 113813078204559) (lf 1004418179583852624) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 7748569341049868779540) (lf 8121147495) (lf 8121147495))) (node (node (lf 13959831694) (lf 100065222246416) (lf 13959831694) (lf 13959831694)) (node (lf 32439284424723) (lf 129757338238984) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139035) (lf 828755793682972680) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 936839987327369254) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 6715389547731715719196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101717107859607) (lf 909832139095752740) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 828752495148040204) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 990889781536456754) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 7600878308063751618604) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1099000916571226162) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598572) (lf 990906273405468684) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375457) (lf 1098999263142838332) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13745036271621) (lf 1597560) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 16107110512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 1099008064269221996) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710125199416) (lf 801730897652367396) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 79172890968080) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 122608700391436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510321693) (lf 936849882931986440) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 9002812842170206535722) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 131951865233436) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279119913) (lf 105014501015590) (lf 66524279119913) (lf 66524279119913)) (node (lf 6912794663) (lf 936839987327189004) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 7674728341350577111096) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499013) (lf 1135001672419639340) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 108864469516348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946281) (lf 7305649324896429572116) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 8707800059272789360708) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624369291) (lf 8855139796094808195088) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 122606552866852) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810643) (lf 129749619933192) (lf 1810643) (lf 1810643)) (node (lf 9298289549712696230074) (lf 909817289648865316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626117) (lf 1134992876326060056) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 1004392886789505044) (lf 31339638464533) (lf 31339638464533)) (node (lf 12986944728738600452128) (lf 107759119400968) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 909820590197129258) (lf 3178761) (lf 3178761))) (node (node (lf 120957017759892) (lf 100066832859176) (lf 120957017759892) (lf 120957017759892)) (node (lf 94905178124557991190806554) (lf 1098983323579875366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449976939) (lf 101159096745996) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 990893080071340088) (lf 3506491) (lf 3506491))) (node (node (lf 127005875298439) (lf 8053850158) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053962173398212802) (lf 909834889686761540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 7674647256766074994708) (lf 7852679251) (lf 7852679251)) (node (lf 3187075) (lf 945866979402203210) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p30429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7960e081e4889313ec2244257838a095a12dc1c504b509660e28258898b13e426244078786101a200c3c308010ffe1e183fea097071c825444389f6110a220c4fb0881111e27d844686930ed41a4434d876a0d321a7c3b5069d0e461d9839087170ecc1c5438987660e22103c1c3040d080e0e182028413070c104425d838a097216cc1c705b10b760e382dc88fb0f1423e4201838608021a3c3b5068d0d2e1da834a85c3071c17042db838e0b6a16fc1c705bd097e0e2825e87bf0f041ef44038786100a202c3c30809133627c84cc899313e426444c789f2131a265c4f9099543fe1e090fea1b3071486c50b18a9e42c2861c1c1218505fe0e3817ea23b0f9c05f511b81960b0c85b80f4a23304ac88bc7c30e471fe43915115806e0f22889c0f5217e0f22888c5230c71443e3ba87b18f921ec23b9c7f90ee544361008203001e145c0f4510b8c4e0f24884c78f0fe1441e06590f0a20b1c6c3f851038b5216bc2985101829e418287fc0570ad20f7a336c1c70ce619b417043c9876e0f2281ac14d206943f615682af11a543ee33884e90d5543e628b81e6a1ef02740d247318f0e1cc287ac673071514162788504a1e7174c2e88530922f1f0c3fbc7f90fed0d661ac890106b625fa1acc36306b2245a647ccf118fa05746484c63a1e6323c0b0816318c5323e647815d18f543ce6448c6f02be33ba6dec413085a36f285ec551217943c61db803701e642fc1e450e9a1d22492870d0e112c143be0a18174a1db1b9c2d986a8a1d70f0c2cb8530a1c343844e8438d87660e323acc7850eb143a64ca83571449439e0a6838ea1cb159c2b186d6858706fc16150e3855627da870c3991465437e339838ca1231b9c84850dd8fb61c1e3de8706871f0ecc1c750db876619cc1c750d98b2e020412e50d78db6188c34a41eb8382153c18b81ea9adf35bc6b382691b3535be13d82651add411e13c9046a1ab14e42bc4247837a01ac12350d1837a01ac12650cfa19e43446d384131b95434686790d1082236aa869c5390791434620b90cf9b7636dc2148da0a19b1094210840f1fa1432e05980b718d9412682490cb14060d6c50850cba0922452864c03b020d358611882171ac132ee65d82191a35431e20c84151fd543160de807704991e3e3de878ea187154401f81e8a183153c31c471b8f7a1c6a85fc7910e3b1e1438e50bd807e079a85dc5210a4619fa7fdc5691ff542c60e08321216142e682f873aa16f030c38a50b5878213ec1ef476580ee092a061c7ff0ec902fe061818f017d42ce0e0831b216300ec0f450af855222a2856d0ad0a8a15047f950ad9d2214f474950ab81c611f219ac3af066942761e084fb213a2db2854c02320a60b541a5475b901e1d6a853c4f10a06059c852c7c1213f201c395504f8cde19b429841e78382079a102c1c304093fee0e1904e9b87370c7ef909f1f9d370e7fd84150826370a7fdcffb085a36d200fc59308060ffc00f86750a61428e33884e90d59428609b84b6a13f106c2098da2a13b015c1ef509b8cea11dc2645099a1323f7c2158dc2a13310a42178da2a12f36fc806842d1fb542562c585ba8f8f1f243e350938cd604f41bd50918ba21b5a847c4f9076619f436b417f8c36038c16e417d82fa062c0bf508d85ee032c07a508b8a760742844c55f009e0f52843c211210b073c841c06321031cf4380c8010e0141fe33986d6a0fb1eb4407871ea0f708ac0e75079837200c414181d2a0ef06e4183826b03a51f7e3f987dea0eb1a343144751a0ea1d4237bc6f70fde18a283ac7ff0f1141ce30c867d05bd41c606680f4a0df06b40c485010e66203c3df506d877a17fc0668474a0d703d4834c7410e331f8c38c50678e4a1f243fd5065875e043c32183370cba1dc440787f4a0c319c4264474f878641822fdc74f020d17d62fa86c10bf541862cb80810805416e710831d1c091e5e33d838a8e9f035406981a483c7070418d823503c51d1e3b287ff0fd11ac683087468d5f1abc35e86b0888b13ec22246fd8dfa1d3a3c9c7bd0f2d1bb63768792800f001c00282f120b5418e3c990618ffe1f5282fc7ff0ea11eae37b87aaa0bb156c1e947d78af21bc637887d6a0b70dcc30082c48f2b1bc43ca47498e9220043b3505990021d223b4c7ff0e8d1d563b487f30ea9415e0e081eaa0ab15742bc47118f8a17063f387108b7b170428c85bca0a7046408b8022a0a319c40a384c8a09f015c103504d8ef2203c401504b8622035c16e5049a0920d841aa8916a09328941a98924a08f09f41338ef0a08b361c0578ce0a08717ac2f38f84a08306340ca817aa07f40fc7b084151ee140fe20c842b1eb940f681e8f73085a3d7281ec41b082a3d9281dc42d1f15006e0e1801b0a4a082281ccf83060e39ca81bd0371b3610ac7de5037885a10a46cb503186720da20e7c1b9039d40ae0e1852305a6082272ece5d206240aa6bacd751a820bd46ce5031a0623a241738f16a06b1b1435e824f071d397672e82fd05ca0be473550338d8a1af40a2838ca0630bac1808e5ea05f216c816c81b055620fa815d02b1cbb40b417883071cb940b673c82ed1e0d40ae7368f0305ea3d62814c5e70bd63f02813c5e70bd63d12812c05100aa0692811c235052140868109023004e00ac6905023a042320c0188c62a04300a4017803518c9) (ReplayFast.packedGroup 6 0x185630c8614a3c722c422d8a0ca3c319a434b51df811206ac0b55159813645628eec6bf0d9e17ca8edc641022212a28ecc1b3012a4634282508180ca42040e851d78c82044437181b102561c7c39187ad0f8612a428283cf08960fa28eac1510cfa13228c4c6df2311474e04e809f0045474609a866906f5473e324834ea39b13441f6844d1fed472e3228115066d47261d282452295471e270816aa38b044432084a6a3870aec30f832aa383151c1e451bfa1321a62398c39d0e6146f68de8231044639d28decce3044a326a8ddc7c30f8a1fdc3f1865d0d7217b23e5c505236a1dde3bb87caa373414c01182c9069546de166838ca1d306b409b84d521d24402801c35b200546d61ad810f0c860cda8d9c5a30d3123fe26988fea36306c409751af8c8219624e0c10f02222702801c10f2345038686787f31fa210b480140dd81c203740d251ad8222468a4b3c4dd09be13444b351ab89ba137c47f51a9820605d28d3c4630e9d469681b8f90a3471b8c8a1c1b1228545b605285d522d946860a2838ea33f1af42fc519d91aa11545215183822a460a8cdc31522a942362c6825a94f329e4475845911dd29e622d845d14f1049e2788111211a1412055c135075a06ac8cd8165015602bc3898723024d466e39687290e461bec0568126a333152431c5197809207e28cac3e50891464e3338696a32304bc3928774a25f44bc0b7496989ba138c4b4518f85be41cc30d84c8822f045c1a3518d886e1e863d087c4a317035c16c5189a202426434a46bb8eee1aea4fec095012627f28c3d0990a0546161e283c3098d460e3228334a303005c08347a58e4e1e928bfc80d0a611cc609a86690e6205aa395c4e10e5545f61d687790df60dec08482bb069545ee37885148eaf1c6c3ab51798de21e2a8abc3b322ad45de84c9100a2eb112c05f517382a20e328b3c24f22cd45c62a69056a2df1ebc3e1516d87b2111a89cd139079145ae01d81e8a2d31eb43df8504a2cf0b440115149826a45220a0c1410286008a8b2c1ed047d45261ce9148a2c71edc3cf51618a0a445c098515f8d7e1b1c356515d8dce16cc2f9515b87da45662e68436a2af19dc1c686158c2a1b5a8aac03b20ad454e378873ca2a3165412f514f8cf60e3a8a6c1ab20c244c61ce9130a0c3138436f850282ff41840bf90c4a29704d48a4c66906f9451e2c68258a28b1f343d784a88f3300343cc83d4a287141488b812ea28307b411d513f826a44f60b5909f0f8213fa89dc1d122731d143c844b78cd60fb425b5137a0a60d3289ac67d099944ce2d88530a26304d427081ad0f82427c044816aa25f1cb4391812a9017054426547318d2e1cc4405512d889617d2895c243051944a62a681e4a24f051c26551258b9210da05ec1970179448e09b84db0cce12da890c1510cfa132a88fc1ad0a0543a6852816aa1a704d40b550c782d6429428150af8ce2132a854c6eb0f11429e3d5878ca1431a5c84cc7e10f81425e3c787328eb31d6439a50918e721efa846c6fb0f7d422e37c8732a10f06243e750778baa111a837c5432215419633387e4a0bb17542fc48178dbe2056270910090271dfc36f84e10f8e4402408c4670be9203e071861b05bd20361da90a8900f13c48374805835a429a400c02b210d140637185008fff0d6c83247f9a132425a3f9c41b218d1fbe01690d28cdf19bc848435986b243a23f3c2b3215d1d962c287648fcb13cc85047c9877241723dec54520ed1e8e0dc908a803f0f0c00f4787806e42320e5c1b9039509260de8248849b06f4126424b837a092a281c4f10a050f561dc83d4866f0ebc19b41f9837607e20fac1bb03e907de0dd81f683e706ec0f94333875e0cca14fc3b1053d07460dc81d0839b06e40e641d38372074a162c1bf058911ce1de847287a70ee41e94471877a11c225bc4f3096d10de27b84368e4f1e1c39347818f0e1e023bbc7870eed06263e481888e5f1f2439747858f921e8a392c7c90e4900363c2800c8ec71e143b147458f0a1d12384c7850e111db63c2876c8df31ef437c470f8f7a1c3a3f1c7e70fc91e863f387a081a31fe4068476f8ff21dba3d7c7f90f5d1f8640388048f6f201c3db479b900e1e6a3bdc8070ef51ce640787388df7203c37d47b5901e1ed23d6c80f0f591e76407879c8ef3203c3bc4771901e1dc23e9c7e30fdd1e0e3f18782827f1fcc09f475f8fe61d7a386c7f30e19173e40085ce8e6f1ffc39b46eb8ffe1baa3d3c7ff0f4d1aee40b86ba8fa3204435d47cf902a1aea3e6c8130d751ce640686ba8b9f1f842e745158f9e145239bc7cd0a291cd63e985148e671f4428a41898e6e0622393c73903111c4e39a81888df71ccc0c4413f8e4e04fa068c71301a1003637d800c8df31be400646f58dea0032379c6f300191bbe377800c8dd71bac006472b835a13c428187c1100e1cac09a8169100a19a434a87bf101e1de417b837a86ff0eb41bf437b875a0dea1bec3ad06f912d627984b4894f13d425344a989ea12a221cc4f7087111d61de8474a20313c428044fd89e213f227fc4f109fd43d627c9100a1d70ecc87a506189f2418286fc1c521d543161d990dea157161486250798c3642aa2a0c54120f141ce0e39072a1270eb484950898772422284dc4f921351e5e1d98796a0a313a482841e38076078a0f4c1c103d1)) (q (ReplayFast.packedGroup 6 0xb45b7428184da0b8c57c83b50402082410585550f462cdc6098281188207325b9c04b024601923d1c3b50402082c1718b5b18762dcc3d18b3a98772d2c3d1c03922721e8a5b9c3b3076a082429182e101ae1554100820b05c62dcc57e8037079230ec3c54b7380722dbe8fe87a295f32d6c1da8ba517522cb45da8039244a080410592270f4509b65ad83b3076a2be46299223165a2ed401c8b730a424894100820b244e073c130826d16dd489e10591fca44b2dcc29080390766005412f8a97170608ac8fe826d039d2dce01c83b3076a080c104820b002a47f40e7826104da2dca911c3b3076a0b6c16c852323ff005c1044c5387660ed460b91ff17492be61d983b5175247fc6154281966e304c1408bda850b0ecc1da8c0d1692317462c8bb30072184416d82e317de0a0414243ab8756303455bcabb16b630940258b49007231641118277039e2ace3a1870700c602bc579479588660f4a1d5c3ab15f22a9455e8413155a47b43ca858315291e562098aad0a2a18241da87950416080410180150a422acc20284b908522ada3cac039168e09dc6294515882600e41db8b47037e145439a87950e8a487c105922184ee073a90fcb5b076a08041018043002a14845548aad0806487621987c8968f2d6c2ad8aa895f32a3c1d5c1bf16b60ecc1da83ab041608ac1008203166e2cec5a78b4b008600542908555076e097c595858308262cfc20184330f921e545a3851487572d6c57c83ab17f62cec613921ba436104c60d521b80722d6c8f68b8f04da483e89c81ce87570eac59b8b4b08262cfc2ad83b9037e47b4595858315061ccc5a3c609168610a42448b46950700b4301c78f07910eae2ad804b07722d6c36a81a1075600ac9078a831826486c301873b0e861cf45c586ed0e0e1bc48f687c900c615dc2248c038152177422b84691805486e3d1921185da2f6a907c02b241b156c02583b90fde1e443c587090e8a1bc403181cf056215da8fec55b188147b61d990698b2e020412f4c53839e310639e8c3b8de230be2f2857695f3305c62f842d15f1180e2ad804b037e160c13681cf0e761d0c39e86ed0e6e1c1c37887c907aa1824303860300ca15dc2bc85c9238a1b843d887ce96ff00ac17a87a296f7156c1dc86ed0e6e1f242c285830866100c61d4b778b061cda593c23521652b9e29182e088770a0c21d8b2707ce2b9a3d4c6f10f512c9e141843b164d2d8e27b809b03112c9e5ad86d503420f9c2478b63088e31045938419185d2dce12b8b8296df09645c14b6981960bcc8344b538df21d0a21dc44b08762d4c5938b638d9a0664240848f09912d4e225843b091e2d4c2058aad186e112c36a81a10d8a06442fc80c1016e17ac5afc8e9089a236a5adc3b516af15a402b820896a7112c0d081910182112c21d8ab718a6066436684cb0d8a112c36a85f9016e17ac46d88e9239a2392593c3b516030ffc2008acb8a421e0e00a820888771b540d083b5088e0f5c1ec8208874f10ec3a74285a272074a141cb5f050a2c9c5bb853b23da0b8c14183a7006a074c3a1871b16de2b2c1d4c15d01e90e9e1418285164e2ddc29d91ed05c62c045ad835106222d7c5ab920f041607343a0878324220e9c1b983a916a50e9e1d983b5143624641d391b5021e06a439fc7750e4a04aa1d4d1ed16022d6c18f8b7f16ee0a1459382e3050614ec907820b039a1cfc3ef8b5f07522dec8fe868d0bca169a1d4cb0116be0ecc2c6825f159602045b483a902c648321d4c285164e2ddc8f68b0116b60c7c5bf82e3050614ec907820b039a1d043c18b5f07521a3c20a8b73091e2d8a908c285164e47b4171828316ee14ec907820b039a1d043e98b0116b60c7c5bf92110c4d483e5ad83b506d92d6e1da8b5b241e0d6290cc3b513d20d6c488520f850a08e2141c285164e483c1308285164e480c14152118c0248445ab4b6f819a032c5b78b57242f0ecc1da921581c6186c17052138b1616da908c3b3076a17f42ff82e101c62dba907c26316a548362498b72a3fb160c8fe8b52a417297c1ad8a22a41326f41ad89d0a40323541abc2a313ed0a16565835723da06440cc8b5f050a48041908b0102ea05744a0520196be2dfc1ab8acb050a48045ad8b77240f194c4e84285850a09bc5bd920316a548068f6830f16ae2d7c18e8357076648049018b53240b09941b989c4a4070ecc8a3520196ee2dfc5af86cd0daa1b142f98b7b0d5217944f1c68d04f6278a1abd1ed03aa48049018b5f16b62c04565819103320ed40ae8175126a25441ab88f8a40748045808acb23da075436683b30322066418e830f16be05d45bf8b5702ba24d44aa894b06e60aa45a9895f050e43b45bd868d12c548068f68b5f062a2d5c18d8b5b06420ecc1da920124060a1c5a9837314360d5c48c520396be2d6c5bf86cd0d8a0ed45bd86a90d1a289c1ab8926a40347b45af831516ae0c845bf81d50d9a0ecc362898306e62d4c1438b7b0d521a344cb51ff8c220b6a8fec3b30afa160412f808116d147ee1b9858321a147e61b982c4a3ef0ed41b4506981e641a43d151f58ab6012c1ea51f38ab643528f8c609019e11ca8f7c3b5209147b61da836920922d6a8f5c7d30e810a0e5bd8283159547a63008626a21f443c25451e78a9e07a2232c46520ed47961d686690e710dfe335813d06fd) (ReplayFast.packedGroup 6 0x2f1436a86c5159600a45878b31182e194c003854d182617cc2f2826913c1001e5988c1723362e940038bda85cf2d6c5fd855b046a2f1410582e50af215dc32985e5182e304c2a782e683c72a1c11a820b16b6078c301802d15662d6c0f18a87046a180c562802d0416224c5658b8f15ce019c0578ae095cf048c5898b311856194c4e8826517bd2b2e0258abd00c60ed4565920895a30d6c4de4acb854648644fb4ac5805a2d6c5438235041600ec5598acb015e2b145b98ae09597018c033804b02462c4a559cbc915a2012c5734a87876a08040078b328c07224c54a83b31536180c2a78acb150e07ac54b9205153d2a1e4498a950076076c5458a872446099c54b82e91365180e54d83b515822acc301800f0402076c824460395fa2d1c599820b21aa180c3ed4afd91262a545a38025006e2a2c599820b21aa1f540618afd23362a5c0038a9e95fb146c0ee8afd14220bac54b4b33876a43e410141e38e121f745958025005a00dc5a38a8b03c62a6c5988ab3045e4352598c54f0642415a57cc57d0b752bce29085be95970ed4100800f03cd2a3e1728c0d151e2e5c5ad8c251576012c01681a103222b2c62c854d15e602ec0578af9165b018c595c7090f220f2257ccaf3157602bc5f783b303220664105822d0f462f545d98b2706e62c740ba815d10f12b2e606842d15e52a3e8f68c37151e104c62c489387660ed412c8acb04ad0b964498c0d0a8614fc62e8c5911ee0b945cb8a8f850e480a47bc1c3076a08d418e910c85cb224c606854318ba2f5447b922317660b945f748f797aa2aec1d9831706422ecc5f78b1d06e6048c48c48938a66070c1d9819103320ed429a85390a6e304c60b8aa505ce0804101910d21621e8c00a8521063a2c3c5d28adb02ea097c5e28bdb024605745c5837311ed0b9e5528c17046a2f145478af924062e2c449832105cd224e9018b8b0342064482b8c5315b602ec01d826711260ba45874af9850e07545ed8b8b18a60b961728af8951f2a940578ada85cf2f6c587826502462432135c43b04d609b6136853b0a722cda136cc0d0a8e2d22135c43b050609b41738a8f04d6303401c828104462aea3dec5210b6d09ae141843b151e09b4173826b165609b41738a8f050a00e41db81b907660ed4105822b0402080c3d18b47002a148454b825f0c022a543de873b0dda1cdc2c2921e8f7b0ecc12f8a950f7a2a7a595c28308762d6c5fd855b154a00ac025822b03a21cec3a1873d0dda1c1c37883d300c615dc2198c028ecb17742dd426b850610ec547826b04da0b9c1da876500720f243c8874503a2074c105822b04c2080c28b8521158218d42df47658876305c2a486350eca08ac552476585062d6c21d8bfb0ab606e41da8b2b0e761d0c39e905f0e0e1bc42bb85dd0b6e16f4290858b0b1a09841048bff1716010c3b28aa500560aac0314b2b83a200ac5524afd87660ed406b82e0956f04448d78aada0ce04aa547cb3716922d6c59d8aad04162a3c2ad804b076e1fbc3c486ed07a610cc3c586f10f221c2401680630aee02a422b85dd08d22d02556c3b506b20db4598426b84d60ed48248369166109ae13682e716b609ac5568c2518562d6c1da8a110ca60da45e44aad955a2adc1da904906d22f5255bd1f7156d2af60258064956f00e41dc8a11156e2ace560865315352aa63298a1084d72ab4135803504da0b9c5ad83b7156630945548ab7845607443a1878f0fdd2aa65ad8aa895670ed45598abb050a082c114836715352ace0258afd156647dc5ea4ab3806a048c113908084d709b41738ab700722af4135804b15fa47dc5ea822715660742573c0af00c509ae13582e716b62b9c5c78b5b17be2be61d9837314092b9e8f68ae1082a306a55ecabd09322c7255ecab7050a08a48fb8a9a956f12645874aad876a41241b48bc49507149c31c42e785c6488c1738b3724222e92173c2e705c6488c5968a8323ee2cc2385c0af0dd61c2c0474a8385ca2cca173c2e304d60bb417391f7178109ae9118bb304d608ac54b426b84d6145601c920e84d709849018b8304d62e82136c26d0a2a0b8c9118aad15062d2417a8bb295070b8c9118b5b156e2cec5a58b2d0c022a0a55bc2e324462d6c1da82f500722ea45da92250402082c9139220955b2cdc17a8ba48a2b2d6c28a8bfb181a2cdc609855b154a08ac0158c4103a114561368b5b15ce180455b8abd1676309c28a822b243514565ad8c2708261454556858323da2e3a55ecab715f22d2c55e8afd807208ac9064af9956e180457c8a8395062a3a3cac7930f2a100a541c55b037e0edc2098b3f23da2cac2c18a830e652be630083b3076a0a14105822b0402080c28a80150a42160c12f8a9495cf09b45738b49176600e43d1820b05012b9e1db8b5b15ce2cec5d48c27037200e490b87a3183e082c2ff81d10e761d0c3a0878f0fa61fbc3148b470b3e1cda573caf90f46082c573828516952b9e3d1820b242e156c1db83b3076a0a145a185ff15ce0824290852305c2007406b825f15fa2cac01b81bd0b06425c1e44ae7876e0ecc1da8043002a005c1708a8f0a4e1fbc12f8789165606f45bd47a387660ed41d5c2010406005c573428580720a0689c81d084db2d6c1d983b507560a1413682e315f20a0400b82e10a4618441018c1718562b045a78c5f0416))) (q (q (ReplayFast.packedGroup 6 0x313e0d886e3220229be48b865c8f7713e483887b98c521e060a98c4e896b316461c404d8c021c742a183b705ee1e1c06586290c4e06a409b8607058a0b0c26d84b5073a043c3dc87bb0ee61e0439391b5009a452a533c4ef09f213ec5378a67022a471404c90758f5e1c4a82ac11103621b7c88c91008def1bdc3c64af38a2e2bca64cc54321e1321627c84fb08020ffc00e852708f9320e27c84fb18bf02042cb840698b7184416f4c599836316a627c68109d9311624886a88133025c04c86ea988313e46124c3b869e0da2497c6350d5524ae0798929a20a18a247dc8fb125e24a4270892a925f135426d892e986f30942514b3180762cc2615c3e71889309e60d8af5085a316a5fdc29303ed2b3e3e987d8864315348b5428195ea14e456b8c2705020c84563803707921e243c8878b0ed21c743a286f117f630ac61d8afb09222bc40b080f505de0bec5678ad306d240c461b4c3b95ae0c2432981d115a62b241b78369046a30de1978acd16962a22615c4f9018a03340658aeb159e186c23e432185022bd456b85390326066c2498499090a2bc40bd8afb15d61a3c2ff832107921e343e98629060e0bc45648acf15cf035c8644321805a2a22140caf515ae14e4365819f0326066c3688281007200dc5648ac715ce0c8418a8ad315f60e341a5865306b246a40ea90e085030b8c57a8c2715ae14e41408ad307921e443c5871d0e8a1bc40e88bfb1592194c57d8321062e2b1c56780cb01ea05842488af085030b8c6138ad70a722b9c1408ac895cf0b8c18d831d061e2b1c57d8acf006e180406583c90f121e443c680c30e3a2b9a613c231151130961e2907895c72b8c87f8acc983f15348aa4c1b89f213ec601c58b07fd2fee29c84fb23e62b8c87f905515992fde36f869897bf19f40a8838e97af0e7448c46078c0e19a41624bd589ba196448b9100979f070c0e0823891ff118422348fd922e196247dc8fb11fe23f25e6c6e720fd2f2685b82c4978308c461740bd831602f25dac37104b92ebe02781f6975b0ce41044b8f971e0bd417b8c82971f32141858c9884ff09fc5c74ba9a0d615025d0c33907192e7e184815d20e12e6e33884c4972f16342dd4b8f860a057483581d2970b162c2014b8387ce17d25bdc59708092dbe8a981ce96c7051c2664b5b8d760cda1e9c55b00960f4a5a7c309151e05743f8871b20e12d2e2ae91969693156c2bc46efa0b21bba5a3c58121152d0e31986a8968300e40e94b3f806200ac6384b3b849e05341c442b783ee0adc3af874a966708340e74ae78fa61d261628787073a18a2284c5450c02074416180c30e7507d6573873b03a2142428382c30e9207d2573c76901862b9a596c0cf0c1211d2595cb630f9d2c4e00381bb076607c40f787350dd615f4034825e8017002c1624b098b1616fa3b6c2c50eda1cd2026c1bb00de01340064afd8dfa1e42573c1f50a1e0b0a570c6eb0e292a1e10a8a8695971da40fb4ac587660ed418a918a9567048c87849e197162f6c003826513c12a6e1d983b50c220c4c16d4a8f8bfe41d2543c2930569278614989aa91ef018c3ca81f68f93194c31347a385262e2a3cac2ab0aed115e2ad804b0aee018c22b83d28c07156c21d448d80c643742bb443b8bd615da173c2a313e90b962ad857685070aac488426b82462cac55e4201805a2cb20f1c2910512163412f400788760a0c5ad826b05ca2a3c003826103c60804105823503aa2f1454d8bc924460edc2ad8b9f037e180c173857d0e6e18043048bd709062f3a173cb5b17922a6c02581bf178a00b41db82e717ae1e5403486eb019e2f3c24680cb16111e565e486ed07a610cc82f81bf0766097c5628403170a1cdc5e6807721560b0437542e796b62f2454d804b0dda06fc5e2802d076e18041738b090e6e2b140df8a9b16b62f240258bc5005a0edc03486eb019e12145e74603805a1bfc55942e78c0206fc1db80cb07921e2437687370dd601a4562420183c6001c54782e516b6070c1da8201040644343d18043002a145c290855505ce2a9454d8a97216623dc5458ac1006e2a1a173c3b3076a080c2908201002a097c0e1910d05c6155428b80430f46078c003826105ca2d6c1738bfb178a2e945c583b9216623dc0df8b0f182e2f6c065860106e61d641628bff0f2a1daa173c3b50406148410080150aaa148c00b80430f46070c88681e3000e098454782e516b600b430187c9150e2b2c30489e117920b9c5e749e1876a080c2908201002a1554291801700862d6c47b8c2b189e0b9e4f086cd03320f4c219840305cd2b2e0df83b707660ed410185210402005412f81c3221a0b8c2aa804316b60f243c486ed01861cdc56288f716462e6c5fb80cb23f12b161d9825f17922e141e985850866100c5e64a8784c21f241da836d0c3e0c9a3e4c1bf076e0ecc12f831b21622f245c28bd7178218041b98759179a100c21987c913c31bb4449c78907911d662c287592155180e0168b5b076e0ecc1da82030a42080400a825f0aaa148c00b80430f460b94366819917522e0c0de83c90f121bb41e983d50866100c5d6858500ee1cdc375846f175e0b9e23e847f0995078e1da8359000e07548f74007951e0b945ad8893150e082c11a81e3178a2fec552804b05ce1f543ed80c30e0e001c012803b00ca048c58740079716) (ReplayFast.packedGroup 6 0x1f342f08576895f121458a413b89f62ff2074c609058611cc8e58645221d025e06680cb012e2aac30d84a0818b0ce41b3409789f20314066847d155501c627c85ff0c022aac83c84a080cf030c0df8737058a15f45da40478aba156c5cc8047164101765c88be0808f156c2ae8067185a1a14859802d012e2a142ac85070a1e13bc27c82f707921e243c8878d0f4e1c7438487d309423104555805d019a11cc077847502a604dc023856d0c4a1a0426d84ed20fd01762ae855b00ce30b404b82f7094231045558685216600b428383c90f121e9c28780e908ea04842ad855d0d0a42cc0338c2d012e0c240748071150a047427785590a1e00b428383c90f121e9c17b84a118822aac23984a90f661c9c3d7878b0de2155c2888513027612c425986eb21f21f3460d805d0ca227542f1857a894313ec5db4071805a141c1e487890a22144c02286eb00de01c487c8c831711019e2ad855d0d0a42cc0168a850ab2141c28785110a2613bc27d84991606124424183c920fe2aac3c480cd0f4e11cc23a84ad095e43e464180670242047425487b30e4e0114375806f0941019e2ae855b09062aac248907f0a1e126458180cd0d0a42cc016850707921e243d38475095e11cc3c887090e3a2a142ac84ef01de1354023856d1259011e03380650356011c022907509511a164bb83e30ab61574342849518591a1604b855b06122f8204bc55b0aba025c8598b990d0a25de24b8b148d0b00a434247b1819a11cc07984750c4e18a408886510cce4512342c55b0aba025c8598481155615742ad809721660f8c5f08685185a141c3ba848f20fd1dd60b0868f15e91a1604b849521650cde11a90c2840f08ac0e84097964200dc2ad855d15260d4454285590a0e143c28885130aaa13bc27d8685185a0f243c487910f4e1c7410390ff216a010c5cc833716b231041898aab019a11d423990f101ea1bac09b81110952048450a809720e9081e59080370a0e2a4c2ad855d0d0a30b41e487910e8a1e2406183510ab2143c2aa8b6712ee2e6419b8bab0c220c4c16e8a11002e15b410381d1046a2ca219bc03707921e243d380c3019643c4161811d066e1dd424187b1155612a42394977865e0ce45d580cb05851a16590803718422ca42ad855d152615642ab85070a1e155488586510ada1a145b390b507ca42740218b99016e0802342c03707921e343e9862922160d4454284ef09f643fc11a86850f9a1dcc6148bab06660c3c19c8976985300dc1e487890186032c16191b521e11a1627d90ff0d0a2f82542c4fb150a43fc5404c218a0e143c88583c90ada44ea5f6d1eb03a12f2e3808716976f2eac87f8b58952715742ad8b5d152631045cc8b2100522aac0668bb6955713ec5b890ff1841285627d8a150922135483f4a938aba156c5ae846d16062a4c5e5802915552f2e2368b030ab615745ae8a931756032c5cc8bb78246156c2ae85070a1e2acc07990b30e3612543f887c918592a4e2ae850709f643fc5ac8a9307c6032c09190f121652e6627d8aab21fe2a4a236c0e708d92e4627d90ff16c12d7627d8bcb21fe2d7249ec9b91376135449e4ae389f62b8a5bbc7690dfd2d56293851b0b7d2ca627d8b28969b126458a428185022b7a21dc53b044a10ea567d17b0aed15d63138acf0ae911b6249846c964311b4563c31909262b1a58dc1bd0a6a2dda236c6cb0d8611b43568b1508da2c6c24c8b2118c2315c3488bf896432c84345868f17e92c8662a868d17d92c6e2368319096a1b4c36185f316422c6c62a85e514c12c8627c8a5696372c6c2f28af69637134453d4b1586322b1a236c31908da2bc458a841115be2ba61f38ae8962b306c57249db89a229da236c31918362b942058af086332c5460d831908da2c6c24789da96370c64236842f1635276e2168b1088db0c64249846c912702a423444a1972243fc5aa446d892e128218cc4b516420c6429c849718290c6625a8b15164211b45a68c85189a320c5cc89d509f213ec1ff857d0a32125c60a803311260ef40de83190e6e0984304919b176d275e14982b693ab13ec2ae855b167920ee00e810686330ef482f873721a218242ff8371176e0c64630480180922002236cb15183612d458b873d0de2089429d8b1508da2c0c6178b2088db1b4c36185f3096a124c23644a1885a10bc605446d990607241468b170e7609d401881b909f213ec642840107fe01a400a857d0a4242d425085e513ae276c4ea883b085e312c2368c2289431d1429d81b918aa3134614842b077a156c60a8735094217fc630508181ae041a58bc0310a7609d411281ce962b2c542498b16a0f71574024821f03ed309e29d907a967b30a487f8b7c965315742ad8b19965243fc59e4b17962e2c6420a8b1096330f9c2078b18962b42046134b0389f615742ad8b0321fe2c52840c497210210ac86a50f989f615742ad8b6b21fe30723d2c7a5086d11b623683d10dd5435620c8c00a16f0c6c8aa50b389f615742ad8bfd96ca43fc5fe4c2d89f62e0487f8c2ca163035c16f5081986a125c20a8c0aa0ff13ec2ae855b18b32dd487f8c229873012455c4c2b8b1a16e2613cb1b08322c5a607c4ad16590c6630880d706320b7a5a0c54716812bd62ff892920e112d625a8c0f184e30e420a8af4896b30ac57a840f084e12d23d5c7ab0de9)) (q (ReplayFast.packedGroup 6 0x363a59ecb3d1d16106c6a14b3d885a104c6a34b15962a3e52594d1ff05b92b8657080f49633062c0cb80ba962f3fcc80484151ba52c566cd84151f552c0e0168af5809241ec5bb806295d706d40ba4ae38222450a569c60101960b12566cacd04f609e46a84acd9a8209f47434abd836a02ea559c0cb02b523de02487890f221e2c3b487090de223da555d17914cd2a761c5838d00fa096a549c03117512a3e29c8ab28eb30eec3ac4a8583624582406c6c9233d049e0d881268a5b14b440647c98a6e1f22540c309151d29fe29e8b4e94cf14d45e04a1588aa47624eac6dd236525ee0d691c68e570e5c39544a5835a1292103c53b040d24ce29c9114925b0ecc5e648ff805e2e7a416c27123f512de04d915a827b04f425b450189e214023f7c6e30ffd15e608c85788f9b00ac61347bb843e2d2a3d9c5d511fd1ec601c8b3e8eeb0e748e84705835a4182342c3b70fdd119605084648ca311848b6462789f24142026c04d16f1189641682a1106908868de8221045e329a19ac6430669181e28187a1087118160a384c88af71b3c364861d21e515e60fd834c8adb08b48de4513836a027c0d245118aba07da284c50905e60c2c79b45099c8e0bd46ff44ef89de0bd41798e3289df37f41858f28897b12f47a3830b1c0112f617a82f31c9d12ce7e682f51e3112be27d80a10349129626a91008943175c298445780fe12f420243d58d821b2435343a9835a05a21b5c1ad02d509fe37191ae84d730f46418b9c82b7180416140e98dc606c48b491c4818b0c4c16e4035969a125406280e9167214ec2418c07019a00d456f827f17b904ee308863881df00d483581d081d3125459080e9018a120c026805d180e0334553802901de2f1c0918b730e0a1c6407982fb17b903be590831d046a2b7c073819303362f740ba815d12660bbc1b58339174d03a6062849504622a9a062c15b018a03a41198539164200dc06680ee81d303140ad8539164200dc06680e901df0f243c8871d15462a2417d83a881d300b402e853904d503160ad80ef09322c5406680e90416013409d8313018904ee01b853907921e4438e820b044a04ec18e836e82772b2459a813b075103be07780e981d200e429c83c90f221d141ea8b1715110f5607480390a7201741e487910e8a011c3c586f10aee073c02582b1040103a602e8539009a03a45648ad316420c7411a803715120f243c487910f161bb438486f1094103a602e84a5153a011c29c8319005e0f243c586f10af215dc37087910e121e24376861f00960f4c22b83d5040217248d7809509221fec0748785083210da252c05d008e14e418c802f07921e2c37885790aee1b843c887090f121e9c376815b019a187c27784af14fe2a4402583d3157a0f5410085c9023a048425291af012a1fd43fe87270e7212cc3028474895f017429c8319005e0f243c586f10f221c243c486ed009a0c7411a84a1092210ac55c44a1808e15e42bb86e101ce187c0c9819b00962af422b83d5024246bc3fd84910f8e05dc282893901d625ea0adc05d0a72120c30f804715d60c6401783c90f121e443c586ed0e121bc40ad84a10af215dc3708ab500962af41ea91c5235e1eb43fa44a1890608c455a415b863200bc02e853907921e44384815b04662ad20adc02f16e62ad20abc6e321d104ee09d8b2f060a2e8a09dc2f305de2cd2077c2311539013602683191599013609d8b6501de14e41e4878d0fa61e4438e804d16e2055c5ba84911702056c1848b6082b717fc3dd415782762d942088b6b18362df42178acc82770f9c2478b7516da102c5b58acd1836109c5be404d809a12045b2404d80ba0ee429c80ef07921e343e987910e3a1e2406184f9078a41e45ac81bf08d604ec54084ef08fe120c5ba8b8105ee1804026413b89f203340658b71184a2d62077c037164103a65e98ab900e300a45b9405d80ba14dc61685390a1101765cc8b21005201740388c2d091e120455583e318462f8404bc3090ee901c624a805d80ba13ec87f813b012e01c4289409798362b8c20a8b6a80e304ec1db8b990fde1e2c37880471781017609d83b717321fbc3c687d30f221e245908097005201746168071184611fc55580e9094203bc2b690f081df2d9c5cc84af0a222c840918b5d046a0c3c06240e9876e1fbc3c487a701860bdc55990f1023a03a2038cc2d0e3a030c09d83b7012e039c54284ef09f2133c25183c508d641e403884a1037e0bdc026c787221643c431482c302ae056c02684e114cd01765b3813b076e2e643f787910e3a1e242578511164200a4023854f09062aac2488c2300ba048c5ae8235063a07a400880ef06d60ce425040ef8f4e13e427d81bf0c12303c39b8c1d0afa101a02ec09701de058402e456d86120172288c4fb163112be2888c2d173200ac29d84af040e0c2c59044af895e2aac2888c2d0bfe0ef45cc802b045614ec542804709de1cec3a187410e7a1e9c38d878f0fa61bc43f785770af204ec2f0864d092e2c5418587b08a2713ec59e4511969a2e642578aab077a00ac29d849502761fbc3c88745040e0c1402e4509892a04ea283d0b9215512be2578483185912be27c83c520f212842578b9904562dfc3a087d305ea00ac04b85090e7a1bc439d80c30c0214ec542804709de189c3148b690ca219348da86070ee6) (ReplayFast.packedGroup 6 0x37943e087e10dca168426e8e950ca61a6257ac4cd13951c96087872520c22bd45be461b838e0f1430d8530a2c7459483044a785960d2a08ac645022a1b2436787af0ee6129a801c62b0d551ad60d890e920061f0a32fc2d30719129e253918308d60aec30e465b8cbe1ad432d42218ada08828b0c3ed13e1456e46882a313e5454e36f9152a2970e848a550f98dc606cc4fc84dd230e43e28a9c4dd09f9452e26e86e30c4613f48a2c7c30f821fdc3f086590d6e435a89dc07904b544be4e689c7139606c487487a1096d449e09e9119a2c612da743c1b1021e0ea20b6ce87017e05b2887d17723c120ce3118832a20b0d844bc50fd844a083465c4e918dbe450a077c0cd01dd3a1e0b684671d0d2b3e36d84dd0362462435b8bd490671b6c21cc4dd03622fda1abc231042e088c72b416d86ae2344743835702da0a842ea8533116207747488e870baa232c454809b0b8621a40d888d521d21efc3ce843882db0d5c74385d5113223440b68533889a232a0b6c8d110d206c42ea86c9119622a429988d702da43a446a416d8f7e1f043ce909f22b212dc1f588cf09d221ec046839f01d6137c0b645338dbe137428187c10fc243e446a43579d0e0a842ea83570a660a8c48889f313da279c22a81dd13ee1b8c120823b06ca07b483089e88a670d5c15089d11d0e27344d580931366116c0ee8e910baa271c0d990e90f7e1e742e1843988720f3c2a585ef07d10d5e29983570a66274231fc1470b3f139c26545339d0e175429990fd0546116c4e645339d0e175436485c30a660a8c48889f313da06bc62690e90dc628544a587c107d60fb43f089f121f213a44fc45339d0e0a8410585d50bba14cc36485c3139a24340d9836121d21f0c3df87c10fee1e743f0859f13a626ac04989c7086e12dc1f589cb09d22504044910489d313a4893459f8dc6188c88686590cbe20cc41b859f0c7a18fc567510d8dc6188c26e86590d6e1a4a885caad0cb1441626f82aca1fb116c22889fa915b03ac45650f98dc60e842d2862309ba1a62626c3610dc63132874c6e30a09422626e918721ad0ea688c84fe825302bc09442ad81d60d84371908917f90a8615683a911320a8445443a9910e0ab61d482ad054e26aa1d4c96d054625c2094c0eb07461c1427087c30f821c8c84f8129030a0ea286ec4cb21ab11fc26648ad874622b2869c1a90db613845fbd17717ed42e6371862321714346852906aa173138438283a3237d400e08787230fee04bc1188b7c9cd301848014af595ea2ff2626c39f02cb06c428287c1213e03ac5fe8a85030a02bc0b247fb836206bc4454509a14a440225ec4bd189a1fec753416f8a123a746f182f71cc903b60b780ec8ff70bdc1858e688e4b043c3709003236217ac39287fb16f91aee1d786450d76472a83ed07d025d42d61b2832ca16706c474a423986ca08e284ec2c7218942260c28804a0ff137c8355079858e43140ca834ea0eb043c19a506b835a0e6486950678dc641860d887ca9bcb1b942824c4d897a3792277c4ef1899414649182a512211cb639682e4a013012c7bccbc105c93b661c081a49d33190c1ad865c9d2b1b943f185049d230f2c31b85529d0f2d9c28c85170bb6398e23180be9c8b40f46c58d810826360a700c02b0f9a012c8414dfd8e0e018a6efc6e3025e419c32c472d8faa1da43964baf8a32145c2ed4acb95961cea5cfc2e7173d2e3e36486c10d592d9e1738b43973e273a388c71101711cb62af8bae8caf40146e784151fdd06063c28b6682df07245c78c9505e6335a0b6c16d030205ba0c1c6230dba1cb439787f71012435c34c86b70cad04c636486c1168504b609881830259364e0c2816893ab1384382909913a92d763b98334915b138438290a502dd195e2f2865685672d7415989ce90cf364c456886506aa219a456c35b06c222b26c9c8c314220d4c43642e785ce0ac415288a89a3b2d941528b4f12220d844f34ca9a0863dec2f28f78990b0d8c4914c6198c2338c10c8caa98c308c410b8eb8989b3a546ef82f71cc52dce7488d51082a3a625aecb7321fa0ac4443478596ba1e1247eca59089a29023c2cc4d13251bce02b82048d63325c10c8ca6827f157483d86b10aed03b65c78ca880eb188c47e850480b7188c36d809509ee06bc32c87fb0fea1c943c2818923ca1ce4095812f086e032403a866701d603b402d813f0de530be0d88c2e85cf0b9c4694c2f8c86043c3718c2e989b0a844fa4b7396e643f44464c2f8a0a1f0c616c7230ee61fdc6164af580522bd2616c33502560bdc32c4c278dfe018a611cc230bd6179c7264c239c8a17947214c218db6188c32c4c1d8c86043c84347938dc606c4282474d8e9a1e4c8444c0f81d62ff688c850497c315742bb4bd381ae0b725e6c19d01752f0686e8062976f19ac8484bb581d6475a5d5c46301812ea607581a9225d2e7e4d582ab11312e661188cba972327445bfc9b306c2243221ec43d0e9d2df6321865c96f31b2436086a913a52dd60a884cc96e70ab44c942b391320acc4b64b71922e14125b6c14507192dae76c82171a392da64e785a113a52d9e5b389ce8fc71f142f6c7e30bd92d9e4b682a913552d9652f8a0f06c2248a5b0ca6114be188c5074b5d854a0abc4b84b5994be2d3e15289f6969b26cc5a5c9c5072e274a59fcd930826)))) (q (q (q (ReplayFast.packedGroup 6 0x45490082a3048a23422d1c08d1acd09160b6811505462064173881b21e6175446586cf0daa1b4c33786c11eda22c431684a7118a168c12290c710f62df487d85ef0a66233c1ff83ed1df9431e0d885d50a66137c04690d121d13db62ea88cb0d9e1b54369866f0d923db443d917709d6460c1ff88cf216717bc8e64f6d86c21a663718698976f13c45db84a4975702845d54b9f8c461b8c8de4b4f89aa04dc403497b89c21b8c0ab827d23251c9626f90c68a13043c32181b10c4630bc05b8dde87ab1384284897a87a304542ee83d102da0f548fc8d1c87ab04541528725129627dc4f981b10bba0f440b684eb230e0f5422c861f1bca1f0c3fb827f13dd1c9608a82a513ee27cc1e885dd02da1c948fc89e68e4b1b8434cc39f0bdb03ac8e843d1822a0f445a745a38b2209621e8c16d0bba16e45cf8115054a1b242e189f313f206c41e88d1d06b627a422c86990bda0e6c4a5921113d50f462ee87850b460ac415282af08b2137439290b3229627a42b789e706ca3dec7c08ce508c6123c1f289ed1eca27bc7b683d10401411e3e08185213e059a6b7c6690cce28bc8b98a508bb306a42ec49d5a08e35ba2f6c5a30dca0e9438289d50f8a194c2f64725836243a43e187f70dca1c925b6c2cf16d945de2739176a3670b3c30e4c2d821e190c6164a6fa1d21904537516d826e1e92897c6a50b7d435e0d984550a09400e29185270bb52dfe35b87e121ad20d627b813d0cd646ca253c5d10d920b3c8014115921a274408a89cc83e3139484d4115822a07c425348318d921b04355462789d61ab20f8c1f102da26ac4e788351072175487989c722da189c8974115894e07c40b68b7f1062482408a51fd889a12da8b9c2cf22e5045637181b1139e250408a87c309be4402418c1f102da1b3c41886c90d9e26ac4e7883921e618b4165861d22db17544e38477225f11348974b7f83e22dfc8b689cf136626f42ea8c2f23b311344e3516d96fe1b8c0f8816d0d92273c41a8839136625042e890f301d645b48e8c4df1b2545b61ca916d1389472e0a28174906320c48fd83650c49129e25381f102da273c2e884b0a3170d2c1a48119040945b61698a9c8963119c2584b79828a2de2801cb7907162d760a6825a95eb1b7c07591fc955b2d7438945d981d62ab2258c5bf0be9129e44c89d1121a400c4e682a103e2273c2ea89c708aa129c65489bc894f24344e681b103e2273c2ea89c708aa43a43df86e30b8628541f5809509e205b436486cf23f617645bf89ab10720ec487984a70212065437d89c901d211ac2588af48bb324344e681f1139e17544e3845502da176436791fb036243a43e187f70d9220e44d990f305962724074827f08d645b2801d0031131458e311827ea007273437181b106a207c40b689cf0baa271c22a90e90f86400c08ac835107226f487981151391400e1a882a106ca26cc2ecc9cd0bb225040f889cf02da1b243608835107243cc8b189d309d6400a8b1c1f1139e06c42ea89c708aa445e87487c30fee1b8c90245d983e2273c2ea86e3036203ac4e384550bb22722654c6e322c52de62e886c9071a0e3c0e382cf04b6008487947cb8db61f2a0f8c1f112192b4632091e48f9706b48df46658a52176a310d117220107c64e886e10bba18840b686c90b86273427881b10cca11648c390e90f7e07c45688b7f242227144e4864123ca274c3168b7883e327444e681b10bba0604332845921d21f043f087c30fee05b45cf86210a46149c2ed918703e226f48c189d30f9626cc1b284631951460e36486c109d620de31586a68f971684886466593a217745cf86210a46149c2ed80a10d921b3c332835115a22dfc165834b13920634317861d08d6460c0744665928227440f889bd239647444e84621a3b2274490489bd139a07c632186e10bba05b436486c1036207c44e9845921d21f0c3fb86590c3e462a0f8c1b109e2190c08783af0dc2170c22c90e9185e2ff43e587c30f7e06ec3b987f723ca1ce419a89ab0cb2198c33280cb03e2188441b876ca3fb13846c945b98b0e16e28ecd1d913a217740b689cd241a47f43649211138a27340d886e108b214143df84f10b86479432089c8a4230514907c2c7071948360d889d10dc247642ee84590a0a1f0c3fb816d0d921b045bf920d09d6272413f861f230e1a9a906c9b313a21b844e992058c4646bc4e451d9928206a44e885dd02da27348e8883923b247f64e991f98c6a471a8ecc6cf0bba06041b291fb09e21b840b686d50d921b4c36085c309c244043df877923b20d241a589c921ca0654320853123ca16441c889c4a39747e44e98635239547ee0e181c7069147e62ee818106ca06a43708b9f0d9e138488087bf0ef247648f7c34b179b06345e651d985760b1c3ba89c4a3a325040d486e116fe26cc07591d10c3e2adc4e451d18dc225040d48b7f136646fc4e991cb8bba05b48e3c6c90d82462a8dfc3a3237d364e0d491010f861f04391909f1b2604aa8dfc4e10c4646f68a29100a3671edc3e851a98daa1b4c0b880ff23a606928cfc02b21061f328c5c6a9230f161c2dd45d982222ff2250c5d909412e7e2ee8b9ea307112c060517b874625028bbc4770c0904563fb81150c3e46ba607c31d0d510d4e08781b106a6303a8b6c61f0c3945a61f280be96fb1b2436086a88d33) (ReplayFast.packedGroup 6 0xb4c826522b859618723f7c5eb0fdd20de36486c1106d48a60bd849302e9489e07c8174a44b3df470583091ea1488e04d829ea43f1b6c52e5193882210ac6dc423983aa08e215bc04f056d443e270910ea2ff0b1c59d50f78a9216da84cc1d505213a5636a86d323661a6487b4baf9eae17947aa4655a39623e449390f90c46138432a86b723111a6603e91b28bcf179c80d46658cca1a6205ec3c1243d006e00d80bd0bde02fa5bac95d145e0e7452e4a3792ce25744edc4d914a11a664b48a7c8ccb25a44ed40bd817a02fa326cf3705da3a722f6ce811e1e0bd47da43d18d921b04272892e817b006c2c3859b022a1b24367844b08c6400c5d785db0b6e158c1e8823b06a207541438b19179a0e3c82682bb101e42c416f801d12f6133457583e7017a486c2f640bd8b86199437080bd124228344ae8a2f072a2dd205ec6e10d921b042e191cb1d2a14148c987bf0c3e19343ce86ab099e1a648bf8a37017a0c248eb4a378dc24262332ca5b124a28dc33291cb0dca061c5fe51938dc2472c28287c30f7e1fdc3ce91af0d3145fe5028a0b129a2ede1d68bb68bdb17b490c8a5e8bdb283c491895f0bda296200dc01b017d434e1f4856107bd38b619c823a9b271054716401b88c6204400d83d10bb616441478114946f284449280eb12c10f2e3b487ba80372044231852520060f9400d81150d9e0da41e581c103ae08d48bf8bcd209a28dc1474b75817a25744f98a3f14a229240d483b109ee026c5ba40bda39643a43e187bf0fee1de43ce80bd21a61a644f38a05141619041d88bb6947b137c6c94a37a2ce464c8d943cb9022118c08a86d50d921b4c3608a3c817b472c87487bf0f3a1a648eb827f01d60bdc869401b9022045436a86c90da61b040ea916d047600548728057146e02f41f486c10daa1b4c36490e5022a0a2c1e5801a946f04542318a368ccb24944b08a33149a295452181a90cca0eb427a811107da113c3d252218c220b728ded1bd141d487e1e18525241b0284221401b838616448d9920d0bb60b1c167801b0941486e5078a31072a257a90cc6e314b14266488891d1236246448f83b12131485e04f8058a41b1b241c691b2a10b00ac842520ba416248a902c02b2106072a8fcc055094d259626f84d112c9474606586eaa39706b40d888f8a39315e48dc4ad189ea2b428e3cf4f1eae104c7a551bd94c20e8c4af51b38b22097a8c9c01d05bd364e3728d92a30729640d88922a2ff027c08c80588033006400a800f03f6414c02c516d83aa08ec1208365094d45861778f06a29729844af839d146143ee7ac8e0505ee3c0a87cc91511f20e8c49350d392aa424c4ad50d18d921b0431586a8a18f15e429650b3a09241fc851c57922fd42663208834a0ff210442f8361104d41ae49081a912b941361b48235069d34760e281c105192eae36486c109ca1ab2523c28f071a097a51ec23b21ca28de2ed85910515055e5068a0b02ae2532332c137026a28da292c5250cc9129e36a86c90da61b04253497b8b1e100a47ec6112181222624886ac8d3327bc51e84b7148d19be22d844d1111169603e81a4894f439410443d18ac608fa122c7bf0a01045608a8245209a4142122c699209a129c1e8816d0d921b0452f885910b619bc12291c70c5a461c25090a30d5a290452984cf07da296447e91590dc606c43d09100848b091433781b5209a04541e8869914be298436d8103239628c41cd8a59036213742d289ed21324782337d04d094e0f4434c8a5f02da257c33791f914c119be08a86cf14b21b8c0d4885b10b205b436483a509c219bc8808a310f861f043d7879b0fc225ec5298151175613341f5808d0b4a434c218861f11fa46cc2504bab88d647145254b61832a0d2a34ccb61209a04541e8824502da1a6452f8d1d09d629640d881b50d921b045d5918711fa1a9c874861f0f861fdc13f8a4a8d33413408a83d114be283c68e895f0d3229625b0d04d022a0f445308a5f141e34745b083a1159e2962826c2451edb119c05f4efd90ae11344254c4d892211fc2bd4b7983620d845cf4b7587da04448b649f1878a0f0c4278b751091189e36486c10c4d27b636d84dd2201129e1e884a713e912c622684fe894f27dc25884a7129627cc0b6883f107a43cc2ea89ed0ba21b24275917723060ffc85989f0894f04540b689f3011a20fc41e90f30baa27b40d4844d09be43a415687c113ce427c253906b13d512c62e8824502da12c2122c115048a0f52337c4e1239219bc3bf827d0e5e41aa1eac86905462442122c24507a919be1d291c909d341348f043d5822a480433782a311a205b408a82a310320b9c40d90f30ba2175436481b111ae232c2df853321d21efc3ce84b722b2233c1f583d522ee21ea1eac5a509ba1b6c1d2808d09d20f52337c8a913e6045490082e70baa27b422a866f21f2279a337c5c3022a0b9c2ea89ed13f21b6c86b87c10fc2427c50a81af07d6045417385d513da27e436d85d102da1b242df84dd0b4a022c1f689f10cde252c5bc89eb07364782337c5a5074a05ac274c13321aa372a122c11502da1b242e182e70baa4804122866f13da20f441f90f322b61b8c86b8a150f82427c62689e7094e27ac1f5808b07da27c4274907f1295313637185c30baa27b450a83eb08aa1b24626894b09d24582337c8a9048b)) (q (ReplayFast.packedGroup 6 0x4cc4908a5d075e1b242e181af021e27cc5288a3f1ade13cc595435383aa1b8c8e5845b06a646ac28187bf0f3a246c41389110a6212dc8b9891e86a743a483087bf0f3a210c50e91730a61056e00d88d106a6059c08a82e3026e175400d91cb10d21b8c2ee82610416235c461887b11520ae446588c5101613841d8875d013604d433487bf100e030c8c487790ffe042c0ad877486a7059c08a81d5026e175400d832911a214cc92c432986ca48e20b3c13714b649144b08a6302ce0ca422d8704865344c4519416794b6258453184e110ba217c08a81d50ba6174436482910bde16c422d8531011245cc2768dbe826f04dc0b386c90d8213ac355849902f9059e00d8115026e0a0c0b3893121c60ca491b835324622d94311850924ae2b3a284c01b022a04dc141816706a648c48718931065248dc5b286230dc606bc284817d01ce18da284c01b022a04dc141816706a648c48718931065248dc5b28509246a1b240a2838d05a646840e286230dc606bc81784cf22021f0c3e087f70fc2308435b86930b360a440ec84a108b611a43a7848f1b850d4e00d8115026e24c4141816721c60ca41a981d50e430a242ecd0990b0e097c00a916d02290d4e08a813703aa006c141893102ce06bc364814524220e3491a920b0576043c8309075016e4642194c6e3035e117c91b90e90f861fdc194923106c2188c9274329835e117c87487bf05561b8c27886c90b8607548309235242227ac8f286412459059e00d90e3026e0ca400d8167247e0a0c0d886c1126248cc36484eb02fa1aac073861f156e2332194c01b1262059c91f90e3116249341414167822a006c141893102ce438a0c1c10302f9059e0ea81670d9e0d94928416791a648d422c906082cb44c44054137830604541a9801b205e0ca42ec82830e4224c4918923d01d621641b0902f21c648640968a53026e116c0b241379006486a096c1af09aa04dc25287c30f821c8c84f812d015e059a390c01b0506060c08a8353205e0ca42ec9231247a24c41b090e308be4922194c01b0506060c4988353065248c43979237237a1c8491e472f850624c49188361035e1b8491b923d0c4603ac31bcab724590ca61b29239065248dc8a5923d1462006c49881af0db627d431b877f0e5e138c09a91de90171b6c40a4329a46e48f400d89310dc206bc1b29239055627ac2e1832909c604d41ce81690e522b449174329822a0d9491c89eb003640bc07383290efe138c3978135073a477a0c1c1830036234a0c1c01b06a60a0c0c18115205e176491f887b116203ac4058a3d21c5202e14188b1247e21ec1ca88c501d624c408a90e3103221ec9369233205e200c46784a50f861c8c09581111199200e3648bab09ca2f7c0a885b51016426c250874e8bb31b3c0ea8365052247ec2c385b524bd060e00d828312620d4c46b85d9247e22c40c1887f237a1c8643390e28307188c936923310f603ac1d19141030605a40c2812b22162dfc39045d98036234c00d887b00360d9491c88c5118649b44989233026a22a42ec86370efe1cbc8a081688c6f04d433483ad0b861b3c3ba914905760a541a5922f021213d432090868bb3045400d893103aa0d9491c92331186231481780e706521de440185d9051a166c8a091e08bb3006c46189312466090c2ec43298d9e0d948fd81d50eea452415d824306920ca414681fd0c6e18bc2c38530918721ec1ce88c490cf0d8457a47ff8ee21de48da8293229117662d0887b118a4504274c4e922910d4e08a87ff03aa412400d90e300360a0c2ec8353022a1ffc0ea801b246a48c422d8c2e8bb3006c49843538036438c00d81150ffe07544338353050648d44588643021e30bc46985eb0bb10d4e08a87ff03aa006c508891311de23ac461835311011ffe00d893121c60a0c91a86e320c21ffc2f5845b11a548d691a88bea4f70e541cb8962a4cb29144fc845124c949e61cb8a32a4ef0b94838871d0fb927ee04a809313f549d62718a5ca4e703ac55b8a48a283138c43d4a6988a229a23ffd1410ffd49c61828e46a4df0da4120525f83aa0d9411c81fd0a620b2c92f526d835221ea3fac7f5184149ae2c385b6945b199c5165269924e0d845095267929a44c45025265948a12dc52b5263942628148f286411411287e4fc89e7072e27aa50ec9e9143a12dc50f52618dc6252c4fc91bf13cd497e3178324a4bb188c1cb8acea4b722a446584b7119d49664349061117d495e1cb8a30a4ab16d4298525383aa0902928c57922d9493e8d7922ca49b06c437188d311ae188c4f685a109ba2f543e086b724971f84349524981d606c43718bfd022248b2830c6e322824182923d0d121e5411e0d886df09ba27dc52185030f7e1e7425b863f14a929360d884ff208e0ea2512c4b70f42140a322c3b10e7228943228a4c8e231c44281524580362352921c3610505490686d8a3094df1b8c537523f916223541b08868a46b48d4511523d92be48ee155894aa4731b243678b61858e2d841c6523794c20aac4fc5235855627a21a9c6e514f20d4a919c6e111a548c650782ab13cd216642c82ab10791766370887b1162176432e522fa45a2332871d0e311a148b64f782ab1495438e9168a58926323548718a5e922724c448982ab10d90a0e491828310d148b615589f2a09b0da436791b320a6) (ReplayFast.packedGroup 6 0x14c41d8845102520ca450641298d9207545b6872081270d4c0d78115026e02e42d9859b01561754130820b0d92170c22d823902521b8c87487c30f7e1f043fb879d0fc20a7c14682ad0126281c4f38a15096e0fac31f8a0a81270d84049429fa0fe21848868840847304541a98137015602e422d85b103aa0a240b3823920c217643648b6d2422210c8794239822a04dc05c85d501560754144824302ce0d4c22d84f1035e16c42d985d30ba21b242e1885f14c627f44fb85310dbe13745b6850314661efc334875b053e07b411c864486a7006c43481370156175400d86c911a222a446588d5036214cc87487bf0f3a496c8ac83eb16c611ac07488cc851b045409b85b10156174c2e886c9028a46841c68167050e14c4169926e817302ac31380b882b712dc3d084b08173045484c8137003602e40ad8869124e249448a8919072e19a489686db122a24840d9908882b704dc89681152132056c094828d141a297409b80b90baa170c517885110aa28fc1d6832980b62922146c15b08b6045484c815b02521b8c27881af0172170c87487bf051a0d84931428d822a02ac84c80b902b604a40d790e90f7e1e7409b85d504c2082c2e1828d055a024e0d790e90f861fdc610863d0c46196c3718c2d0f821f843df875b09ba44345678a1f072e024c5148845108e181c1a98a14855b1b8c36485c324ca29140a38a1507d6167a146c115213202e40ad8129035e43a43df86e309e2170c9314129835e02ac09b85d50d92170c52d845b14c6290c4fe81290dbe13741f5918d0a05056e05c81152132006c91f88d51162235c468925d118902e608a80ab2132347409b85d50ba6174436486cf028a4684127838d02b60a443a7813b03ae02e44938925104e24543118655216636347ba841b1f0d02e609b912d0d92045409b85d5015642648d0874f017204a42e885d302b605141c6861b16c604ec68e828d06c20ab442b8a3f14a2297432a83ed0c463dd2156c361035e1b2405581370baa04548d0874f0ba2174c0ad8145071a186c5b190991a3a43a461787c30f7e1fdc3ce9265143a188c331827f10990a3608a90991a3a0ca2094ca5b08b6411c53140b9826e44b400d81370baa045405586c923421d3c2e885d302b605141c6861b16c6235446881b121d21efc3ce925a8157045409481370156209c05c412d81121c9205cc5b30d2902ae09b8115025216cc2fa844b213234742ea85d30ba2170c36786fb025a1a4c05c80ab105225744ab86e3142a0fac1f6895b051a14c42728836851b1b240ec828d0d32139426540ab86c203ac1568a2f147e0e5427b80ab02222922156c0eb06c206bc36486c10dc62a1405786ad099e0ab205cca0d129a1b8c0d780b9140e279c5028095076204d404484df100e047c38840b9835e43a43e285c10f82427c3df8a0713ce281404a83b1026a022426f80b906d51a4e0d78a5b12c227f450884f101d6022426f869306a241245198135072a20141b586b322fa1ca2349c4df011203ac526412d8df604dc08a81290b6617d42258d1d0d920dc40ad86fd0d264344879882906c203ac42b89f10dc604b2349c115026e04a42d9815b1a3a174c2e8885f0d251bf608a81370b66426468e8a1106532834420866306511bee09b8115025216cc2fa844b2132177400d8261041648fc93688d5116221ec07588d105721b8c5fe8a850ec2137c526810d004e37f234ac15b1a3a491a349d0d10a61198e09b85d30ba204543678291051e19540eb81d9049e428a32ac1370ba6174408a8291051e075c0ec824f209a14c2284d0cb1b0a02bc66f4167838a0704144415b83b216c4148415791ae0e8c458405b86c21904088805a825304a4490801b02b605940948a5b243e283452e8623035e0d84939895c8253045400d81370baa056c0b282610416170c8e581290dc6055c493891b11f224544888825104243e404a845509c2188c85c872b0e0a181c3e187bf0f821fdc3ad879d0fc210dc34a866302ce0d5432a83538b02156c29a87350eb21bf414f81f9809e07e20b3c27f1239055e00d81370baa056c0b281290dc6059c0ab8957129a435c1b086230f861fdc8d7895882af04dc2ea815b0d92006c0b285c30252059c37191cb1016055c1b08a0724ce28541f583ed1416054486e41578b86006c09b85d502b61b240b281292396059c40587c50b821f0484f87bf09c21b8c93091bf0762024c5038455142a0fac05c808923be055c09990dc817313c404480b9149a055408e86fa86530da46548a0282cf1b8c8e59269142629144b1845501d62ff40888a4e8253472c508892512c2298c8ce812911590596468923f10f6235c46a87cb1161056e0b2892102b6059452e81370baa27ec0b3921f022a0ca42e186cf035e28bc4ae8a3f075a0e7409a866909ee3074510836522fa1ca493a91de82cb045409b816702b60ca42ea8165124e246c47c891908aa45320b2c1670dc6045409b815b06520d4c08a8137239605940ea85d50b8614241b282408c6f0224388450987621b8c278850912aa25444ab86690c86424486b450990161efc28487ff145211548304509a262286a0b2c94b02ca27aa1a9c5d5148a28d44b1809508aa0eb409a8127149d0ca60ea85d50ba61744364832905220a242d881c506a6487c42b8a210a62190c8b982cf071a))) (q (q (ReplayFast.packedGroup 6 0x11c578844b0da6068c361819309f213ec2fc80c10bd608c405b88db103a207c03188e50dfe1c2437587dd07e2299c5b68c3495e3310c1f38c0b164200dc25a80470a720edc1e48789176200d462b8b0315e230d46418c1b172a2c6c62a4bb187ce302c27c84fb176201a42008c3515e310545784bd5850e042a5d8c3e718162c8401b8ae7076e06ec61c86ea96ff06f403586ea8e5706ec3954b71815e211a5b6cc1b18a92d7627d804900963162599c54517da1a9a573c0cd01962b9a581c6010bfe2b9e5d88c4118952b2e22c85a68feb1b7c5fb47718bfe11d2286c54b2425092e286905f04950af656581ce82530d5415e86430cd21fd43b8877902512b460da817a8c1f43cc2fc414b829e052a1fbc6750a620fdc265460d8c1a183c3024acf82a219f41c64ab7831a05d2532c3c30a9229920a5c14b004519e60a891348ceb19d433c8530955b17542224a8589ea13c452444718a8611c2540c07f080929fe2c4858b098929962c58530949b14842dd47c986061f223e6c4f709ea13c453244718792429c2ff84f309ea11c209cc7450f9901ce82f8073049a04e437542c38c120b0a51ec2872119091e13c83730526091a514c547166528960138062943f00fc2a89056895337948b784a88b4f1b9428140c98d1a14f42d340c78192031c0658aac943b16ac8994a1b81022dea4fec16d0bf127ee812820893e327c418582f51bf527c66ee82f71cc1185e30a82da8c27185c30986d692cb418c172460b8c1a182c36b492f83aa0cb2489c5ad24a923f669082f71a7923be37385f89187150c3c386011251219e43389928acb159436b48ada46222c2433c9710556221a42ec32d064618441704859831e065c575922701fe474a429c59307fd03de27586ae81e31b2435e85f2806b00d425a400581ee00140784211837208440248b530395211e02585e50a6a08c47bc4845819a032c78e48438a9616da420c08120d246dc011483792ae28a41ce8a44904b24d44cb839d1305208e37286df14c11a4e3498990904314f45404819805e29fa394c24f21cd16462c88728902b1b8c90f4807835e49b2402c31711f9200e37092188fff0c5457347f386b641d2103c02b040d1f8e33a91768f8b19dc5b646f38ad21bca3d2c4f70f491db60df876c8f431b6c5ea47998d4a0cb22e8cdc30ba2107c213840d1b411d863b08799083e109c6c047999b0a10b47af47619ef63d942108d8a8bb310ac20e8d848ba3174420784211fa917466d584091b75170e2088db48ac710846a043d18eb23502085c54d03cd006e7b686c90d82006c08540bd8ac6080a00dc6c90d82006c267892e8037006c3b081c1017e118c5e68b190896166c2e180bd0bb21704349879907a217422ecc1b50bb205ea3ccc2a90c0e15c44fb47618b0e1d8400d45d18ba2297a3b0c0bf08c61ca41ab412792e245644c5401b8d821b2400d810b8c6a1aa200dc6350d921b043b086ab099e042c1438b19071e02fc2318bcd0b0e1e640e0801b0daa1b4c36780bd0bb643941a68127120225fc4b889351326260c4c8898b075e043c37281350136201a3ccc10b00361e841878587017e2f3423186cf06da1ca41a7410b8ec20a4431a810b017e006c3678bcd0b0e118c394834d06b245d436486c1065a1aac07384cf12fe240474389908cc70b1c87546078dca1f8c281410b8ec2042c1484127836a1762085c5870ec20a2405f84630e52112c0b38bcd16321b24360866306260c44355902115d6133c05e87c50bb61554394801b0b861b3c0d3836d20f2097c0348971120224d44c9882f1056260c4c8898b076204d4372809b0c0e201c093810b021a1e623e2c0bb1d2a0b348e983e70081198e5e6801b0d9e198a0e8c53b009607423d0c6c90d82303a3b0c01b03010ea60d883a88eb339ec20a8e7e8e5f43d45c2472b809e422a358c2930df90d5e1ab90fd0d611ca62b185da8e432d042a38039227108762a18ea684370cb419c832a841f086c1078ca7192e087464d420f8e4208a41078cb88e431c84671421b8e5208cc10d82271cad1ca63948e53043e39d2394c22b04223ae2392c56304091c861098caa8e2300b483746fd843e2c0a37dc5ff0c02333a356c6010c511a9e2ff86288d3306b489e469585522442349ca59055227ca331c34f06d904c636486c10d5204c431690f283a300ac84181d08cb700dc83746558246414231ec63d12b918ce0ee86330aa51496904890c817b149423180bc8c8b06b489f463f8f42456231eca2f07322732313c1c103b6008a2ecc17501f246a22e9c45912c917464fa8a4114a629648c19219144917068e5906a8b3f07540ee85ba8667190c19944b189260cb21bdd0eb16ba43121b5c36b083a102c7c5436b9f4e10247c84353827a295215bc55f056d0cd62a4813a855b10547b7429f99ce02bc6c640758dc601d2146c4dd0a0508e63718b7104fd061646188d6826f48dc1d1923c825b1b54369859104be1a6403c81a482530cd40c2837a81c3139435340b9836604b2055d0cf01c21fcc217842b1fa9024e08a80ab026e17542e985d10d9202e42d985b106a6024c49389251236209c36d88231222248429881b308b6137428187bf0f3a12dc8bb891e81270d4c08a8137017216c42d980ab0baa174c2e885c30126296c42b885314ba27cc4288855147e) (ReplayFast.packedGroup 6 0x156c84b4169872a13540b4479fa0820d3a1aec35d06c628423aac1b113d91ace16383228b4f190c3f98ae70cb114a62e68b2a894b492c3e040cf8c12033a232c4151f59114e1f69064878b3cb46be84151e490f0e0cd86d6819f033c1b982c50eaa42aa1e0c14507110efe36f8b4e83f3157c0fc41f38d8e1aa20adc4d1224d0086010815b078211920adc1f310c2056c42784e51735056e77e884b10ae00840f98861107e13441f684b7224e1e7c3ce88490f6e1efc0ad8829028a13ac568415b8fca1acc5524021a05e0efc40d88570b4e06cc41384cf107e1294010815b109d00860f988610b66008429483c3078a19e4229482783e6218446d85b309490efe1df884a8b4f112c22f845510b6217c425445384be0a3a1dfc5d507860f045ff41f383e6216c1df844b10be3bf21dfc85703e6216c1df8829107e114c41c884f104e169c42648278786217c8e6884a88a7209c229485f87820f0c5b94827904e21368a98856904f07cc42d83bf105220fc3df879d096e212c5e28197031e48a22d3c7bf0f3a12dc230884a88a70efc41484e7109d07ce42b81f3099e40b4229883f0b961b7c2788be10762209c0d885a70f7e1ce4426885e83e7177434081f311b5114e1e083c30896114c906884a97c30f0c1e2866917c10efe34083bf03e60f041e18bed0baa2ffe2308440877f0f041df8bed08cb3034232885a97db215c0d686df09c620fc1e183c510963bf428187bf0f821e7484f87e1096e45644278679109205ac20d8bec877f215c0d686df09c6054c34083bf07860f1440d845b0156140c27687c10cf2427c5ff8848981b20fc1e083c30556206c231920c91b70efc1e180aa85e7236c1794c0b82a613b2604c6e309f930161b091d696db0e745b644ad98f631e42568c7497370f0c1e28b9a97ff02240b5484d8c8221325fbc2c706492fb61ce91e097c321243338679109d2f6e0ca818d02f12f161e083c30baa11225b9c5d5088120e60a39184894b206c41c82a3107d05a609a81ad0dc612943e187bf0f821fdc3bc909f212605a417482f7235d1dde0d8880b0eee1fca59ecb3d16e52ec65d8830705e52ec65d88de705e2375a5d8c2ef061239aa5d2c6a30d3a1b5a274c39d09d102e637180b8972b0b1c1b74b8b8856105461949f18982128a11bc9f1046d2dde2c385890dad1ef628b87bc8a2b151c28a4b71931e260c09e898a86870d0c76c4b6d8dbe13842744a838a322a0a1fdc0a307f52d76493839712312cde1d18a34962710cc3a74b0f883e10347e94b03897213b2228c451147d1f9e3f389f5054e234a578c0a1013a100a573c601058923be2fa811511de16fa56dc6bf0d9e17e2005c373001609321fdc3fb08890a162a38284958b1a9487b4ab9822241f48ed4aa5835a13542814237846e3a4a54dc2510cf60e4247fc8ff085a3c84216842711fe3c6c1f28f19199627960138b7093c3164c25d840492a312ec42948ff87ce23fa018c293006123fe213842f091e3cc246dc2f5060e0c2c6fc42f391b60bcc1828f1691b738841768e0290bb19f4907416b826a0e740b5481f8456380240ec94d24f625523d1c61505c11d4e28d85b68e8b15242dd47278a9a090238dc04b042e157c0318b77232d1c3e1d7810f0e4d1bbe323834d069e0b2c1b745a5a2f21a1205cc45b0171147e024851d8a720802094c3970251122e12b80790b490afe15f8dd31b5a107c6e2431f884a108c6d542c3819e0b0a15fc2bf084210b480942bf9fe6109c7f042ad8b161012136c26d1b0236142048d8284db09b47af840f1eb909b621082ac848f107c40e4237839227c479282f31c5d08762a3853b1ec5084629f85390a86407a0fbc539043907d6295851f0b6d07ce294851d0b6d07be0a08174839743cc2f940318dde07da004c0310396002414740318012304c1d990690061072e1d980091826278486c803195b6106c5ff400997b600249018b8b0f4609944d5400997b606440cc8009050e2e2c3d18adb00622e945628b0f02ea07ca018cadb000e091c3a99059000e2a9483d8c0c80132f6c1d98b3700121e8c2c6825f15b607d401882e3060e0bb46294031966e00c400e87a3000e083413081cb0e761d0c39e87450e361c3c3788211174a07bc11b815302c63024061801d00220ecc8348bff0776041c18f848b182e30142a28601019e2c4c1614237966e00c41d987a320d22ffc0368007041a023c1558c0d04da2f820f7c3b30f4641a45ff806d0776001c0dd8191076a2c3c877815d01961bac0f7895084230ecc1da921515360afc6028c1711fe2c3a0fac3b300121e8c2c6825f003a2b6c59b826117b606441da8bc505f207d458790ef02ba21744a641f5800e2cdc106803117b62f1417c81cb0e861c3c1d987a320d22ffc03681f5011e058c2498c0883eb02bc5524009800e2cdc106826117b607b41d9881f171641a42c68bff04be2b6c1dd806d03ea002411b897083eb064458790ef03e705744a5400995b600c400e8007041a0afc5d282ed0422072c0fa873b00121da40f942bf87660ed418882d884232b6c0188007041a0ecc17681cb0e761da4061821113ca236c18f8601182d0846003803105da0afc1088aa491b7001c16280090a22303240fc24305111e8e3d18006903b0f1c3fc8421083a372a1f8cab9164200a45ae8ae7096a)) (q (ReplayFast.packedGroup 6 0x6ec03b803083472f7460c84b50da61b2c36185f3182a2cbc35489e283272a9c0d18035032613e427d80bb15be22ec0578c03116e22cc1f68c0091772a9c56f84b5006a1b4c0d186c3032602ec2f98b2f015e22ea4f8c0cd0f221c7460580f48e670c748f3458586de064c236819b02ea0c740d180bb0b091c2e2a18b108b0b05dc1f886cb09f20a8442690ed09d9126e01a8aa720de2b0a244c5e504d1101e10c8ad687eb08c442041e589f22a646128ab4809f013c0dd80cd008e0ee427c84fb126613543c488f70afa1e9c375847500d20fd42038aae806b2f9401a81e516a22fe41828b2483cb30d401a8b35061611b4586403380660f2201acc3302ee0fc42c28035091231045df4035806a1ccc2c282e302ee0fc427c84fb096a2c840f289f1143e0a3c601849b0e1630f24f8cb21005e12d45f28c51173a2b0c60c83bd019a06f40358b2b21521a120f2c58503c909ae0bb848f07e107965f28afa806b1ccc2c2846d05c6064c0cd8175096a2c84023826b0a9e00d40f2820b13e22a240148c2d15be14e456bc8f70d0927c60d181930176320c4f88aaf02ee0fc420a849b154d27c6590815d015e21ea0f2c6d303461b0c0c981e5050e17cc05d884c84d7090c1358afb0e172b0c0ae802f00da314406683bd17860b8c59589f1046a2e040dd82790e1527c6861841518311cce618858596420c2456b84f908da2c1c6128b2106122fa406685ff077a12d429b8047005e2d1c5c481bd00d6161439986f916562a8a2c2c4f909f6160c2c289f117e92d1e27c8bc308da2c1c6128b21005e0c245f480cd0bfe0ef425a8537008e0b8c6418be300da2e8c5ee8a1f066e0a1c0268bf5154606ec0248b4697472c841848c8318352c1e6198ba306122c1a60dc41517c52f0e60d8be517b22f0c61ac3091641097600e825c986730cc17782f117ca2c962368b2498672c8417b8c3197ca2fe2617c00f03d130b60bb849b07e13086007918098372c841818be505f62fe25f2c17709220fc25c9ca0b141a134c5094b1185ee441a4bbc233005201940388976951b2c4401b802d15192c465888029154d2cbe2f28c1495d324c414190e323ae48ba356c54505ea1ab2572c5ff0c022d146208b2e91870bdc4614ab187ca15aa4f8cc0317c525de024805c8a3704443db431983620d8411c42818a4e146c2dd4177863205dc20c8281063205dc4bb83e708162ac24bbc49512ee12d418c8177081612041f38029189230fc29b809717c90c6660d89f082ef12d418c84fb02ee2b9423481a3032602ea572c5eb186105de0bb8aae9433152c2dd417786322c8423684cf0346064c0cd8ae5017605dc057815f10fd0c6636986c30bf2286427d84f906320ffc5748a1909f613e418c83ff08562b92595c0490096017250ccc211655136e26d8a1886330c64595c6d30d8617e2574c3e718010c66290852b0a4e2ba45958a1d0b1630842c68b93099e064c0cd84f915ca0c6413380e702be05dc4b38942984310641f3828095ef17fc3008c0718822e9a574c6c30a3214ac29381ca93e327c457b8423085e2ba257bc9f115ee10941f38c4693e327c460a842f15bd27c6214842b15ed12ee25d89f097af2f5c47c4a17827a11343da87bf22a5002e300853d0d1a160c31487e920be030c005494f8aa242da239c0cd08e5136e4a784db142d30762ea84610bf107e6087811103f1305e88c845298271b9488f485d82a221720bfc15102fd303e040859704b5204e4098e88981b02940114bffa11a436a5fec2250a7600ac420c04b016e2f043014475819a11d23a6c5cd2445159633384d30e721efc41c41f98e9a07e22b0c5610ac9008601088409227008448943f780420fda33ac0210ce9072e01081ca829700840a541ef804207ba307c0210c1d0506010814090b3008442c4bed804244da50ec021143904c601081308c4f00843134be18042459a00cc02100312f1601091c8894300842504b9b804231322bdc0210af52d4e01091d2969f00848dc4b2b8042440a58bc02121e52b46010904e954b008482940238042008a298c0210a6123f647e8d528edb032c300876c878706641e14a29835a2b4235ac6e30d69114e26b8452848f112c12340e18ce20382430c039145114be2978aa48a5b14bc29645d7829221820fbc54703ed0fee2eb83fa95eb0ebc60e4ae78db64512568c6df221d0d561aa8c2c88731b7c21c46b586b61ad23d0c1b10f412a9632390c6950f0e8c57a46bb8456467a27ac4f50d7527b61328a868a5b191c29641d184560742405c1a9101520f647f8d768c4b1364893416793ae059a103cb53040d059e0b386251079188608886df06c619046ef91b10d1e18824ebc1c1038608ea1d6c6410759236e6a082671cb1098e13182751acd219e7df8e8305ea3c42409c2f71cbd1dd60d488130ee92186168839090bf190c08787230ee61fdc09587f30cb2039c8e1485b8096157c10b89d684d309a44eb46fb8bde17c430546098df6335c3048d128e57157c3954857873a284a427cd951f5e057c70c4637835a137c22d8636909b1f9c433484b8a860f22424c04b0a3920fe0da922890731b7c8804835a07e361a414c6c70d55209e7f48da908323f4a40dcb171b7a3f5c20d8dac875b0eb437085c91069056e226815a8fcb14dc09f47b783622ff226ac5391266) (q (ReplayFast.packedGroup 6 0x163458c90db0f462bac0da9155007603e45a980ba8f471e8c15287c88f471e8c4af47c993d60e644a547b996b20a941ad89e88f470e941cc924114c11d6643d83a511ad1d1e16680228dfb054484d42b184e60ac437e472d8a9244ba32fc5490c2616fa185cf5906163812131c36b04c5184e2d786e707e21a6c32f42d785ae14c22d2c6131f69098e7d784111f49031613180c5159909d60148096818b098c2d28261018a02fc23385bd0f0a09d411d45a591b6099413c8d3a84eb098c3a38261211a16343dc801504b2145c5d6837a84e701242ae8231005a14e413940c584c20a84131827504ca09e4062823b16ce17bc2f885dd0416059c6a78d3b18ca42342c6807d04b201741f28d450b4a350c2a585bf0a62159c0c940c584c20a841058b6704ea09e413282630e8e08ec6a78d3b1a923194846858d002a007403e8259094e17e435e838d20560ce482580c516ae40846a98d450a6e21022d2c539086b1694172427785261cb213ac2e704c2098c6a082671cb2163412c908d00fa01e4607827507ce1d6213ac2610542098c1338e59181e1d1c74080b304ea08ec5ab880d174109d61318e811cfe39f42218435119509ce09f857705462f02131c7c90dae09d413b82730e8e09841318d9b211a163400a807d04b208ec3eb84670f4616f428b8bad21891f5e13982751b321f2436b853b041609845b385dd0fae364417287db0f1e0f9c139827518de00ac6cc853b0792363a3ebc3e50f911b5e13086d705411236024855d09191f2613a827704e61d1c13082631b3636546cc908d0b1a005403e8259017e31bc1508b6717fa08ec2538d910bf22d5c35e8ba08f7309845cb8acc8f472e5c6cd478786063a223c0c6531b391bee37d87108e8f090437d87468ecb013c104474784821c4232fc04f0a61129e0b386c902da2c5c32f84a68e87048c1ea473591620a8c4f3471184c20a8237dcf6d0f091be606b80228daf119c3c2425585a2095401146d38b9a2852368c14b09911b2e12885988d8719d4262463f8d221a3c8094617854e279a30ac2a913f1184e1858e188c1705dc16e45fb8cea132a2cec80f224230922c2c14d004515d618782908ae7052401142f383ba07542df42c58c7e1c12079c2f31026376a02acf5716623f1432982e3062a3c5430080550e223e5202ac055092e387a02ac0551f8a14dc85e820b143e0b8c0798f57061e08d478a8ec519e6180406580490aba00a42b987d5058a0f9c7d942c5a05215da006c1bf001a1be439a876b0afa0b141b882588ae706fc3b480c30a220b1414983711de2436412b8fab00d20eec3754055943e2cc418e8f5701e6387a028c05500a2011a2b0c49d07c2150670f8cf31f421504384879101e624cc7ca40f399e615840798303092a3f122b0c7170e020f8c7e08fa10a8308cc03840f38052048c24080f3019a3ee2157c5390ab647cc15785728a27150c88a44fb8462157447b44f985ee2aca25ac787217e212a24dc07d008d122e185872088e70d945e2446d880610042c984c8806300c42b043f180621bea1f6c0310c2d0d0e01885fa866300c45bb426b80622e92103c03106850796018848a837300c43d141a58062184a0d1c0310c15067e01889fa833700c42894193806224b20bbc0310c29037601880dc80bb00c48ab404f80624392026c0310dad011e01881a480730a9c46640359a0a33dc2158c74806300c401a803904d62ce201cc031006a2a4456484b508da2bfc1e38027009900d601c804702ee0fc45638039005606e4018803502ee0fc427c84fb009e300c1358adf18020eec036847f180e033425a8b2b040d013e01a817707e213e4248848f08fe2b7c60a8c19215a301c2a08af7019a1d0454987d30f7100e60bb83f10072123c5534039806a2a8c01c874304e62d0201cc0390f1e4702026c03502ee0fc427c8b390a72124423f868516a22d143c8878d15ca033438e87d30c521e0407a4047806a088c1424031806205dc23f83f0806300c40238bd102ee0fc427c803517ca00c40238bd90bfe123c5e3854309262a34425878d0fa618a434089f11615011e027817707e2123c026804717ca12d4590823312ee241c38486530f221a1460c404f809a048c590404d97ca2b0c25a846d0ca62f94561817707e2123c23f8a8d156a17fc24d404797ca00d40bb83f1096a2c840238653091e11fc02640479642011c0918924808f12d40238b2117ca013c0ee81d5041600d45618537032601741dc819b153206fc30087c90aea1fa42ee85e50e6e2be455f419b896a2f945618537008e2c8410582bb03ca17fc3e487d70fd5064e25a8be5158614dc0238b210da200c402781dd03aa082c01a819f03da06ec1a68525032607941de85ff0f9215d43f487370afa16743b28abe832718041988ab30e8e1f22027c17707e211fc2478be5006a284425a8b210ca601365618c1918a20334547403182ee0fc42488585164208d40268031096a14e401b8047080e2b0c0188585096a14e411a804d04162c8401b8047080e0d440bb83f108fe2ad42ff80cd0a7200dc0238407006a0f2402790f10cb61e243c887a70e3a11cc83881a9157100c61358585096a011c11a804d1642082c23686cb033613e427d8a8d154e2cac0c9831d061e07545d3838d0196068c6018c010062451c5c640318776) (ReplayFast.packedGroup 6 0x5b63f79066818b006c2dc408d953e2e1c3588bee810f24a407a4055805a14e4804400d8df6003402a823e80cf23140ad88ce801b01540628261001a287c033854d20ae004451e808c801b0314006815306360c74187816d02fa123c02a8265010e099a13cc56b15a1099e6568ebb1d5637a432a8ec6840f0cc413585be83772ac456841938c9609aa0b6c261018a0c3c18d81dd001a031c17382071706019a063cb1915d5023613284d5010f064c13c82671dde031c773406780aa05b413d806704f209f47e080c71f2900360438261018a003450f820b00aa02340dd427b99e609f4637408d84c2031450f80550a9a415c0088025147a09940c984d5011a022c13ccd99018e363a046c04900c61bfc3b4808d0526168c43d408d90e641ec0468d9884cb099413c8d551ada31a40638d6884e71c446ca408784c203140068a1f00aa021c0ddc9d5181e1fac0b6c27b04f231fc6e78d631b56031e15882a504e5021e02a823f01520984062800d0416153482b80bf1632003c009802508ce118c14085bb0a4216342c4838f05be05b40c984d50092018c37f876906d20cbc3dd871b07be3e7a006c055047e021c00688110bea04c423089d50e9e1d64063400d85ce0314187831d0636021c17189d50152082c02a8261181e02fc00680c787ce1faa033cd5904fa3b12006c26104f609e46e78c7f1a6e374c6dd8d7b1ac615740248029019614dc30083bb00c6003437f806900cd021e02a823f010e177406281dd04160154130835106360c74187820705322c6490083d5100e0dac26a81930376129c2258461055e0a8c06384f780fe2e12157d0eb0f2e0bca14cc261018a01540ee8087061e081c18e831b06a217741058389053248041ea880706d61354253844b03260f9c02481bb00520a8c03186ff0e121da43ee850b055e3bba151c2a30116252c8ad89eb09be1912063c0c709e213dc46c44a78bba0984477858b03262a140dd84a7018f00a402480630dfe1da4063850b84ce0a4c2888d98818f359c775806d018d129e38884a689ab3aa41338d5886d71774130826504f21d642d488ef1ada3554634827307ce35a214ccf6d010d06ee70e8def1c420a4c3f240c78376012401480630dfe1c243ee80c71dfe3b741dd91d0818f1da401480490376157428887bb0aee0ec414c850b018e1baa157c55d04e615dc29b8efa840f163451e914700fa43142df408780aa08fc17380c5061e0c7418d820b015202fc58c859f0afa16342c5816d07ce021a0c9ccc104ce31ba043c0550326021c6cc8d5918de359c3588d8e83270f9415784d50376064c6748cf519123324678836b19d5064e10381931c3a1ac470944d59d523aec7618de91d8e3aac75e81bd06d7180426a4207809200a41038c26855f0ee41dd8f98840f1da401480490376064c3758293019641ec78941939bde3b6c7748ef31dde00a406586010a6e1caa0b6c3890f45015615782610542015415780c504c208d40c989d506d62d9c6078561143e02ac0b683d50a821f5c39a416d83da001c8aa817102e6145c28c816d00a2082412c913b0be6081c35e838c8ac309845b385f513aa303c1b5810302fa0f542a0878104fa3f042b08b148e6b387c0918cf28a8309ec13c8d37024631fa0c9c193018a153411a82af04c2150460f905704ce09e40088a3d0f0a1f220c9c743116e09840628235055e2d9c0c987c90e6a099c3c2c78507a91cd615787348e8709e41328261018a08d41578b67116e064c3e48d250e8631a245bc10300a9064e2a681928e2302cc0578cec80ab0abc02a87108c271534615405584c2184c4ea8c0f018a015450f82af16ce22cc3ac87ea91671b9c420c1150be5184e02a82af0c2615061578261018a307c2a69057002228f411a87c90a821cd64208c6e8a83099413c8d2505f61cd2253c0b71b2901560628235055e129c13089d5181e0dac0628b670bea04c43ac878104fa01542a0478184c22d9c2fa89d5181e366c1f387d68263059c37381310be5129e15784a70c27022c046887a894f0abc30980c518de09841578b67046a07740c987c90f0248020c9ca3d0b1a096400a807d0b7e129c0c9461384c22d9c06281dd046a07b4003816704ca09e43ac85a911de0454900861303261f244598d6c832716a451e8259002a01f40c9909d0ace08222a0c54107c22c52459c6531ae11e063c08b3110831d0c69547598eb20a8c4fc83a512950dae1b5827b04f2362a3c0c7811b311f263e4826504f2359202accf300aa3f02409c1ed000e05dc1a286d7866214c21b5cd7f04fa3d5a157c0bf0dae02fc1f382af04c20dac4ea8c0f0fd72c543ebc27d167d0dae0628235017e119c15782610a9a16f42dd858d0b161f241b587d7183e41443c2826718de048c69547d7963208d40b381db0fd602ec04e8b530fae11ca3f5c1fb02ce063c041847300461f5e1a2863501fa0c9a1b5c2af018a08d413080bf08ce15342dd858d0f920dac82847c99afe099c77047b989da19d486a411b803a046a2a0c5411f811e1666081231bdd0dae3dc920a84c70dac1318f8c8cab00b425a42af818a02fc3e4827b04f2373c23380a904c21e1463f820b046a362c32a8b311ba6194c1f383e51b5636c4016804b17820aba32ac27b04f2362c32a8d368f9302fc23380c502ce09842a685bd0b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30660f1838105112f465e8897897cb1d3c41ad03f106a2f942088d828563145470942af855e0ac420d842d1c49163e006858e982b0a641ff4c07a4421844475c0df01b623ac16d46dd8dba172427a4c019c8608646f54bd1941e0aa44f3458f844a145214cc58f053125ee4bd8bd097fb2a0c87b4bf99ffa10546e24bf59b4610647e74bef85e20c1c7324bed822a09aa5b7c53b16dd2f867ee8be11ff10d761ae8901220a26525f4c4430882063c0ce812c97cb40fc6c04be391e6265a2c9c3b50b2526267d78dbf02ba39023facb390b8208bc4cb87f523c2194c4c44be1882a37025eec59704be2b3c50d4bd98e9e0a3a5e8c01f00992f1e2d682a517892f065e0895e970f2e1c6af84151da12f1600d826a9787264c6428a5e934705145594987930e41a24ceca1b159e41a24c3cacf18bd24ee49d89a3133a28a44c34bc1926a0aa44a548cf858e0e3436388ce8e23152434f8710977f42ec0274bad809e14c2526c5171499247e152891e8ea7149c3a94ba7867205dc5bb4ba58f4e2cb25d1cba3174a3a3420c8d42974b104420a8d4c9747351c745842b1d2d2c467388d3f082a39ba548c2c7071509560e2825480170bc400541ef82ce07ba205c44b08151fae3f58a90818b3db406244b5806e12d215ac00d05690ae600682b88cef19dc5884817835a205a309c2870c2521860068860974316bc2d48b9d82ce14c2027c1ed009d2e5637091ba80e706f40394ae78c462b9a42dc00d10b504fe10f813e971b071c5f04b4fa3f62d3a5c4cf6d05412e1e7658ec9081e356a499c00d12652e06337899096ef16c40b38a1d162e15aa3b6c3730ed92d665578b7496a31b642fc4a7386c62352182c305060e38424b6c0a7008d24ce539896c85af008c0a4c14905ad00862cb893300412d1e5ef8c248e87059c3a143a3874629725a2c30705e2399a294ca5d14b61b6c2944b3f93de29bc4fb42239a1a088c74d4b3996622642226c44d132d1e8e3d181c3068d2cde212841d1b1d14a62e08921149227cc52d8a2f147e257452e864102220ec4294447d88163fdc6df84151fb5102e205847c966b2ac405546458eb61e743a6915904860fac2cc444d91e6264422689830c8a24d2598c92106c6296a1d1ca0d07462572536ccef04623eea51dc9f3147e28bc8938a50940329d45368a01224e28ea2dcc5b914b9247e8fd8bec9233247c48c89211222056c48d4a0b93ce28145058a0d02b6281a15bcee31eb60adc75a4af78bb22bdc2128d80965f39cc1428f609657093c1c84b2588263dc216bc16705ae0e3a590c0df008d2c46167838a961b35fc2108f4a961733841188f7e960f059c5a94aff9eaa08c466c4269809215741344afb99b610b4672485990b22af257cc74f05112bde2ec8f6095cb25745068395145d2b7e558851122a100d620c80348a5319a42944acd8cea187216bc25105ae0e3232ac655065512fe25f84ec90af215c5024ac9a4f62cda563ca1308a6282a3a1cb170e852b0e30e8a1c957f1374553435394660d4c5214ab9956a31d42098c7e956b10b420a8d08956701f412f4ab1a1aa13b221ec28f087a02aa557c4dd09be258a553c6df2142454a51cc6df094a140a23eca39219a11f215bc293056d2a8e8ec89cc8fcb1b9c0f6800703861f9254cca9113652a4e89389c4952345ec4e94a29873a28a2547c07f08012a364e98941073a2712294c1350a512a267d98d95085a3e32543c41f084e363a161ccfb0586332a539c9d106c62432535c1ed0406013e003804e94733f6c8668da6942f052c26349ff9d0633bc1158fba93f706540418aa493e31fac4a6493789a2137c49b49eb87322532479c4dd11e5278e1c781490c160e2a4eac67d21b925de1da8aa50046011c06f834e9273046c023493382962a02204c4091b7124b62078fa8925333847bf822b1ce511364c5844d1321102e212840b083a3682483c99b09b224e247bc01507bd23ce271893886bb0d74479835f124923ce5088363122917662ec8f770842361a475c3b3008d236e1a6834f061e0dba467c34d172a0d3a45dc53b005622ea45fcaa506d9123610f848c917708ac80448b786c6258212cc59504b1204640889550736258a45ac04b00923af2440c3b50a620a940bb918a8e570ee43954873967e106c81d486584b2095c28c801103cd20461d2839914691f960fe87e4900f0e9450947ef834605dc19547eb873e0e844b147e58b5216bc56885928faf29cc5358a39224e27fa3e4cb5315791e8e152834a8e7f043c39f91b48f0b1ec45994781916a188c4704759854a0d3a0d2c1a303491d0e2cc85308e6b11dc2764711866216ea37dc0fd004511f62048db681bb037423e4655a42a128a324c6e70be5175e0d191988237005408d45b9941a188c52d459f8b3e182a05dc191034202ea18cc6230631168e008851920ad167e1a2833d047d11b623680aa8b0b175c2c24593854a0132288c51109d915866a482851b451506890851188fe19e2285c1b706da0cfc02344d581ca008a253c5890cee14c2233c467036d0f5646888bf11aa419c434436b836221a2173c4dd142d06960d284a28563364c71d42af9a5a34dc2098d30854b192432385308547052c265427d88b209f214cc593009909f622d8b5e84f71634298426790ca22d48eb88b884cb23cc4758a871101) (ReplayFast.packedGroup 6 0x3eea3ddc33b067a0e141e180468f630ecc40e45638b9220da0e7c5631cf500ce6a081cf1d0a395473d8c9d0f762bf401941cf8f6231640e7481d90ae2b2440e490399461c8467c485790ae207246cc3d11aea337420a846505ea3c32299cfdd1d961eec67c444f8a6623642278b5e8d7723b422e8a7a85872e8c5a087210e76209c06186bb0585134e484890309a62412606ce971cb6399c0678e9e8797344402640a3814630320e7c1cf0a2a1cec7c98ebb079633a218fcfdb0a2a3a6a0b9c31f216205ca5a3c62b0c6a11a45a38368966718d41b749378a2a310c66e41d38f622ccc78e87b10a8a074c8f586ac920f24dc4834c438a2a310a6a0cd410a2a363a326c64d07a23e5c5998f8e9a7f30dc1954d3d8d8215aa414c6bf10511cbe3978c0292e7172c2e489729a77013c489464d88ca2fbc24583d08bdb3cb420a8d7c88cb11946ce41738c9a17b20b8c17302e2011a688c04f0bb52f1e1da85b5178d34167f38fd71e4a033c77d4ce39fa6103c6d44cdd9cf63c2417a8f96997f18648d0427982ce16d413c4af79f1a14547404385808e0e1457b4aa5954a0d3a13cc6ab0d9209e2655ce49190705746e44c5983ee151429d8ff096832e8c3d88b4103a614ec4134b3791ee2cdc2158f8c93ff27fc74185151f21314e6888cd119de330c0678d04989b3c7c77b8fe3019e3f4261ed0730c0930be20c842b1f1529662e18a0c94433fa46e484152001051e0a384c68dbb297451f8a2114b21b745244a818ae22e52433ca8110cd2fbe69584151c2d278e4f182db20060fb24f1c38f13c6065c8018c52806707dc0194bb7a0061fba5a3c4a1187100c6315869b0062244a5a2cef51e363f3c0678fd8966b0cac2518b470ca919365f7864c95032d1475282ed1e8523ae2c58a808b4b23ac16e431f863e169474e83091bc52c46040838304bd2b5620a842d20092a4633d8a9093cf13742688a568b2b279c4fb83611221089e11382331d4109762ca838304ba06e2266c675099929ce2a78c2e93f7190c5db48f79b1e365420e8d968a832f7c3a78540914f24d40448886874b273452e83a512b9223e54f80af15a9222e5068a13129a281c16289e68f5b33640578d7e85d30ba418182eb1bf10ba671082e91e2d017602e8c590f59221667480af1b1d216e56886a8907302bc687427384e61fd605980b718dd126e03c849a8f5b017462647758766475460a47619efa36342108f6687f70fec47b466f94e6221a252c0af19f90d36006890c86930f945bb42b78dbe129441c413f9eda059c09f82b7047e0d741ac87610b5616c42d982a5069a0d241658b77143a2c5c1f283d70bf21b64641835d06b20b1c15d8b390b822abc88087c10fc206742cd835906ba09840b387ad03be0a1c4fd83eb0eea19bc41287f51f611eb61ae82e3044232143378825187a3e423b0c13f047e0adc1ae835923ba0d341a482c7032a03c4098828f190641a459a42b7847e24cc09f42778526229a09fc5dd18c2222c44282610ec20f943d6813f19b60adc6c0413f8a7204fc6558cdd04ee32fa09fc53910b602bc6ab813f1ac9216e016853900aa123475b47ad99c63ae46c48f6b1dca02bc42d47618ec222141308287111e3d8c66d8d810f5a39bc05786ba911f22141308761111611843a7828718c21454588488b98c208fc7b68509110d221611f8b8890e3222c438888f145222123b0c23f1eda1d8462bc28f054104fe149813e827304e417242b7815e0ada0abc15710f50ade62b82b695f72bec6364a3989ba28e269ac2f71e0934b60ce89fa8f5b336c0248eb4848b1eb41224d2180f6011a0d1c17703460c9a3a8c75121553426506892106c2296a62fcc5f1a1210ac2168f809a13362c2148d868ec31d8472284610e9d33ae4e389ab23fa272a673c94101122262653d1a117be214a547d0db17be2a3a12cc25909da14440a7825684b3144412c8ab099070d340ca834d031b06349144b2585e20c246fb48b7916e320c2148b2494671b1c2b548b79eca3e042088f728eeb29cc65388b706c628cc3ba8a62994f244448d8455124e0b1447c4c9797ae2dd462787f8990b124c248832c8c6318ac3188530827304e43ee4c839ec2105c7ae4c5f9eca3d842178d8094e729cc4344c5984a214c262bccdb042e3ad25ebcbd7124d315601d810a98a7036c16e4c51854a0d32626d14f0a61312e02680310c95224e2198892979700b401b8c86800b2f2c00246fb820a1bea185c30b1cd92bde06d82de8bb32bdc2ec8f5e97eb128422040dd89da03742514a69904a452c2b887f8945f10847ca47f992c228cc1ce8a628ae745fc2b983888e87058469a45c3945e0e5c52e45a5860e49c218fc5a51d01091e3fc8247063d14ce22e8a6888a3114422d853288a31144468447d8ad61d0a18fc31f1fd6109c6d3440b881611f42e18bf4989335dc17a8dac94ab290c4fb8a55224e28ca496c92d1b31311e695840f1c2d31066208c43860e0bb47924c419d260bc473040f3976203ca204c421081130fe61f8da702c234b261fc16302ba38a261ec7211a9210ac74d4c398d3e1a6c2c94c35a1ee30ce37483308b8710ac2e14ab7832a2ada22bc58b08ad30c628b9110985b00dc8894c2b92021a54491444d904a1132590cf6d0301036e06d8b2098373db42de475f8e2216f215ac75f0569)) (q (ReplayFast.packedGroup 6 0x3b5243ac51518910bd668182f5199521be26c8a74825304a4283c8b9117a21d451488ae82530994283886f110621dc094887884cf099c50849d785a620ca4ead06917d1014e02980a692070a1c46d81df1a5923860b081631a650b5e0b3906901020b5a463c2e306d1001600280648ccf06c45cf82b7072e199c463486f8f9623845da886e89b7057c0b18e1c84ef09dc26d486d9da6404410f8d0e84cb0994436444f889e38647da82f71e1d033e70c8df31bfe38d40678e3e919f08641188cbc919329b463182311955230632a91211a7d1f2607491aa8ea315745fc85430ea212d401b8ad719991d4669984151c691b76433862d0b2119f62768d3e8c9b330c0578d6a8c5b02bc2b0459199fa1c8465245619a9a37242c78da689f70bdc42585431d563c4c27d8cc88a0f23b446081291191136e45e88b910ea2db445744779b7e02bc6864465802207a2161c6e30cb109162328f96826f13ec342410d915a04dc0ab40fd81fa37746f88e250a0e073207ec515079237543a88de0814b024c0264033858609140e280a503a603f405f844b179a2c64054858d050e0984231836d21ee1d3c1b7810d06ae00ca086c36f05c60cbc1a88339186a039c2498485021900ce1b688cf065e00ca161c5b5048a071405281d301fa02fc2258b19017602a42c6828704c20d44231874f06da0cbc152836f16662f1417190af1a7e039c2428311021b1a4c1618bc11856043426f83a8888b0d5c019c8250065074e58c87c915d503f60528245017e118c3a782870476164407e858d21ee1ef4105844b163202ec05482610b361ba41f2883f08ee0da48188341079619840e98561211e111449b8ba2888b11144b384da8ac3098440e8d41185e27fa0e9c4cf08fe124c288902101e620740e98a0c88ef1d3c11d81ed041609841a88365041200540f18adf13aa1b744b38445988628820e9caa70c9903f612280a5050e08ec05f84630b2216d458c80bb0b1a071407e8369206230e40fe8341218a244c552826b213612140798a0a81fb09140528287047602fc23185910e9e1a041058b19017602a40e2826105c618b45288365088a42bc69f848506222e8c28a882703a603f44eb4445978a1a8c24985670fde192a167c9d71fd103f67eb84191b59029642680930149036e2b08902814b036c12280a507d21ba407e9069010247b43a98a1b17ba19f4847833d189503f606d80a507d20914143884d047643fc2228197031e01e491481e30a22102a052c0db048a0a1c22580a50102286c8348bdd0dd2423c19e836d047607b45a040a5909a036c1228287047607b400380a520621ba42eb828715fa065c0c780792452078c56f912121c622b44b38866814b091406d8365050e08ec3de846915fa029410440db848a0a1c06d83e914f6294452540db8b6a09142c68287038a2d1c23b8a4b07ca11a42da8287038a03f402089090656086c0db812d01b601e405182cd03c5036e0f6800708d2036c57e866d004104b60e284a123f20b3c096402183da001c0e28a1b07f2008460c805081fb0714188810501fa124c05188310892286c1fc8bdc88ef07142c685b5168e11a4143836906de0a9411d81fd20622b44489861d090a11ec23f84770082028c4188a1b15f930d60f68007068230d410d462d8d361a7c3168d3a94a329443794a4b8476213206ec19703160372392c23b06dd0916144824516321c9418d80c703aa0c740e0859b06a2292c6518c3b09d9292e34984a308d6031c2e080c7017e112c5e08c2b09be318c27f8a4b164f2654074898c94972c9c1188a5f14de292a67ccfa71b2e10547c84ca3978e0db2593c2a9150227da447cdef1c26387464486b11bd11c961448b27111e2c9c34d869f0b5a0a242a68724987715340e087bd24261ee42fd4b27964e0a241228b19107e15340e080bf0152118c1f2836f0f7a16dc90987cd041608d42c4914f0f72132c40e8c3b19de3e447dd88b50a3930ee4b38528964f0a241228b19179a436c59385ad0a9a07041b482a506de08d41a7880f09461a743518724964f0a241228b19107e15345e68493164e1ffc4148c3a880f36746378d991b1e356429b802d080d310e5d18b5f8a2a275e7e4881f19f91c961b4836f0126275c2c944438886110405287249683438c141893120ce48d2564cb5707d125b6028833f12d9113e2278dff06123cda227c2ef05e2391a13ec27d089d2a964898ad10c390916144824503aa21322b0c0af0ac129461b28b56920b23e44ac80e912c11b7636e8a510cce2972419cb3b1549091653d859b051215342db921324d61624482883302fa215c8d084cf1592296457e83e9079e0a0c498922f23b606c41224afda32a11a2564c35121c60a0c49888ad03622e7c541d23711ad20ce1a8808d0b821ba41b4804d0c760cf41c5881d21c60a0c4988ae9115a03ac541845b1066220a541c07512c529ee0b385b50b5a29ec34f8b4706d20fa41da803094f716b42da816706a2241448488ad21c621341418369012624c457483b5054a48bc13580eb094611ac074845b10f52426275817c920b039c1a88ae88eb31ffc86480d3069d0cd619a8758911f0c743a990c08f63438c141851b245d02363d880070012223c046475995061d641b44857832e063c0ba47c981f604043e448379d8233bc7c88eed0d62) (ReplayFast.packedGroup 6 0xa943f1817d08fe187435e84a7183a282a069c02112b6034c086880d15b60a1c53d83510392121424980e706d20ed43ac9041234218141a782bb04ce0b5413985c316ba02cc26e84d114ee475c53840b3816611da16ac2d5166e170c16cc4dd09a2239a16ac09316a2102c16a81a702563ebc47b84211f2104ae2e18b5d22021f0c391876f02560c34088878111bd099e133827314b22e4c4aa8476821b256c143802101a629ec24981670be217bc1f2810d06d104a64ab8cee821b16ac2d883b5054a1d645d3879e81a7256c14384850926039c01085ab0b62166c0698129101a181416c85d91a120d0c4f3810c85b30b64284826685b348fc684834308ee137450941298bba17c42f782d881a743243ff80d501a61e8c1c4904902510b6611f81ed0926039c10582f113120b62178c3e5089614b4824897713ba27ac1ea829f05e23c142158d7293d73d2c2158d7e93bb33847b48f611efe411402a497784ce284c82287ad0d1e0a7a4adc4850042059c120823b12ee2b6c406884f12b628724bbc0210482059c4ee83a112ee0da24eec0210476090453d84610e9e0d44242849301ce09840a390310146099c5c986dc931307f43104977847617bc2f885ab0b6207f42c984a703c5256e818861c92af02bc6cb495588b622c2497cb8115ed23862738182881331946508415193d0c065ba845b030908a62048ce2844f089c68a822919490be6470830105fa0be4752471b87d21bcc09f42d185a21c6a478c03518e1050e42b814291d72fbc709462b8c561a6c34f8d3a84d3085c1344137805a04da221c4df088523663a78ca690bf1d3c547400b84e2002a080c1011695204e2cb8b108df3133c05545a7838e1be213dc1c504f50d6e1ad85a68b3f1afc2cf465f86b6217a2b2c1c30cbd13ce279856484d317941344621838e204a2e3c1b10c4117162e285c70e6d22e618290811cb921be25391a0909f0fa42b4823a8e8f2b2411d4743865601043a345cb8b9627ea26dcc630462136c3a18d98907720941398870900f0a9422747b18ba6058c0b08d288f0f074467744a5894a369a1cfc863112a1cfc4524393873e0e4c4aa46bb95321aec4f843a1802220ea080c393074228d207dc10101f6008a3a0c84f13111aee4038a988ba738147a9815f1afd02ce05b80b318f504a6094881d0f590b6606b82d88a5b1e8c0ca818c85b32f4c65f82d88a472b2411f44d98702014222ec1970031113e696834a87ef0034292435589b2250a16ec58d06f6451a12ec25d0099046e16a811b0559037e16e82db01be436a185c00d17210bb650289eb13650b564758d2105590ade15b845908b6228a15bc8a108ba2772051c8d905da2e8a010cb670042028a08bc5230c8e462a051c117056e040c05142b7822e24bc42641178042028c08b828705aa15342db858923420adc456830b0ae6438c54188b909ba3e0a185c0e7099e15cc87182831506415491742b78b3605f445684cf0ae6438c1418a83126222e427381b1173e0e5c51682b686033a0c1808fbe860b0c1417fc2ff06161e1c6ed430b85fa0bec6f3430586160c1473c83091bb10b5605182d50686242424b80e715d10d0e684845b247d0b5645680a31212039c498857310061ec208bc2411099043680782fd1f5d028e051884c814f20944cb88f31ea5028e01081670e820d541da85d3036e21bc0ec81d7014e113c049810d0b5a0a94135811707ce0f8c240823f244a07f413e8aa512260b540514117a45e0a0c49890e3094611ac074844b0bb1029e0eb828703b20ed40b38c21092642048648343090a045c00e80d5014e07f4296838907ee29d440e82ad0ae61aea470d0391ea522f6253838e8ba71d0445643558e8200842e09049115a438c4989235050604344018ca906aa1f0c28084cf0ba6109422c817f243635fa437c02104810bfe17f82f9060238823a0c02124a50ba617490fa821b22e40868f588d773d3c7a984191afd0eb64aa895b12ae25641d6895e881f38f42078d38889f48fc2278573a48624c2227ca0f05561652221c4e310dd050e0a1808284f30ed419e833084ef19dc2b981ff0a6104b6379844280b30f9c0194021909a23c40b380330a96166c1a8802111c20ed41b28a9b007e0a1c13c850d0b6e34b424783e707c605f402c86bb025a207419e8ebf04e6113c13b4059a29e1e5c0c58197029a0cf402c89768e3740d40114279865e059c2a585ad12120a9424783e707c612044188279117a17042b586d912260b54051827d115a438c91789310e821ec411c802906123afc139871b1f352a6e010823a91c3008443c83688b0b161454d402183da001c0b380330a96008419c834103fa04b42408aa4825b30cc2db4021806608d44788369079a07b424783e702fa06dc010827d168100862a5828916ae1634195812d08822c44010484f91c2213a361c6c3098e07fc0a548399072371253dc235051129d64148aa491e3125c01948bd905215ac55246bb82ce1d4c9098bf504f907de62c81f71d2614dc74744478d76116422d88f08147028c22343c587660b62183c14b09990bb618382ed078900c634f80308e8324c414190e3235a48ba356c44b0b36133c5538990839b15140e687410fa61a9c3568f1d1e72104479548b9926222b43118a82915f02bc646487983aa08ea43bcd15042e))) (q (q (ReplayFast.packedGroup 6 0x842d5805500a20bcc081818306da0c9c24783ab027d019e02a805103be0a1c01085ab0b62059c1528067058e09dc419406780aa008402881df0b560bcc2cd816700ce04ac0948091101a0424166848105e2259c22181a485e3132436884c500fe194420142cd8b560bcc2cd812902122abc5ba8b36834b2dd4139887c821329b405981848123166c01085ab00aa014417980670b620a1c0ef812b025204240db8167076a112c2f885ef08c20f9c0d285930f9a128c330867f0982130c69680470372024416682d9955e14a2166c12914da0b345ba412997c604a2095c0210b6216ac02a8051050e077c033810905e6059c152832f091e13b409582d907d21bcc48188db027e22fc19d83f908a221b460082f109f21dac3b3878f20b2144c29942f19d5e333410f8f3285b304ac27681b702ce0ed42cd844b0be217bc23085930f9a198425d84bf1a5a011c04881b90a520b3616682d5157e0a9c4fc42d58ff22f5c40a806115c618dc4ac42cd830a2afc46b41b98cde08bc11682a7191e252a095c59b02ce209441d89970be217bc2c986610d590426179859b01ce125c18d8315092604fc3d186f302120fa4225812b17c606e410dcb5915fd06e65578b30825704a45368b750ff22f5c1b183a8825321c4412812880cf015401081670b6216ac152805105e6166c081818311c22adc42b84cf091e236c37983e90f66112c2f885ef0b26198406d8067147606cc27f87bf0f821ed43f08353054e24644f7806113f21b7c2e3869680cf234445480671195036e4438991036613fc03cc7bf0f6a2dc2028c05100aa04ac195832d05c600842d585b104c2059c1b682a504360b2c186835716ee28741f183d71702036c443405180aa04ac19580210b56059c43c90b503da001c0dc848f079a0f9c406817d036e0a2403c82cd0e520e04028802280f3097c559807912710a7e16c88e309ae23b20dcc055025642d443c832b00420a7c3a384610372150433e41b983da001c2f885ef037200740f1429f80aa21e40f68007065600842d88167053e1f1450e8b17109e159c2f8804d07060a2214fd0b510f21954273874704cf07b400385ab0be217bc3f78a1d0cfe013a0b2c825125d029e12080a68257015408185c1036e121408284930042125c2d585b102ce0a2409583b3049e475437d865102ca099c188836d054a20cc4b681ff070e2b0a133c3b3064a136409f41658086039c1718261041621e412081fb03da0d441888165088623ec4b386650e7e254a0b2c1f70b221b7410092051d1904ae14481b700aa00842d582610256029c1b6832f076a078c55980790a161112053c221014e209459c8aaf13fd04ae2d58879048207b41b28007156641a43a3819f098e17c45df40dd92d225ac26f8a7c811b01342b5867480ab01541b7835d011a05942848021011a059402a835d06de16c423083e70f5a207409580dd050e07a45ef801109da0ab441a412b892612141d0883523aa1002046c055004204ac1ae836f01a604fc2ec849309ce1bcc046412b87ce0084230844b00aa0d741b7812b02fa0c845f2828882570d741b7849302561eb414f82658c2e25e2095c8b110d2235446688d70632234206ec305044225e2046c85704da1ecc6014055804201541f3880d15b612041f183cd092e123c2ee808d06a2037408680b304e620741d191d512cd04362e081571162099446b88d1155e2e7a06ec05501a7123c24b817c811b082c0be808d0a12055c6bf8f5519b23d647a680270a6e4022046c167209248fc684857901661b444b3405581a600842d585b10b36059c08681d7050e04ac0468055046a0da41528267101a0b54139881d17be275c06e838e85ab055c16a8b37106d0b560ab84cf09da2f7c1e0850684cf16c42d582a50be217bc1f2830d0ad62ddc16a81a480ab04ac086828703ae008410585dd003e01541f2850902ae2c347a8405580aa1eb440e83a317be13b44b389dc80ab055c7a58f5519b201547a6401f847e16ac2d88167209248fc0fe8a1d0a5e007c1f4827321fe207481a8c1c803f17c42f784610b26188400f88068257043414381c901a600842d585b10b36059c55b817d099e139c1788351046a0da4152834f05760c3440683e923420f3c133812b04e6296422d833f061220e219fcc8d015e34ca095c12b067e0f06468834390d223545bc88d6867f29645ae830911aa199c46b412b911e29645ae81b102561b7c46b426794222054458827314b206cc88087c30f5e099a186c3b50be217bc1f28ba685e30084086828701a605f4273823f03da0bc482485230896118418683d50f5a0a7e14f8309190e02bc69443339e9635fc20a8f4e861b41240be84cf14220c3415d833318122832199c7c30ee60ccc501430d8782282a178c021047e043414380d310ae05f427384cf156e075c0e485ab0b62166c0b382a50af207f41a581ef143a21bc15d81a70a5e050c1f583ff08c21ecc60e83cf0db20bc428488b1244a1d84186830916190c360958e0485e348fc684834304e644043e187c10f5e1e6c21882f105f622ba178ca1104cf24548ed8a08821b034c01085b102ce090411d836920620ed40fe81fb067e287408681b704cd0b5627687351599099e1448041133a052c251847b0936008a0a5c4ed02961ee2086c0f302ce008450e85b10b56) (ReplayFast.packedGroup 6 0x300c073848502060c4416e85c1001a0e7c5d18091050a0734682410983da001c249869d009e069207ec165000a1b9c31a836505c616bc2d485dd0416007c1a88167046a0c3c07686ab099e11fc5cd84eb0bf2112c1f2837b02122e8430e863b01fa04ee006812902763b0c2af8f9e8277170431e90e114de313c4874129801a15742ad8cb11aba02bc01241098aaa15ac31d80fd8b821a041bd800d01fa339c20340fd8c7a438427f86e30f861fdc32c865d0a6e15dc3ec87d30d4e18a430086091e3a042475840ed8d8e1b240dd880c804b2254452827710c500160b280050be20fa435e86bf003e2d54105802523320da407e823b206200340db80ed0816303c1c58b4d02e624dc0e740ed801a133c249816f01da2ec405b80ce81fb2d54579854d046a16fc13d90570b16003c00983df155a065c0ce834f229e0b7a067c3431141009600285f102ca007c1b280cf004a1d1a067c16506ca00142f8874705c6007c5aa8af302ca082c18e854d05e6076c11a830f04f6162c205800d07d2059c23f8899019e0f6409440cf801a04ec2288273170e033c5a28751021206e2002c01f16aa059c00289fd0c1d00d62c58783080500160b2801f183a0f940028025047607b424984850932039c2ee820b06a2003407e836920620d040a180350eea2d3449b88671aea10ac73d4035974600d428a84b305ea22ec41341439422242c4db91d7137503f6006802501ce112c1a8836502060c442e0890d073e270436e80dd102a03be39f87b7138500962a690b6800b1774002836916aa4664105800d004a08ec8188229136500960068b5523322bcc2a682350b7e09ec82b85890b1609e4012838b169a23ac12289b305ee13ec7844005800a2bcc5aa83650c9617bc077823b03da001c198804d0aca128c46084c107fd03be17985890b160cc41e184cb032200240bc8b8b146e2bba002c47f09222bcc5aa83650c9617bc225820b033207dc11d81ed000e0cc40268951033e139c33f832b04ba0dc40a9800d05c6059c81081430e8603f4021823704ce001464f80ef19f500160068005015e22544528277a0ce2282133cda501de350a11bc285079210243c882010e3a02bc8388d4a833f2bcc5aa864b0bde07b4003804d08ce12fc0cf41998a9a0c3c17982070b12162c0cc800700122ac40a9823718ba04245604237800e08dc0848a97096a2a2a11bcbb3096a2c72114c1f7097a13bc11b843501d9088e40686aa843715245aa86388373057463b41b7801a26ca0d2c7ef0c961b5a0cac5891895061e00f85bc82cb007c1504147876e0ee47e3413b84522f82053c331079501460768237015e145447e40359746145443a80af05e9007e053816700a2007c01a862b047d00d6028801f0b6600d2053c01f0b66213200fc0a700a2007c5fe4129860e13b455b81430081029e0539253003e2132086c6bf1a79029e028801f006b1254019401f80a212540288499092200d400f80a68083050426a401f80a246640208241027e0a1c0eb81ed02fa007c003810d07e21422053c051006a4664020813f03da001c1f8871a806b0104929816700a218bc50e8549162e0b8c24884990906010430f813f03da15a42b383e9089617c4230803515f20c8c11080a7058e423c1ac8b2f09a61fec4c8899520ce08e44c040a7827e09841338147014d00d60f6800702ce01442488499008216ac2a4859b050e0c5c0ef818302522b3c13b8034825304a40dc821b161504de442842b025731bc6cc8d59021314e409b404180a2126408480510a924664020812b101a059c24a84910276059419a819517b6426c51b416584160d44130823502fa043451b816515ee02dc6748515193904ee2a4813b06a2059c0c38335032a2f6c1c6810d103a1fd47d7418784160d44130823513fe0c7c0be83a308b604320b2c60d0dfa2072095c10900a217c42f791f70bad0426020805102ce18bc50e810910f215a402a41098082042443c411b946a27e4522815b14ad042602881090922060a084c16700a218bc50e80410ad217c4027866103da0c742308af908960d9418982e30416187c130859b092a12443e68109159e28dc2c88a210c5a310a084c10905b227fa084c5c10ff22dd45eb90671472289a020c05109320102048c3d10a2a2212020c04106dd019e67882171d8501060288041092205f2020c05106260c740208acf167613b41568a3700ce20341c6819701662ab444384510445019e020805106262b3c51b84ed036e0db40b385f100a215242d585ef0b260a9418983b307e2118459d8acf055a0c741718261092a120c1f289ff16ee25b41c38c4d0e423032020c04100a20c74028826102ce18bc50e80550ad20f5c1ab83e302c9015624a83e88083014418e85ab0a92059c317836d054a0d242d580510c5e059c2f785490be2164c33f846115f2059c24a848309220104361405180a216cc010405180aa014401085ab05e60a1c033809117be0ecc1b680352342060c406848f089604fc0f68109120226444ca906712fd04261ea82a7122227dc4f48e6913e500d61ac836d036e13b408d8035110e241c822403589da2c2c14f88fb0a1201841f3803518d9024603380210b56015402882f30b3602441b6835902122bfc0c28b750ff22f5c86582d500c2061c8d1410990e220943d6409180ce)) (q (ReplayFast.packedGroup 6 0xab605f84e508c610042d183fe8253075c0ec81d5038208d414780bf03a6118c1f283690e9e04a40d3c511034d04a65e69217051e1d3c12284e502520d3c16882ad14150b66482894285af0eb44b042d598d623fc66a42cfa42e11242b582d685330a64578412996fa04a2166c2ad036d05c6583817083270a045268192855b206c0cc8309055d01a63da8068853f200c4d086e5133d073e55c81ce84f30b3c74642779442464c4134269a02a371c217901684cf3e747dd87871d05074668b8ea31fea074480d426582ce22f203fc07f0805089e113892884bb1a4c5e081370d31091635f86c7188a457a114c21104523fc429e8fee845314d4114420183de0914100851d0a7e3f02122ccad19e23304679855d091107be0f78f94845314dc7f941f99a36085c76b410d8f2e04320f7cf9319d23aec1348ee6839b0c0c55441a7903a06620d2c9c5072a25020cfc6bf0d8e457c24f86a8833321cc58a415b8a861bda0a1c39305d904f62a29084826f2f0426f869282370d544ec410d8cee14c2070c57101b70aa459f40cf8c8213c40d88ae30222146c0748793047212a401480cd0f861f1c02580630ee61fdc28e86ff18223c8c06187a70f9e0bdc27c8b2d0cd60d6a052c137035e2342028c4db1191009600285f501b601440678461014a12142498025000a40c406b823b22aa1ffc28c8c3d04b9036e00280a500a2033c06b848509260094818823b0ffe30f41478a1b0155033e05280510926009406d8369019e082c073800506a200340a18867034a24dc21584291aa1033e002823523ba033a06dc0510926009400291dd06d20a4411a80cf8f3e1d62052c02506dd016e13288b080a3036c00280a5116601440028025014a1184225835100b6038446c800d037606dc067881a81c328dc27680ed2349016e070817d099e016c0808a0a81c3207451b805a80a3001402886e701c10146230854100a1033e31189d280a30014012844b014a0f941b4810d103a003402884a3206e11ac442815a80a30d4440e89b306de082c26780cf027a08d419c8050821b139c0be40a5800a03c48768005004a02948ee83e508c2112c0be84cf09ce2f6408d405b9416043450087d711a2292442a89f310a2248402d8a3e821b05cc086411b86de0da41a88ab710ae0a3c14890230032075c1a781ef171a069c157881b14160c240868a010c461f5a086c4ff02362b9c52a40a5800a03c48768005004a0dbc8ee80f106d20ed40528005004a03c41f28461048a0dbc1b481670219016e1d885cd00b504f62e08199027a249449087cb124d06664ae814b89fe258c5738960827b03ac0448ba91a5e07e4691410d851e0a44811874f03b2075c0868ab108ba052a09bc173124103be4e589d32246250206eca8704ed009601280db800a17d2034c9c5138e04f44e540258896036c002835102ce01a42a9813706ca06640738493090a0c44081857b0b821abc11d85f3001a07b436c890d004a1b744e080ef01b9066609b8069047607b400280f102620d9410581f708c2112c06d800d004a06643a788c108fe067c0a982e3055e2cf439081cf015e099a0ccc44b08c22cd4267819f11c246840cc419f88c2112c276890d0a82067c6738d40833f0e94870813ba0ce26f209bc0db054104a63548a3310b50426898880a80d3036c0348365054101a600280f102620c3c18d83e508c2112c06d85dd06a20db410581dd046a01a44ce800d07162434094846b08fe056c0c1884103761b6409b89c70276042209bc13713921f241d24129826217740b384a30af6133c2f986d9025223840ccc9c7139604ee54989af135a0b9c4d44129899e243427684ab021306ec0848ce7033d04262e089c113920e9432087b7189e03a411c813b0a6e15dc06687a90ee101a60b38279053e03c48ee813102ce15ec30e85f30ad614c42be84a305c609640a988e12066095c034800d121a042440d82af0252073c0cc8845015e017c6d48da51b3e36ac29a85ff0e5504a610882290252073213cc279053f11fc055427981e247742bd861d08f909de5178d9a845330b425a80cd1e75036e0029099000a17d423082910bea0c6c11480db094611ac2258901164e264206dc30f01e243b42fa844b099e0db4147898704ee484427380da84ef1444453844c84e721dc1188219196d094e129828e845308a41b6425d87fe02aa114c30f063608a4122cbd9015508de66a842919a108a6197847f051e261c11b82af103608441144237855e206c114803707921e2406184f9046e08c456a8d78846f2ad46354229839e08c46d48fe51f2620647f741cf9a0233dc20d8c70839b00dc25a83c90f221e2c38e86f120e23cf46678a671e7506ee00689d083731a9401041a5988233720cfc12b1b1d06666ad80af195d00160028179803e2d9a0b9c1b306d505be07981b681db1fac35d4091878a182a002c09102ca00143738c1d01da08ec87f83e90bde1f941b440ed812200143738c1d0b5e007c82b800f01da17bc86940ed82ca001437380910b5e059c11a80ed0b52164c1b440fd927a03f20adc89d114a218c07488a08213225c448889b113e056c45040fd936a26944dc9127136102460b28365000a1b9c60e85af003e059c31a80fd047643fc1f485ef02121aac11d81ed0c6a0d94171868104160d4433986710caa) (q (ReplayFast.packedGroup 6 0x380c24e86851e4903e6116804913da0a4c0b6824b0eb903161708d7d001a031417882f316cd031617382f105e615340628edf04de3c1c5dd8bbd17723c5c193834d139e26ac14a82971e8e335c58c8bcd0bd2047c092838901f227144a0837706f20e740b1908713a63d0c31d826a85e709bc7838f17064e0754173854d1776335c057822d110e2c645e6838901f220942d687a306b10bc67b6801f1eda22640578cd685cf09bc2c682e705e628f403e8287218a451a173c28718aa0c9a137c2e71e2e0c6c70182e105e235f40ae830d062e042c0088a3d1dbe09bc4a0817d1e4a001457584570bd90c5e18680ff05c10c467b6801e861b0b841788307a17a0bd688e801e85e30b9c1708cd71776005c0ea80fd1e6e0034176c0b711310b9e1708bbb05ce430c50f8017003d0b9e1708bbb05ce005c00242e7a25203fe07f803285c335f447f8f4885bb12e450d42d987c63ca216bcb2105410b464678b6a859f129c13d862107210b366bd88c31a6d0ae611a836e856b0ba4156cb2522c2384213fc25d01ef03dc24c890884f3059c42c425d803e074e0b381d284b32df43244023804607ec17041f38d7e07ca05ec0bd0be5095e1b4801906dd080636786d510621c445c741f9819a00a42ad86ed0f4e171439b83d308ea0fbc04c843683ef1b1436686aa83a3138c26f89de833f1eec2d240259eda00920bdc01f0521017e088817b0dbe06c428287c30f5e476c3fb80e90c822b8c537851b04fe01d402f853724ed05ee03083631d21021e30080cb010d05c62c5874482d3160c1264155937e45644d3405780ae0f7c731801e827b013419e83ec82570bdc56940ff9eda001207ec3e70009038600b8b20814f031c00b8f6d014e060206dc985133225d4893899a814f118c58c857508960f9c00b80db218a0a3c3a783511eda2f040cc82af02ba055405340db88c60a3c3a7844b07ce005c58c85750b820d447b68693033202ac0e88825229629a406d40d9973207e2033c0670462086465640a78b823db409b869304ba13fc3df879d0f6a029c35784e516e2295407089f5148247f452940a78b823db4226914b01c21fe2051c1b5163205ea00bc0bf002e036407f812b183e3db42de8369014606d47b68b19179a08ec0bd84af06821a8c34e80a6814703fc00b80d90256307c1b48f6d0b7a2c6411d800d20620d045f683e708960e848468f6d0b7a436c60f8463170a42bc05180fc8257059c06c80ff002e082c1b4813d046a253c58c81d307421ffc3ac86c7033e0e340768257025504f60b381d304760f9c2a980ff06d207f41a08017074203647b68463027a1ba4076897b033104f624986ae81b33db402c80ff002e0a4481181d91a3a074c86487ff01b2067c09e40d9851e267406c8d1d03a62f3458c83e706d2473c26684ed015504f63ac836881ff02fc00680ff002e124c7b6816f063629341b282e3041602a411d8a510412010c231803507ce07dc13b8ba3210a2d7c14288f081ff005c58c8bcd027a03e60da817b01f203fc0b8413d802e0c6c148800d06ca08ec1f3849303da0b8c054813d14a2069426f816883df033c075834c83a3431456784ec834b00344e6416d97f60a4c15a874a802f005c05f413d801a3db44a28947127e23d40b6894281e7123c1f4401780d203cc716801701e6069409e80691eda08ec1408a4d165103ce00b806901e606940db401780d208ec0e8832b06ca069409e8f6d050229341048015002e423433682e116320e3a0e8c1a5183604f20d2c13d02df3db402c413d80d205bc1b2823b2046082c0068b1914a2118c1958f6d07ce04f46078b0117be48540d286e9176e0b8400e801708da25443b241a589ca1aba0b7c0690476408c11d903102dd04f605481cf10360abc59e813d0916012c6cf8fc708363f2a0b4c2790ac210b40e8411b89be046a0a5c5eb0bcd04ae05483e50255050e00689b301da033c86d8395138904a62ce84a281c71d8c15c40cf801a2502046c143034a0bb2034c0bf07ce01a47b680330b7a3db403480330a9a07040e980bf163208d40468f6d069a0034251846b089629342dd8b9715a209942c584cb019e18f487080e91391033e00680a905b220dc26f89da811b01a47b680330a9a461c58c8b97149a09940e081d3017e08d400686a30d3a01347b68033149a0a0427284630c960d940db808d0c7a43844a089c9139605a44e2408d9eda00cc1a680a9111e1394267819305ae0d9407581b680d3447403484a30d5e00340e081d3163208d405480ab011a07541878c0f07122a34067408d815202340768c0f019f40dc0f7408d979a02fc0ec81d7051e10f44ce874f074e204c071859f01420b3a034c2350252045423f84cf0382074c5e68b1904160d447b6814b06ca07740ed830f01ca0234607838900d213b437484bb009a18ec006890d16320e2405f844b1eda02a423183e502560e948a589d11392325c2b188230bca033a034cc0f099e13942e0800d017e112c054846307ca04ac31e84ff00d21efa095c1ef040204ac21688b519e502365a981151eda0ab412c84ed0dd21ee455880830d8e008c1ed808c855b003427290c5033218f487089cf100625044d589cb138a172c4de414b817e07040e985c1046a04a400684cf08960d4405481b7059a0ab460780ed121a223c075814b1285) (ReplayFast.packedGroup 6 0x2fc11088250202007405483470dde0b7c171899707ca23cc13341018202081209bc1e700fa184c120407d80fa02fc02c807d043e03e4143820d02ee09045e8813705f105de03e80f9043e0a1c192832d092e05dc163848523aa494c50d818082ef01f407c8287065a125c1718b19043e1a041069069215e121412082211746241c142817683030d6441a407d80fa03e42c6825b002a480c5cb8a4d0a9a08240c080170479088e3d885d31b0e0574706407d81f2451c2c6825b00fa42740c0801122e2480c0a1421f81f201e2106c58d134620fa0e2c1c523aa41a450b40f98a922e5c14381e704822c645e6858d038a43dc31a862b01f1079e02c80be83c7161c2ed411f8742169a034c54b1611015e0348e4700ae3944106841f1c5d01a664a83e51c66393c02b8e51041a38bc08f802d0bca211c44981f680af079c7238e4f00d2015c6f3800d003e02a40f18c9483cf393c08f820d00d200cc708805703ce17ac17f832d048225f2034ce4f00d2079c02b8de7001a047c64a824112de17ac723821f01520aca0f3c0571bce08947274069823e06045918017041a001202bc20d00ae32545918d39015e079c034800483cf047c106805700660d442a6800d03ce44a42de8011061e416c51e802b21d637d41b98b21112d015e64a8e11045a0834717854d023e393c11182871a7237d405786b11bda10542158e3d1c96484c34e86a300ae21247194057809e015a111c54d041a38bc08f8d39082a16ec2c58e3c843f393c0f1c81f03c5083664a820d1a71038e07187dc841b083420783e71c8d0836727820d1ca2047c17a8124843b02fc00f420d93ca38cc21383e11c8d047e64a820d1ca234e472785f513ca38cc216811e84270c445c4420d9a720c4464a80af001a3db444c41f78a7208c44b283d283c70f94719419f85c60dba08fc3e11c5d036e36286d50bf102462d485af0b6623bc04886350dce30742d48f6d02ce16bc0c980050b6617bc09f87e5023e1aac338885301b5047e0f680070926067a048c6e7183a16a47b685af032600142d981e320ae4554009813f03da43fc00383e90bde15943f280912092003408f41e39eda064c0d1c0050481067e34e81a31759064e24a848f07ce054637382228237046c4a0414f92be48ec43d41059e963c241758f9680cb459400340038faa1f6c82f8707049a000c03241018a42145c00f8f6d0b6d035e0808a130d022d341cd8a0480ff01fc64d8e751cde147c729407f843a145466d88011d69008e011807f03c602fa011c02300f207dc0704023964201e44148f6d149a059c05f80230a9a466c0ed819f15a207c461282a3224215e490a40239eda0a0403c8167065a08f406b8105032619c401184850991008e0a8814f0045078e58c81e283e30f9c25141e380f23db4140883f0b3a0f9c25183a117fe42c203fc0790b1602fc231807f18061cbc42f8479231d067e7b69094832701e40fb88290286005c7b6854d0b7602fc5e6858b07ce064c1a580da8327466c61b41779d1a3f8c3c28fec8287005c12040f38a8618a206dc00d0a4a20d203cc0bf02ce1a743518079009e03cc48985b50b5a036c7b68463028609040278a6b200622020a1c4e508c6300c0b3869d0d4601e402780f3122616d42d680db09d61a041438b1921b6050c0ea8bc70405050e249816708c6064c22585fd0b82133c2cd8f6d0152050c1f28a11091e05da0c9cf6d2092400c2c941778666486c5728a0915962a0411c8a6f0a6e18a43f887070f1e05dc5e583c882ef336c7ad80c51b01050e23181ed000e3db4801816702ee164c82482b481e713ac35180db00f207b4003869d009e3db424980f3172e461c0c98621064e2c640a182e9036d03ce2a68799060a06da06dc07903da001c00b81ed000e036c5e2836e81b70d041b6407982fe2c848b480f3089605fc0cf85b502ce16b427585c109ca133c7b6846303c60a1c5e68b1918a2436c1ac8c61053e036c03c850283c705fc0cf85ad09622f3458c80f8833f3db4247803282ff08fc0b6c0bb002d058e1b791f7002d04e60bb819e824b162c50c411f856a0c9c4d941178596045a06ec0dd151103e61ae85b504fe059c62880f90742078c862908117a600f40f88405092620d207cc28901f2286c83484e502fd03e61ae85b3003e02fc1f38835158a023e1828bd080d7087c031402b80d639ac07c8eb3011e3cdc7a382130aba335c015800d16de10ea047c06b1cd603e4759808f1e4a3d1c66b855d10c21cf4378873b0ed2151c106800d20f61e54400408f81f23acc0358e6b041a00347a38cd707c214ec2ae802b00923ca440082bd0556023a07ccf47023e17947a480f9055602a4006801f1355047e0358e6b1e8e047c2c78f24823f3d1c006806b1cd6047c66b808f07c23ca208fc0f91e6e02dc66b40f980d639ac7a3800d01f2335c40f86f31e5103e666b806b1cd600347a380f91e4a2eec40f82411e52005c0028f49083e0f9479b40f999ae01ac7358f47001a207c16c40c580962892047c53b045604e2035c06b1e2e03141378f07001a26cc17d8e03183e45547a38f490a3217944e780f111662a745a6406b9afa335c1308f1704de3c1c47f8f49050e3b7c057822d00d603e47598f47011e012c794856900ad023e0358027144a1c0c384870d0f22023c0b1815d1e86))))) (q (q (q (ReplayFast.packedGroup 6 0x8418d82e3012e0264300853d0d1a00dc000806f18e10006346853d0c02121c631800b0c5201bc04387e918d231ec0008423082e1bb463b8c7507c21d3c63e921d18e500de01b815a8133025c18e8c810132121c2168d02813332042178d18812f008401580cb063a0b8c04b8d13190200bc0ae810d01ea331c38a87a7165a10b42558d031436123c68584191a31025e015802105c614f4346806f0d1a14f418e830f0c1200ac01082e3001618a43f487f10f4e1e3c2898c7118f231a42478b2d056612b2037c02f02ba021a015c30f063a002401082e3012e02647a28cd5091e3c8c01585370d0a1e243d387910e3a1e343e9806f08fe3cf2037c02900dd026604b848f061e0264790842d1af10266187800905aa0c3c18e802b0132025c01080f3021e11fc78e410f903235da079c02100520c3c18e802b01321a3429e82e301e5026604b8099061e0c74015800900423c4c664848f021e156c1f28f0a821f3c240148f150a7a2aac1e4409781320c3c00480971e2a3c441f384291e11025e187831d0056002404b868f0d1a3d0204bc09905c60c3c0108009063a00ac04b831b07ce043c11b8cca821f0f9c0878f411e46058421582cc821f0f9c08784291079043e08783e71e3d043e014853701e70a541e4850f1555025e79f8f4519a614f401480971e7612042148f2081330c7418780210132002401580f3021e3c3c2118f10821f0c7418780210132002401580f3021e04bc240853d026a3cfc66982751e7504d618e830f00420264004802b01e6043c097848107c614f409a8cd11e623c9c01483f4826b0c3c18e802b0042002404c80f30a7a108c66682751e5d04be78f84231e35043e214841f1e6103ce7a28f1519aa3cd47a085370052025c79e8481083a3c8a04cc099061e0c7401580090042123c79082f307d10266187831d005600840048211006e0b8c28987890f221e343d3871d0fa601bc23f8f3d083e3cba037c0cd0d4e1dc483886810956302a00bc60101e61a0c8f486db018613e4321870b021e12d40d4812b026a005c1db804519e20264097837d0e3e0b6458d4045896a1c2c0d480c3025604d427c8601019606fc01b83b701320df42c18737008a0a8c2ab8af4808b011403786ea8133190c1d7810f019606fc01b83b70efa1dfc3bd87730fee06243e88c291d3202642ab85df0afe0a742e742f9826a478439884e910122dfc022818885e714dc78d8ccb204e00a405b848d14a23ab2178c15d0a6e318c6df802907c60fd46d742ed818604aa175c2351ff50b9e05f887f04e302dc41c416984e20dcc03b816882bf057c0b0815d1b95057e6cd815f1f790b864f28f8885b3155c8f242d38d16021a163c2c702c2057c6cc42c799063eea15ac60122350a8e38787fd1d310a7e29e85431f2909ee0b0815d1b99064e0ae802f019618041b98bc901e90436065802f02ba20b43ab80f4802f150c06586010e91002613d8009021a0c6c00681931282123c6314009801202fc002400981fa09ec590831d04f603f414f80151eda04342a68021061e0b8c00b85bb000e2b040048abb153e2a5454b857d0aba0edc2a1876c853f05b485e427b843a05bc07e410d84f60a7c086415b82b6212a14fc27b063a05b4002427b860e0c7418d816d01fa064c0ea848f001a25041768740821b00147b682a2818b14dc0864021863a0c6c02b829f0042393429b8c93163e34dc0138231015e09ec05383e51c62012c06290090dfe1774376921d08d109ee00685f5017e308c45181d511190436347829480430ad418e831b004200140548017002a001c0048b05163a1ac45454021856a0c740b682b5061e0c7418d80fd004204340c9c48f02f904360ea854d0382064c5aa8af300d209ec086800d057a339c1808d32857b311c70c42b5856a001400f90bc856b3db488e82a380662c8214fc2a3085a0a7a151c2b5053f0c6c18e8057053e0c3c693800b0546349215ac2b507ce0ad4247831b084e10bc72042b586360ad42138e26856b0c6c7158c8b13ca0f9471142a385460ace187899c85470c6c2cd82af06360a8c206841b07ce34ca151c31b1a6210bc2478e36853f0c6c151829f1c250a8e18d8d2b091e10bc70d429f86360a662168d2a852b18a48848684850b324c66a8d1f096a3402140ce45039e048c157426f903a0754412425f891e372421183e71b810936126840d0826105c12f900b07ce3fa2133c0cb0c0224aa12fc48f049a104c20d8da884b70c3c407424d849a3f4c2149001092638e429f803707921e343e99001092211fc8038fff10423ea2126c24d07ce3fe2126cb0f0846123c80040798d4a01e2125c53905c908f60d082988457191c9154177838618aa0b9c6cd02ed05360a68b2a814b05cc05241478776051a00acf6d0029089633d8584843f1b3c2cf420da3f6113a104c16713ad079e0b3883280bb059c02e41818dbe13ca0bbc619070904de1818c988033075c1288b8d05a60062080c6a51c3503e67b68291002a0a22047c5f901fa17ca00cc1d90a620f7400c407d835206ac434401580fa16f42c680f900fa184c00a8843006609042498c85011d005600a807d0b1a04dc42181e70c2603e40bb8bf706ba04020bbc359020302fc8d38834802b01f42c681371086079c834818100fa04dc2c6825f002a2f34106861303ce) (ReplayFast.packedGroup 6 0xce7b6801f23b9002e89591488013013c11f400380920114001842d01b1000e1ab8009045e318400082190092000c02283c70382082c2a69129006607a42d58011084232d42f885ef082a10ac659827313c2164c1b34009800601140248357041632e410a8c610002019c2168cbb064244a41438c91191e3314149800906120bbc168800b19a500260048948801700042a681e9002244a41e380330b560a1c0058bdf080a1054683400386ae08b4630820b000501261ab820b009208b4118821718c2018c766404986ae082c024822f0432318465780638002430a024c357041633fc65c90c3042a000463040459ac2011410c8c66808b358463e402f971a07ec022402b805e0caa013ce1d004e3864024802a804f009c70f85e50a6a01247098c89046202dc1f18e1501c6180a024c0270532387a015c3e71c25009e032801f01523db46448d2b01f202fc013854d00d63854025806d00c61c243ee83e71c2601244758e1d085638149098539020200ac02b406d845a085c7028de90066000419b406b80ca45a400f4065800e045469580651c320af421084251c26386c092806915b609aa032c06507ce23aa032c58b07ce322470e82311a5602bc0068e13009210ac7028e1b0e5a015c15886531bb615342dd8f6d1149012600380051eda00cc024817101c1012600380051eda00cc2de8e131c2e104408080e0808b0944127891e805f00041934007805e0f9c022800703da08ec36a81a10d8a064416b80c1109a007c2fb4045805e06840c8804507ce030406d884c808b01140ea91f700c901160178551007e42f482b800100c900de07c817a805f00bc00381ed017647dc0008a4b0daa1b147b6808e805f001c0f6823f027e02ec426402b8ca608cc5a44021824604da005c0010e66004c62d4009818e016a001c36f000300ac0018601005e00840008029019606fc004831d05c60114114800b006e05740378fef032603d477c87150dda01247e583b90096156c1e98ae10e6e10cc1f9874f1fa90126010802f02ba000401482e30056032c07a87170e02000c15a832f001201b41758fdf1d9e02c4024806a80db0084017815d00060004014802b019606fc00482e303260ad407a8ef9065e1c641d382eb1faa3b3c1dd806d00921bd2037c03702ba032c61640378c0200a40658dcf1b56031461683c9006e05643c486890e620bb2005c02f00061a34004831d008a08a4015802105c6002c037868d0c0200dc6d4400b805e000c3468009063a0114114802b0c0200841718085010e00dc0058d68810f1a340374085808a002418e8229005e000c346808505c60084037802a810b00bc0018009063a0114114802b0042000418d82e306a21a343008029019606fc04382670c520a5461f811d0fd21fb456e8ad901861f7c27c812b06ea0e640428da505ba36841dd858101921cdc2f185c50ab215745ad40858f4e18040df83bd0ee247c42558a1b1b42160406487370bc617142ae84f4808b000c0178021000200a4015831b05c6011429e868d010e058424783e705e20b1a022c003005e008400080290056032c004831d06360b8c24784810d5e057c0be80f50e2a1e9c022868f146e021c255853720da09a2022c021000600040148009091e0f8c1f3901b201a3fd429b83f4800700bc0108001005200ac0658009063a0b8c0018dd302ba0114042848f09021abc80e901901ea28dc38a84ab174902166e9815d010901160018009063a0c6c0be848f1fe600840178dd302ba00ac06582e3008902167f98045845230b2001c003005e00040048021063a0c6c042804500120c741f282be810b123c1f386af04f605f42fa80bf110616841734045805201142168ff113ca3f32022cdd1108e36ca001c02f000200ac0048021063a02dc05780451b5a371429f8dd10bca206c1f28db3000607dc5898d708007160c1b985e5046202b405a80b7001a00a41dc804b05ca1f54001905f0dda01cc08e816904920f4c1d882970f490116000831d07ce09c2017c045005e0c740048fc51f2e10b46ce404580120c740178fc507c6011429a8fc2808b0c740178fa300020c74017802100520f9c7e183f51f6900be17180210056000401780450012021400b80dd1f260f941704085808a00bc000802b001200841718f95096a3e5421580dd076e180406581bf02a602140cc80970d0200da04bcfbd00520f9458184ed1f423ee4255804b0f5641b2022c02f0012011424783e71f7a10947d9404587ce14f40108001005200ac18d82e3008a123c3a082d31f5d0116213802f80020024010802f008a3f04014853707ce0f8c7d983f51f410116004802f17e22fcc01586010042000401480cb05c63e5414f83b71f820a5434284b50e16196c36d878902420474061812b09c60be2017c02f008a123c6ca84231b2d01161f3802f8056000401082e31b1e005e0148429002e2fac238847f17cd005e29e86010052056c289865b0d0e1a0c3c480450f150006004800119e60084187831d063600bc00b8284805f057463f4017891e00240008cf3063a347c015802105c6345c3478c7f00de14dc68d40018056008418e831b05c6000467a853d002e33bc3458c6f18c600bc0434017891e0c740008cf50a7a00ac550802105c60d4467485130f121e443c6878b0e3a1f4c00b40018056)) (q (ReplayFast.packedGroup 6 0x1e8c1f58315013201445e040999bca1efc3ce8126808b00c41f380790b5a09742da904906ba08fc12081fd03ae05045e6852f008a0e84251408d804600c403c8f6d07ce097441a872f10be1214111808d24a62f02046c80f00ae2532011cf6d0b7a028c7b685bd0062050c05f805507ee008c8f740559eda0f9c23185bd006201e40068941106a1cbc24282228063015401880e880ab447407f40318296059c04680ff07ce00c402a408d82961a6c7b686a5016e02642a485bb07ce0054009838b014602a40a88369011a120c1a08a7f106e003408d41518c6a052a05bc49502963db40b886a5040215242dd82d7002a004c34d838b01461a7c1f480b706ca0234131414b9eda16f424a80fe828720a403c81f282832f3c489405780ae0ba209bc137014604f64cb84dd132104de09b899082733db4349413789be24d209ac81b055e39140e680ca825f14841fd412b942249e453140af815e3ed2092d1af122e140208fc251023d03de2c680f6824719ec365405780ae0ab200cc1c7003102de29380b6823f14ac11241118c8e0822086c6df0519042e61080e1023d021605180850b79040604885be81c300ec07040f78b2e174201ec03b007a0386148803d0076038207ac00d13a500f616b803b048200f424c816c807b00ec16b824116ce00f424c802481e734d47b3401785ee005a06fc1cf0462032a06ed1530b422e52005c00b102d034e225807c819f05f43a080ce811702fc07940898112022c4a040c18b42116430386530871015e17e82fb00ad01a600f80688167109c12f404f809e000a03ec0d3091e12041f1807d01660304240848f23aa00341f180bf04fa0adc4ea828e8183123c240854b14fe08742dd40b38bea203426284c9032e41dc27b407d801a0f8c060807d0bea087408a8aa300d2110203ec0c1146e123c05f80b314f2111c0c3814b10fe21ac03e88e511ba23a445581110c820ec41df829b03010306006848f092a054405f82b7043a1aba05dc1b9030d02d67b68c2a815f3ecc3458fae8143000414840338066382c05083e71c0d02867078c871a5200cc70580af0462147402583e51c1100ce05080331c0d02862108d28808b186c3d14033891e38342128d28805f28e435b87a080233db40b380a306a200440428045003e118401980f1014215e484c824103b2075c0a0802f07ce02d40c6834a816b0d4411f81fd02ce075c0a081d9003e112c402880f051e41a437c80cb103613343298a54805f4684017838c81430044042835124a64122022c045010b3db40518085001a226405d81bb069a26ac1d889d3138a1b6c33480a10bea166c8a389cd08b628e43aa86530c9e1efc78082970201028600680a3010a06ec1a689d3138a19a436d89ab139202d42e6844b07621904050810c817706bc48640b588c2271a050c7c70f262732042c3f7014203c404240a1814205141fb8011014617c42f78351047e07f40b38b550e4e0b3a050c3f7101a0216908830a80db0d84521401180220c44499401186a200445c1813e80233db415082130522028c00883110216003c036401180223db462b4011802217d4230835102ce0d741ac8117002203c4908886503c2072c36c90690bea07b41f380110bea090c7b68b39014a112c28287bf0eb603644b8874d1315004651e801117a90166806868d201d01167b68044807f0374468401d92f224d41ca898280270c4c009854f008d004e189861100b200fc33982df002600748a8828f20ae011a01fc0bf00b20214050803f1111011e8188724807f0c4c818836f04761844189903106d21b0435f8047031e00fc1f280f4807f016401f80f68143021402c83130c220b7c16d801d067a46cc834804d0d4212540554085808e062c02c83130c22037c1c7828f06720b7c009836f20ae08ea02cc04703163db418986110d3e1a6c00a838f05be030400980bf010a01640f5408581f20452023cf6d06261844023869f0d36005405d80b5067a013405f816f0229011e1898085180e0cec58c8046810b021404f831301f20a3c050836906de075c5c640a1810a0a3c04e8495062646cc8a8906901821a840554085832e125404290db0626203c050809d032e12442364085833a125404280f781ee02fa05dc1c70942028405d40f7892202ac231885e80ff083c03f404f809e081207ac1c704ae15ac12a85308147028c13f82d6814703dc13f80a301e9047654291e4821f2a14389410d950a1f3a080ca850e7103d60488b6681e7125c00240e982da2c82051c4eb0145038e2318461030d038607c801e81bb264415389f281b71b1c0b9834a81b3073c11980cb849a195a064cce519be109c63640c7801a2a8a058c04d0ce202c2005c59b001500a60d881110c821b846f284a922861f0c3df804b0fee1e740888641036212a407486e1235e29bc28d91430bfe15bc01481f9184d03164a081ab1131030e11d8a510481001e00381428183001c09e40bb800e04e2053c007014d02de00381948063001c01840b5800e278a058c00718290266003875e812f001c10f408f800e081a043c0070661021600381e480df001c0cd404d800e0132023c007008d01b6579820480d7187c073802a80cf13840d68705214a05aa032c8111519018e2a6854b034501262c68015003e16fa005c7bf0ef2002a022c01f0be9) (ReplayFast.packedGroup 6 0x165408f8463103a137c56587bf0c8a281c02b8105092640da033c0f9001500760038013103a003c7b6816306ba0072017c00f0016118c23f8bd9005d00a601480131eda1ba2014cbcd00ce01bc1a58029157a08f4007800707ce4124722406f801600a455e809d16322f3403781b50103022c0ba4067800e058c00ac491002900a600a8013001e001c1f381a708c600a200ac00f07ce02ac005800f051e00540408066803b2bfc00e406788c6100a017c00f07ce02aa00ac00b001e0f9c0558597051d004e00a800706de0da401780130016003c0338bcd20460d3a00ec993003a2eba00ac083001609fc017800706ba005424c803281070f9c007802f0922317c0058bcf00ce118c1f3802f0922120c12081d70a9e08fc0078007209215e40fe808d0c62094c20080aa80cf003c122402f801e07cc2318007005e002c1a88067179a3db45b280a3001e0f9c1a5810b0106217c09a40838146042c2258d0900fa137c60987bf0f6a203c0f884e506a6282c1b0891880cf00bc0039048805f118c033800b001e001c017874f0d5e0a2c27283ff08021464232402f800e058c017406b802a00ca033c02902da00be00783e71c8900ae7c38f6708263dd2014c74f0016003c147400b801a001c0db8f6d139e0d340d2800b0146112c0f786e51722146c4e4401b81da051406b400b8016003c00383e708963db400682d701ea06944e7834d0362043423189ab0f7e271c04d875b0f3a449467583eb047e07b43a682431722471c5ef80d680170d4400381630c3e0034005844b037603d40d2834d036200ba005cf6d16d1001e00586350016001c00286af0926029c003c3e70036003c231800700ce0a3a003c00f08c6006c00383e700522f6440d80d90ca62652014c3e717b2032a00dc2d7000f001c11f80010475001e1f3800f0052001c0ea846300361d3c01580cb10360034903402b800201aa00dc00b001e00a41f38633000e021c00d86af092600aa00dc00b0cc6070c0fe8ad103b60754231800f003609e422582cb068a14c4239859907fa00340418940810f0f9c0078029000e0754000800b08c61abc1fb84e516023912035c463001e0f9c033c74f1c8900a631a800a800f002c31a80068017021c0588279016a002c033844b132a265c49a806b005224043c987bf0f6a13842e084631316172422980c1131e21744124029932a2404415882f089602a4014898c80d724043c987c30fee13841ac897f0eee190c74382bb00d60b0a033c0b51eda021c0058993104609e42e081d508962984491895f0e0a1f0c033836514be197c5114067a4a6021a005c0b50016019c2258615055227dc2b880dc80cf002c34a8363055227da005c463016a3db4105827907ce112c05b8bc314c227d44af8a41058a0fac005800f116e40f428880671461002e2258279016a021c7b68a4113ea257c000800b1462217460b8a52816f02d42258f6d016e297c35a8a22816f3db449140b58272021c058c1d501f1021e16b800d08c6021c13c80f5034a2504007844b0e0a1efc3ce834d01620fac8ac89aa81630f9c0558493092205b414040a7800a029a04ccf850462339202cc63f00b1023633a86d0811703842d3406d80da281a043c00d138d020e4d589cb138e18944e2403598be20d42c585d9003e0b5c08a823f0e4e16ec2df85f1183a1f940588567006901fe24780d307ce125c00f80ce80b72f447b6805a80fb253447c836112c101560008051800a0a42026d0e3126208e491740458d722852005c00b1451001600f80451eda03f4002808b091e01f40674045801e05e2021c00f02c9007e007801e80630b2407240238a32149c2c58bf4800b003c00240159eda30ac5e080eb17a1003e0078f6d002a16f405f80a30c6a0c2c02a40159eda008c3de800f0a9200c45fe9253008a0814021875321ee1ba4043864b068a0b8c248848314fe484c0fa8261223a00540c18a37009a2a4441a8c53163208b4041404d8152089c2c89205174501167b680230f7a00c43a9800f21ee2ff437480870c96494c2a48491090629fc909849904c24474054859b0306170451b8045041e01fc3598a21104a24ec4ca8b39016a265c2f080c0808b00c44028bcd068d008e01880bf001e120c2488463223a18d40bb872f047e0d7441a400f80460bd47b6804503ea1ef40118015001e484c0268b1904ca0144105883f01071ee413785fb146e33e2028c00f002a3db402287bd16320994028921303ea00c40e985c10f7217ec51b8277106a1a4c6158a69045e2f0c4ca899712e60302026cf6d008a1ef4007926b0b6e16243a986e9009a192c0228f6d001e49ac011803104821ef413080990c4239741928bd0801f00c4011854d04823db402287bd001e080c1208082801f02dc0188023008a3db4374854d048201443de826103c60814007809f0232038c09e80e9068a013404680db12f206d445c40e99cba0c944bc40e38062153411040b78a9a00c40118241008a098404cc20f015201fc1ae813d011b0cb45fb8c85020620944ff408384c202a41ac807e80a3008c02280e304390116011804508c60872022c023043a008c046803102860f9403c883102ce01149298359022e244c2b581ff002a0a24018807924a62ce47b68bc306b2112c12e85c10b5a16d400a81df169e2c645e6809d0106))) (q (q (ReplayFast.packedGroup 6 0xfac120803f03aa0214225809300521b640d285050f7e1e740dd834d1952076c0ee803b001a0084013804d02aa07f402b8035092211fc1158b9d07fa33aa01fc093002e004c2258009009200fc026874f010a0a3c021403f812600a436c8049009a0fac2ca80671a121b4c01f4049807600240558491001202ac2498134808700340dd81a5036e445c4e9403f80da246a01dc3e7002500e603d8052801f00e466f800f07ce336a01cc00f19b601fc22580c8801f00e40078ce480730f1c2cd8afa801700e40058049122a28340258a110072054c2ee801100be282201cca0d14221b8c4a689150092013401d8a070f261f0c3df80390f5e1ed403089790126005c5098ac70212281401f867907d6222a01fc46b238a282201dc04908aa117c01d40398092253431b80690092025401c403b941e00e60268a06805700148114029801217ca013c00901e1008e1378064803b01a40408623009d000e001836f00060b5c03580010119000e0458003054e0aac4c980090bea112c8ee80f105ae2654026898b007e04dc2e681b30dc6140c3df879d024e12dc1f5898f003a008c4cb808d004e2d844c1811d0c822632013c99512f2188c861802706ba00aa013cc31100a462a011c0091756457200ec08b00060a9c155899300120b5c00e86e702620a4404490c3027d00760458003054e2654155899312fe190c00485f5089601344c58137007e06cc37185030f7e1e7425b898f0f861dcc2e68997023a260c56782bb0fe62402001c0290086000c0f6806f001217d4225807300461a040378027001200748ee80f10db6022c5b08079002200fc04280990d1a1a440928038804f008c02d835f0c46088402d806f0012008c34090c3003a026403e83970d22013401d8b0b11b21244015402385ae010c037802700121b9c12c8131052229cc011408d80120a42045c97100d6013400485f505ae0a3c3a783e701bd022600480bc809b11840094007800e0132029c00700a500fe003803e810f001c0a74085800e0292041c0070ae502060038a8280fb001c0ab4079800e061203bc167054901ce00383d48073001c01c4071800e2d9a037c0070fcd01ae003884c80d3001c4564067800e48fa031c007245d0176003828280b3001c871405782ce11ca027c0071261012e00391e28093001c4584043800e221a020c007113100ee00388c48063001c469402f800e2342014c00711a9009e46b8007800e02fa00ec02704620072013c02919d20f9c013402998de00a400f8c6f00520024013800716cd00b601b82d6805310b467940278052009c679402980120074676800d0bd6007c4e7400f803e003c00680091685009e676842718dd008e00480f1009d008600491dc803b00740118f93085a366200ecfc10012007405d8fbb1b3200841f3842b1f2500860108fc3092a00a2010c02d004e00a46cc807f1f8200842178fb7090e3eea016c49700533ec40148f9280430084678402988423662010cd9900463e4c066842d1f8200140108f54804701fc7e080b307ce3ec200ec01d000e3ec47b68d99016624b42128fc10a1a01e47dd401d801e3e4c0038fb1083e3f0200bc0090c91005602c80ae802700242fa400b8146284a004c01f0012031c00540098016112c0048f6d0baa2dcc2fc86e700d20fa2005c00b08c20014009801f04820b5a009c01f0a9a059c004800b004623ba005c07f003e00247b685dd000a002c2f785f10086082c393800d002a00d4009801104ee250404880490b7e07442be80c51132051c00684a50112193429c8aed1b5e31ec6db81bd00ee012c2ad824b015a00b43ea87db20be1bb439b86eb00e61c1c85591f5058211bc089810f00e2034200ac091000a007c393808f0d8e0054267800d034a06ec37184fd0f7e139c3ce8cea802b16fc2c5800d1eda2ac42888941026606940dd806501722262009c58b0201002e1f480098012007c16b8017002a004c35f800507c604fc1eb83e5003e002c7b6816700c609042df858b025e2d5c5568197033a0d2c00e81290f720214136401d83b611ca00bc015000a0f8c09f801f00162d541eb865107ca059c2a48483043629942df8aad025a2b240978197033a030c0188626802b004c35f8043000a0f8c09f801f00163db40318241009216fc01d919b0b1608345ab401387ca4172005c6e7183a00261f1800521fe04fa003c0290d8e002c007800700ce002400b806f002a0074017814d01c2041c8b580d5002500be00b8009000e0dbc1ae806a802f002c0da8abd1632027404f8081000e002400580290d8e2c6455e809d00ce003c00b80e115d5005e0f480138a32291a004c067038200bc00581d70012004c55e8bcd013a027c07d804080270024014801502da019c0bf800b03b2075c0e0800f000e0f9c7b6805700fa00cc0098f6301e63d942f28a0e801300a436386bf002a05b4004817f000e0d148ff8096802700a436386bf002a05b40048067001607643678013000e005c40e8b1900b9005e01480670382002c0eb81d9002a05fc0b6805700fa00cc0078f591eae336400b8f0280fb00a403381c10016075c0ec801502fe1b1c35f816d0012015c009800f000e0f9c0838149103a35fc7ab842d1e95015e2e081ed02da1b3c36380130016003c00383e708963db48248d0916ca01f40fd82a5068a) (ReplayFast.packedGroup 4 0x8c0058021037601044e98085009a01d402289c68043002414780090026024c008801b052207640eb823508960004010906906d2044486f83a70ad5008e0088009034a008c050800a804724844f983b110aa2144049801714ba00bc52d80130896013451f85cd0651006e00d803f001200ec0558093002e16e4248881a803700ec00d80090331006e04280130896024c01486d90a0a1efc3bc87c30f5e010c008803f06d2005c01080270416002400d808d051e00ac0eb81d9048600945318023024604445ce856b079e476c527402386a2008c023834f149e2adc073851a808f28d415d825b16c60dfc52b402580360234008802b007e002c04280130896024c01486d90a0a1f0c3fb836900760d4400b8397004a04ac8b18a2a804b075c00b802103ce2014012401b807e002c0088093002e00ec0068027001206ec00d80d713a60e343118047100a206a021c03f0022024c49080850026112c01486d90a0a1f0c3fb8351002e002c492892722c6247201fc0090022004c225800180020d9411d81ed052200340dd81a502760d32008c009007600440558241007e07541a6849305010046120803f03aa0214009844b012600a436c81a50a0a1efc3da879d03b6005c006802107d6010c29289ab0022015c8ac80ef07f2271a021c23f0026)) (q (ReplayFast.packedGroup 3 0x1540114005800a39d2004ce77000b00140e4802c800b07241208005001100a62f28028805f002c0188003005e0902018c051005f002c01781d5000500be2498497005e00d40128022805f002c01780a30926125c002824708960d440428001000d00be2498497000a02ac01e84850742308414781c516f500ae21f8038803b0754011400180020072003c001000d00a60008992804f000404340258002020a011c00100d1008600080628037000402e401780020162009c00110050046000804e801b0004018400b800201c2004c001052201c2000c0030012004c2258011003600041f58351012600a436c8017001a) (q (ReplayFast.packedGroup 2 0x8c0cf803703ae076401688c7003e0a3c04280070036004401080170002301422580eb01ee0fa42e8802700ee00ac83488d90032079a003c48f01a612541f3817d0e821abc00a89628003004400980170042001c28d800101d6028c0134005801e0024002856d048200a2000c2e3000100b617182b88047) (ReplayFast.packedGroup 1 0x2c000802500020d44001801d04810006017801f000e003c019800500360484000904321960032002c01f000a00740014007805e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30429 : (runProg 6 (evenMask 217) (s30429,get4 s30429 0) p30429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h70 h87 h88 h94 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7812 u116 116),(R u1 Z3 1)⟩,⟨(R Z964 u87 87),(R (R Z5505 u87 87) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1919 u102 102),Z6540,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),(R Z7104 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4766 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,Z5890,Z1094,Z1094⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6730 u68 68) u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3177,(R Z7241 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1303,Z6106,Z1303,Z1303⟩,⟨(R Z2477 u44 44),(R Z6846 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3352,(R Z7471 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z5241 u107 107),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1490,Z6292,Z1490,Z1490⟩,⟨(R u49 Z2706 49),(R Z6972 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z7683,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z981 24),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1937 38),Z6580,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2976,(R Z7127 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z335 79),(R Z4795 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1183 24),(R (R Z5987 u68 68) u94 94),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u106 Z2182 106),(R Z6756 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3215,(R Z7287 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z576,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),Z576,Z576⟩,⟨Z1334,Z6164,Z1334,Z1334⟩,⟨(R u113 Z2530 113),(R Z6884 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7594 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z754 79),(R Z5310 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1518,(R Z6406 u94 94),Z1518,Z1518⟩,⟨(R u38 Z2767 38),(R Z6993 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3684,(R Z7703 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z4380 u32 32) u96 96),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z5729 u32 32) u96 96),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2024,Z6638,Z2024,Z2024⟩,⟨(R u63 Z3024 63),Z7154,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4834 u112 112),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1254,(R Z6026 u68 68),Z1254,Z1254⟩,⟨Z2338,(R (R Z6782 u68 68) u94 94),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z7349 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5077 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1376,Z6206,Z1376,Z1376⟩,⟨(R u49 Z2548 49),(R (R Z6906 u70 70) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,Z7628,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5346 u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6450 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2805 u102 102),(R (R Z7019 u70 70) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3759,(R (R Z7730 u94 94) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4552 u32 32) u96 96),Z158,Z158⟩,⟨Z1076,(R (R Z5751 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u100 Z2062 100),Z6712,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3124,Z7217,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4893 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,(R Z6066 u70 70),Z1287,Z1287⟩,⟨Z2364,(R Z6825 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R Z7423 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R (R (R Z5146 u32 32) u96 96) u124 124),Z690,Z690⟩,⟨Z1410,(R Z6252 u94 94),Z1410,Z1410⟩,⟨(R u113 Z2632 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3550,Z7648,Z3550,Z3550⟩⟩,⟨⟨Z908,(R Z5415 u124 124),Z908,Z908⟩,⟨(R u100 Z1845 100),(R Z6500 u94 94),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u24 Z2866 24),Z7045,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3820,Z7753,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,Z7817,(R u1 Z9 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5536 u32 32) u96 96) u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1925 38),Z6554,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),Z7109,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4776,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R Z5956 u68 68) u70 70),(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R (R Z1123 u70 70) u88 88) u94 94)⟩,⟨(R u106 Z2168 106),(R (R Z6737 u68 68) u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3190,(R Z7247 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z512,(R Z4936 u76 76),Z512,Z512⟩,⟨Z1307,Z6122,Z1307,Z1307⟩,⟨(R u49 Z2511 49),(R Z6861 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z7578 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z5256 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1494 u94 94),(R Z6308 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z6979 u70 70) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,(R Z7688 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4148 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R (R Z5655 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z1941 38),Z6596,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2990 u42 42),Z7133,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z353,(R (R (R Z4802 u32 32) u87 87) u96 96),Z353,Z353⟩,⟨(R u24 Z1189 24),(R Z5994 u68 68),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2214 u44 44),(R Z6763 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3225 u94 94),(R Z7296 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5047 u76 76) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1338,Z6172,Z1338,Z1338⟩,⟨(R u113 Z2535 113),(R Z6889 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7604,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z759 15),(R Z5315 u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1526 u32 32),Z6414,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2781,(R (R Z6998 u70 70) u116 116),Z2781,Z2781⟩,⟨Z3699,(R (R Z7709 u94 94) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4472 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1045,(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),Z1045,Z1045⟩,⟨Z2029,Z6652,Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z7167 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4845 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1264,(R Z6036 u70 70),Z1264,Z1264⟩,⟨Z2344,(R (R Z6807 u68 68) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z7354,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5088 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1389,(R Z6222 u116 116),Z1389,Z1389⟩,⟨(R u113 Z2572 113),(R Z6910 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3500,Z7632,Z3500,Z3500⟩⟩,⟨⟨Z864,(R (R (R Z5367 u32 32) u96 96) u107 107),Z864,Z864⟩,⟨(R (R Z1736 u36 36) u42 42),Z6458,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2814 63),(R (R Z7031 u70 70) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7737,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4740 u32 32) u76 76) u96 96),Z194,Z194⟩,⟨(R u24 Z1080 24),(R Z5832 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6716 u68 68) u70 70),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3128 63),(R Z7224 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z462,(R Z4898 u112 112),Z462,Z462⟩,⟨Z1291,(R Z6076 u70 70),Z1291,Z1291⟩,⟨Z2384,(R (R Z6829 u68 68) u94 94),Z2384,Z2384⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7435 u94 94),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z694,(R (R Z5188 u112 112) u124 124),Z694,Z694⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6262,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2636 113),(R Z6936 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,Z7656,Z3557,Z3557⟩⟩,⟨⟨Z914,(R (R (R Z5432 u32 32) u87 87) u96 96),Z914,Z914⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6512 u94 94),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u24 Z2877 24),(R Z7057 u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3842,(R Z7763 u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7831 u116 116),(R u65 Z20 65)⟩,⟨Z973,(R (R (R Z5540 u32 32) u96 96) u124 124),Z973,Z973⟩,⟨(R u38 Z1929 38),Z6561,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),Z7117,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R Z4784 u87 87),Z300,Z300⟩,⟨(R (R (R Z1128 u70 70) u88 88) u94 94),(R Z5964 u68 68),(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z6745 u68 68) u116 116),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3197,Z7255,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1317,Z6132,Z1317,Z1317⟩,⟨(R u49 Z2516 49),(R Z6870 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3395,(R Z7584 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1499,Z6316,Z1499,Z1499⟩,⟨(R u113 Z2739 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R Z7693 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4254 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z989 24),(R (R Z5660 u32 32) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1948 38),Z6604,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u106 Z3008 106),Z7143,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z366,(R (R Z4815 u32 32) u96 96),Z366,Z366⟩,⟨(R u24 Z1198 24),(R Z6004 u68 68),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2313,(R Z6770 u68 68),Z2313,Z2313⟩,⟨(R Z3229 u94 94),Z7326,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5054 u76 76) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1343,Z6186,Z1343,Z1343⟩,⟨(R u113 Z2540 113),(R Z6893 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7614,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z5328,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6436,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2792,(R Z7007 u70 70),Z2792,Z2792⟩,⟨Z3722,(R (R Z7715 u94 94) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4537 u32 32) u96 96) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,(R (R (R Z5743 u32 32) u96 96) u112 112),Z1058,Z1058⟩,⟨(R u38 Z2034 38),Z6672,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3082,Z7172,Z3082,Z3082⟩⟩,⟨⟨Z429,(R (R (R Z4855 u32 32) u96 96) u112 112),Z429,Z429⟩,⟨Z1273,(R Z6054 u70 70),Z1273,Z1273⟩,⟨(R u38 Z2350 38),(R Z6814 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3258 127),Z7370,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5116 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1394,Z6232,Z1394,Z1394⟩,⟨(R u113 Z2577 113),(R Z6915 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R Z7636 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z888,(R (R (R Z5371 u32 32) u96 96) u124 124),Z888,Z888⟩,⟨Z1783,Z6472,Z1783,Z1783⟩,⟨(R u127 Z2834 127),(R (R Z7035 u70 70) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3773,Z7744,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4751,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1085,(R Z5856 u107 107),Z1085,Z1085⟩,⟨(R Z2104 u42 42),(R (R Z6721 u68 68) u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3153 127),Z7230,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4902,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1295,(R Z6088 u70 70),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z7442 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z704,(R (R (R Z5211 u32 32) u87 87) u96 96),Z704,Z704⟩,⟨Z1447,Z6272,Z1447,Z1447⟩,⟨Z2665,(R Z6945 u70 70),Z2665,Z2665⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩,⟨⟨Z935,(R (R (R Z5459 u32 32) u87 87) u96 96),Z935,Z935⟩,⟨Z1886,(R Z6525 u94 94),Z1886,Z1886⟩,⟨Z2899,Z7072,Z2899,Z2899⟩,⟨Z3848,(R Z7767 u116 116),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u32 32) u96 96),Z7842,(R u65 Z26 65)⟩,⟨(R u24 Z977 24),(R Z5583 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1933 38),Z6568,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),(R Z7121 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4788 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1135 24),(R Z5980 u68 68),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6751 u68 68),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3203,Z7270,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1324,Z6144,Z1324,Z1324⟩,⟨(R u113 Z2526 113),(R Z6880 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,Z7588,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R Z5288 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1508,Z6344,Z1508,Z1508⟩,⟨Z2750,(R (R (R Z6989 u70 70) u94 94) u116 116),Z2750,Z2750⟩,⟨Z3651,(R Z7697 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4272 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5703 u112 112) u124 124),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2002,(R Z6620 u116 116),Z2002,Z2002⟩,⟨(R Z3013 u124 124),(R Z7149 u116 116),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z375,(R Z4822 u112 112),Z375,Z375⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z6016 u68 68),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2326,(R (R Z6776 u68 68) u116 116),Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z7340 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5069 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1369,Z6196,Z1369,Z1369⟩,⟨(R u49 Z2544 49),(R Z6900 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7619,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5335,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6445,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2801,(R (R Z7013 u70 70) u116 116),Z2801,Z2801⟩,⟨Z3737,(R Z7721 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4542 u32 32) u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1071 u87 87),(R (R (R Z5747 u32 32) u96 96) u112 112),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u38 Z2044 38),(R Z6702 u116 116),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3094 u44 44),(R Z7191 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4879 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1282,(R Z6061 u70 70),Z1282,Z1282⟩,⟨(R u38 Z2357 38),(R (R Z6818 u68 68) u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3264,(R Z7396 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z683,(R (R (R Z5142 u32 32) u96 96) u107 107),Z683,Z683⟩,⟨Z1403,Z6244,Z1403,Z1403⟩,⟨(R u49 Z2596 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,(R Z7642 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z903,(R Z5408 u112 112),Z903,Z903⟩,⟨(R u100 Z1798 100),Z6492,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),Z7041,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3797,Z7748,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R (R Z5869 u112 112) u124 124),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u106 Z2116 106),(R (R Z6725 u68 68) u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3164 127),Z7237,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z491,(R (R (R Z4910 u32 32) u76 76) u96 96),Z491,Z491⟩,⟨Z1299,(R Z6098 u70 70),Z1299,Z1299⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6841 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7451,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5224 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1456,(R Z6284 u116 116),Z1456,Z1456⟩,⟨(R Z2671 u36 36),(R (R Z6968 u70 70) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,(R Z7670 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z941,(R (R (R Z5463 u32 32) u87 87) u96 96),Z941,Z941⟩,⟨Z1912,(R Z6532 u94 94),Z1912,Z1912⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7096 u94 94),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3861,(R Z7800 u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,Z7813,(R u1 Z4 1)⟩,⟨(R Z965 u87 87),(R (R Z5510 u32 32) u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z1920 u102 102),Z6542,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z7106,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4767,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1095,Z5915,Z1095,Z1095⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6731 u68 68),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3182,(R Z7244 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z504 106),(R Z4932 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1304,Z6108,Z1304,Z1304⟩,⟨Z2478,(R Z6847 u68 68),Z2478,Z2478⟩,⟨Z3353,(R Z7567 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5247 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1491,Z6298,Z1491,Z1491⟩,⟨(R u49 Z2707 49),(R Z6974 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z7684,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z982 24),(R (R Z5605 u32 32) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1938 38),Z6588,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2978,Z7128,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4796,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),(R (R Z5988 u68 68) u94 94),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2187 106),(R Z6757 u68 68),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3217,Z7288,Z3217,Z3217⟩⟩,⟨⟨Z579,(R (R (R Z5009 u32 32) u76 76) u96 96),Z579,Z579⟩,⟨(R Z1335 u94 94),Z6166,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6885 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7595,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),Z5311,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1519,(R Z6408 u94 94),Z1519,Z1519⟩,⟨Z2768,(R Z6994 u70 70),Z2768,Z2768⟩,⟨Z3686,(R Z7704 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4428 u32 32) u96 96),Z88,Z88⟩,⟨Z1023,(R (R (R Z5730 u32 32) u96 96) u124 124),Z1023,Z1023⟩,⟨Z2025,Z6640,Z2025,Z2025⟩,⟨(R u63 Z3025 63),(R Z7155 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R Z4836 u124 124),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1259,(R Z6028 u68 68),Z1259,Z1259⟩,⟨Z2340,(R Z6789 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3251 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5084 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1381,Z6210,Z1381,Z1381⟩,⟨(R u49 Z2549 49),(R Z6907 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7629,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5348 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6452 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z7020 u70 70),Z2806,Z2806⟩,⟨Z3760,(R (R Z7731 u94 94) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4735 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1077 24),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u100 Z2063 100),(R (R Z6713 u68 68) u70 70),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3125 63),Z7218,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4894 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,(R Z6068 u70 70),Z1288,Z1288⟩,⟨(R u38 Z2368 38),(R (R Z6826 u68 68) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3270 63),Z7424,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,(R (R Z5147 u32 32) u96 96),Z691,Z691⟩,⟨Z1414,Z6254,Z1414,Z1414⟩,⟨(R u113 Z2633 113),(R Z6930 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3551,(R Z7649 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z911,Z5416,Z911,Z911⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6504 u94 94),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2870,Z7046,Z2870,Z2870⟩,⟨Z3823,Z7755,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7827 u116 116),(R u1 Z12 1)⟩,⟨Z970,(R (R Z5537 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1926 38),Z6556,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2940 113),Z7111,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4780 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5958 u68 68),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u106 Z2169 106),(R Z6738 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3194,Z7249,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z513 15),(R Z4938 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1308,Z6124,Z1308,Z1308⟩,⟨(R u49 Z2512 49),(R Z6862 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3372,(R Z7579 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5260 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1495 u94 94),Z6310,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2732 113),(R Z6980 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,(R Z7689 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4209 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R (R Z5657 u32 32) u96 96) u107 107),Z986,Z986⟩,⟨(R u38 Z1942 38),Z6598,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u106 Z2997 106),(R Z7134 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4810 u87 87),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),(R Z5996 u68 68),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2295,(R Z6767 u68 68),Z2295,Z2295⟩,⟨(R Z3226 u94 94),(R Z7321 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5050 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1339 u94 94),Z6174,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7606,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5316 u32 32) u87 87) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,⟨Z2783,(R Z6999 u70 70),Z2783,Z2783⟩,⟨Z3703,(R Z7710 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4524 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R (R (R Z5740 u32 32) u96 96) u107 107),Z1046,Z1046⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,⟨(R (R Z3068 u107 107) u124 124),Z7169,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4851 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1265,(R Z6038 u70 70),Z1265,Z1265⟩,⟨Z2345,(R Z6808 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z7355,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1390,Z6226,Z1390,Z1390⟩,⟨(R u113 Z2573 113),(R Z6911 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3501,(R Z7633 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z885,(R (R Z5368 u32 32) u96 96),Z885,Z885⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6460,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u63 Z2815 63),(R Z7032 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7739,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4748 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,(R (R Z5833 u112 112) u124 124),Z1081,Z1081⟩,⟨Z2083,(R (R Z6718 u68 68) u70 70),Z2083,Z2083⟩,⟨(R u63 Z3140 63),Z7226,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z471,(R (R Z4899 u112 112) u124 124),Z471,Z471⟩,⟨Z1292,(R Z6080 u70 70),Z1292,Z1292⟩,⟨(R u106 Z2393 106),(R (R Z6830 u68 68) u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3317,(R Z7436 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z695,(R Z5192 u124 124),Z695,Z695⟩,⟨(R (R Z1444 u76 76) u124 124),Z6264,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R Z2645 u116 116),(R Z6942 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3560,(R Z7657 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z915,(R (R (R Z5443 u32 32) u87 87) u96 96),Z915,Z915⟩,⟨Z1871,(R Z6519 u94 94),Z1871,Z1871⟩,⟨(R u24 Z2878 24),Z7061,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3843,Z7764,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7832,(R u65 Z21 65)⟩,⟨Z974,(R (R Z5541 u32 32) u96 96),Z974,Z974⟩,⟨(R u38 Z1930 38),Z6562,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),(R Z7118 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4785,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1130 24),(R Z5968 u68 68),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6746 u68 68),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3198,Z7256,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1318,Z6134,Z1318,Z1318⟩,⟨(R u49 Z2517 49),(R Z6873 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3405,(R (R Z7585 u94 94) u116 116),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5265 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1505,Z6320,Z1505,Z1505⟩,⟨(R u113 Z2743 113),(R (R Z6984 u70 70) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R (R Z7694 u94 94) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4269 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R (R Z5661 u32 32) u96 96) u124 124),Z990,Z990⟩,⟨Z1977,Z6614,Z1977,Z1977⟩,⟨Z3009,Z7144,Z3009,Z3009⟩⟩,⟨⟨(R u24 Z369 24),Z4818,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),(R Z6006 u68 68),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2314,(R Z6771 u68 68),Z2314,Z2314⟩,⟨(R u63 Z3232 63),Z7331,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z5059,Z618,Z618⟩,⟨Z1363,(R Z6190 u94 94),Z1363,Z1363⟩,⟨Z2541,(R Z6894 u70 70),Z2541,Z2541⟩,⟨Z3460,(R Z7615 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5329 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2794,(R Z7008 u70 70),Z2794,Z2794⟩,⟨Z3724,(R Z7716 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4538 u32 32) u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1059,(R (R Z5744 u32 32) u96 96),Z1059,Z1059⟩,⟨Z2038,(R Z6690 u116 116),Z2038,Z2038⟩,⟨Z3086,Z7176,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4856 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,(R Z6056 u70 70),Z1274,Z1274⟩,⟨Z2351,(R (R Z6815 u68 68) u116 116),Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z7382,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z5123 u112 112),Z671,Z671⟩,⟨Z1397,Z6234,Z1397,Z1397⟩,⟨(R Z2593 u116 116),(R Z6916 u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3519,(R Z7639 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z889,(R (R Z5372 u32 32) u96 96),Z889,Z889⟩,⟨(R Z1788 u36 36),Z6480,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7036 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3774,(R Z7745 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4753 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1087 24),(R (R Z5864 u112 112) u124 124),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2107 u42 42),(R (R Z6722 u68 68) u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3154 127),Z7234,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4903 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1296,(R (R Z6090 u70 70) u116 116),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6837 u68 68) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,(R Z7443 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z710,(R Z5214 u87 87),Z710,Z710⟩,⟨Z1452,Z6278,Z1452,Z1452⟩,⟨(R Z2668 u36 36),(R Z6959 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,Z7665,Z3575,Z3575⟩⟩,⟨⟨Z938,(R (R (R (R Z5460 u32 32) u87 87) u96 96) u112 112),Z938,Z938⟩,⟨Z1887,(R Z6527 u94 94),Z1887,Z1887⟩,⟨(R (R Z2907 u88 88) u116 116),Z7075,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3854,Z7768,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u32 32) u96 96),(R Z7849 u116 116),(R u65 Z27 65)⟩,⟨Z978,(R (R Z5587 u32 32) u96 96),Z978,Z978⟩,⟨(R u38 Z1934 38),Z6570,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R Z7124 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4791,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1139 24),(R Z5982 u68 68),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨(R u106 Z2179 106),(R Z6752 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3208,Z7274,Z3208,Z3208⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z5004 u32 32) u76 76) u96 96),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1328,Z6156,Z1328,Z1328⟩,⟨(R u113 Z2527 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z7590,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R Z5303 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1509,Z6346,Z1509,Z1509⟩,⟨Z2753,(R (R Z6990 u70 70) u94 94),Z2753,Z2753⟩,⟨Z3672,(R Z7698 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5704 u112 112),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2004,Z6622,Z2004,Z2004⟩,⟨Z3018,Z7150,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z4823,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1235,(R (R Z6018 u68 68) u116 116),Z1235,Z1235⟩,⟨Z2329,(R Z6777 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z7343 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z633 15),Z5070,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1370,Z6198,Z1370,Z1370⟩,⟨(R u49 Z2545 49),(R Z6902 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7620 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5336 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6446,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2802 u102 102),(R Z7014 u70 70),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3741,(R (R Z7727 u94 94) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4544 u32 32) u96 96),Z146,Z146⟩,⟨(R Z1072 u87 87),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u38 Z2045 38),(R Z6704 u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3095 u44 44),Z7198,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R Z6062 u70 70),Z1283,Z1283⟩,⟨Z2358,(R Z6819 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7412 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z684,(R (R Z5143 u32 32) u96 96),Z684,Z684⟩,⟨Z1404,Z6246,Z1404,Z1404⟩,⟨(R u49 Z2597 49),(R Z6922 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,Z7643,Z3536,Z3536⟩⟩,⟨⟨Z904,Z5409,Z904,Z904⟩,⟨(R u100 Z1801 100),(R Z6494 u94 94),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2855 u87 87),(R Z7042 u94 94),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3799,Z7750,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4757 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1091 24),(R Z5870 u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u106 Z2119 106),(R (R Z6727 u68 68) u70 70),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3165 127),(R Z7238 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4916 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1300,(R Z6100 u70 70),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6842 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z7452,Z3327,Z3327⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5231 u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1470,Z6286,Z1470,Z1470⟩,⟨(R Z2673 u36 36),(R Z6969 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3591,Z7671,Z3591,Z3591⟩⟩,⟨⟨Z951,(R (R Z5484 u87 87) u112 112),Z951,Z951⟩,⟨Z1913,Z6534,Z1913,Z1913⟩,⟨(R (R Z2911 u88 88) u116 116),Z7097,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3863,Z7801,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7815 u116 116),(R u1 Z5 1)⟩,⟨(R Z966 u87 87),(R (R Z5521 u32 32) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1922 u102 102),Z6546,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),(R Z7107 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4772,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1096,Z5918,Z1096,Z1096⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6735 u68 68),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3184,(R (R Z7245 u94 94) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4933 u76 76) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1305,Z6110,Z1305,Z1305⟩,⟨(R Z2479 u44 44),(R Z6859 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3355,Z7568,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R Z5254 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1492,Z6302,Z1492,Z1492⟩,⟨(R u49 Z2719 49),(R Z6975 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7685 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4079 u32 32) u76 76) u96 96),Z35,Z35⟩,⟨(R u24 Z983 24),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1939 38),(R Z6590 u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2986 u42 42),Z7129,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4797 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1186 24),(R Z5990 u68 68),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2203,(R Z6760 u68 68),Z2203,Z2203⟩,⟨Z3220,Z7289,Z3220,Z3220⟩⟩,⟨⟨Z582,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),Z582,Z582⟩,⟨(R Z1336 u94 94),Z6168,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6886 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7596,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z757 79),(R Z5313 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1520,Z6410,Z1520,Z1520⟩,⟨(R u38 Z2773 38),(R Z6995 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3688,(R Z7705 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4469 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,(R (R Z5731 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2027,(R Z6644 u116 116),Z2027,Z2027⟩,⟨(R u63 Z3037 63),Z7156,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R (R Z4838 u32 32) u96 96),Z406,Z406⟩,⟨Z1260,(R Z6030 u70 70),Z1260,Z1260⟩,⟨Z2342,(R (R Z6790 u68 68) u116 116),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7351 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5085,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1382,Z6212,Z1382,Z1382⟩,⟨(R u49 Z2550 49),(R Z6908 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7630 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5352 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2808 63),(R Z7021 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3761,(R Z7732 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4737 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1078 24),(R (R Z5824 u107 107) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2066,(R (R Z6714 u68 68) u70 70),Z2066,Z2066⟩,⟨(R u63 Z3126 63),Z7220,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,Z4895,Z455,Z455⟩,⟨Z1289,(R Z6072 u70 70),Z1289,Z1289⟩,⟨(R u106 Z2380 106),(R Z6827 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3272 63),(R Z7431 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,Z5184,Z692,Z692⟩,⟨Z1422,Z6256,Z1422,Z1422⟩,⟨(R u113 Z2634 113),(R Z6934 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,Z7650,Z3553,Z3553⟩⟩,⟨⟨Z912,(R Z5419 u87 87),Z912,Z912⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6508 u94 94),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u24 Z2872 24),(R Z7050 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3829,(R Z7756 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7828,(R u1 Z18 1)⟩,⟨(R u24 Z971 24),(R (R (R Z5538 u32 32) u96 96) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1927 38),(R Z6558 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),Z7114,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4781,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1125 u70 70) u88 88),(R Z5960 u68 68),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨(R u106 Z2172 106),(R Z6741 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3195,Z7253,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1312,(R Z6128 u94 94),Z1312,Z1312⟩,⟨(R u49 Z2514 49),(R Z6865 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R Z7580 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5262 u32 32) u96 96) u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1496 u94 94),Z6312,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6981 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,(R Z7690 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4210 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z987 24),(R (R Z5658 u32 32) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1943 38),Z6600,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2998,Z7135,Z2998,Z2998⟩⟩,⟨⟨(R u24 Z359 24),Z4813,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1194 24),(R Z5998 u68 68),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2300,(R (R Z6768 u68 68) u94 94),Z2300,Z2300⟩,⟨(R Z3227 u94 94),Z7322,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1340 u94 94),Z6182,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6891 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,Z7611,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5323 u87 87) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6418,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2788,(R Z7000 u70 70),Z2788,Z2788⟩,⟨Z3716,(R Z7711 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4532 u32 32) u96 96) u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1048,(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124),Z1048,Z1048⟩,⟨(R u38 Z2032 38),Z6668,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3073,(R Z7170 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4853 u32 32) u96 96) u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1267,(R Z6040 u70 70),Z1267,Z1267⟩,⟨Z2347,(R Z6811 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z7359 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5104 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1392,Z6228,Z1392,Z1392⟩,⟨(R u113 Z2574 113),(R Z6913 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3505,(R Z7634 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z886,(R (R (R Z5369 u32 32) u96 96) u112 112),Z886,Z886⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6462,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u63 Z2826 63),(R Z7033 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,Z7740,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4749 u76 76) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1083,(R Z5834 u112 112),Z1083,Z1083⟩,⟨Z2096,(R (R Z6719 u68 68) u70 70),Z2096,Z2096⟩,⟨(R u127 Z3151 127),(R Z7227 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z473,(R Z4900 u112 112),Z473,Z473⟩,⟨Z1293,(R Z6085 u70 70),Z1293,Z1293⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6832 u68 68) u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3318,(R Z7440 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z696,(R (R Z5197 u32 32) u96 96),Z696,Z696⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6268,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2656,(R (R Z6943 u70 70) u116 116),Z2656,Z2656⟩,⟨Z3561,Z7658,Z3561,Z3561⟩⟩,⟨⟨Z917,(R (R (R Z5456 u32 32) u87 87) u96 96),Z917,Z917⟩,⟨(R u38 Z1873 38),(R Z6520 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2880,Z7067,Z2880,Z2880⟩,⟨Z3845,Z7765,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7837 u116 116),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R Z5562 u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1931 38),Z6564,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R Z7119 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4786,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1132 24),(R Z5970 u68 68),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6747 u68 68),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3200,Z7264,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4968 u32 32) u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1322,Z6136,Z1322,Z1322⟩,⟨(R u49 Z2524 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7586 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1506,Z6336,Z1506,Z1506⟩,⟨(R u113 Z2744 113),(R (R Z6985 u70 70) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R Z7695 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4270 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R (R Z5662 u32 32) u96 96),Z998,Z998⟩,⟨Z1978,Z6616,Z1978,Z1978⟩,⟨(R u106 Z3010 106),Z7145,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4820 u107 107),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z6008 u68 68),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2318,(R Z6772 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z7333,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5062 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1364,(R Z6192 u94 94),Z1364,Z1364⟩,⟨(R u49 Z2542 49),(R (R Z6898 u70 70) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z7616,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),Z5332,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6442,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2797,(R Z7009 u70 70),Z2797,Z2797⟩,⟨Z3733,(R Z7717 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4539 u32 32) u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R (R (R Z5745 u32 32) u96 96) u124 124),Z1069,Z1069⟩,⟨Z2039,Z6696,Z2039,Z2039⟩,⟨(R Z3092 u44 44),(R Z7177 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4857 u32 32) u96 96) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,(R (R Z6058 u70 70) u94 94),Z1277,Z1277⟩,⟨Z2352,(R Z6816 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z7392 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z677,(R (R Z5127 u32 32) u96 96),Z677,Z677⟩,⟨Z1398,Z6236,Z1398,Z1398⟩,⟨Z2594,(R Z6917 u70 70),Z2594,Z2594⟩,⟨Z3521,(R (R Z7640 u94 94) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z901,Z5394,Z901,Z901⟩,⟨(R Z1789 u36 36),(R Z6482 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z7038,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3793,Z7746,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4754,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1088 24),(R Z5865 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2108 u42 42),(R (R Z6723 u68 68) u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7235 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4905 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1297,(R (R Z6092 u70 70) u116 116),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6838 u68 68) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,Z7446,Z3323,Z3323⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5218 u87 87) u112 112),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1454,Z6280,Z1454,Z1454⟩,⟨Z2669,(R (R Z6960 u70 70) u94 94),Z2669,Z2669⟩,⟨Z3578,Z7666,Z3578,Z3578⟩⟩,⟨⟨Z939,(R (R (R Z5461 u32 32) u87 87) u96 96),Z939,Z939⟩,⟨Z1891,(R Z6528 u94 94),Z1891,Z1891⟩,⟨(R (R Z2908 u88 88) u116 116),Z7081,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3858,Z7792,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4037,Z7851,(R u65 Z28 65)⟩,⟨Z979,(R (R Z5600 u32 32) u96 96),Z979,Z979⟩,⟨(R u38 Z1935 38),Z6572,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,(R (R Z7125 u94 94) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),(R Z4793 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1148,(R Z5984 u68 68),Z1148,Z1148⟩,⟨(R u106 Z2180 106),(R (R Z6753 u68 68) u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3211,Z7277,Z3211,Z3211⟩⟩,⟨⟨Z567,(R (R (R (R Z5006 u32 32) u76 76) u96 96) u107 107),Z567,Z567⟩,⟨Z1329,(R Z6158 u116 116),Z1329,Z1329⟩,⟨(R u113 Z2528 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,Z7591,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R Z5307 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1510,Z6348,Z1510,Z1510⟩,⟨Z2757,(R (R Z6991 u70 70) u94 94),Z2757,Z2757⟩,⟨Z3680,(R Z7701 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R (R (R Z5726 u32 32) u96 96) u107 107),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2006,Z6628,Z2006,Z2006⟩,⟨(R u63 Z3019 63),Z7151,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z4825,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1236,(R Z6022 u68 68),Z1236,Z1236⟩,⟨Z2330,(R Z6778 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z7344 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5074,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1371,Z6200,Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z6904 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,Z7621,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5341 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6447,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2803 u102 102),(R Z7015 u70 70),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3756,(R Z7728 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z149,(R (R (R Z4546 u32 32) u96 96) u124 124),Z149,Z149⟩,⟨Z1074,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1074,Z1074⟩,⟨(R u38 Z2046 38),(R Z6706 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3096 u44 44),Z7215,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4891 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1285,(R Z6063 u70 70),Z1285,Z1285⟩,⟨(R u38 Z2362 38),(R Z6820 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3266 63),(R Z7420 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R (R (R Z5144 u32 32) u96 96) u112 112),Z688,Z688⟩,⟨Z1408,Z6248,Z1408,Z1408⟩,⟨(R u49 Z2598 49),(R Z6923 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3545,Z7644,Z3545,Z3545⟩⟩,⟨⟨Z905,(R Z5412 u112 112),Z905,Z905⟩,⟨Z1810,(R Z6496 u94 94),Z1810,Z1810⟩,⟨Z2859,Z7043,Z2859,Z2859⟩,⟨Z3800,(R Z7751 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4764 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1092 24),(R (R Z5871 u112 112) u124 124),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2135 u107 107),(R (R (R Z6728 u68 68) u70 70) u116 116),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3166 127),(R Z7239 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4917 u76 76) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1301,Z6102,Z1301,Z1301⟩,⟨(R Z2475 u44 44),(R Z6844 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5232,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1471,Z6288,Z1471,Z1471⟩,⟨Z2700,(R Z6970 u70 70),Z2700,Z2700⟩,⟨Z3593,Z7672,Z3593,Z3593⟩⟩,⟨⟨Z952,(R (R Z5486 u87 87) u124 124),Z952,Z952⟩,⟨Z1917,Z6536,Z1917,Z1917⟩,⟨Z2912,Z7098,Z2912,Z2912⟩,⟨Z3864,Z7802,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z7816 u116 116),(R u1 Z6 1)⟩,⟨Z967,(R (R Z5534 u32 32) u96 96),Z967,Z967⟩,⟨Z1923,Z6548,Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z7108,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z257 38),(R (R Z4773 u32 32) u96 96),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1109,(R (R Z5954 u68 68) u70 70),Z1109,Z1109⟩,⟨(R u106 Z2167 106),(R Z6736 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3188,(R Z7246 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4935 u76 76) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1306,Z6120,Z1306,Z1306⟩,⟨(R u49 Z2509 49),(R (R Z6860 u68 68) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z7577,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),Z5255,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1493,(R Z6306 u94 94),Z1493,Z1493⟩,⟨(R u113 Z2727 113),(R Z6978 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,Z7687,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R (R Z5607 u32 32) u96 96),Z984,Z984⟩,⟨(R u38 Z1940 38),Z6594,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2989 u42 42),Z7130,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4799 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u24 Z1188 24),(R Z5992 u68 68),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2212 u44 44),(R (R Z6761 u68 68) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3224,(R Z7291 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z586,(R (R (R Z5011 u32 32) u76 76) u96 96),Z586,Z586⟩,⟨(R Z1337 u94 94),Z6170,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6888 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3445,Z7601,Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z5314 u87 87),Z758,Z758⟩,⟨(R Z1521 u32 32),Z6412,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2775,(R Z6997 u70 70),Z2775,Z2775⟩,⟨Z3697,(R Z7708 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4471 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1044,(R (R (R Z5738 u32 32) u96 96) u107 107),Z1044,Z1044⟩,⟨Z2028,Z6648,Z2028,Z2028⟩,⟨(R u127 Z3057 127),Z7157,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4844,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1262,(R Z6032 u70 70),Z1262,Z1262⟩,⟨Z2343,(R Z6792 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z7352 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5086 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1388,Z6218,Z1388,Z1388⟩,⟨(R u49 Z2551 49),(R Z6909 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z7631 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5365 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z6456,Z1712,Z1712⟩,⟨(R u63 Z2811 63),(R (R Z7024 u70 70) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3762,Z7733,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4738 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1079 24),(R Z5828 u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u100 Z2075 100),(R (R Z6715 u68 68) u70 70),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3127 63),Z7223,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4897,Z459,Z459⟩,⟨Z1290,(R Z6074 u70 70),Z1290,Z1290⟩,⟨(R u106 Z2381 106),(R Z6828 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3292 127),(R Z7434 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,Z5186,Z693,Z693⟩,⟨(R (R Z1442 u96 96) u124 124),Z6260,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 Z2635 113),(R (R Z6935 u70 70) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,Z7651,Z3555,Z3555⟩⟩,⟨⟨Z913,(R (R (R Z5420 u32 32) u87 87) u96 96),Z913,Z913⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6511 u94 94),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u24 Z2875 24),Z7052,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3830,Z7758,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7829,(R u65 Z19 65)⟩,⟨Z972,(R (R Z5539 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z1928 38),(R Z6560 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),(R Z7115 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,Z4783,Z268,Z268⟩,⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z5962 u68 68),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6744 u68 68),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3196,(R Z7254 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4946 u76 76) u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1316,Z6130,Z1316,Z1316⟩,⟨(R u49 Z2515 49),(R Z6868 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z7581 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5263 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1497 u94 94),Z6314,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2738 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7691 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4211 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z988 24),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1944 38),Z6602,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u106 Z3001 106),Z7136,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u24 Z365 24),Z4814,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1195 24),(R Z6000 u68 68),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2302,(R Z6769 u68 68),Z2302,Z2302⟩,⟨(R Z3228 u94 94),Z7325,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5053 u76 76) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1341,Z6184,Z1341,Z1341⟩,⟨(R u113 Z2538 113),(R Z6892 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R Z5326 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6426,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2790,(R Z7005 u70 70),Z2790,Z2790⟩,⟨Z3719,(R Z7714 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4536 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1057,(R (R (R Z5742 u32 32) u96 96) u107 107),Z1057,Z1057⟩,⟨(R u38 Z2033 38),Z6670,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3075,(R Z7171 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4854 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1268,(R Z6052 u70 70),Z1268,Z1268⟩,⟨Z2348,(R Z6812 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7360,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5111 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1393,Z6230,Z1393,Z1393⟩,⟨(R u113 Z2576 113),(R (R Z6914 u70 70) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3506,(R Z7635 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z887,(R (R Z5370 u32 32) u96 96),Z887,Z887⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨Z2829,(R (R Z7034 u70 70) u116 116),Z2829,Z2829⟩,⟨Z3767,Z7741,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4750 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1084,(R (R Z5853 u107 107) u112 112),Z1084,Z1084⟩,⟨Z2099,(R (R (R Z6720 u68 68) u70 70) u94 94),Z2099,Z2099⟩,⟨(R u127 Z3152 127),Z7228,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4901 u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1294,(R Z6086 u70 70),Z1294,Z1294⟩,⟨Z2401,(R (R Z6835 u68 68) u94 94),Z2401,Z2401⟩,⟨Z3319,(R (R Z7441 u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z697,Z5205,Z697,Z697⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z6270,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2658,(R Z6944 u70 70),Z2658,Z2658⟩,⟨Z3566,Z7660,Z3566,Z3566⟩⟩,⟨⟨Z934,(R (R (R (R Z5458 u32 32) u87 87) u96 96) u107 107),Z934,Z934⟩,⟨Z1885,(R (R Z6522 u94 94) u116 116),Z1885,Z1885⟩,⟨Z2888,(R Z7071 u94 94),Z2888,Z2888⟩,⟨Z3847,(R Z7766 u116 116),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7840 u116 116),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),(R Z5577 u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1932 38),Z6566,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),(R Z7120 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4787,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1133 24),(R Z5978 u68 68),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6748 u68 68),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3201,Z7268,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1323,Z6140,Z1323,Z1323⟩,⟨(R u113 Z2525 113),(R Z6879 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3413,(R Z7587 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5267 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1507,(R Z6338 u116 116),Z1507,Z1507⟩,⟨(R u113 Z2745 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7696 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4271 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5700 u124 124),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2001,(R Z6618 u116 116),Z2001,Z2001⟩,⟨(R u106 Z3011 106),Z7148,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u24 Z372 24),Z4821,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1205 24),(R Z6014 u68 68),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2319,(R Z6775 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z7334,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5068,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1366,Z6194,Z1366,Z1366⟩,⟨(R u49 Z2543 49),(R Z6899 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z7617,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5334 u107 107),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2800 u102 102),(R Z7012 u70 70),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3735,(R (R Z7720 u94 94) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4540 u32 32) u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u87 87),(R (R Z5746 u32 32) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2040,Z6700,Z2040,Z2040⟩,⟨Z3093,(R Z7185 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4858 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,(R (R Z6060 u70 70) u94 94),Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R Z6817 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3263 127),(R Z7395 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z678,(R (R Z5140 u32 32) u96 96),Z678,Z678⟩,⟨Z1402,Z6242,Z1402,Z1402⟩,⟨(R u49 Z2595 49),(R Z6920 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,(R Z7641 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z902,(R Z5405 u107 107),Z902,Z902⟩,⟨(R u100 Z1797 100),Z6490,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2846 127),Z7040,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,Z7747,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4755,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1089 24),(R Z5868 u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2115 106),(R (R Z6724 u68 68) u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3163 127),Z7236,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4909 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1298,(R Z6096 u70 70),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6840 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z7449,Z3324,Z3324⟩⟩,⟨⟨(R Z719 u70 70),Z5222,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1455,(R Z6282 u116 116),Z1455,Z1455⟩,⟨(R Z2670 u36 36),(R Z6961 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3579,Z7669,Z3579,Z3579⟩⟩,⟨⟨Z940,(R (R (R (R Z5462 u32 32) u87 87) u96 96) u124 124),Z940,Z940⟩,⟨Z1911,(R Z6530 u94 94),Z1911,Z1911⟩,⟨(R Z2909 u88 88),Z7095,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3860,Z7799,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4039,(R Z7852 u116 116),(R u65 Z29 65)⟩,⟨Z980,(R (R Z5603 u32 32) u96 96),Z980,Z980⟩,⟨(R u38 Z1936 38),Z6578,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,(R Z7126 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4794,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1155,(R (R Z5986 u68 68) u94 94),Z1155,Z1155⟩,⟨(R u106 Z2181 106),(R Z6754 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3214,Z7279,Z3214,Z3214⟩⟩,⟨⟨Z573,(R (R (R Z5007 u32 32) u76 76) u96 96),Z573,Z573⟩,⟨Z1330,Z6162,Z1330,Z1330⟩,⟨(R u113 Z2529 113),(R Z6883 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z7593,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5308 u112 112) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1517,Z6402,Z1517,Z1517⟩,⟨(R u38 Z2761 38),(R Z6992 u70 70),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3682,(R (R Z7702 u94 94) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z5728 u32 32) u96 96) u112 112),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2016,Z6632,Z2016,Z2016⟩,⟨(R u63 Z3023 63),Z7152,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z4827 u32 32) u96 96),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨Z1247,(R Z6024 u68 68),Z1247,Z1247⟩,⟨Z2331,(R Z6781 u68 68),Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R Z7346 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,Z5075,Z643,Z643⟩,⟨Z1375,Z6202,Z1375,Z1375⟩,⟨(R u49 Z2547 49),(R Z6905 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z7627 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5344,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2804 u102 102),(R Z7018 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3758,(R Z7729 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4548 u32 32) u96 96) u124 124),Z152,Z152⟩,⟨(R Z1075 u87 87),(R (R (R Z5750 u32 32) u96 96) u124 124),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2050,Z6710,Z2050,Z2050⟩,⟨(R Z3097 u44 44),(R Z7216 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4892 u107 107) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1286,(R Z6064 u70 70),Z1286,Z1286⟩,⟨(R u38 Z2363 38),(R Z6822 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3267 63),Z7422,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R (R Z5145 u32 32) u96 96),Z689,Z689⟩,⟨Z1409,(R Z6250 u94 94),Z1409,Z1409⟩,⟨(R u49 Z2610 49),(R Z6925 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,Z7645,Z3547,Z3547⟩⟩,⟨⟨Z907,(R Z5414 u112 112),Z907,Z907⟩,⟨(R Z1817 u107 107),(R Z6498 u94 94),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2860,Z7044,Z2860,Z2860⟩,⟨Z3813,Z7752,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4765,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,Z5886,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6729 u68 68) u70 70),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3175,(R Z7240 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z502,(R Z4920 u76 76),Z502,Z502⟩,⟨Z1302,Z6104,Z1302,Z1302⟩,⟨(R Z2476 u44 44),(R (R Z6845 u68 68) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3351,(R Z7465 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5236 u32 32) u96 96),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1473,Z6290,Z1473,Z1473⟩,⟨(R u49 Z2701 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R Z7682 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z963,(R (R (R Z5504 u87 87) u112 112) u124 124),Z963,Z963⟩,⟨(R Z1918 u102 102),Z6538,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z7100,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3866,(R Z7805 u116 116),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30429 ok30429)
