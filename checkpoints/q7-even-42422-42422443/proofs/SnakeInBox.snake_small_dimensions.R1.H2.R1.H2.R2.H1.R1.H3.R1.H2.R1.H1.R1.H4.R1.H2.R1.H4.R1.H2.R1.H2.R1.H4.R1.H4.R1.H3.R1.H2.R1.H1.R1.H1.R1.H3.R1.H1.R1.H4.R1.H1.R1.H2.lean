import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 909808493555646484) (lf 155653)) (node (lf 12349415590) (lf 1080969474624847936) (lf 846774592386596914) (lf 12349415590)) (node (lf 1053962173398212802) (lf 9150404810258172526636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 16375513183) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3178869) (lf 11140382756) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 8264898028930557345808) (lf 8707755018878469062716) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 100063880069172) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 1062930883167813640) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 107213926793244) (lf 945866977925742628) (lf 1237015)) (node (lf 16711622839) (lf 954857684640038940) (lf 1062977062656868440) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 8265105220901695832128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 1044938474622779400) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826959) (lf 963865988708352046) (lf 11946098738) (lf 1826959)) (node (lf 11806208975238779568160) (lf 9150368779262130241576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 134153237331976) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 107761535320076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3162443) (lf 9932832788) (lf 1335443)) (node (lf 129205167038635) (lf 963886881576763476) (lf 909824987169898546) (lf 129205167038635)) (node (lf 1495254456089477132) (lf 7896161321232462676012) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1080994218402152620) (lf 1062972120760156228) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5301985295) (lf 3416479) (lf 12348489764) (lf 5301985295)) (node (lf 29140480991253) (lf 864770297587728400) (lf 891820484265033796) (lf 29140480991253)) (node (lf 121510330671253) (lf 105561438289972) (lf 121510330671253) (lf 121510330671253)) (node (lf 136355885498596) (lf 134148203511816) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10738647188) (lf 119859854393372) (lf 8707628905994274553894) (lf 10738647188)) (node (lf 138001394393259) (lf 116553870114844) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 8265105231896812109908) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 1044946171204288520) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 116561319460916) (lf 111063291478076) (lf 319523)) (node (lf 680003) (lf 9150404808059149271080) (lf 680003) (lf 680003)) (node (lf 1099008067021611204) (lf 882786897200971796) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440925) (lf 7453313345080875483148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 107762072780933) (lf 3424597) (lf 9002839851673342902292) (lf 107762072780933)) (node (lf 33538124849165) (lf 1080983768276009050) (lf 846777890921480248) (lf 33538124849165)) (node (lf 15034073232) (lf 1080958476891324460) (lf 15034073232) (lf 15034073232)) (node (lf 16040911055) (lf 990907373118521426) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971768328) (lf 89619861569552) (lf 945853783786012708) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 864770301614358544) (lf 1098986069003272260) (lf 31339772796967)) (node (lf 135804116066455) (lf 1008926169741606964) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 12348489736) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 927833893154439208) (lf 7231970444888118886438) (lf 14698373275)) (node (lf 33539064504365) (lf 1008911876090232860) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 1117012562677792858) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 81373255860236) (lf 2056431) (lf 2056431))) (node (node (lf 56627600613383) (lf 981884785264377910) (lf 13288276038) (lf 56627600613383)) (node (lf 98531217821735768159698950) (lf 8265105207707556298792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 120952655151140) (lf 8121032807) (lf 8121032807)) (node (lf 3424553) (lf 8560172032700990390284) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 8707754996888236507156) (lf 5033271307)) (node (lf 1433647) (lf 774698303697944592) (lf 990893079266000952) (lf 1433647)) (node (lf 8929206032956583854226) (lf 7822347324439237607470) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17248952557) (lf 990868890009567240) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 954870333050617872) (lf 1044938474622779428) (lf 12013756563)) (node (lf 1515577) (lf 774711497837576220) (lf 9003056051943247773766) (lf 1515577)) (node (lf 1794139) (lf 9150593966940080570422) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 945853783786012680) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221199) (lf 927836092177694764) (lf 107763548586026) (lf 221199)) (node (lf 106115557187757) (lf 123153624596508) (lf 106115557187757) (lf 106115557187757)) (node (lf 106994141370981130044981282) (lf 105015977410568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 76971719819276) (lf 8657969217) (lf 8657969217))) (node (node (lf 8486322024707295297670) (lf 1008913531397734458) (lf 16375513176) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 8264925065921484406828) (lf 7046995977) (lf 7046995977)) (node (lf 9150666052579048063144) (lf 13289119814) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227955) (lf 8560235083095773691916) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1098959680723779604) (lf 1106053)) (node (lf 127555698237606) (lf 107215269625920) (lf 7305793456577180106802) (lf 127555698237606)) (node (lf 6241738821) (lf 8264979109117012951084) (lf 6241738821) (lf 6241738821)) (node (lf 1941613) (lf 1044936275599810616) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 3252619) (lf 91265370996772) (lf 95117487743115)) (node (lf 133602945163411) (lf 774698304234946576) (lf 9002920938456868274236) (lf 133602945163411)) (node (lf 64327672045589) (lf 963872580610506804) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415221) (lf 294920) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237139) (lf 13086654492) (lf 1044950569250865188) (lf 1237139)) (node (lf 16711622825) (lf 1080958476085461020) (lf 9003056064037875679324) (lf 16711622825)) (node (lf 6510321755) (lf 981890280205271104) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 107758045659144) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830173) (lf 1008913530592428078) (lf 134152364916786) (lf 6509830173)) (node (lf 11806492703664705568800) (lf 927833887449972776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 9396019212) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 120955675049996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3359055) (lf 134150351650836) (lf 872488965)) (node (lf 6862972516324592599178) (lf 1117009268907638868) (lf 945853784188928050) (lf 6862972516324592599178)) (node (lf 12322920488879339913230) (lf 954857687324721196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 990900776048754758) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3539325) (lf 13556596772) (lf 13892722831)) (node (lf 33538930286613) (lf 981863889644191760) (lf 7748542345840383574084) (lf 33538930286613)) (node (lf 990909030104334484) (lf 1008919572671742004) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136355885383892) (lf 91265370996744) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 12349341844) (lf 131954482479132) (lf 107763280150566) (lf 12349341844)) (node (lf 138001260109979) (lf 131948911951900) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 1008922873085821012) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 1044950569250865160) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 123158389325876) (lf 127555966140476) (lf 1400995)) (node (lf 1728707) (lf 9150422822457658785832) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 990873288258060308) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 7231970430594467725324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8560136008302017871892) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 119859854671962) (lf 7305793459875714990136) (lf 11068532865973856059404)) (node (lf 1728595) (lf 927837185984856110) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 127556167467096) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 878296495001272336) (lf 1062947375842476068) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 9150539902853831098384) (lf 9003074065242245660740) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1117015860944044084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 13556596744) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 1008898686447255592) (lf 8707709970787567370278) (lf 51131384569877)) (node (lf 68723570860077) (lf 1117005965339246620) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695256) (lf 76972189384712) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 8559955859918876213260) (lf 1958111) (lf 1958111))) (node (node (lf 96218610196615) (lf 1116992774085738550) (lf 134153707094086) (lf 96218610196615)) (node (lf 963883583311200390) (lf 8855419032465845207080) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 12819185706) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 7748524300655548481548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476770955) (lf 3309923) (lf 8707773011286746021908) (lf 11476770955)) (node (lf 96218744414351) (lf 1116971880478375952) (lf 9003074058645175894072) (lf 96218744414351)) (node (lf 48933972369477) (lf 9150539919346505515054) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 81366276538376) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 981891930814890000) (lf 909834881834975268) (lf 1220629)) (node (lf 35737953558569) (lf 864783491727163420) (lf 1062960569982320714) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 8265006138411358617658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 1062947375842476040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319067) (lf 1008913530458210348) (lf 127554758180906) (lf 1319067)) (node (lf 105565801365676) (lf 6715389554328785485864) (lf 105565801365676) (lf 105565801365676)) (node (lf 1876163) (lf 108858027065352) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 1098955282677268492) (lf 17249018049) (lf 17249018049))) (node (node (lf 57727112241189) (lf 102265521143866) (lf 129757942218856) (lf 57727112241189)) (node (lf 1477237857080344584) (lf 864785690750517292) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1117024664621449384) (lf 14966931530) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375413) (lf 1062926485121859596) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8707628896098669903892) (lf 1597573)) (node (lf 90068884532267570048622626) (lf 1008919577168183374) (lf 9002893911361545863218) (lf 90068884532267570048622626)) (node (lf 6241738765) (lf 8855301941074556616748) (lf 6241738765) (lf 6241738765)) (node (lf 68727060930605) (lf 1098983325056270396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 3449251) (lf 11408850980) (lf 774698310208405636)) (node (lf 1089973376418857106) (lf 8855211853688846254096) (lf 1062952873400926268) (lf 1089973376418857106)) (node (lf 102762974726246480931749908) (lf 102262903357492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300533) (lf 107756703219720) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159251) (lf 107214866432028) (lf 129749620555812) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 864786790262095900) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369947) (lf 9150666030031676768320) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084845) (lf 909835981346619400) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319057) (lf 100066497314868) (lf 111063023042616) (lf 1319057)) (node (lf 1153027620231151800) (lf 1008898681950601256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 891789696731439116) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 6789203536828359393292) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 7453286327881157722132) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 1044932977064869938) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 9150548925446248644652) (lf 16040714439) (lf 16040714439)) (node (lf 7449927727) (lf 1098987173548294214) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 3473791) (lf 15570108452) (lf 13892706439)) (node (lf 64325255864341) (lf 79173159125008) (lf 9002920942854914785348) (lf 64325255864341)) (node (lf 1761367) (lf 1008922871206674484) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 801734195516096520) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 13087244316) (lf 127554489745446) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 100063880069148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034196186) (lf 9150566962934502342742) (lf 15034196186) (lf 15034196186)) (node (lf 909375) (lf 134148203937800) (lf 909375) (lf 909375))) (node (node (lf 88253503491431971867082756) (lf 136347495456820) (lf 111063828348996) (lf 88253503491431971867082756)) (node (lf 116561454579844) (lf 9150449844055423057960) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257831) (lf 1564708) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8117414146134136815628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 7748515297854340235284) (lf 11208417415)) (node (lf 130303739125901) (lf 1117015865977405536) (lf 8560172056890246201400) (lf 130303739125901)) (node (lf 102158438002440724053245970) (lf 1116988373152989230) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723052) (lf 1062970465587028060) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570256915) (lf 878301992559493136) (lf 990893079265738788) (lf 5570256915)) (node (lf 135802102669479) (lf 963849493416689680) (lf 945864779305205830) (lf 135802102669479)) (node (lf 66526426882133) (lf 136347764326452) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 15570108424) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 1116999921246863400) (lf 891803991590617126) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 116556554731548) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450662432) (lf 12818087944) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067577) (lf 9395535884) (lf 8658067577) (lf 8658067577))) (node (node (lf 127004935774343) (lf 864793393975787578) (lf 129755928952906) (lf 127004935774343)) (node (lf 5973270597) (lf 9150593959243499175976) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803303) (lf 11946156082) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391789) (lf 8707754992490189996044) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11476885643) (lf 3375473) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 855780147877691534) (lf 756683905725431824) (lf 882808886963765308) (lf 855780147877691534)) (node (lf 64327672045651) (lf 1116988373421981742) (lf 64327672045651) (lf 64327672045651)) (node (lf 111830139851395719213236274) (lf 801722100888010760) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981046450943836164) (lf 1080971122617221136) (lf 1044942872669356068) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 1080956277062172700) (lf 9003074068540780544074) (lf 66524816023605)) (node (lf 138003542139083) (lf 9150566947541339553850) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284664) (lf 101160975794184) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826977) (lf 94568939749420) (lf 8707709972986590625834) (lf 1826977)) (node (lf 516155) (lf 7895981175048344272936) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 115455096930312) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 93467883945996) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 954868685058244672) (lf 7231952437086679138354) (lf 31338833158153)) (node (lf 6107553867) (lf 981879282806980652) (lf 6107553867) (lf 6107553867)) (node (lf 7315742763) (lf 778328) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 9003056020057410568204) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 107762072190996) (lf 1597575)) (node (lf 102816082665643) (lf 1117005968225271886) (lf 8117459203021131530290) (lf 102816082665643)) (node (lf 7315431437) (lf 8043708252224643252268) (lf 7315431437) (lf 7315431437)) (node (lf 132507057873069) (lf 945863680263340100) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 3187075) (lf 882798990016725028) (lf 1171471)) (node (lf 64325255864371) (lf 7822203192758487072784) (lf 9003002003250161090620) (lf 64325255864371)) (node (lf 134704470319301) (lf 981890277923356724) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676543674628493180980) (lf 5905874952) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 113262784528412) (lf 1098999263142838308) (lf 14429905047)) (node (lf 103916399648939) (lf 100059182432284) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 8043744299713359953998) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 1098987168514752520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100813457) (lf 105564055535668) (lf 129754720993336) (lf 15100813457)) (node (lf 1597507) (lf 7084369471799921393704) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 76972190007308) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 8560090967907697573900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 8707664924895688933396) (lf 4630814725)) (node (lf 59926403964965) (lf 1117010368419266646) (lf 9003056040948131495986) (lf 59926403964965)) (node (lf 15101190289) (lf 8855446056262632734764) (lf 15101190289) (lf 15101190289)) (node (lf 16175194319) (lf 1044946171204460618) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 94568939282476) (lf 846774590507466788) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 819734305340571664) (lf 9002956971651933814852) (lf 64324987297813)) (node (lf 48934106488855) (lf 1008923970718318644) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 1044928579017981960) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 819747502097350696) (lf 8707664934791293583398) (lf 12550627475)) (node (lf 35738222026805) (lf 102262903357468) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 1008923972597448790) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1062977062656868360) (lf 2105583) (lf 2105583))) (node (node (lf 88255274414894044026257412) (lf 878304194132918326) (lf 127556503011396) (lf 88255274414894044026257412)) (node (lf 5839118407) (lf 8265096200508301541416) (lf 5839118407) (lf 5839118407)) (node (lf 16577781927) (lf 107758515421220) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 7453367388276404027404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751602697) (lf 3440993) (lf 9002893894868871446548) (lf 2751602697)) (node (lf 129753983303820) (lf 131952335093872) (lf 891813887195267128) (lf 129753983303820)) (node (lf 120410819158163) (lf 8264979110216524578862) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194349) (lf 9395339272) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 882808885621522468) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9150593946049359642640) (lf 1098987168514900038) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 864791192335286326) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943288) (lf 846774590507466760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270363) (lf 94568939159596) (lf 8707854085975643488294) (lf 270363)) (node (lf 33538661785629) (lf 1008926169741606940) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 1564680) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 882782497342259212) (lf 8658034801) (lf 8658034801))) (node (node (lf 6715398561535624495238) (lf 954870335869190202) (lf 134154512400466) (lf 6715398561535624495238)) (node (lf 5973270537) (lf 1116985074887098408) (lf 5973270537) (lf 5973270537)) (node (lf 132506789388457) (lf 12617244732) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 8117477196528920117260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155085) (lf 3482023) (lf 8707908119275567382548) (lf 1155085)) (node (lf 1466419) (lf 7600815242275805528080) (lf 9002893916859104002108) (lf 1466419)) (node (lf 51133264076869) (lf 954863182198259764) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 891794094777597960) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156100) (lf 107212048400400) (lf 108857557303332) (lf 10182981059645553156100)) (node (lf 106115288719529) (lf 94561490010140) (lf 9003002015344788996178) (lf 106115288719529)) (node (lf 138003407855771) (lf 7896161332227578953792) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 891816085010481160) (lf 2056315) (lf 2056315))) (node (node (lf 1826971) (lf 837765199141748782) (lf 103366038880306) (lf 1826971)) (node (lf 1564859) (lf 9150359772062875484200) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 127556167467016) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 9002776796880513089548) (lf 3260675) (lf 3260675))) (node (node (lf 10920940896786378440740) (lf 981891934036115520) (lf 828760193877082162) (lf 10920940896786378440740)) (node (lf 99740291233317385788735498) (lf 94566321913900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 15570821224) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 828743699055018004) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 81369766330388) (lf 155655)) (node (lf 127555698237606) (lf 1080971125838446656) (lf 8117414167024857743410) (lf 127555698237606)) (node (lf 981897982089117834) (lf 819749698503360556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 891817741525762098) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3277173) (lf 801731996492808228) (lf 1946296333)) (node (lf 92487031319405306755432466) (lf 8855193839290336739344) (lf 7748542341442337062972) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 864793387331960884) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 1098959680723648520) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 95668450738204) (lf 111056580591652) (lf 3691175955)) (node (lf 12953526441) (lf 963864884028997660) (lf 1099005860212703320) (lf 12953526441)) (node (lf 9224371956933029609626) (lf 9150548936441364922432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 1062952873400696840) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140627507527822) (lf 963877534318641198) (lf 120958225186866) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 819747494782468136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 76972189581324) (lf 7315726437) (lf 7315726437)) (node (lf 3408135) (lf 108861046964236) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1597587) (lf 3244363) (lf 120956211920916) (lf 1597587)) (node (lf 102816082649227) (lf 981901280086278228) (lf 8117477217419641045042) (lf 102816082649227)) (node (lf 1695823) (lf 8265096202707324796972) (lf 1695823) (lf 1695823)) (node (lf 131957302050988) (lf 945864779774967878) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 9731956875) (lf 3441021) (lf 12616957988) (lf 9731956875)) (node (lf 64324987412517) (lf 927820693310439440) (lf 8117459212916736180292) (lf 64324987412517)) (node (lf 134705007206549) (lf 954876376337989684) (lf 134705007206549) (lf 134705007206549)) (node (lf 136355885498580) (lf 11140382728) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 101165808402580) (lf 123156241842204) (lf 97867675353126) (lf 101165808402580)) (node (lf 138001394393243) (lf 117653515960348) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369941) (lf 9150548947436481200212) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 1062960569982205960) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 352291) (lf 117660831105076) (lf 115461338054716) (lf 352291)) (node (lf 1614019) (lf 7084387486198430908456) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 909808494965243924) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 7748461250260765179916) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3359063) (lf 7231970434992514236436) (lf 1105927)) (node (lf 59927477723173) (lf 1080983770423492698) (lf 8117414170323392626744) (lf 59927477723173)) (node (lf 16107815056) (lf 1116987273910353964) (lf 16107815056) (lf 16107815056)) (node (lf 16040911023) (lf 1044950569250971730) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 107212047613968) (lf 97862440861732) (lf 9731956877)) (node (lf 65424633159703) (lf 8265069165716397735952) (lf 8707854102468317904964) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 1117012562409111604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 12616957960) (lf 16577880247) (lf 16577880247))) (node (node (lf 981886983751221386) (lf 963862690173468712) (lf 7453331373773036159014) (lf 981886983751221386)) (node (lf 33539064504349) (lf 1116998268757737500) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 1080987064193646688) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 7305577262904345001996) (lf 2056383) (lf 2056383))) (node (node (lf 56628003266567) (lf 981891933365026870) (lf 120959567364166) (lf 56628003266567)) (node (lf 127008023109831) (lf 8855401018067335692328) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 127550328922148) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506473) (lf 8707745985290935238668) (lf 3506473) (lf 3506473)))) (node (node (node (lf 5033517067) (lf 3162467) (lf 9002902902068126203924) (lf 5033517067)) (node (lf 25841409253391) (lf 79168327090192) (lf 1098979471933505592) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 7896161322331974303790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 1044912086343319560) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161240211) (lf 963859940119330832) (lf 1062952873400696868) (lf 14161240211)) (node (lf 35737953558581) (lf 92362466721820) (lf 8707809069770579001418) (lf 35737953558581)) (node (lf 51133398278219) (lf 1008906380411404342) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 97862440861704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 188431) (lf 927848737165393964) (lf 108863060230186) (lf 188431)) (node (lf 105565801365676) (lf 136347764326428) (lf 105565801365676) (lf 105565801365676)) (node (lf 1892581) (lf 107764957872136) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 990868890009763852) (lf 8657838145) (lf 8657838145))) (node (node (lf 1384489) (lf 1080966176089964602) (lf 127558113624156) (lf 1384489)) (node (lf 7047159817) (lf 8855220876281263800364) (lf 7047159817) (lf 7047159817)) (node (lf 1080992019110461608) (lf 13288333382) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277107) (lf 9002956940865608237068) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 91269397528596) (lf 1138821)) (node (lf 15570763945) (lf 954876383787122766) (lf 7748515314347014651954) (lf 15570763945)) (node (lf 7315480645) (lf 8855274919476792344620) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 909830485197799484) (lf 8389501035) (lf 8389501035))) (node (node (lf 95117487743109) (lf 3375481) (lf 1044926379994693668) (lf 95117487743109)) (node (lf 837769598262853778) (lf 7084324422609508073488) (lf 9002956967253887303740) (lf 837769598262853778)) (node (lf 64327135043605) (lf 981886979388424244) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 97859890610184) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 100066497314844) (lf 1062964968028782628) (lf 1237127)) (node (lf 1116998273120780456) (lf 1116987273641295900) (lf 9003074085033454960744) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 8855446067257749012544) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 990899676335603720) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346513) (lf 1116988376039227438) (lf 103366441533496) (lf 4362346513)) (node (lf 106115557171361) (lf 954855485616848936) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 14966423564) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 127552744914956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 6936777493816350752788) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 116561319788628) (lf 8560235103986494619698) (lf 8633913991695816810658)) (node (lf 13893198023) (lf 8043744281021662281772) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 1044943978019749958) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3359103) (lf 14093533220) (lf 11745222795)) (node (lf 64325524332597) (lf 1008885487811067920) (lf 909834882774548548) (lf 64325524332597)) (node (lf 1098999269653364884) (lf 1117005965339246644) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1044926379994693640) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 136350381572124) (lf 115459861659686) (lf 1269787)) (node (lf 138001260044443) (lf 136347495333916) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890978005) (lf 1117009264142909524) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007727) (lf 120952453791752) (lf 1007727) (lf 1007727))) (node (node (lf 1466531) (lf 131952334995508) (lf 129754989428796) (lf 1466531)) (node (lf 696389) (lf 7822284270745919422504) (lf 696389) (lf 696389)) (node (lf 16040927463) (lf 1044916484390510612) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 7305757406889440149516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79187223900077411688054791) (lf 3391835) (lf 8707709960891962720276) (lf 79187223900077411688054791)) (node (lf 11068532865973856010252) (lf 1080987066810892384) (lf 7453367412465659838520) (lf 11068532865973856010252)) (node (lf 50033618231379) (lf 954858784151732270) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 127550328922200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 89619861766160) (lf 1098976173398310948) (lf 1812111379)) (node (lf 101717107957927) (lf 954842294161932304) (lf 8560199086184591867974) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 123153624596532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 14093533192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 1008913530189774888) (lf 9002857875967457067046) (lf 51131384569869)) (node (lf 68723570860061) (lf 113258019799068) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600517664) (lf 81368088477704) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958079) (lf 9002677717688710758412) (lf 1958079) (lf 1958079))) (node (node (lf 127005338443943) (lf 1116999922186387510) (lf 13556711498) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 9150566937645734903848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161833) (lf 11409285162) (lf 7584161833) (lf 7584161833)) (node (lf 3260715) (lf 891789697939456012) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624254603) (lf 3342691) (lf 9002920916466635718676) (lf 13624254603)) (node (lf 131403384971431) (lf 79173158928400) (lf 7305793462074738245692) (lf 131403384971431)) (node (lf 64327403610195) (lf 954858786836348974) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 747678904554258440) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 1008895936393117712) (lf 945863679390810148) (lf 29139004465171)) (node (lf 66524816023607) (lf 954855485616750620) (lf 1098989367538155594) (lf 66524816023607)) (node (lf 121510733439179) (lf 864793391358541882) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 1098976173398310920) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319063) (lf 1080958479508570156) (lf 129753781469226) (lf 1319063)) (node (lf 12685099180) (lf 6862963506918730334248) (lf 12685099180) (lf 12685099180)) (node (lf 1876131) (lf 111063492804616) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 6272640659568023879692) (lf 17248952545) (lf 17248952545))) (node (node (lf 31338833174537) (lf 107214866972730) (lf 134155988795496) (lf 31338833174537)) (node (lf 1477237858288320520) (lf 927836086473228332) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1925227) (lf 14094426194) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 1098955282677694476) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 97866467393556) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1008919579315667022) (lf 7453376416366379712562) (lf 90068884478223274941366282)) (node (lf 7315480589) (lf 9150449846254446313516) (lf 7315480589) (lf 7315480589)) (node (lf 7584194605) (lf 891820484734795844) (lf 7584194605) (lf 7584194605))) (node (node (lf 94567664820362) (lf 3473785) (lf 801734195516096548) (lf 94567664820362)) (node (lf 8929061901273685835922) (lf 9150359758868735950864) (lf 1098981670956761148) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 927847081589604404) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 108856349065224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 105564055535644) (lf 134148203937828) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 954858784151683100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 1116998269026631744) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 108857557303304) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1581217) (lf 107214597963828) (lf 12348751928) (lf 1581217)) (node (lf 9445602264933595545760) (lf 1080956277062271016) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 909804096918732812) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 6936777489418304241676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 7748434233061047418900) (lf 2483134469)) (node (lf 1417261) (lf 1008923977362178134) (lf 1098976173398622258) (lf 1417261)) (node (lf 13893165199) (lf 8265123224305089069100) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 945866978798223434) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3506559) (lf 15838576676) (lf 13892968591)) (node (lf 33538661720085) (lf 7084369458605781860368) (lf 945863679793578052) (lf 33538661720085)) (node (lf 48934106587207) (lf 1080980466318344244) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 882798990016725000) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 774711505823563816) (lf 129753513033766) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 864793387331960860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832845012) (lf 981902374833176662) (lf 14832845012) (lf 14832845012)) (node (lf 115457138689183988937637950) (lf 1044956066809085960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88255274414894044227608610) (lf 136352529055796) (lf 115461874925636) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 864783495753891880) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 778276) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8707709956493916209164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 882786896731209748) (lf 13355901063)) (node (lf 130304812884109) (lf 123156242071648) (lf 8707746009480191049784) (lf 130304812884109)) (node (lf 102158438020455122562727954) (lf 95665833541678) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723048) (lf 1062977062656868447) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570453523) (lf 837759150552727568) (lf 1044936275599491108) (lf 5570453523)) (node (lf 100617327796375) (lf 8265123208911926280208) (lf 990900775847395398) (lf 100617327796375)) (node (lf 6510288983) (lf 8265006136212335362102) (lf 6510288983) (lf 6510288983)) (node (lf 66528305946681) (lf 15838576648) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 92369916493864) (lf 8707773021182350671910) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 1008923970718318620) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 6375637000) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 801717702841630732) (lf 8658067569) (lf 8658067569))) (node (node (lf 100617059360903) (lf 878307492936286266) (lf 134153975529546) (lf 100617059360903)) (node (lf 7047012421) (lf 1008898683830009896) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 12819300408) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522861) (lf 9002902897670079692812) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13624369291) (lf 3408241) (lf 1044916484390453268) (lf 13624369291)) (node (lf 1071961176664260774) (lf 6715371526736136437776) (lf 8117450201319434911804) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 837769590141796404) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 828743699054886920) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645553156114) (lf 1116982327450206224) (lf 1062957271447273508) (lf 10182981059645553156114)) (node (lf 66524279119913) (lf 1116985074618007580) (lf 990907372917162066) (lf 66524279119913)) (node (lf 121510733373595) (lf 1008908579434659898) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 1044936275599491080) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269911) (lf 107213927448620) (lf 8560235099588448108586) (lf 1269911)) (node (lf 516151) (lf 8043555127638289121320) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 6376062984) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 6936741460621285212172) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999397) (lf 954870336271843392) (lf 7305739413381651562546) (lf 57728185999397)) (node (lf 7181393995) (lf 1008900880973856812) (lf 7181393995) (lf 7181393995)) (node (lf 7181262891) (lf 14765514844) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 9003074034455920082956) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 108861583835156) (lf 1204363)) (node (lf 96218878664843) (lf 1117005970372755534) (lf 8560181060790966075442) (lf 96218878664843)) (node (lf 7315628045) (lf 8265069181109560524844) (lf 7315628045) (lf 7315628045)) (node (lf 132507057823917) (lf 107758515585092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3154255887) (lf 3219847) (lf 990885382684229668) (lf 3154255887)) (node (lf 33538661834789) (lf 783705508321542160) (lf 9003056046445689634876) (lf 33538661834789)) (node (lf 117112149942421) (lf 1008911876090232884) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 120952453365768) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416376981) (lf 116561319460892) (lf 1099005860212703268) (lf 12416376981)) (node (lf 103916399648923) (lf 102258474123292) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 963883578277150798) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 945866977925742600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15101075617) (lf 107215269134388) (lf 134152767569976) (lf 15101075617)) (node (lf 565315) (lf 7822239234749645635624) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1062972117002059788) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 9002812825677532119052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 9002812830075578630164) (lf 10000375941)) (node (lf 33538124898317) (lf 117660831416406) (lf 9003074055346641010738) (lf 33538124898317)) (node (lf 16174932113) (lf 9150593961442522431532) (lf 16174932113) (lf 16174932113)) (node (lf 16175194287) (lf 1062960569982378058) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224988445433233416) (lf 102265520676922) (lf 882803388063301668) (lf 1224988445433233416)) (node (lf 93091568025198314593337380) (lf 9150422809263519252496) (lf 990899676335767620) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1080981565829988404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 1062942977795899400) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 837761900606865448) (lf 9002812839971183280166) (lf 14698111123)) (node (lf 35738222026797) (lf 927847081589604380) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 1117010363654537302) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1099005860212703240) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 864791194952532022) (lf 129755526299716) (lf 1368103)) (node (lf 6912860231) (lf 8855392010868080934952) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 108864469516324) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 7748515293456293724172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 7453376399873705295892) (lf 9740061023700435124228)) (node (lf 1062952877763674252) (lf 136350381604984) (lf 7748542339243313807416) (lf 1062952877763674252)) (node (lf 8929206034056162730178) (lf 7822284274044454305838) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194345) (lf 882782497342062600) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 927831143100301328) (lf 909830483788398628) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1008885489690476560) (lf 8707854103567829532742) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 9150539923744552026166) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 882803388063301640) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270359) (lf 819749701120606252) (lf 9003074048749571244070) (lf 270359)) (node (lf 68723570810925) (lf 1117012562409111580) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 778248) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 891789696731217932) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486322024707362447522) (lf 963877535123947578) (lf 14764703832) (lf 8486322024707362447522)) (node (lf 7047012361) (lf 783720896652492844) (lf 7047012361) (lf 7047012361)) (node (lf 136904835899561) (lf 13154902084) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506479) (lf 8707773006888699510796) (lf 3506479) (lf 3506479)))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 9003056024455457079316) (lf 15944059559947)) (node (lf 32439284441139) (lf 7822176171160722800656) (lf 7453376421863937851452) (lf 32439284441139)) (node (lf 64327672078421) (lf 963870381587218484) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 909808493555515400) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 92369915805724) (lf 1044943972181000228) (lf 14295408787)) (node (lf 12953526455) (lf 819749693805658140) (lf 1044956066809086040) (lf 12953526455)) (node (lf 138003407790235) (lf 8265096213702441074752) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 909830483788398600) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237135) (lf 864786796906020910) (lf 107764085456946) (lf 1237135)) (node (lf 1564855) (lf 774711503206318120) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 127550328922120) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 97865930522636) (lf 3285391) (lf 3285391))) (node (node (lf 10920940896786378440712) (lf 1008911880586788928) (lf 8117396152626348228658) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 7084369473998944649260) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 15570108511) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 846758097832935444) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 1044916484390027284) (lf 155659)) (node (lf 15570641062) (lf 1116998271643877440) (lf 8560136024794692288562) (lf 15570641062)) (node (lf 1053955576127045770) (lf 7084387488397454164012) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 990896933328093234) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020038157) (lf 3309941) (lf 828753594659684388) (lf 3020038157)) (node (lf 102816619585683) (lf 9150341744470226436112) (lf 8117477222917199183932) (lf 102816619585683)) (node (lf 64327672045637) (lf 927843783054671924) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 91262015537160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 107214061027356) (lf 990902974870536228) (lf 5838659591)) (node (lf 136902151184553) (lf 981879282806915100) (lf 1099008059235991640) (lf 136902151184553)) (node (lf 9224371956382669815962) (lf 963875881695756352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1098981670956531720) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830097) (lf 981880387217866798) (lf 127555295051826) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 837761893560385576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 765688908842614796) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 111060070252556) (lf 3457287) (lf 3457287)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1008922877850550356) (lf 8560199075189475590194) (lf 129205167055019)) (node (lf 12322848423038629232654) (lf 8855392013067104190508) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307833233580) (lf 108864469663814) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956871) (lf 3473789) (lf 13153894436) (lf 9731956871)) (node (lf 64324987412501) (lf 954842291477315600) (lf 8707755023276515573828) (lf 64324987412501)) (node (lf 134704470204565) (lf 963883575726948404) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 828753594659684360) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12349259924) (lf 123158389325852) (lf 101166210285606) (lf 12349259924)) (node (lf 102816351084699) (lf 119852807651356) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 963886876812034132) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 1098989367538040840) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 119857706909748) (lf 12617187388) (lf 417827)) (node (lf 1630403) (lf 8264979106917989695528) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 945837291984273428) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 8707691942095406694412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7748479269057321205780) (lf 2617319431)) (node (lf 59926403915789) (lf 1117012567442522202) (lf 8560136028093227171896) (lf 59926403915789)) (node (lf 131956429406352) (lf 837765192095268910) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040714415) (lf 1062964968028889170) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 756694357259911184) (lf 990889780730806308) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 9150512881256066826256) (lf 9003002007648207601732) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 119855089664052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 13153894408) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 963877533915988008) (lf 8117414160427787976742) (lf 33537050976269)) (node (lf 68723570860085) (lf 105561438289948) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 1117015861212676192) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 7748299120674179547148) (lf 2023663) (lf 2023663))) (node (node (lf 88859811120682653817520134) (lf 1008906383028650038) (lf 127556637229126) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 9150548923247225389096) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274537) (lf 129749620613156) (lf 7047274537) (lf 7047274537)) (node (lf 3522857) (lf 9002893890470824935436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597722763) (lf 3228003) (lf 7748542319452104507412) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 864770297587531792) (lf 8560280143281303289912) (lf 11142328850567594852366)) (node (lf 1744981) (lf 8265096203806836424750) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 1062926485121237000) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 963877532305375248) (lf 1098981670956531748) (lf 14161436819)) (node (lf 31339772813353) (lf 819747494782369820) (lf 9002956974950468698186) (lf 31339772813353)) (node (lf 104576584825608357357961290) (lf 9150666024534118629430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283625) (lf 990889780730806280) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778263) (lf 981879287706239020) (lf 11409227818) (lf 778263)) (node (lf 105565801365676) (lf 6420241649148895789096) (lf 105565801365676) (lf 105565801365676)) (node (lf 1925349) (lf 107758515421192) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 1044912086343516172) (lf 17249018097) (lf 17249018097))) (node (node (lf 31338833174565) (lf 1080971125435793466) (lf 129757136912476) (lf 31338833174565)) (node (lf 1477237858288320580) (lf 819749693805723692) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1117020816129425576) (lf 13557555274) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309875) (lf 990868890010189836) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8707610881700160389140) (lf 1204357)) (node (lf 1400875) (lf 963883583041880142) (lf 882803389405626418) (lf 1400875)) (node (lf 5033730061) (lf 837764097012875308) (lf 5033730061) (lf 5033730061)) (node (lf 68726792478765) (lf 990896933999181884) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774698310208405636) (lf 3408249) (lf 1062940778772611108) (lf 774698310208405636)) (node (lf 1089973376620322978) (lf 7600833256674315042832) (lf 990895278289256508) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 1008908577555300404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 101158828146696) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 107214597963804) (lf 120952453791780) (lf 1499287)) (node (lf 1531963) (lf 94566321848348) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 9150593972437638709312) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1062957271447273480) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830161) (lf 1116999921649516590) (lf 107764488110136) (lf 6509830161)) (node (lf 141300197728441) (lf 963862685005807656) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 882782499154460684) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 129751768203276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 7231925398996240449556) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 981902377450422358) (lf 9002956961756329164850) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 8265105209906579554348) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3383707) (lf 720932) (lf 13892706443)) (node (lf 31339638464533) (lf 1080943082922737680) (lf 8117477227315245695044) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 113258019799092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 1098969576328445960) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946378259) (lf 136352529055772) (lf 11140792358) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 8321925148) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123160135155924) (lf 8265123247394833252438) (lf 123160135155924) (lf 123160135155924)) (node (lf 974959) (lf 127550328864776) (lf 974959) (lf 974959))) (node (node (lf 29140078370853) (lf 136347495333923) (lf 134153036005436) (lf 29140078370853)) (node (lf 125908377182341) (lf 8265006128515753967656) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1062930883168428052) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 7453331359479384997900) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 9002857866071852417044) (lf 11208351879)) (node (lf 103915460059277) (lf 1080987068958376032) (lf 7748515317645549535288) (lf 103915460059277)) (node (lf 102158438020456222141603906) (lf 963865983540690990) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 129749620613208) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 107212047810576) (lf 846777889042399268) (lf 3422724115)) (node (lf 135802102669491) (lf 8265105194513416765456) (lf 8707773038774536716358) (lf 135802102669491)) (node (lf 53332287348821) (lf 1117024657037197364) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 720904) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 1080956280485314600) (lf 882796792335859750) (lf 85835946946058649289785356)) (node (lf 35738221977645) (lf 1008922871206674460) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095537184) (lf 81370235961352) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 747674506507878412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 100616656707719) (lf 100066497888310) (lf 120959835799626) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 981877086065737768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 990885382885965866) (lf 8121032745) (lf 8121032745)) (node (lf 3309867) (lf 8117459182130410602508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11476787339) (lf 3211625) (lf 945837291514511380) (lf 11476787339)) (node (lf 131403384971407) (lf 6346436645261274316816) (lf 7453367414664683094076) (lf 131403384971407)) (node (lf 48933972369429) (lf 9150593962542034059310) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679219) (lf 765693303332175880) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465157) (lf 1008913528579162128) (lf 107758045659172) (lf 29139004465157)) (node (lf 66524279136297) (lf 981877083783626780) (lf 8707854105766852788298) (lf 66524279136297)) (node (lf 138003542139091) (lf 9150539925943575281722) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 882806686598234120) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319055) (lf 1080971124496269356) (lf 134151828045866) (lf 1319055)) (node (lf 12886450348) (lf 7084324435803647606824) (lf 12886450348) (lf 12886450348)) (node (lf 1925351) (lf 111057050353672) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 91268860657676) (lf 17248952513) (lf 17248952513))) (node (node (lf 57728185999399) (lf 927847087293972544) (lf 134156257230956) (lf 57728185999399)) (node (lf 1477237858288304136) (lf 954857684640104492) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7449976939) (lf 14093639762) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 8707854071681992327180) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 101165002326036) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 1080977171206242382) (lf 7748524321546269409330) (lf 90068884532266470469812234)) (node (lf 7315628101) (lf 864785694777147436) (lf 7315628101) (lf 7315628101)) (node (lf 68726792429613) (lf 909834883244310596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 94567463469188) (lf 3506553) (lf 828755793682972708) (lf 94567463469188)) (node (lf 33538930286643) (lf 774698309066784784) (lf 8560280145480326545468) (lf 33538930286643)) (node (lf 134705007206611) (lf 954868679756480564) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 111055640756232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 107215269134364) (lf 1044956066809085988) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1116988373152940060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 9150539936938691559502) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 1044943972181000200) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1843361) (lf 102265520603188) (lf 120958627840056) (lf 1843361)) (node (lf 1153027620231151776) (lf 1116985074618105896) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906709733) (lf 1004413776973873164) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 7305712370893166362636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 801722103438393364) (lf 2483200005)) (node (lf 33538124898341) (lf 1080981571400237142) (lf 8560280139982768406578) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 8855419034664868462636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 111057050468426) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 16375513124) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 7896026197850478526480) (lf 8117513256112264724548) (lf 64325524299813)) (node (lf 65426915254355) (lf 1117009263874179124) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798679) (lf 891806189405683720) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959644179) (lf 783718705078321192) (lf 134151559610406) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 1008908577555300380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034196180) (lf 8855446079352376918102) (lf 15034196180) (lf 15034196180)) (node (lf 2105595) (lf 1062970465587003400) (lf 2105595) (lf 2105595))) (node (node (lf 88255274378863047984037892) (lf 10939760692) (lf 13154058308) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 8265069178910537269288) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 105015708942372) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 9002857861673805905932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8117450179329202356244) (lf 13356032135)) (node (lf 103365704237196) (lf 123158389555296) (lf 9002893914660080746552) (lf 103365704237196)) (node (lf 120410953392339) (lf 8264961095818015064110) (lf 120410953392339) (lf 120410953392339)) (node (lf 1657395039200706664) (lf 666609712007053320) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10134659219) (lf 878304191582781456) (lf 1062950674377408548) (lf 10134659219)) (node (lf 135801968418983) (lf 9150566924451595370512) (lf 1044943972181147718) (lf 135801968418983)) (node (lf 66526963769431) (lf 8855301946572114755638) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 16375513096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663780156267462668) (lf 107213659013160) (lf 8560235097389424853030) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 1080981565829988380) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304993) (lf 14965571592) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 828739301008506892) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005875364007) (lf 927843788759089210) (lf 14093582418) (lf 127005875364007)) (node (lf 4765294601) (lf 9150666016837537234984) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 12348809272) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359023) (lf 7748542315054057996300) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624500363) (lf 3441009) (lf 1062930883168370708) (lf 13624500363)) (node (lf 1071961176664260750) (lf 6862945479326081286160) (lf 8560172059089269456956) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 864791188308672564) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 846758097832804360) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 1116999919636250640) (lf 1098986069003108388) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 92367298560028) (lf 1044950569250914386) (lf 66524816023593)) (node (lf 138003542139035) (lf 9150512907644345892928) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315186360) (lf 1098979471933243400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269903) (lf 95668450787374) (lf 9003074050948594499626) (lf 1269903)) (node (lf 516143) (lf 8264916056523206393896) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 120959097602056) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8117333081340843999244) (lf 3195139) (lf 3195139))) (node (node (lf 57727112224777) (lf 963877535526600768) (lf 7453313365971596410930) (lf 57727112224777)) (node (lf 6107521035) (lf 1080958476085526572) (lf 6107521035) (lf 6107521035)) (node (lf 16040960235) (lf 14764728412) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 9932406804) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 111060607123476) (lf 1335435)) (node (lf 129204361732267) (lf 113260637421646) (lf 9002902918560800620594) (lf 129204361732267)) (node (lf 1495254456089526340) (lf 8855364991469339918380) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 131957302051044) (lf 990899676537126980) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301739535) (lf 3375485) (lf 1062942977795899428) (lf 5301739535)) (node (lf 33538661834773) (lf 819734300642934800) (lf 9003074060844199149628) (lf 33538661834773)) (node (lf 134704470319253) (lf 1080969471201902644) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 127550328438792) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416458901) (lf 117660831105052) (lf 1099008059235991588) (lf 12416458901)) (node (lf 138001394393267) (lf 105557411659804) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389402717) (lf 9150593980134220103758) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658288700) (lf 111056580591624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1335331) (lf 113260637044788) (lf 107764756545596) (lf 1335331)) (node (lf 581699) (lf 8264961092519480180776) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 12819005460) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 7231952416195958210572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 6936804515414115024916) (lf 13221601413)) (node (lf 59927477723179) (lf 1008926174237950042) (lf 7231970454783723536440) (lf 59927477723179)) (node (lf 16175079569) (lf 1008900882853265452) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 1062972121162809418) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784716) (lf 105564055560256) (lf 891810587452260388) (lf 1224996691971784716)) (node (lf 93091568025198314593337364) (lf 837748703850086416) (lf 1044942872669519940) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 1117010363385823284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 1098971775351734280) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 864783498371137576) (lf 6936804525309719674918) (lf 12550627467)) (node (lf 35738222026781) (lf 954868679756480540) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 9150593986731289870426) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1099008059235991560) (lf 2105535) (lf 2105535))) (node (node (lf 30239724216359) (lf 878307492667850806) (lf 134153572876356) (lf 30239724216359)) (node (lf 56630151012359) (lf 9150539916047970631720) (lf 56630151012359) (lf 56630151012359)) (node (lf 9076870068535266164902) (lf 111057050353700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 882782498684698636) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3490145) (lf 891794095985967124) (lf 1138699)) (node (lf 1062952877763674252) (lf 136352529088632) (lf 8707773031077955321912) (lf 1062952877763674252)) (node (lf 8043744303020015894674) (lf 9150449847353957941294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 909804095508938760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 103359999082532) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1080943083728535568) (lf 9003002008747719229510) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 954863184882860086) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 891810587452260360) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270351) (lf 837764099630121004) (lf 101166478721066) (lf 270351)) (node (lf 68723570810909) (lf 119855089664028) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 105015306240008) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 909804095509135372) (lf 8658034753) (lf 8658034753))) (node (node (lf 8486285992611741450374) (lf 981891933633462330) (lf 15570108504) (lf 8486285992611741450374)) (node (lf 7047159877) (lf 7822203208151649861676) (lf 7047159877) (lf 7047159877)) (node (lf 136905372803241) (lf 13154115652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522863) (lf 9002920912068589207564) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1946263563) (lf 3539313) (lf 9003074038853966594068) (lf 1946263563)) (node (lf 63225878470707) (lf 7895963147455695224848) (lf 891816086218522684) (lf 63225878470707)) (node (lf 51133264076821) (lf 1008906378532012084) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 81369766199304) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 107213658325020) (lf 1062958370958917668) (lf 14295408773)) (node (lf 136902151184567) (lf 864785690750451740) (lf 1062970465587003480) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 9150539929242110165056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 103359999082504) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564823) (lf 878307492130979886) (lf 108863597101106) (lf 1564823)) (node (lf 1564847) (lf 783718697629237288) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 129755190755336) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 101164465455116) (lf 3293443) (lf 3293443))) (node (node (lf 10920940896786378424328) (lf 1008911876090257472) (lf 9002839868166017318962) (lf 10920940896786378424328)) (node (lf 120410416439435) (lf 8264961094718503436332) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 15839256684) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 882786895388770324) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 1062930883167944724) (lf 77978150488493595035746308)) (node (lf 127555698237606) (lf 105564056027200) (lf 9002857882564526833714) (lf 127555698237606)) (node (lf 1053962173196812426) (lf 7896044227642150830124) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 860290895269298232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020136461) (lf 3342709) (lf 846767993437601828) (lf 3020136461)) (node (lf 133603213631667) (lf 756683910557270032) (lf 8707773033276978577468) (lf 133603213631667)) (node (lf 51132995510293) (lf 954865381221548084) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 93461307228168) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 10939170844) (lf 1062960569982205988) (lf 5838921751)) (node (lf 16711688377) (lf 1008900880973791260) (lf 8707908158857985982556) (lf 16711688377)) (node (lf 1810525) (lf 8265123235300205346880) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 909834881834975240) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346525) (lf 981891932828155950) (lf 129754318340146) (lf 4362346525)) (node (lf 11806492703664705601568) (lf 864783491727261736) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 12818939916) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 9395961868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3490125) (lf 129752305074196) (lf 1089541)) (node (lf 129205167022219) (lf 1080980471888609364) (lf 9002920932959310135346) (lf 129205167022219)) (node (lf 12322920488879339945998) (lf 9150539918246993887276) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957302001836) (lf 108858027212870) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 11745239183) (lf 3506557) (lf 13288128548) (lf 11745239183)) (node (lf 33538930286629) (lf 963849490866274320) (lf 9002902928456405270596) (lf 33538930286629)) (node (lf 1098999269653364932) (lf 981897974504865844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416615636) (lf 846767993437601800) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12349341846) (lf 131952334995484) (lf 103365233573926) (lf 12349341846)) (node (lf 138001260109995) (lf 123151745187868) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 9150593983432754987092) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 115454627168264) (lf 1056879) (lf 1056879))) (node (node (lf 1368227) (lf 123156241842228) (lf 120958896275516) (lf 1368227)) (node (lf 1663171) (lf 8855274917277769089064) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 81370236518420) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 9002839847275296391180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 846758099712180244) (lf 4764803079)) (node (lf 59927477723149) (lf 119857707188314) (lf 9002857885863061717048) (lf 59927477723149)) (node (lf 16107962512) (lf 864786790262145070) (lf 16107962512) (lf 16107962512)) (node (lf 8855513644349823500462) (lf 120952655151192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170764) (lf 774708755769425936) (lf 1044932977064558628) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 927820696397660176) (lf 8707908145663846449220) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1080987063388209204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 13288128520) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 981877088682983464) (lf 8560136018197622521894) (lf 51129237020685)) (node (lf 33539064438813) (lf 1008919572671741980) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1117024657305698416) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 666609716570521612) (lf 2023615) (lf 2023615))) (node (node (lf 100617059377319) (lf 1008913531129298998) (lf 129755660517446) (lf 100617059377319)) (node (lf 1035945575865442498) (lf 963862687556223016) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 12819152934) (lf 8121098345) (lf 8121098345)) (node (lf 3162411) (lf 7453376395475658784780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10403029131) (lf 3260771) (lf 909808494495481876) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1008885487810871312) (lf 9003002001051137835064) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 8855392014166615818286) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990771) (lf 1098955282677071880) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 981874338628845584) (lf 891820483057057828) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 837761893560287260) (lf 990902974870650954) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 1116992771468492854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 1044932977064558600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86441664369572614215221262) (lf 1008900885470511148) (lf 120957688315946) (lf 86441664369572614215221262)) (node (lf 12886450362) (lf 774711498374479912) (lf 12886450362) (lf 12886450362)) (node (lf 1990885) (lf 108864469516296) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 1062926485121433612) (lf 17249018081) (lf 17249018081))) (node (node (lf 22542605918217) (lf 1116999922454822970) (lf 134155183489116) (lf 22542605918217)) (node (lf 1477229060987322376) (lf 837764092583641132) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1117024664621465768) (lf 13556768842) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326259) (lf 1044912086343942156) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 93468420816916) (lf 1335429)) (node (lf 32438747504683) (lf 981897979403911246) (lf 8117450195821876772914) (lf 32438747504683)) (node (lf 7315628107) (lf 8265006130714777223212) (lf 7315628107) (lf 7315628107)) (node (lf 8389533805) (lf 990895278490615868) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 3424633) (lf 1098969576328445988) (lf 79174300680324)) (node (lf 1089971177395601554) (lf 8264916043329066860560) (lf 1044938474623008828) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1116994970222805044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 103358119837704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1761431) (lf 102265520603164) (lf 127550328864804) (lf 1761431)) (node (lf 33539064487979) (lf 95661001654300) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 1008911877969543232) (lf 51133398294557) (lf 51133398294557)) (node (lf 1130536563082215610) (lf 1098986069003108360) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6510092321) (lf 95668451377198) (lf 108863999754296) (lf 6510092321)) (node (lf 869299194305118368) (lf 981877083783725096) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 1004410478438940684) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 134149814779916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 7305712375291212873748) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 981902379597906006) (lf 990889780731117618) (lf 8633913990596238000266)) (node (lf 13893197967) (lf 8855401020266358947884) (lf 13893197967) (lf 13893197967)) (node (lf 7449927759) (lf 1062958370959122502) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222791) (lf 3408255) (lf 14764703780) (lf 11745222791)) (node (lf 64325255864357) (lf 1116971880478572560) (lf 8707773037675025088580) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 963886874261880884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147495) (lf 11408850952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378251) (lf 10939760668) (lf 120957419880486) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 864791188308672540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135155924) (lf 8855419057754612645974) (lf 123160135155924) (lf 123160135155924)) (node (lf 909407) (lf 129749620555784) (lf 909407) (lf 909407))) (node (node (lf 55528357437477) (lf 136350381572148) (lf 108864805060676) (lf 55528357437477)) (node (lf 125358554259650) (lf 8855301938875533361192) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 93464864047140) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 7748479264659274694668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 7305793440084505690132) (lf 13355835527)) (node (lf 130304812884139) (lf 1117015863829921888) (lf 882806687940509752) (lf 130304812884139)) (node (lf 102157552558725185994768402) (lf 1008901980485484590) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657386792662171752) (lf 1044956066809110620) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 882806686598234148) (lf 5570207763)) (node (lf 101717107859607) (lf 8855401004873196158992) (lf 9002920943954426413126) (lf 101717107859607)) (node (lf 5973401685) (lf 131949717749812) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077785) (lf 14764703752) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127537679366701088780) (lf 1116985077504344104) (lf 8707745999584586399782) (lf 85837127537679366701088780)) (node (lf 35738221977629) (lf 1117009263874179100) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 122605478772744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 765688905285795852) (lf 2105473) (lf 2105473))) (node (node (lf 127005875314855) (lf 107214598537270) (lf 127556905664586) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 8855446054063609479208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 12819251250) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 8560181039900245147660) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624270987) (lf 3285391) (lf 8117513229723985657876) (lf 13624270987)) (node (lf 131403384938639) (lf 6420223621556246741008) (lf 7748515319844572790844) (lf 131403384938639)) (node (lf 51132995625029) (lf 1008901982364893230) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 9932275720) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 1080953530431176720) (lf 990899676335603748) (lf 46732801187861)) (node (lf 35737953542185) (lf 1008898681950502940) (lf 8707908148962381332554) (lf 35737953542185)) (node (lf 121510733439131) (lf 954865383906115642) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 891813885987192840) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564833) (lf 1116987276527599660) (lf 8117414162626811232298) (lf 1564833)) (node (lf 532543) (lf 7600833269868454576168) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 115461539381256) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 9002758782482003574796) (lf 17248821441) (lf 17248821441))) (node (node (lf 57727112241161) (lf 927848738507571264) (lf 6936804531906789441586) (lf 57727112241161)) (node (lf 1663051) (lf 963864884029063212) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1564760) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 8707908114877520871436) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 103364025614356) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 1080977173353726030) (lf 891810588660383794) (lf 90068884532267569981440010)) (node (lf 6241689613) (lf 7896134299634698403884) (lf 6241689613) (lf 6241689613)) (node (lf 8389500973) (lf 1004413780731969604) (lf 8389500973) (lf 8389500973))) (node (node (lf 94567664820356) (lf 3539321) (lf 846770192460890148) (lf 94567664820356)) (node (lf 31339638579237) (lf 783705503489703952) (lf 8707854098070271393852) (lf 31339638579237)) (node (lf 121510330785941) (lf 963875879145439284) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434528969722038816768052) (lf 115454224138248) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 113260637044764) (lf 1062970465587003428) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 95665833492508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 954876379022393422) (lf 6510321749) (lf 6510321749)) (node (lf 68726792364093) (lf 1062958370958917640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329809) (lf 107214866432052) (lf 127555697705016) (lf 12953329809)) (node (lf 1153027620231119008) (lf 92367298658344) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 7748434228663000907788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 24741897609229) (lf 1117010366271782998) (lf 9003001997752602951730) (lf 24741897609229)) (node (lf 16175079631) (lf 981879285088993324) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 990902975072010314) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 89619861889040) (lf 828760191729549348) (lf 1187857)) (node (lf 64325524299797) (lf 9150404794865009737744) (lf 8707809066472044118084) (lf 64325524299797)) (node (lf 48934106587159) (lf 116556554731572) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 93464394285064) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 92369915904040) (lf 6936777503711955402790) (lf 6107389979)) (node (lf 1548349) (lf 1116994970222805020) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 9150593984532266614870) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 1098999263142838280) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414891845003001860) (lf 13087244340) (lf 120959433146436) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7896161319033439420456) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 103360468844580) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7305793435686459179020) (lf 3260709) (lf 3260709)))) (node (node (node (lf 891803995751956615) (lf 3408225) (lf 8560172037099036901396) (lf 891803995751956615)) (node (lf 129754989961386) (lf 1117024662070427760) (lf 7453376419664914595896) (lf 129754989961386)) (node (lf 133605092925651) (lf 7822257252446690033710) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107241) (lf 76968229961736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 864780748316999696) (lf 1098979471933243428) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 981863891926204432) (lf 1062958370959065158) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 9150449851752004452406) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 828760191729549320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736230924) (lf 783720904101576748) (lf 990883183661350950) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 117656066375708) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 105014769303560) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 846753699786424332) (lf 8658067521) (lf 8658067521))) (node (node (lf 127005875298439) (lf 927848738104918074) (lf 127557442535506) (lf 127005875298439)) (node (lf 7047159879) (lf 1080956277868068904) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803301) (lf 12819333180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408175) (lf 909804096448970764) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7453250302387237781643) (lf 3457393) (lf 1098959680724205588) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 7084306408210998558736) (lf 8707746011679214305340) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 927841584031383604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 882786895388639240) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 89619862355984) (lf 909835981346619428) (lf 83418980840616371454885892)) (node (lf 11511308765289750364200) (lf 783720896249823260) (lf 1098993765584666706) (lf 11511308765289750364200)) (node (lf 120410684874907) (lf 927847084676726848) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 882808885621522440) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564827) (lf 819750800632234030) (lf 101167015591986) (lf 1564827)) (node (lf 1581247) (lf 8855211866882985787432) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 120952655151112) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8707628891700623392780) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999369) (lf 981890282822516800) (lf 7748461271151486107698) (lf 57728185999369)) (node (lf 50033081278475) (lf 1116987273641361452) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846266603) (lf 14967079004) (lf 16846266603) (lf 16846266603)) (node (lf 3211577) (lf 801722100888141844) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597579) (lf 3539273) (lf 115458653700116) (lf 1597579)) (node (lf 102815948431499) (lf 113262784905294) (lf 7748542335944778924082) (lf 102815948431499)) (node (lf 1495254456089526284) (lf 927836089560449068) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1080994218402152620) (lf 1062957271447494724) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3154239495) (lf 3391869) (lf 11945787428) (lf 3154239495)) (node (lf 64325524299827) (lf 837748699420852240) (lf 7453376426261984362564) (lf 64325524299827)) (node (lf 134705007206597) (lf 1116998268757737524) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 129749620129800) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101165808402580) (lf 119857706909724) (lf 6936741474914936373286) (lf 101165808402580)) (node (lf 103916399583387) (lf 113254932578332) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 1117005965608026190) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672121417788) (lf 990902974870536200) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 113262784528436) (lf 108864268189756) (lf 303139)) (node (lf 614467) (lf 8855256902879259574312) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9932890132) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 7305739392490930634764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 8707691946493453205524) (lf 13221666949)) (node (lf 59926403964941) (lf 1008926176385433690) (lf 7305757431078695960632) (lf 59926403964941)) (node (lf 16107962574) (lf 9150666019036560490540) (lf 16107962574) (lf 16107962574)) (node (lf 16040943791) (lf 115455096979538) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784712) (lf 131952334995523) (lf 909824986230177828) (lf 1224996691971784712)) (node (lf 1499191) (lf 9150449830861283524624) (lf 1062957271447437380) (lf 1499191)) (node (lf 118211661586583) (lf 117656066375732) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 11945787400) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 878307491728326696) (lf 8560118003799113007142) (lf 14698111115)) (node (lf 68723839311931) (lf 963875879145439260) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 1008926171620704346) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 666609713080860684) (lf 2056439) (lf 2056439))) (node (node (lf 56628003282983) (lf 963877534855512118) (lf 115462009143366) (lf 56628003282983)) (node (lf 56630687883271) (lf 954855488301465640) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 6376063012) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 8117450174931155845132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 8560181044298291658772) (lf 2885787659)) (node (lf 129754989961356) (lf 756683904920027152) (lf 9002956965054864048184) (lf 129754989961356)) (node (lf 8929188018558074372242) (lf 864786794288775214) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177961) (lf 76971719622664) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 954852740864573456) (lf 990895278289027108) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1116971880747565072) (lf 8707908146763358076998) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 9150548930943806783542) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 909824986230177800) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 221207) (lf 864785697394393132) (lf 103365502009386) (lf 221207)) (node (lf 68723570745373) (lf 1117015860944044060) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 105015708942344) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 945832893064970252) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322021408760414342) (lf 1008908582051905594) (lf 15838576728) (lf 8486322021408760414342)) (node (lf 5973254153) (lf 7895990184446622285868) (lf 5973254153) (lf 5973254153)) (node (lf 1117024664621465828) (lf 14966882372) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 8117513225325939146764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 15944059559941) (lf 3424627) (lf 765703198936973348) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 8043537100045640073232) (lf 8560181066288524214332) (lf 92484965266054652776169490)) (node (lf 64327403610181) (lf 1080963973643681844) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 1044916484389896200) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 94568939094044) (lf 1098987168514752548) (lf 116558232961156)) (node (lf 12416639145) (lf 927836086473162780) (lf 1098999263142838360) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 954868682440998976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 990895278289027080) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564815) (lf 954870335063883822) (lf 115460666966066) (lf 1564815)) (node (lf 1581121) (lf 7822203205952626606120) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 129749620613128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 103363488743436) (lf 3326211) (lf 3326211))) (node (node (lf 128105521160359) (lf 1008913531800387648) (lf 7231970451485188653106) (lf 128105521160359)) (node (lf 129206509461643) (lf 8855256905078282829868) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 16376127604) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 891794094777729044) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p35606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe29aec54326b94dee0d5937aa6d30dec9b4544f807a4cba9a3c1a7268d4cae01f932aa89b165c350427583b2077c2da8274a89714542908cc319921504a06544981b603fa3d5c7ab02cd1e66429879901e9511e2b786a08f8322443e05445821e0482423c85f108d1fc644887f0a8874cf414054418c761992a1fc193072950f62ce83b4a8770654093426f8e9a09bc0c1543980aa16ec1e75437815e02ac012543586f61afc08682daa86714dc3b1854ca0db408c8d381451f11414e829846b090611fc8285053a0da11dc2399052a0db41b424592b2a8630df4053934ca85f061c19e942d82620542a15c5950bc950a60c4886102a21e9e40987a6a84f064408f45518a6e1542a12c4db09a22f02a11c5b10bc9508631b86350afd507e1bd810d05ad507642c888f9122223aa0dc5b10bc13f7620584191fb9506682c92c108da4ae2a0bc3a9074612b2a0ad1bd205211d48ec5413832a048a69ec50f0a3634f2a08c3a70c0a15fa198c3790661503e0b48173023d50360ca8556a81717c402f8561042621ac3e7c8050f9d502606d8460a80f16e42da874ca80b08641974281834a0a02a01c2471ea1117e1d480db08bd50061d4845e8f13214c3c453ff821a0b72410c1a70b62076a3eac8210fa94ff604d8266a7f715840e2878110d50cce1bc8332a7f3181403a822ea7ef1d44346871c84ef0df413b53f584e64b56321863f0afd4af60d1805f04294a8696a92bd07b64a8296ac3e107aa4b521cbc76f072d4fce6668cc3279a33427edcfdb27e63efc2058feca7e73f6c9f984091f854fce2078fdb9fb63f6420a8fb8a7e31cfc39a86f4a7df1d4c38e53ed821e131a9f5c411081a4b0a9f4c16902e604829f3c1a300c608529f2c16902e6049a9f1c0cf006a0ae423b877b26bd4f864298798a7bf166c350479b900a1e6a9eec415082e39929edc56d0ade1c3a9ecc5650ace1c3a991c5bb26454f5e0778150a7ab136c2a653d386ee1dbc0cd8392a7a31dbc0cd8394a79f18b41ba809b04c94f363a986ff0c1e144438f86512797227c4508872a79318b43088650a78f1d5c1c253c58a6e1d7c2a753c3832e0e529e0c58d0be2068c02f937304264efe3e387b2a77b1f7c3ca53bb8dc61bac3a653b9890603d29dbc06304254ed62958c288fbf22643ef53b3a76616442c692c8a76743cc2c490f4825342940f39128824b04940b58128858f0dcc163538b86de4e2a9d8c3a5009e02cc1e74289804a044414482daa75f01ac20153ad915a1f52805cff503ce402a9d5c5370a9e053c9d4c857274f22843cf53a58326025e08781268127024c005809683bb069c0ee53a380d61012991c1a726454e861bb876905fa0e5a9cfc601080a100400e87050afd4e761bb8396a737165c37485e0a733058405e5397826613a29cac62d0ca54e4e31681bd04cd4e460358406a71f14dc0c7938b0a9e4e36407885d90be21729c5c18f07114e261b981bd0c5a099c0b182c8a70f00ec99f8024a70b04340c982fb024d4e0e381813706294e061bc870b0c6a1d329bfc54106f21c343a643b3807e0eca9bec19b072d4dee34180e5051d4de60538197018d4dde2c381b68f0f064409346f78f6a226c3c346f38dee1cdc37953758e26122434c5373833e00cc12281b8a6e3067c15a823503714dbe0c98122a6db0c7c0c1536b856a1c5638a8698a6d31b2408c82daa6cf033c07a5365803e002c1d953638d021c34148536188ee033c07b535f8b220ae40dc535d8d920464263535b874219ac0678452a6b303dc9abc7b70f2f21bc3cb477b8f6e1dec3cb80f4a6ab059c42588a10f554d4e36f86e50e994d4601e83b2a69f05b40b582770e8a0b729a6c63b04ed4d2e36e87ed115a222a9a4c06901194d061d39340a68f16c40ff82cf00a2077a9a2c11d2687046c0c153418c0a01d4202533f81ae03540c1533d8fbe2264440533b874616741d95339874610ac1d9856508094cde1be8274a66b15143228434a4bb06ac92e47bfa36e103c8d847818f021efa410c8ad10e1205644c88208ee71dcc40a532b87464caa3e3c8990f8d4cce20791b690db043c0c148398ef620e23bbc77710d94cc68e7840f23c51f8e3bd87e28f7b226c3de532f8b324cb61d183b2a657167c25283b484e30df413847c991121f223c7c85b0c4f21e43c746238c4e15943114111822a0444012532982160424012439586ee0e52993c09b017d4c9630b8085083d4c8e02a81de870f0dbc1c346a981b20a3a351c6a90ace1a8a5cccb9905e20b8c1778ba097332e6466b82e517612e6617382f317314c867b8824522d54c7e7a890b3047e424298ec2451f1d497606c8679051d494e0868126a497494c92e84192495494e209840d24a547be93382b521a13c4e1e983e107ba3c4a0dac19f036942de0d3856f050e078214ac295216e47ba7c9cf931eae0a8c7da50b7a63a439414b9206852b42dc1558295054e432a98cd31905560a9c85a531d85320abc85c531ba1460a8c8bc51efa3de42de98d829f056a42da98dd0d7053647f298cd0a1056a466a8f7d0cd23de0a8c9235317809a01440c15315807a0ed2989c03b01fd41be234847920dd3cfe9899315005200b479f5315a62639a40198e54a62700ac01880351cad4c4611e824321214c3e9878fe9082e4bf2987c419082a3f92986c18f0709) (ReplayFast.packedGroup 6 0x4cda327c6550e4e193a9f9cb95199a172c66887530c1e195443d887310fa2174413887f10222cac6668cd10c1e1d4c19b85290e3e1be4395870127e6323c0a094a3193e0d845fb80870842107c1d583ef196a140c2958cc90312153aa51c187293952860c48b2aa93f215c42d949b90fe21dca4d549d8ec20e1aa4dc71f0e561942a4cc791101d525e0539336a92b1d8c1c35493a8a24ea40a95491814e51daa2ec76328b9523e086830aa91b0434091548b813a109aa44c8770ca5521e0a993a90a9d5216408887ca90706642ab546d810e184c125544b814e031a9ffccd116564ffc5958cd12896327c3ab818728d951c609986ff0896139aa36c33728da0e1aa25d471289552062a7947f90ba21eaa3ec79310a151ee414878aa8f3029c10c94778c764cdaa3ac645266d51c65958cd128e2327c9ff8337030e0b846688757070a51b6407885d28da153c6645471965633441c594710a0e14842ab8cc8a8e718cc1335471a8da33241c590af215a13642698cb5197a043c74490ad07be048425090a4a8df215c43f93a710aa1fe419b8361191e04c4380831702a61c7c10680790c120962a0ad053282951b67448b9500b22abc856843d07c60f7c85890a50b3217a2a35c599075d51a605f94050ca5519e31387a2a8cb4f2c38f54638e3e518643f8856a8bf07bc858439786ee0e5aa2ec38727734ee4407545b8f9e1ebaa2cd199231a10647be54578efa1eb2a2ac5950bc1512e0c9939ca833020c3078753030a502e05e8651280b1e4c43e540390de15829ffc50728954ff637f8898a7eb027405f53eb8eaa14842a653e390ee19429eac63b04e54f26072868305214f1e004801501fd4f0643f8722a77321742a753b78e3a162438f426f86fa09ba9d5c03b01194e7e0d1940a85130dec14453978b36187213ac1a704e94e3e1bd93fea6fb0df49fa537783124eaa9bad05328314dc601593b8a6d71d6c9ea535f8ea64f229a7c58926e94c362c8936a916b0dbc9c748b388264faa458c243280522be1ba93fc915b0df4a0248ab86de4f1a450c19f27c5227e12293c0913717cc9db48998a724e5a448c16f269d22263b5937c910700d49af48798b224dc242fc19f26ed214e1d3939e84ff069413f41b1833e06c21c4c36f071109961ba82648423068c10842158346085210bc1a3042d084e0d1821287f30e7c1fc484f83164c9a2a7c5370a9d0b261b982c8838b06840e2426786ea099a162c37305890c4e1b88312836f067c0db41b3833e06ca0dcc19f03710a0e0d2828290270dbc986438586de0e121c1c36f07050e061b7838088a30e8422843c1873a0f02226c3a10899113e1d0844e89d314e427444278a7a109a272c53909c91e1640987849023204c40848039026200a3fac8130fe91f7640987dc8fa7204c3e947c590261f123c9c8130f25059e42f81668f4b217c3d2482790be209a418c85f1061201642f884e8f23217c3c84007900a001a3ddc8050f751f9e40287e68efb214c3be483b90a620ea3bfc8790efd21de43c8876905f21e4417481d90f220723ecc8790fb119c644886709083224442047eb91221faa422c8911089206e448881a90ff228444f484b9142212a41fc8a1107d209645088248ff722843fd47d191421f42432c8ad10c91e0e4568782909322b44244843915a210a414c8ad10511fe645687f88fdb22b43f6486f90de220a411c88910451fde44d87f68f6322643d8477191321dc241ac89910691cce458873290d722d43994869915e1cca433c8b30e65219645587328ce321fc338456190ce1582431c8650ac11ec643185608f5f21ac2b047ad90d215820b3c7af02cd1ea63d681668f0b1ec40b347838f52059a025c78300951dfe3c2804a800f1dfc003477d8efa001a3bcc779000d1dd63ba80068ee31dc4003479f831214dc2a7885711421e7c0988151113e1c0438e8855115a1fe41528314a8a700fc25083b486230dc4188431586e20c5218bc371062d139e29c84e6897714ec25d44258a7a1092214c53d0851114e1d084528a9b14dc2a645498a6e15222a5c5370a9541be240906ea87b0e8ca1e5433831e50ca1cbc19b072d503629f940ca62b0e8c98a53ed8a864fb2a08c1a9282150261d49408a8a306349e2538b8ec64e2a9f3c5f327cd4ebe1d393aea7230e9c9c853738b1a4dca9b1c1ab26c54e0e1b89382a7470e9c9d143b387460eca9a8c3a326a14d361be934c84e70df413944358a8a10d2114c1a9045108b60d4822c845706a411544fd8a8213f21d8c3a307610ed61d183b4875f0e8c1d74403874e100a200c3a708011aa60d586a885b30dec16c42dd86f60b7216fc37b05bd116e1d4845a866b0de419a432f86f20cba196c3790659077e0d381de83b7069c0ed41e1834e0782117c1a9045d0a2e0d5828a851f06ac14744638752118a22ec3a908b907660d381d8879b0e941e644cb8a86132a264c5430991131e2a184c685af0dec16b42db86f60b6a149c1ab05250a360d5828c852306ac1484231835208c21e7c3a5079d0f2e1d283ca878f0e941e343c9874a0f22202c3a70809101e1d3840688c30ea423044c38a86130a262c54309890e461bb839087270ddc1c9438f86ee0e3a2abc53f0aad14162a085048a03150428044ff8a8213fa281c5410a0550e61d29438a86b0c04a1a53f98352)) (q (ReplayFast.packedGroup 6 0x4e6609887012732054a9f1c85b0e564f8aa95c03b26911e7e290879eaa53086c99b5527900a2002a92c1c704ee05ec16e550d837a0b948924b2b86c22caaa81c21928eb02cca3a412d81d604b2a7bc3792a1953be2db83cca9db4ca409354a98f1e53e2666c84b10ad33261c38c9f82a631463d2880e97ef027405e4b2ba9e608641ca816902da53ba444c741293504be4448bf7087a33240978cab193e063c595888917ee10f4664812f18a232ae3b693c297ef2cac66694ed193e1d844448bf7087232ac315950329ee52a2a76cbf7025e4f42a50c20d19a304c4a764bf7999252846668cc916562fdc628cc9f0a3e53dca2e4bf791122cac3af851f0a9e215c42d887f10ee065c097839519a21ce430786510e5618ac316871f195631441a5835f01522fdaa91c10f099153b61a594ec85a70b4c14747a98c4e1ea2a90c84b1055547e2e5805928d154763ab835529c1546e7c48f8108123e12a8cc3f12a2f20a42135515881a46eaa89c6c10e9954461f8950f8c66109aa86c7070662542e33e874caa131db41ca55078c660992a82c80f10ba1542a81c60f19a15406a808417082246c2a80d1b7081a4732647c70b06652abe307809b0c5a502a444cc8f16562abc4448ccd086e32ac557809d025e4f4464f8b2b0106061405e8627101a3344992c357264922260419501111214a46685501825e4f44a7b8c9e911304bc9e88c9f0ec20614a5c91a702c2154c44454f786ae3342647cb2b1992147c5578083030a53dc64794f7025e53fe3b6943ea9fb206c1f554fb830a53d4a5ec34b2979323e64f87630a9e216c31394f918a218ec0c287630a9e216c31394f918a2517405e8353067a02645fbcbf72936323aa7cc09b017953de5958cc9155e3334668851f28a2216c43b862710ae4e9c3af80830c1e061412480bd0ca20d7c1a58099013618a45fb8c8f29363142a7ac5210eaa153aa79c2190e6a1ce41998175293553c642d88770c4e21549d6809b0c5a4e5445781ef017d53bea4d8741066553b63808316a9d717ec115486d8a8621b2a74c75729cf0e1ca72c71f29c721fc40454e183160214a5c54df841e0c5aa6ec83110cd536e42284baa9b31dbc4d654d78132058432a54d5831e5172a69c03d076153460dd8204a99f09c413b863f045d53260cd8556a9830584a5c54938f1e1542a45d3ad0f1551e638183f109d132f605084289113528c40787a5030e020c0a98507281906be2909478825f334459581af1112332465e8bf706da04bc66693ff8eda26b24d8c70d0a0926b60c993fe825f0cdc29086110eaa06244d889ad0a9e215c42d93a7104a21fc43b871f0e461cac3268585010e1084097803702ad04b60968150a8f3062404094512926216c0b08627017932f6444948b199a5304a64836728f232f462854cd8c3615fa661c08b0112009265ec43b19562cac6688cc90a4206243aa854f10aa20a431980a1084e10a41f783f10772330c65e870d0282532e282850308aa14d2a64c1af0eda065c9ff54c1a91633345958cd111123324290875503120cdc55794c1193e0d9c041854f297e215c4308c51274e204431d81571156526c07482e1298f05b40bd811ea98b0ee4a61c6b7020e12eaa60c5210eaa062419b8361191e153ca5ec1310a42062442b93a70106054aa45cb2b19a22224a458cc8a96b0644063549f821a0b6aa45c5210eaa062419b860f293e153aa01c62b291526be04e842907b6194a444c1af280626bc444836c9367159c14749afa8061dac5958cd10a7e06bc19b89b3135e52d464f83670eae061c21e8aaf010652f4a5fc09b297152f6628863b293605b431d949b015605ec0ba821904e6072ca5e86190c3615fc383826f0cfa0cd2a5ec63b04e651040ff811f04b252ee01d808ea9730e1ca4c80bca96b06bc444c37706062222a01ccd116560cdc66687530c1e500c39c876f193e0db41b394b718a2086499b80b3296952de31694a8a937086499b5403999a33443078753165614a419b94032936327aa5accab0c5652a6a5194a7a90a1942a37c60f0ea614a409986ff07e21c7ca5484e8a80706bc0cd93ff86064e729f9c8490f391eae9d387aaa7331c7c65ac7a711511bf60a986fba8ce02f20d7ccb5199206bc64f818f19a20cdc28e945c883f04dc27443bd82da0eee0bd8120825f1d540c485210a9e215c43f8825274e215441480870c2e4e64210815302ae107c391872b0dfa1bfc37d8161025a04bc2458697110220543d8877107f20ef421441af99a206bc55783bb16554e663aa851d0c2e2e56a31854e877732d4664818d0eaa0cdc290854f10ae216c9d3862704920204a534249a732054a0d7d3f3087632ac5958cb5199214749f9876d27fe1d545ca8337136226b40c4854f10aa215ca378829274e1f44412887f17ee06bc043861702a6092438f8421083e1c8c0b085f30e561bec1d584290d2e0eeca014cb5996a3342a59c5b103b952c62ce83ae996b2e549f9843d155e10dc655809d1656016419b8529030a020c05c878d0c4e4e9c412880d02a604ac09981311986323c3868cb517ee0d8464f93258eae0e1a65ac617264a10841f783ab0a0614ac65a54af8b760f32a56c1330a2a52ae37f84e8a9532014453549ba9462024a4d880ca9270624a4954a7a8de2fdaa52c1410e1a140a32ac317041a) (ReplayFast.packedGroup 6 0x4c0c06780270cd64c048878fe7033e091415c965d1106114c3db84e110de4d3c29992faacbb0ae4b04d639107941e683c907b200a39fc7a4960909620f3482f84b320e558268399609079a0f6482f565b8be206d49df92bcac1319ac224935d2cb64dcc3d9883508a2034cb04565b854658261479036a6171124b0483cd09624d74b2f965d2cb64c2ab2fd65b1fe15976067965b223659743bdc77b26e55976150828f2471596e067866b08a220f43cd80f5054a0ae414790c6ac1358247e790fb25be4b84b2cc2451141582606784b307b23ce479d8e9d1cc619ac0cf824508a258244415657821e1312b2ac46d08d641eaabec6c92af9594e2b2856308560f2c3f1c01308091f2e01c81b8861f00d418780cd042a1f2c3e387e30f660a0c2ad81b8aca300ec07f8e0d80360252702ce0d05363812b27c7bd0f6959362759408ac971d741c2963f0db55926129964786f20ddc1b45645830e3322b21c0cd0ef51e8644787a08cdf034c3378452ac83166c35355e58b365792b1fc811112d58f63ae8388ac77182412b56398f3603d2b1bc799110958d60098090ac67003400d808eac471654b11563180360a2ab17cd5703ce356238ac4770cd61c52b16c37906f65502b15c37906fa3782a05c60f281558a66ab81bb040158662ba828c9b8f09140da4d579b8e58646ab5627807200bc6a8562584be09542fd8230ac47197c2ef56218be6516c9f3561f80fa1dc26b1c56d0c49355e6ab8d631b8d58762b6861cac2f15d430e56078bf24e8aae7c5750d41573633b80db093a5002724c37906ee0d9a718c37b06ee5732305c60b0f6138ae00a81e09ac7358c6fc4de180d208c26b1cde11ac6581c1e98d669bc30f6cb038de09c4b181403a82309b7758242284d79805a0a8c42f4d579b8e581cb0b85810b32167c2ce837d06f6158c0ed81e303c20de42b280130462159c00a82931aae00241d88dbb1c920f6c7124d579b0235f46b38d791aa2355c6ae85f1073a168c0cf82390cda0a8c3d887b3036536eeb038dbb1ace0f5c6bc4dbbac0e11940f183d91b75380e2f887b09b7738ac6dd8e031c6200b433682a30d9e1a5cae7885eac3305f40b7837b06fa5864410561b8ada1012b0cc1ff024d585e0be816f2c2b0ecc0905613819e19ac228560d8b0a0a94b0656118dee06d2b07c53d0142059a9abc0cd05424d5ab06c66d2bed582e3d987b90ee24f8403e80f6ac1320ec3dc560786f60df4b02c5bb00aa0782b01c035055a4d5ab00c599076557fe009808eabfb095c04a55fb8b32514aafcc42b26814e462759390abef1b3c2418696abeb167c24f9314abe717e430e55f18b324c52af7c7dd10d557861bc837d2bc153ae1bc837d29d557b619e8c90abd70c2437a55e9aba206daaf3c5970d49579633b86a6abc72c7458d833f165957860348228a6af03d49ab885eabbf00d4aea55dd8e7a1d1c37a55db8b5e0f32aecc66f01a61142aebc73d0e8e1bc2aeac77b036d574e0dc95d18d2e573e43787b6ab9b571418555cb82fa05bc09355c98cee5022ae3c17d02de0482ae2c73d0e8e1bb2ae1c62d0ca157061a888aaab7f0dc43808864ab7b1d84a5cc18b297156ee0d481a704e556e63b285dd0cc9542e340950aab6f1acc13d82e7058956d6380871eaa530094a1b9528836300d40d855b3810606140a955b18b3e4d42ad7c195021e155c39b84c8ab5b1ac426b86d6ab5356a464155ab8bf61872a87c0a12a1d56a6599835d19d553d639b87450cc9518628586ff0eaa0624a7a835d28c1569e0c9838eab4b1bdc0db55a382821c3428055a18ece1bc2acfc0a3014a0092a4cd4990711567609887010629566e36382deab3306345fb5597831a1542acac6b7020e0b22ac5c3052b15564e2908152ab2314a49cc558f8a422efaac6c1f12161562e3b4939ca7330d2c9cc55899d82465c0fa90a0aa930d2caa4538780d206a49c3558780d20252ac0d57f2b02560c36a95859f16091485855839efa09148505581a3d21b548cc4d3b9a7630dc2868b0c9a77142c2908b049a63137c2698d310a1634eaabfd0ad23be09147c3557d8232132aabdc6ff17294c7685a931d23d94bb635886daa55b3f6c45992ad08324bb206fc0e301be060aabcd2e91fd2103495f55778c26183c62155758a3a147c2848b5caae7115426155718c1e4c02987d30f257555be28e851f0a2e2d42ab6c00900260252ab5c7570dfe1444a7342d3a16e0b4aab4c2371b61559e8518f7f046e457aa9ac1072a695596aa08294a92b063ca4a441f8e06107a55bc2e3156d4f3e0c593cf0ec24eb44038388a7c714a43078753031253d49f18b948bd306143a98083155d179e2f385630bd109260c287910f4a0922ab0c0832ac1558e04e9561830a557ea7a878f8f1e02f2aaec0af03a609daaadc0fb01fa00923d4c7a90179556622a84c6aaaf01140e255378c8a54daaaac76f0aad554e301822eaaa30624a7a554f8dfe1c7aaa6d52d02a1552e1518ed4aa93183c9cc55478a3a14a45af55458e7e4d8c16d482f905e216aaa1c27b2705550606c828aaa7f04642645461a8c21c72a9ec7f510d52e563aa8b94aa7750dc13b553987520e9c27f5537816609daa9ac6b7058d54ce093812501fa4ca2a6dd4db105954c638086ff19e1549617c939d0e6e1ce4a92552f996a054aa96c7a51001))) (q (q (ReplayFast.packedGroup 6 0x33c2c4823f0346017c431821304c23a647d38451107a20e43f380070ac20a040e182bf03c23a127d3c4b109663e9a431c56d0bd60e843e687c910761df4431845109620efc7d34d4f9a9e400680082a3054a39a2800ce7105723a2a6a7c6050bf215d42b6866b07420a44147830d06f2353c7348e9f1d0e033c15881a300be3da474687cd059620ec3be8e8508a201242588fa7879a3a4a6a7c6050c0217f42fc856d0bd6067c15c8591055e353c7408e6d1ce609147b482cb0f8e1f2473587b310c606d42d281e31f4e39fa7dad2bd061a0a427d3d3bb0bc93e6e32f861d0ada17dc2fa93bb2c453dbe2d783ca9b7709046dd40f79ede03da7bcd35926e53dbe22988350f293d861e68e789e9720ec3f24f47863208ba792c03f1cdd3af615b814526c13ab611b88a09cab17ec12786249b770acc0a29359037135e62fc84048f7b0fcc1d747758ada07722e1c605080d0fce01e803f0b3e16741d68599038a002c1f9847708da47821f9c3f32caa41ca1f9c3f31d0611ac73e43f38aca0fcc2e18e550aca1dd423590668eeb10141ed846b085641722e1c41320fa11ac83a43f39e9611ac7a341c5804e0034005800920f207142e18f410ace15942c085630eea41f480383f307b641821f9c1f50cd60f342588d7920723ab41f987b320d220d43de84069af307d433580d31b7635e21f9c1f5033e19ac1d08ead0f661edc41a886f089a0fcc3d885a5201a3af4157828f059640fa75ec6970d9e41d2756c1b5048208dc825901113670c6414847758ace15942c085630eea26cc1ed8fff2ca6104c80049b39366104c72ad06b080a10ac1ed9062936726cc20983db0892416c1e6935d051d26ce33581f5048a06d43d98835080e138422684b1079a217e1ed901a8eeb15942c087750f66217c0fa8dc690bf104c800840508560f6c7ff47758aca158c1d088350eea40247fb866b034a034c337845109c212c420383cd20023ffc03080470ee11dd641a85650eea40ec337841309c2101c83547758b0215943ba82a310be0f6c817485faca6104c81847758cd609140fa81b50f6e21bc34b86cf0eea40d23dec4e108991dd641a866f0826138420390668b87159c2b283a11d0239a47418e550cd6170c9b987b30f6e1f1c41a886f261a39d43ba8e710cde138420384131cf51dd6148830d06323da473645c3833e159c2c082a3056a0abc7388e751ce60a3c14882cb061a0c647358e6d0b4a17c4a2d8f68838b159c2b285810ac6009c006800b0012033c0e2866b0eea170c74f8e570e2a3a3c3de883d106a1f3c440885f054a3a2c148830d06323da4743485f8cd657dc74c47bd88a61384203878188263a522e1c66b019e0e843c08e650b86114c27084071cba138c2998e608b870ae40cf883d107220d43dd888110be220c34c86970b8618342b047818572067c3c0883d0f361eec9b0808711051e063c0866b019e114425883cd1e2e12cc7974781857219ac06793730f661edc41a886f08a657dc9a784e10a663caa3bac66b019e159c2b285810ac61dd43c087bd057207d40db87b30f7220d49f0845326e24d842708147080e14cc97e888588264b9a3dec66b019e15942c0856307421ef44d981a5054a22149f0883b26e24d847b0804700fa1df24d9c565082642fc202842b07b642f2442c8850cd657dc9b38795106a3ab23dec66b019e432415287bd110a3c923dec0cf27c24dc488847818b02158c3de878103c607dc0f789b321aa3d4c84649b38cd6033c2b385650b02158c38a89b31d7a0a427aac83b0f993af60f781f707b63af238ac2b70e2a051444293e126c13af67aa87cd1076114422984b109c20f342038ebc9eab3dbc16595888f03158c2c087bd0cd6033c2b385651eaa0adc158828f05221e0441e845108a612c427083cd080e0f6c75ed0fd082643da3c0c30d057e1f3c3c08ebd1ede0b2c86a90cd1ed20c6484a4f6f861a42347b49087063241fa7b4c5f1047e4af27b0c45109620f3487c4f55819e58dc2c087bd0cd6033c2b28f25abee5824756c66b019e114c27084072222104c88147bd819e0ae40fa95d48f2f0f6c96b47758cd6033c1d087971d5a1ef40fa81b70f661ee43db883527c221bc229937126c21a6427085150ee91ef679287bc9ea70b2c0ef47bd8cd6033c41e87bd08a13c961d0866b1d5a033c3cd93711ec13af62d295569d5b0ae415b82b1051e0a447b38f571eaa0afc16583191e9a3d3c0d085a503de01142f893fa8f2f1e5c1528e6785723d4a3cbc79703ea3d423cbc66b019e03d43ca8797106a1edc228885f0f7b12c41e683db1eb51dd62998fe4838b159c2c08027001a1dd47b48e6703ea07149ab8f9a838b033c7b481f52c063e9c7f995d503ea0acc14782911f6a0afc16583191ede3de42d2804504720714b2781b48eeb033c2b38581004e00341d08ead223a3cf40cf81f52c0649a475e923b1e4a0acc1478291253a0afc165831922b645d42d2804500be07143de87749e4b575488e4ebd83ea009c9ab4ead8ace15942c08027001a002cb2e8ea11d5a033c75093730f724f8407b81471e6e104c0418f25154a14d421c84049d5b091415082b31dd63c14b2f82911d5a0c3418c81e92cb63af2b2fc2ad051e0b2c77a565d88260f8c1ed92eb2ca64b62985c2cb051d41e62b38563004e003400490792616) (ReplayFast.packedGroup 6 0x17026e3c0331b8d40fe152903e813f067c04f4ebd80623af2a9fc3752c1d54460509510a8f304dca3c5471831653e20d7c35f035d51760c6945c8a1f143ca38536b8a6e4daa9c9c3752725125624a95e4aa371db49ce5361822a4d820e0c10d0381541e1a5959ca64b061c9925501832a025a44dc1a31135220e0cf8882a7130bb4359938890271d8c40954e7893a572219fd4e7067e27a419e892e867f0cfc1ab890ea9cf274450394c18696244aa57c4eb080d524ea678228a9134cfc07f547f8d9254faa2dc5ab0b5a1d321dfc4db077d514635982c6a88701a40329336a87b153c4178428a7f715c42b485dea77b014c1e453838bea16542bf53738b660f2a9b3c04f03054d860e682dca6b307dcac65063a6b20a8c1509062a6b340bc15c921ca0f741ec91c82b9206d41ee15182a120f54d5e95382a324114d260f39315ac22016a986d407262e077a942c17902ee49cea858290a0eb135483a526da4da10542059284a4db49cc207926ca57b0ce419e8b26a53b09ec15e49af8c560274407880d0f2220c443b89af017d49a604d878f28a122d63b188b4a47702743158428a2eb066caaa515b80e613cc20350d580d208ba2c2c7690b09195609581750ca943260999078a12b06240a850798312054a83ac75b25d90a063368280a0d712ccaec506980d209349d55067976e13545dc50618cf24c2a825c51516a540fe066866d2886583281cc19f11064efc44d501181b203fa2e2c59f262917060fa81b68ab315642ae85c10b8a57a2803c25126913ed60c080929f4f15d42b386249ec301a41164f478812377a792c2cb05193aee2ce93509c07068c2c18e029d7314246a04eb78f4e21aa34ac7130d290a0e00d80fe81a7034c1414eb58bf608ba213c831084d20e604e818d292602fa337c39f0cde034c41c4eb1807e50f2337c4e30cdd3ab633c8e8181b20a423e5c5930f9520e641c87789cf7507436e4d638ac6358a73ac59d28a539ce18683669ce319e41484e6d8a7e15042984e6b8142541a734ccc90a9d06060c081710b3a35569a880c69a9f227c1c44d4b8ebe5144664d47f0ca526ce3b08382913f52244064863831e1d8c37f850b06a257043f3d4e30e391f3e004856326591ebe2fc84008ee314a404181850ea60d5ca608cc88d6b1c340a083328d5f094c04946318eae1bfca7345ebaa02546a2c2c193060e4e72101c1a70405158602a94ae877f14dc28c868b26d6085ea0e86da83871d9437a41c185fe0b72082c0cd0cda0a9407a93bd0505012e0258e8880fb1614afb404b9daa1ef403e8f2500960ae423280270ef5012e76a8f2511420414013807d1daa16443de84651e4a36ec15c804b07e6002c11981c10b221ee431287e71e8e3c0a0e0c4650f310416013807d1daa1ef4792804b07e6002c4508233048a08dc2c884651b760ae433587990f721f94082862505061f9c186822e820b3b647748e551d6103462d88f5280fb00fc03e404b807e012c03ec0cf1cdd012e3de8ed501a215d42f5866b08ca00fc013800d00120e840258e691cf6067c2c88061020a1ecc03e9001056a0abc148828f1cea39cc1868319059639b47358237257a06d4b1087cd03821df2082c56d0bd60e8441a87b10ee2114425883bf1ec101f69b981b91d0208dc2fd8e6c80971ef476a856d0cd61194013804b054a01f4b04810480fb3b543de804b054a1194013877b1daa228411b8ed30bf63aba025c2170386164415c804b00fa15b42f5866b08ca0fcc01383a1107a221c3d784510d2e1b342b085a3077e582c44181b7046e078c2f28f390bf63ae22b0c0090ada12c41e68f170bf63ab475a4217804e070c23282b92c71070e025807d01a215b42f5866b08ca0fcc01f8027001a0e8474f8e951d1617ec0308e87020a20f441d879b0f9e001c2b087ad03863a3415880f4838715d42f58291051e0c34165821703863a122b0c5851d3a35446aa8f9b02490416232800908a23e9c74c407d833e068c74f85fb1d0d012e068804b033e1e02025c5890bd619ac1d0804b00fa1ec2025c04b004e162438a8575001a1ecc04f8e871d1626cc747409f848a220a03ec02701a215b4335846500120e8441a845109620f3403e8771077e3a4c15c877a80fb018474a82b900fa3de2025c0270b121c542f5866b08ca0e840d1823f013e012c3d8409f847e017c0d180270b1215d42f5866b08ca003400487b31106027c745404b80be068c3e392bd0096084a068c5750bd619ac232803f004e003400485f90c0a15840688e691d3e3a1c0678589047e068c02f809f90c63ed2025c3a1106a1dc42298451020a027c0e183bf27061fec02540d18ac209e4004800d004e00fc1f984651a9e18142fc85eb0cd60e840cf85910d6a1f9c06780d10f661edc6a68d4b1d0239b43e387b110de0914986889f257a1a6434b86310e021d4435788690eff1fec18a4561807e158435a80d3019e39c235ac4650b2200240068027007e0fcc6a7866b0bf218143f387b710de1a5c34c8751033e17ac1d087b30f6220d42b6845308a214e425886ff079a3aec35a8eb509663ada35ac6b5033e017c44f877106ea18c4082809f03860efc3bf87329d773aec78b805f077e1dc23f3d373037208dc75d456180120034013803f07e611946a786050bf215b42f5866b074239a474f8e871d16)) (q (ReplayFast.packedGroup 6 0x5b3e04396ceae870db419853778a3e4ddaba0c43d16e920be1dc882f0aa15cfe2d585e2905f20bc65e573d8c6e18e43a29703021e549426494212e77005c1e55739877652d2b9bc10d05fe1e1ab80c1950c6e18e439c87452a46155cb5fd6bf2e015cd60c3834f07095cce0d38200adb31464b6c571f830e0d5c455963f2e3d5cc62b785750c8d5cbe0a88cb5996a4fda606cc0d17cf2be419e8be6ae5b0b6c16c811503b95caeb618afaae4b1d043a282872e4a0b7a22bc457098d5b8629396e0ad1f1d44b47572982161e1ab47c1892d1d5ab630796acae4f04c41a193d6ae4b05cc19a57238bfe3d82b47c35d0a421a34b47854cae43541c1a581312a995c7e3a8868b0db55c76008801f01295c6e1ae8afcae33066cac557178b8e5c42b8ad5250afd5c4e26384c3022e0f2aa92c3a9074a130a448c1ab07521a0c2bf42f985f254940e3889092d3259c4b4857eae230bacb07570f821a0c043c3570d85e22d9ab85c2b722255c2615290c298635c2461d84d318615c2626f84d71859308661084d7099e309a610cc2109ba30c2878d0fb07aa43c2214c09d08515c1e2e385cd16ed5c160d481a72c055c0e22b93eca8fb0fc444c947d01715c063a283c707964fb4a228015092e03fab7fc4d70772020c7e556fd8612070ab7dc0831f795be626b8428ade71d54b7955eb8e721d14af556f78d161c72b4fc10f2d3d5bbe346875b2ddd4ee628e8351277222aab5cc18f069e5ae2b7ac69301de123ab11c6b32c1e09ecb11888b02b61fb4a2856f38a3a1522b78c68f0d1a2efab32c6b30eb65992b77c5492d1f216442b888f10fe1b6c39493f68a975a3c2a556ed88363ef2b75c06d04595ba6a3c9521aa425442b73d51117e15b960508429820e10a2b71c6ff02665b8638e96df996a0542b6ec693025d41f6349907cadb7148c349872288530ee435b8428adb30d44b2e56d79ec208b403680c6adab1a343458becaa7b1c04a9e56d38a460eac21056d185c21bd2446c88d0db55b3e1ac87510d1a185c2948155196a1c8ab66c75b0aa15b2e00d801501695b2608c82dead8f104c79756c5a0c63ffc1ed8e82a85350a42a7507ba7521532831d07b20c6565488d568fa75241e2741ce832d1d565615282b9218d54f61b986b72a7a5652773ce9d05463b9aa6dc1690a0110a6a6d8428ad8714841ab965cad8305cc16f56bf80120f2ab5ec50309fa04eca0056b98a3e5ae2b5dc7632d734ee4409488d90fe2232b5bc75f0aa1418e83d90049fff418c7ff568b82c610a2950d2a12d15439e1f083db21cd5696a678182a783569402d524b81c2060a7d2c3d725493e869e088089f3b492c7d28f9d08163e82b5acb09069e2fd2790cf391e42104c73156b3828204e42305661acc206d216ec11905b93f0e7f78fc307a63f42b30d6610f654d2e9a59594ad630c1cb2a5231a0e60a8491856af830e0d5c45556ad87564afab55c84b10115aa61e88f16ad4f04cca97954ead4b4b5c7978f1707a23c3296bd2d7254a0f6495f52d787aa0f7c96b500185f6077a741d0011d060a8477541578b0a2c2a0aac15502b2055ab51c03503695a8629b8eb72aa95a7e1db84c8ad3b0bec14654398a4255449d481568f3f1d543cf53b1a8724ec4138569b879602bc1385699ad220154322937295672acc1738aa0ad2f01440ef567f8b2e59fa87fcb9f05c62e4a7ffd0ff1ffe0a9485e56958a5645d2883d3c905bd43ce8798f67081a441ab49c75b2c45445e0a08334a20b441488390f30812445ab48c05503b959e60289678ad1f4004750568d870a58fc36e42178d1a085c2a8568b9e5a3c4c78454cf82ea533c138568982820daab43c31b05215a1613d9450ad071ce43a286f4ad031d4434686daacd74d1c0c15635801258d2600d66b18020b8c609567f8de2179a841c2a5210559f618183070bcd59ee0049674acf30b3c0ef567780760482b39d6732cee3a441e88e92acef0f641ef90e6acb7063cb2d567580ce0252a7ed4fd105943de873840b21ed59ce74c90ed07aa43e2b36d66d16dd59c644588970fda2044164815b0709533e18f8071299d59be18f822eacdb0ee45b8566b85ce0bc45fd56698c1e2fe2b33c18f2c4559960c49622acc7063c26f965aacc31f1c44d565f82f6031ab2ed433271a204ab2dc7632a0a204ab2ac1972739593e322844498532fb4614868d184d58e606f8462ac6f1ce43a286ecac47137cb10ce7b0aa158460e381c0ac1f1acc36e5105a20a43bc20790e8a20b102c20a9104ac1b50742a8560b8c1e2deab01c0a704e157de42d88770c9957a620692ee980b3014606c35106723032602cc05068a30527acd5e921d2104c7ac55e98832102c7ae41a580c20692978c6930d1e310a964c16902ea031a7f9d2c925e210347f955d581ba0a3aae4cb770c2e2f5aacecbb306be2ba277dc40b1df50a060668280ab272dec570835716d94d262b3856305963d4c00a82928cdf00b49a441a5834a19ba7bcc0331ef11dee019877a861f0a74187558d873e5882a94d5bb2a514e7e11f939e851315ec14445598072156234ac5890d2936ee0198dba877f1d441df47158b121c52abdc50b2af50b4e02882d2aaaf56148f455558312564aa5bc761296d52fe0c594be8f3f0d143cf53838b564e0a942c0e1250949a60c69268a193143486445c18b0e) (q (ReplayFast.packedGroup 6 0x371ab48c6c12e050b7636482dca6eb16ecb484799819e1e627cdc5951f354dce8cb918d07a6463a990c5b52d314c7e2189372a5cf195cbe74fb3a5763f9420692e69ee75eec36986d523d53d5e11e8fb29e9f4c7cbf49321046e3e32123c5ab0b32178a11fd7df08fe1204814423d847e091c11e82431e9d08fe11f8f5704723dca11fc245047d41c69ba9053090211a483846218b2a188283fc1730a013d367a6823b20fd121e2439029090a4062243c489090e46f2bf9cd0109ae3432bf8cb4d09ba2d7abf7c5b503b552063af94810ca15fb6a919758abef1d7cafb854eafd73e1c72c83df1f015b5e0c880c7014e5b5abf4d31f04724c8284bd7e923d108fe11f8247212d5fa676981f521655f9eb2f87868c8f16cc2188646ae730644b9c513fa27e5272a82c18f03122ba2a2bd197231a0f84760513fa90a5412869c46d08fa4be27b5c241046a3daa845c04928ad421699494269d5707c47514ea583220482742c59123d907b60f78ea51d3a3a140f68e8c9d4b3a940f981e51d553a967528ef283df07bc0fb81eb03e2422a0f7d13f210a07bc869513f83ea079c89f57e58b6a0772752c1e91d495f8e8b2823923bd5f868f0848b20415f7e8de91b509064062a2fd1311da25f6c7445131a262517c840513183ea079c89857dd9da207cc7444e0d801a3832bedc1f503d23a8a8a3c66b0d313a9e8a38f011d1e07a47535147a28e43840f79086a28f079c0fa9146afb33b4c757ce8904723ababebcecd225a079c85657d5a38246d41ea8eccafa7135c26e8a20afa3470476683db23b95f3e2d597cd8b2a178a337c0450cdd5f2e76690ad03ea47728b8c33d22e15d66bac84d709be2f02072c68301c95f262c681b68b17162c9d954a3a31a463c1ea8ec0a6234c44a5157c7a5423c4e78997c59da20f7c8dc5169a2d242c2789c3e31e263b128b4d169047247a2be1d161047242928b1d0a70472458a988d31122d608d485954a3a2be46ac11c90a2913f1d8444f94a2a2e304c4b224fb39f6645c411b90e2af83003c00e809499935adc2e38cc8af7f171c32957138e8a16ccb89976ea12b04cc2869094af7b1d841c455058ec219429c5d50527155eee8c991dd0da24782bdcce631f820f547e7538d831e1d8c2a8938d29295b7ea42949c9a831c0409896df0e3d33c66788cd1062e1c0c6a057b7aab214c2bc6c7452f193e861a88fa12e695c563f5929cac1b5c0cb8a42178eb6085a83ac75b09aa583483a548787aa3ef203bc17302f601dc994477f8efe5142929c19505fe494a975c74b0e9217fc118954700da060a957c3710d660b9c13d886b0fea200c956d45102bf057c18a4feb831a521a7edcfeb08264baa459cfdb255a22cc20d8417255d109e213880ea90f020c28f94869f4314a47d057b5ac7e5a02bd9c1a904a95ec6560835d154121a613d88690ff6541aa50c7f929411dfe3bf87eeaf5f183cada434386860d145a256878eba5a1abd6c35d2aa949c693a9270a5db1a343a8818b05e25704b1f92ecaf5717d430e57a999420b9c66c57a7831e1542bd2c3331d015e8e28f95b2af4321fc38c53b9831e1d8c9dc56b98ec65ae2bcfd467017158863ad86b109aa588255fc10d287503960728460956f0d9c12b4ab3956e2acc55f4ab7956e0bc41758a9c956f2adc097579d821a5d4ab33c6b305d6599abcdc75528795e66346868f15955e5e0c69692accf1d74b335795af2a0d441ab8a62af2b29ac1a78ab0af2757fc1e55791878a015abc7c3d525b15e362189522ad1b061cb464ab58d622ad2b46c34f2d195e2e06d84a6af13003c00e808eaf0f3f2c1ed8fe6abff0024aff40d38cda034abbdc27b2e415a1e3a88d0ea4971d2c3a4874505be060cb43874b0e920374925554780e25dea75cceb92a8d5e163ae838499d32d04674834b1a1d551eaa38d449d73551c75c57838c1e2e52a9ec53b2a795e0633c828ead1b1d74b46577f814a015aba9c0512ea548c6918910ea41b4b04151920ca4eb49d41ee83e31ded49d693a83df1e015df61ae8d12a4e34a3c93883e11df95dee2ff8230aedf16cc1e3565f82d6597a08ac0a5022a015a969c5632edd34265a2850d1a114af696992fb07b63caa19cc339069e0d4459c4b35a57a33cc59a835d19195d3633c974caeef06a412c57758ebe4ddabaad7552eee2942baac4df2ee933f6baa84d719f95de626b977514621374aad8d20aeef134c51c577589ae28cabb9cd0d2ee3134c6815439831250e2bb7c5650c8d5db63ab8d4499e304cc0988cf0aed71ac463d414d830e0d3cb9a8c5102995da61a7835116c55d9e0c3834f193e5cd2bb2cb0f06ae314a58bc34f06a22c5aba9c74b0e821d2439c9752aec70cd41b357618bfa101296ed2c526120f4c96e5745815210faad2c06700ca060a136c74b0e9209ac13695a4a6db1d2c3a497452dd64db2bafc009001602d2baec0e106360a2a027c04f07955a2e35883b92d1612eabadc0db26255d665e884d317895d5e0388182ad7f1ce43a295232d7e155a67ec4cf19f95d5668184dd19f15afe2d996beaea7501c0f056f9813a5be2ba8c68f19415d3e14882dead1f137cb474311aa5a0c42ba6c89109595d2e346868b16415d261b68332ae8f1b4497f572f835206ac4fb911713a1555637f851502665cba83dc52120f65552ba2c5ff0455) (ReplayFast.packedGroup 6 0x3d72549c507025e2a4c5858ac90b32514c741985515752b569e883770a7e0e5c0cd934715aa0c7c134818295ab16c40ff863b20024cda562cac506320c74139933728b607fc0578f52958b542c9398f25051a006c13982cd045e180c3a641378eda26b409b43bbaa160a3218bc3d11d8d04de31d839703360c5c59591750a7e0ddc09b8599075e4cb4295800b001a050cb3591750b32514c0cd83ba957742b41ec90a6862f159410e916c826f1db431d8397033610dcb309175308e14fc1bb8137268e16c418b8533157640040c14abb8b624d1c27784f5098a1d349dd82d12846159c3654317872e4d1c5959175033614fc1bb852b062e086c13481830286035c06f84ac862f16c41bb933722da02bc9ec831183be0b443a641378c7610dcc2193d116560e5cb3091750a0e197c21e826f066e4d341398099041a614c68a85670bae0c442958317026e33146488ab1195a2cb4099947914d34fccad94137826e29a45548aa3153e51e4a938cd0826f2c9458d8b1f0dfe04da534c185010633745c28c8b190a016437f947c862f0c5c346953114d22b245a48b5b026e2cda534cad5158a2aec53494792a4e33c218bcb3915922b5c55e8ac70e0604cc18b4b3996722d745a58703026f04dc18bd4792a4e0c5a564c18501062b2415c86fb02a92b267ac8f66862345d428383112dba2b241d58ced025e2cb426e96fa99db5b7456496f100b23492564cab12f322b7a188c311154a5e645644311862232dc6438b2119bb04c4668952d2b650c4617d828d06221a3466d8ced169e09ec0418e672a990c465a88cef19ba04c413d83112b653496b3982a32d3a616268ac63b086e610c1cb981b060e45d49e8876d0a6610f431d827330a608349a6817b165610dcb3085070cbe09bc19b853f06ee17942b7945b0b5a13b42648d151a4a414c740967321ee04bcc098adf05460164c2c50f789ba5f52692cb511a4a2b2c69596ff1a2d3456b6e974b025e2b246768d151a462d3caa683b901060ae487b8fd0ae971a34ba58caf154a5bfc651581b8eda2cac1cb91750a7e0ddc295830730361792ae9c5912ba561667718edd07a23b6aaa6c1850262553466849a1934228ac52e868f136d2686b6e8a290d1a2682b35d66b2699615e00980ab03be4d32b6ec68b2db9610e9a098430809615615c82a32025614e1268092b0a314a42888b24b09f04ccad9584da3ca47342098f88b09719fc33d874cb0931b043a6867f0995611e1cb863b0a7e1db41bb8673308e1ba4a26584786ee1db429f863b0ce60e5ca20859b27be1a9c37091750e9a14ac2fb98490e1d610e0559336ae33124ca585001815e4002b30cf6f0b5e013c02a934ca99316c40ef516d84e64cdc02681ff0b62611417e81de84df1db41379441086e45b42b285990b2e46f48f694c9308614ac200840b23a545b63b689ad0eda09bca2093d1072e18ec29f8377060e61142f2917504e615b42b7945b308614ac190870e84df4f441cb863b04c214fc3b683770cbe10dc21e984704e64cdc026817502f602ac6bc984b22da09bc33986a12e32077c2b6966130932cac31246738cea19cc3a6426f833614fc17e82d10d4219d413756618a7e0ddc2b794070d4e5a549ed516db09647ac8e9916d2cc246f4c248253081a3e3ab30d0b50b0e3aec1d98ed51f1e3cfc0fa82372cc1612e2cd861b3095611e21e843727a2093c9a098470b36612e2ce91d3237a612620680931f1d611e72a93d0b08b07fca115843872e1db4a20946b308660fe8f0983f2379610e37486a2b08347b420c91bcb07f0f7c76a54c98eda5322c1ec18506be02040a9583b831660e61aa8386a8e70284a3958378b2a177a9c5c18f271560d635d86b90afd50163b0884f280a4e52c19ccab049a5242328c62b0ca152660c59498b0630cdc9e8419983321dbc9ce582f86024e3ac16c6bd0dd95266a4c80beac231afcb0843fd87fa10d2c15c3072a0160a63968652b04f007420358258d7a1322c11c62d0136547ac10d7c51d9a47741f091b4b03f47848f3847923795f16be283e307ba3b12bb7c3c72ede60762db874cb00f601c2f356f1ade2604ac0dd3db28b560668f0829f23015e3e960978f1e61602626b9808b02f158413b86452edd60563b38556b02704bc5de869317b160462e38b92b01f062c1c354dd8e02537465e580d83161d844d783868fab18b413387d52f7f1d64bdf40f98c66543c07c8266abdf14f41ba86332bde099ac04c62b0eb2171c329887510f62114c04580ba93202f2c04c8312d15601e10085b10bbd5f8638094dcafbf171c36e423f847e5f84bef573b8ae65ceac02c4d725d9600e2b7804e890f121cc00d1b723ce122c81157ff8ac615b430f57fda36e0f8476757fb830a0d7c04096a68eff00fc1d842c78c0210020acc15b02b21dfa0afc80b100e1fc43fc815f058d5fe6767840f1d915fde3a087350cc933263ac8cc8a20f0464a3f935d26ea441abfac7350e7e1bb2a53c10d05bd4c0e735950f01f320c43ed40f38ec2529c1c1400181f200040794e698ebe062473452d9a6060f6c96c57cf828e052c80b4ce98b3a18725d1cae917660d2c5d14b35966a33a2b81c5cb0c9d5a668dc8f8b081a473a38ac0310e290b4e06e82d28b1718242c556878eb65a1a22bc6c108ad32f63198cbc8b8300b42e04dc78b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x20d40ac922b30bb48a41eb921488b3124c22c8407244507160e2800d07611dee15c877a838b6184c2f985d01d2182403c946b075e4fcc1d881c524520f8c915585fb0ca617cc2e84130836618c903946b07c64892c32d85d083648bc1f1946b24696186c2f841308366184c31922908ee4fcc9195863a442481c9175861b0be104c20d848308da6184c31920727e6489ac31d3f3246d61869f9922cb0bf159c1d7585d8826106c1f9520789d611821f9c3af076215947728edf00160fcca578ee0a0570a8c15a82b9205540ee81d82a10566481a81dd04d053640eac17c6bf305d5f7e35884d72fbd616e18195a6a94314a49cc98550c121e74a508256b0ab04c41a58152ad4f1454b5354e58ed25392b4ec5652d3949d693a92a0abc7578c19c83431665611e2ca865f0c39544e3748200a81715bc2b385e48a87150ca894dbb8ea6502a2adc5670c390e5624f815d8b3e0ed207bc36b072903060678dbb0566156c07b40bb8176057406058298eb2202c406888f10ee60a436e562389be1d7cb11447d88fa11ec8145843907e215ab22c75702661454b225827813a56f2c0dc54f199a13a2999c40b26655ffe1b093d0afd71db41c857cf854a42d2a2ad7ff28a95ebe3a997ae8497021c30b824aaeaf1db4b2a42658c520992b72c5630ade1a9aabbc34501e14dbe114806d2ead44960f281e71d813aae755912488b713b422d52af8ada15d4148972c8bb717240fd45d58baa176c2bf52ad8af215ac3124f778e7e132a7b3cf67046a3dda845c5730ad6177a82cccfb2eed342e549921105424162683d577187e185c6a345e18ae215a42f04d018ae615ac2f04cfb8af215ac30e49fd8aee15a430e47e98ac60f323d8c56d0aca177a338d47f26ea0b72325c37d0ed618ec3a645ed85e20d4434682bc8b0716642d785e4865350843324315805a016a189c42b08090b16086837b0e9a0b7c1949284857718ccb724149af9e3d040a48f7e83d3197c31141a18342422a0b2c03b0129057e067847702b319ac229413b8b3a57ca09ac441026e110a081c03d011d039e09d80e681e30b9c13d86b30e021d4434692ad0fd2222c44e929d05765a0436c871d0e3611f42c181030ffa541c18a8313026a08e42e68035036a1ee49f080f082071a34380875104f60b9c956889d0e36182438e85070d66222c36c85830b7e1fa494e968108fa0aec074815f02b222ac15f86cd0fe20b14a28953503d21694080816502064abc314864b0bda137cbf598130ce20c0c9b74671833e00d467d8d0b13fa3404c0d873727da55642248d070ce214543d8879501e1606e3048664b027065409057ebafd645d41859412afd72f3c5d6974b8eda19920acc2e704f60562956c7ed0ff24ab2b8ac27b2a0e03bcb8a87fcadff026c3d4469d8d3a1a6c2bf56f186fa190c3a656d58b5e0f1ab5dc0832a5d4efe09f93bead3b15d4353564d80de1012a97d52f0e39590e2cb85deac2f1c74a719784aaa7538c1c3554d8e6e4fb20d8c1b1006a590aa98c2eb2e3d54b629a95a2aa4f05043868330a9cb0c1c1c854cd8dc21d32a3ed63f0db14fce2cf83aea77f04ec012502da00240b29dad3b508fe11ec2358e1d09d638629dace1b08e6121471f84eb1c8d414e8298e1aa62f53941c2517db04e15fa8b6c0832c8943de0ba8504936305044d847058e0a1c242bf50f1807e0ed2360c5ad0d8215fa873c03d00d6023a829c47b1c3940b66d484831c8d400623d84891b4d3ff63dd85c09ebb14f429c80630be60fe2748c7673059399e25090108b830ae42e04d2588fe12147234d15892e5022678c4972c99113629c853b0cd61132677c46b1c35113e29c853b019e113a676c6bd27d93316277846108ba1b04a914c8b8a420d5ca2e4c858ece503207cc0a101f130de0c796ba983f166cb0b93de97e30dec35f874c85931aac3a282c9037609da5aec61929992d6e2fd86248b8701d42e14b4b8876029c9a68ac580aa2b1259cc5d70ba215fa56ad31703c104de3b689ad026d2a4e56a82b9054640b2137ca9321ce43c209bc63b0eda04dca208437072e4f440cd853f06ee09bc595824f04e64cdc0ba80af158a0bec98681df27b65a54a5897c6958b16ec1e54abba77e06e2137c39705f609ba549ce9d1d220f4c749426f8eda04dca20863b1ac610dc1cb93d104de56ec0cd853f06ee615c549934d04e605ec057804f1caa15a42ce8ac528be2c94aad8abb25412c961838396958b066c0904a9383be59e40578183266e0c7c75a48998d8a132209bc63b072e0ddc29f93d1026e066c32f843d012622647a78a9315924eec3b689ad15892b261909552958b0ddc29f819b072e18ec9e8865f087a04dc04988991e9e2a4c21b957f0eda2b14b30826f2b7629a4117830d063e0c84b35945b015e17942b4859915921194aad8f3f164a0f4480c810522f52c968be810520352b567fe82a521752b26abf8abb2afe59cc0d6812f09ba5fac0438b209577604cb7884dd17152a4e05580712cd529a62b685650bc9226644c93d1026e0daa44cc3770eda14fc31d839727a204dc5629175087a024c21b96610a0e197cc23826f066e2b549a6827301324d0419093bb15262aec5fc8a8915f22facb6a852b17e21bfc1f8813314d2226255dc5070d1e1a349da8b0d152a307c61b8ac901060fc42cc945330aa) (ReplayFast.packedGroup 6 0x42ba0b8d87d19ba18242b485770c4a27f4595863b026e05c419b824f0a9651dc49881752a7224420b8c76d0c762cac1be857b003215dc2b895092fd605a40b681712a724d3438783108a970614a92865513d6275c4f0957b0a96277409595388cab549432a8a13143e1c04c3046558262020c0c283a70a962954294988f0e023f643ce83f10ff228fc32a95388a97020c0c283a3074a0e9c1d4851f1fd63f647ef8fbf1f9a152c3ad875507e212cc2348a5d149228ec51586bd2ae53376c3e93ff13f924464928909122224840c6982c93eb27d428a8521147d27d6492850b124126f64de85270a4228924dec91b0a322492265c4cb0c766222265d52513de23641d383a90996274c4d889f907e26234c43893f87460e941d38fc71f720f447eb44cb9412132c46c952513de007c00883a70e0224540478185010614a41a5988f1fb21e741f887f90caa54e44fc44cb91b22824c42850706e254944f7809d0a7a0e941d383a90e022454041813106963374c47820d0f3a1e8c3fc88490f06189ca3c8101017227e432a82730a0a1cfc26589f5020e26f40e38059127d623e0419854b11b007c008808eadc303bc34996e0b11727e44cd835d21916226a928442b10f020c48a5885830a2452664c4df1991620e1a595b4aa4b19141d283a7016610d2979c57b0ad21a9a95dc6bd2a4911ce97992bb08e64bfac40c3a50752595ac3fc3a909b213742678a5119da28cac3ec3a3074e22cac3dd599291639aa99ac0b326690e4617e8390a7430bf435f82db02d64e82c3cc5630ade1744194587786025232c3ac60f29015c36b868b78a1e7310cb618b0a9eb33d6487955ed86ae578a19cd5e3067257b2c39c1930eda0bec9ce58718eda0d9ac37d86d17a213745dc586d89be13645de53d989f24f627fbcff7056a40ea7fbd86d20120a7c7fb586d853a0adc86557b7af6e14d2b64c59b2d9161ae0cb93a0b0d3137c6585689b09611829edd68906464f6ac33c4df05e2596aa7ed4fd1979619617d941e95cf3d3c4994ae595ce2bd4abb8ae4b0c706242869428b0c314840c48b94b0bf180c19082309a170eac1f34a939526342ac2ec5f50bee1d32b0ec5632c390d0e1a195a8b05b0d14abd5035a0ee400c1519034ad9b1cdc9ce56c9a5aa15fc2fd9336ac3f54dcbb0961eab9f1594ae7565995920e343a65623905232f2b0fd34104e5586e5d7933985e22e4a91cc36704bd48d6a9b9340978b136c2668bc4a45349342359254a00b401414e90c68b4715d42d152278152028c2025225975a0bac5ce522384be01a412b479988da1e62910c7670d7a1bd290cc0a704ed1ef63de83b0a42f1af4263521585da31d28bfc69d305942fe0c696cca1270434b4b48b1916242cc1208f8ca0631b24b644f79a3120a848144d0b9a1643d23bdc19329191dd62e396228c17088438583348b4708749be445985fe58121f9c407058e1dd21d6c60109e2101a1cec42b15890c4e2eb9834858f170ca3a8402838b15bc2b385de822713c416340e783be20840269336800f10648bd841b01ce001c089877e800f001c8094113876612842cc923481cf039c00384130836044c1f981c509420f5c91741c587ae40d2089c3db01cf001c209841b01ce00c4817805f2431039e911903100bf12843bf4031aca610ac99680090016586c1e540078826001c00580e700624cb42cc921b2ca64892018c41b08260714003800b01ce0c4c232803101d24cb42cf81132ca6119402f9217217a3ffc367866b048a574a089c0312442044c85f4313a65a0eb424992152ca6487a073c77b062607140738493000e002c232819f048a0ae404f87b30f6e21bc1ce88a10c150e761ce85a307ae1164914477ba1860f64745460ba65e48aa22cc5890cd6182c8a34313838a039c24f923307b23baa0acc59f2659039e20d8ee508360c4a003c1c50826106c073856d08b2001c2499223245e3de491c9338800f45fc22c80070ef6011c0e28465083648bc861849f02b248ca3bdc007242e039c20d8413038a001c3bd96592c3d1dee2b2856d00be4cb400483cb08564882003c45901ce15942b681c50826106c003932d00120f6402f83cb0856488c24f922680bf486424f921c800f116406780e7038a119401884130cd61decb0f90bf217a181484981a300be001ab0fc5650ada4cb485f923980123b8621583ca800f0e8402384b3000e20f42284459838a106c07385651dca124c24f8ee100964cb2073c1c50836039c22c8ee509263b8222cc0e7038a1164249917e88b3106c2099223080a10ac22c4f7987b24862073c4130836039c911840508563b9422cd21906270f6491740e7838a119424f80e7265a012c22c84131ef25964913831324393de685f831321791166023845902b20f64861445987b248ca073c4130b3e166407392272472594c90e83d72465039e0e285990826106c0738459092648d491783d7075911662cc921f2456594cc2e43ada446594c90c40e7874607141d6856b01ce0094021859908ca104c0ac90bf2ca6617a0acc0cf074200c40cf82b9013e3de4b0f87b281cf07142cc859f0ac611940188413083611640739221243e42fc9128113a44e19ac12286cf0572574a073c015019203a420384e101ce044c1e6985f02b248cc91c83d72439617e86390c307ae42f20acc09f0f66)) (q (ReplayFast.packedGroup 6 0x5540c2979e91b30ad4159907691ab539405c4339abda0ce237dd5790df64aac2098fbc91a3161405c47859f661e1495584111f79233664286a0914b16141b3486ba3f20a8c931480186020a3a3d1c023002203fa37dc40b0df51e1620484171fad1e0e3aa907a8df710647eb454d87460e94bea454b8b2606d2287d1b50816472a284c73f0e6a1bc2265c10d060250ea25ac6092fd10e3e28496e88173282405c891484fb12d427341678a4206243aa84cd0a1e33342a640b9817227f413e8167087a23620b3c3a9074e09f405c89fd086e27bc0b389b113a603c44be80a10a52061404186fb311d09f605c89fd0c1214a41d383a913fe132c3aa81890876236404193990a9e274c42b89b1274e622a05cc0b9071e132c13e843b1405132e4ff81890eaa14a4078897d074e0ea44f7854f10aa215c41493a710fe5444a8789f91362274cc2a841331050e3e05c89ff03121d54294801f074600441d383a911b2023c459854f0a62215c4d893a7311e274a13ec0b913fe06243aa852901e225f41d183a5074e0ea4316860f278a57dc42b887f3106274c4d8853125b60f4c96140b981e225f41d383a901720d2c4e989b102ce27bc21b8a030bd210e446c416793f214a4078897d07e254849fe40b982ce280c078897d086e27bc0508529003e0e8c00883a5074e0ea421e88d9011e061404188b3127e0fc44fc89b10a56274c4f9988f07561e8c7db8fbd0c4e0f6405c416781e225f42f488d902ce10e44f7416781e225f4307862d0ea614a41d183a7075251bc4fc89b113a65ebc45388a5106221dc65e864d07a60f5c95f40f181e2059c4cd80f102ce24541d483a704fa26c44fc813314121bfc1c789ff0eaa0d740c496e113e61454a14946101d21a1ca0b438f81e210f4078816707520e9c13e89b113f22454504835d2a4a27bca378a0284fb03c40b3891514120d741b3827d01e2059c50483a3074a10f44fe8a030c1e4a0494883d124ed09f6078816713a6282448a879f13fd059e2bd802302ce2cac14880a7003215c413e838f03be580c13b8739278609349bc438f814e26b4c2d94b50e720934a4b417193ea152c4984167ae3a4de2078c4cb02e203c41c781668cab40ac81d45e18bde06821c7c655057e00642b8838f03be23f42c285e128bd0e3e18189090a0e24c41cb89250752064c9ce958b071e1cdc496833705ce5bbc26a93ed1239195615f865527fe23f232ac0190ae2078c0ef934d121204dc492816d2a120cdca8d82e102f6141c2c2892d0caa5bbc4984655874a0ea426a84c5123918be3ac862e82cf03c40b384ca8c5f027431585c928d10e6616881de85f30634a4041678af6008c1d283a9121a24240c9957d05f20beca8d891d11fa059c595829104f9059e49489310ad215dc1d283a91202187c0d6861121fa442c259911081ef3c1476c82a31d1d03c626581710caa2cac07b952501e2027450f89d70b0a059c4cf9577143503c632a8b2b01ee141c0788167830a141c2bd80230b0a0a440b3827d1396273c4c989b90ea21a34380834b2d7509f60c982fb021a5b3416d416780460e9c1d4812b026604c44ee89b90a0a0bec086954481e354940b38b2b003215c41d383a9057e0dcc078812b026604c44ee89eb13ae14142c286f90e6a1d044cb89e7135a50fc1ae87510d664fdc173868d03be228c44e8273111e219412786d90c5616fca2089e482cf0e941d4853b0a7a595c50640f1965606143c288610b0a059c080810704fa23542c288d106960e64078955113510e66aa88a5084fb0e941d484c513b5059e2bd85690d420dcc3c181670f3a1fcc400827d13d6265c1ae93d702a22764074941684fb09f44db8a5d05ce5a1213ec8a906e6549413083990e020d2cc2a8cd12a0e09ec13e899f025e1d443599883276e21ac317939e8f0b0dcc59581850f0a040408388d50b0a23344d189db2aee28e246ad881147523462c2810702024f4419b88cd1346276c0788a38919b0e941d484c49193268c3cf89da8cab03dc32a80832a4a258c04e8973030a15ec2b485770ae2558c4b4813712da230e3158dba8cab03dc00f8011011a02042b4857707460e9c7c28f810c4a102c7c644e3a8ce432207bc0f711da04dca9288dd0caa230c47c801111924f4419b88f10af6008c2b485770c22138c30f88e1119a03fc35380ef20f9195607b88ed27a20cdc1cb82e1026e23c4a9288dd1656230c46a88cd11f2138c47086932e2a0bec46844e38a5651bc47440f7918603dc47c8b2b11aa1e7c46640f78caa23c43b6801f0aee138c117947702da03da271c4e310ae230caa888f889c7230c464891107520e9c4d888e90266141c9d384e28cab19542c288f492230d6446646558ebe141c46181892a4a23742a7885d0c5614f41d283a90caa23541b8891110ce1acc35888d12afa2392488c70111f119564618b2b11920ea41d389b111d204cc3af85070312153c42b93a7119a141c1ac84e3810e41e2222ce7b0a9105c62658171088a61cc222876d287e23e42c288f5088a04dc476857b004615a41d383a9066e138c4d888e913ea230c466828f0d420624346955522320a8491b44e3866e234446a80f111991116a9291750889121e1d183a70752121c8e991e723b2138c51141718996007c008808f02e1152e52a850d14910c468c191e70546) (q (ReplayFast.packedGroup 6 0x20ca97868d1345218e51d843d146a51bc21c8a0c90a3242451d83370a0e218c519852b123a28bc46a8133141a0fc4a3793fd146a214421e87a72b662392431c0191212161405c818f14760cdc13c89a3132628bc4318299054a5704407891d0f4a4252431ca2f1476218ca1a82e3137d242651d8909123a006413c8a390af615a41d183a713461a841ae868d1f2649e420692889213247400c850729ca02e451d8279134623f4a1a89be91fb1d5c1ab83a7075209ec17189db2d5e26c44078809145e1e9443f86ff11520a9438e4481936214c200cd8810902006448e48a3a51611a493c40198032120429647ef899e288a2f6c3a5074e0ea497184b3259914b649885ed0a5a135c496452da9ca02e41a889088903120426b8481310200642968a3309b61d6c5108a330312141c1d383a9147614c44d889db2e420d2ca83870112a114b651d86cd07460e941d3852d11ca10f451a89fd0c1e4fec2e392c72bd23f0a296c8a301060e8c1d28fab07a23ea2240d88100320e9c29687ef14721204510852b147628bc45188d5141a0fc4a378fad146a020c21e88e491ab549421c8437130623942f48a3491470d744d14481890223f446a448188ca008c1d180110902228c07f904291eb597c09347ef921a14b400c87ef01e202e43b7819b127e53944c695092786295c2f488f4927f539452e490d803217b2451c02300220ea423289688a5b620400c893f12aa14b42f6c5ed121a228a4b4c48108d203fc822452d874e0ea44b48a2929ca02e419e852d13b125a61d383a9099a2944a7280b9067a14b44f049558a0e0e9c1d48a21147228cca7280b912aa0cf44ed852d936214b24aad4e501721d8c2408955145e258e099986292ab06241d383a91362276c098942889030e8c1d4846d090249ba49fd8810a0e0e9c1d487a3127e28cc51781891362276c51d87012a0e1d541a5972112a31fe4074889d282e1a1c38e493f8f460064269893e928b4aa4259929e921b10341d183a50752243249fc3a3074a0e9c1d48a3f1362278452a834b0bda228c206890da4de12cc93548fd86ae28ea451c3a507523eac2598fae90030d5c3b18189026650a42a780e910ae505c43f8687132d1fbe1ab834f136d1e8e27085308bdb0e941d383a924f612cc941438587e24ff200cd88112c624fc19b857b004615a400c87a314420e1451486a70bda0a3c18089728bdb25a44b682b913a50e16be980198af615a43f786cd00321a84a0b40198fde006426b891c8033258c01184a30fde15ec00c8571070a0dfc078938503c20a3c2f683031146274c865913b10022512451c57b12c6008c14780190ae20dfc07881e10fde1a3451d896d22462554400c1e71d7d17b62bd8023051e0e8c1d385ed0da6266a2f6c57b00460a3c8fe89d305ce26fa1c2c0e9066e141c05c82f10eba061c1c2880b101e1fac3d285ed1152264c52447ef866e141c1d383a911fa0b843f780e9100202e44518301125a243440787a5285e22a44f389b114892436b578a5c9147200405c80e905c20cdc28388a3123a061c48693a710120e02486c3a7075250bc45489db136228ba451c0b9066e141c1d383a9114654d448681870702203c3d2942f115226e44d889c2914702e419b85070fe61fb43d28807114622a44988757070522a60c3813302a120062bd80190ae20dfc18182fb060e03c44a881df0d52272c4c681bd22451fbe47e82e10af615a4a0b86a1100250d43f78307114702e44c98a2f1492270ca9a87ed100e5abc49047ef91fa505c343857b0ad21a84400943505c20cdc18380b9133e228c51d87ef2a69228e2838997114622a43f888112a6a5abc48e499f8a0e273c4cb88a910225abc48647ef8a0e1fbc3f6887f100e265c49881870701265e37f87570e39264e1d383a913620d9a400d4170af615a43508023100123f64b1857b00460e9c1d48993051e0a444d888fd14721afc4cb9877032a14c24cbc4a32b4214c247ec3a513ae23f44cb89dd133e27942068f9f055a3d0a4f2c3a5074e416c1569256933f0e8c1d29249055a413a4cbc3a3074e0ea42598997133e0e8c1d383a9055a3d14828840d20c9275e1d183a70752275c4f284b325ca3f8c20692b893cb0e8c1d283a7259e3f4c20692a693af0e8c1d283a713ae277415792571f3e103492449dd874a429a4ebc3a3074e0ea42598997055e267e8759101081a3d7a4cbc3a3074e0ea492d8fa3081a49324c9c963074a0ea44cf899712da128c4e982af1325274e1d283a9245a12cc90e499f92c628e4a1a89bf07460e9c2c280b905c6266e8f88f91081a47d24cbc3a5075225a44b682ad132747cc25991f692db0e941d490c1096642f24b4c3a5075240cc259902e92c725a44b1896c92fb1b4c7ce496db102268a4b1c57b0046258c14784d709a604bc4d483010d7e56824b1c3a7075225f44b184b312d9258e1d283a712c6484a4bec3a3074a0ea490584b3241125ce283810d024606440ca819311c22894a2e80b892d315ec011856911fa1a844b4828f060204924b4c57b0ad20e8c1d383a90d424aec4d189690966482c4b6cf97081a487a4b4c3a3074a0e9c909920912c710347ca493f88ca245601183a300220ea448a80ff20e1245623292f292235f8c856490182f21d3247ec4a30f450b6635f82d891f3163c2c492be91e3) (ReplayFast.packedGroup 6 0xc1c9d247218e461c94390492586c21c3c29586a692431d6cb07491d8c8a5d8248dc331065a180c7b0491980d652ea48ac6590cc219ca486d42520cd2426810847d204524164a6860f12a51f9e3bf812087071d5c3f3838291fb1d8ca4c48eda9765112472d677011d237698d91ac91a30044383870b16712326bbb836c91530a8cae9447988fe11ac95a446788f611e423392b8829305248364343ab520d0c1a58ca0913b06ac0d4870d066921a60c3818511ad2146bc497b2905f14d427f4145828a0d441a78b50828b32dc1ab8b208183051406048139f0a46c420c91d090031d846a747fd8b2a18723fbc9af2f790e9618283a48fdf1d94b5847ab8ec64e2a326c24d159115ee28d97268ae302041078f708ad34494755454d997a51ec427452d8fee1ed2254c75b0a91121e8f29333239911b67f98fdd2562104c7e243a9a4da4a1c93b8409252d0e9e7b58f4c8747063485f808529510dbe2e682ed2f2d09f631c8664847345748508239233105c61a882f1102503c6319882e81730bd4b614023869650b2008c0110a990066bd088568023620400c83a3075219342438c85124a004425384a90d0e03a44d48a5506ba03c4526802302e228fc05c87a5114e265c46840b982661d94454815101720614183965511d9008e3268019090e32140788a4d0022295449289a906ba0ea41d184a901d2129c343857b00460e9c4d884fd13c20a44a1a89c704f6541c3fe87eb253a0b8417293f10bba252a078c64d0032121c6428a5513520dbc492846d0a7615ec01183a7075214b43a980f1136213f44f082910df250d44e386b710d103c63268019090e32140088a550ea614b449289a906ba0ea41d184a70d0e0dbc236853b02e228fc09986ff27de229c44e880504fa2192008c0110046193400c8487190a289452a89bd01e1121e00c857b004615a400885710d4a03fc4d093e92a72121a326c4d308d914be28681890eaa5b8a236c01907460e9c1d4891d08da288425384a90d0e03a44d1852f146606243268a3b0a421d541ae96e3145e26c44ed8ead2e4250d413d89be8c9b11b45108571875200641d184a70af615a4350452f875200641d184a70af615a4466446d923a00642bd8569074e0ea4232846d146645d40ca8557017260543a78735030e28e427e8a3b0d3e28bc1ab85270d16434cb71446d88ca247401180110a3603c607f801907460ea4837905508da4ad200fc62b227d006600c801f002203c404744b786120e962ee820681e312dc2b8988101e20e94297843b14260ee41d18577a35e0f7c7634571b102134c078452fb10203c426985690ae214bc2f183a3074a5f1a297c4b731025d54c3f8a25061221443a28739024a128c37844b7803212dc21e988c896f620407883a5096e4fec4fe84d714ae297430787ab0aee0f4496f44b7b10203c400c801f074600441d284b70a5627f404784390c9a14bc5248a430772183c96b8f168c9b27f41d183a511ca1eac96b96a88a5f0e941d383f111ba0ee440044b7b10203c400c80790a0e007c00883a5074e023c48480b70b0a02e40c3852f144e12dc3b083b90c9a1fbc1f888dd10030f7c788464d874e0ea44d889d92a9228aa297d881099e03c651d80f1146624741d383a90a6226c446440f18a5e03c44c180b90032141c00f80110ede5c74047843d278628d44fe8a3b066e0d843a9860f0c5a276c2bb95b527961932297c01900f2141c4d1852f120a28e2297c8fd1466268c283857b00460e9c1d48a3b06a224344df9435052226c4517891d100214ba486c2e3186d23f64d180190a0e243451d89a30af6008c00f83a300220e9448e808f087a28d44fe970f0c1e0a3c4df92d711fa3ba2486ca39003201e42838905947624741a8868d05e21d741d383a9030e5d9cb0b812b02661be42828a2e91d30d5ca6a48e1a45211fc234925e90a30e941d3843f088e02a421a44b389460492240c309024900664708851096612c400c8279074e0ea4baa9435138e26a413d848113c12386269885086df0dbc1ba80f1131123561dc8cbc90c7097c12c8361046117b63b086528a5b18ac3168a132a4a262225bc8e10872282a259c851096e14b44fe83a3074a17b446a88dd0826218c2598fb691cb287c3078a1691bb0e8c1d283a70752251246ac419081623522f6c3a50bda1eac20683d11fa11eae1d183a507524adc25992a48aef0e8c1d283dd1f4914b62bb83a3074a0e9c21b843d11ba133c1dc88e10a5623a41f888d5253e10641ee85ed308e4b2a25bc851096e1eac4728919086e14b419b8921016e110ca9289311252241431693cc91cb21442bb83a3074a020c46a886309663edc20583dd1fa2611c7e7486387460e941d48fc907a23eea3d5c52b1212133c5158a0b2a4a10dc4bf85e9144d12de4288507074e0ea443189b10a5624240418185013a14ec1d283a9099e0ee44ec8a2b1f923644098988f096e1eaa431c0b710a2218c49083f111ca2352484c4cf1235239621183a3074a0e9c1dc929f088610641ee85ed0cbe4b2a431c3a3074a020c46a83f10772218c7db840b07ba3f4432f8fce91ab0e941d383a91f8e12cc7ea4863924229244318a4290a3620442848638bd21dc4078898690a3214448a8a2090a324244288a392eaa28ec3a883370a0e14ac48e8a2f0dfe04cc43188e5030a)))) (q (q (ReplayFast.packedGroup 6 0x134c51b49a3949e135c518490182ee24024c0c56713011e0e0c4878293431d4c557499f83160e222bdc1890af511e623d8478870b14441c245ed8c5a17b21b7c6b306dd0ce61bf833893370cdc7fb499386ae59124c7c7592fbd09b6136897692f306544bc498d89a60aea144c57d0511152e01c854a93171d8cbd343918ed20e4222dc67f08b52626b178db08ef70bec3bd498783165ef2325c53f0c951936034864c930b00441308151286d260e1a58d40930315bcba6497f89ae5a2a4bdc2e11ee525e6bc696be92ef17fc9b6495f85e25a32498c75d2e2d03c626980f09217068cac642898d860a22455c5dd2df91e3e3ae97108c3b51d49d845f38ad2420485081eb1d11142e2be856b0dd21a821d3cf71046a3d421c9c2ff12ed018e031823303524ab49884383872614841c14393923e142c49143838a2a28f21a4c7552d410cfe37c86ff0e025cba187c757301e4c944604063861e0cfc4b8806306ae23fa031c063067e0e0c184857d0ad62564350834923590e0eb998062867f0c3c03181a7040215f42b5833f136a24bc1a78349235a0c24350434983564c6a19fc75705c25ecc03c833f0692061c4558383134a2274a508994870706a412b81ab26361d5c3048fa086930cfc18489070afa15ac350897f12550cfe1a88357120d0c3e031834912be0c3c19f830907050cfe0d48257067e0e0e1a48999140e15f42b58a050d4225fa19fc56b0af2080c2ee861c861f0d24503891306ba2662031c34900c60c3c50389d129820d241c9893c861f018c1a481a7061e0cfc1c14393834e0e0e893897921450c3e0318953126624ecbd980790eae23ec0c394a085cb1e3c2a7406380c6254c4c289cd125e05440de8349140e069c893834f1369018e1a482e500c6244c1a8890680c705441a481a905ca0e0c4c28393037a22741ab835d12be27dc28a890b04aa22740d38063225e15ac2bc861d0a6210f4bc44063913a0c340d5856b034e06a48469139224245641d391530be6018c9f3830f0f8e40343d994530f96453a485c34906ae257c0d4963a874f00442be856b0af215cc8be439393760d5c4854383927a0d5c47d42e5869205441c182e5037a24c44994383835606a419786f9130a22744dd895b1382242c0c38515074d0b960d39087035644dc0d4911f065e1be44c2889d061a0d241c1893107260b94151913d22960c2c3748ea69263227449e894711f61d5c0c388aa874f59144bd94e88727241c00881a7035206ac19786f9113a0d242be856b0af215cc1c991490a5245141d389f70c3a14c48be914307e210dc4f643a7830e53a21c9c1a706920c3444e81ab03520cbc37c911f226e421cb1d838392be24cc4b288ff05d214540c39645070618c401982a30b222aec7b44349835606a41d3893130b6260c4998349065e1cd41c94349874e24c44c181511302616c49981bd0356069c4ae834912b209ec89b49818ad615e41d38cab1262187c4b78980925b06ac0d3892c930715ac2bc83a7195624c430f8982930b06ac0d381a9065e0cb439f96c0930706a4988498183524c444ad43a7b0b60e9a4bfc68d2359214609896e0874f21441d3497b8c1201e412e43a7a7a225ec0a8856b0af206a41d3861f262224cc4b888c712d61d540c694f12aa223fa1d3c76d074e0e4c499492d85fa0b621d3c3a7125925be0d581a730c90e9e1a48151035600740d381a9001e0cbc196808d0e7e05cc1d382df12de254c0de89cc92df05444bf835f037a242a1c9c1510afa06ac2b581a712e2064ca72839312de1a844ac82fb0d1a256c0de913b22960a6c847497f92660d7c47d497b94a625ec4d3835d124525ee496885112cd25e60f38ec2925b08cc00e800f011a24b21a4c97912b226541a489b492f325e41a2835b12b925e64b8834113d125de0d581a7283d25d6087982492e7069ca2f496da9c224ca4b4d7771265255e30f8f4e92ab1d5cc1d4951813a52623fbc18b0ec21fda4a5c2f50b922002481c8db0106245a00fc903122e24bc489860f0316007a481c083030a240c315809d304e36ec5034903943a1dc44f64427866e252c2138083030a240c50e8a0f2c8a27b24a5c8db11ee239ca3788c0920718ac04e9827017a27dca8c878a884f245c48f89130c5602741f8818b084e52720a8c1a9034e054413895bb013218a49ea97052f1233ec82c8f4f12d623fc463941912e1054648181512f81240e481815112ae06a47a7492d8352559a481d2ad02a324b44bd81a91206061c0a8898f0eae0d5c12a88ab00f2261444e94a112f122ae0d4825704aa182403c96a682a3263c481892d12ea0d9c0a8889d1309139e94c90df0546480a0a8c92d12f6061c455880910fe203c40287a510161fc44a88357034e04cc28a86ff12964fdc0a884e713160a94224982f19da25dca9a898092a324b44bd81a705e20b8c4c5982f12ed252e28a8996915724b44bd83510356069c45582e105c6507c4bb494580f25dda49fc51f29a924b60d581a7125a61944bb492d8b0a24b249acd0103d924b64c5892d12f225d4abb898e926306a46558cfb04ad24b60d581a9125a0cb419781690e6a0e4c4c78931120625d41ae857d0ad6069ca7283030d4224d48a590e503ce3c12498c9750d1a0c1c4c5492d86c2255c0d497c1255a3d3a44ec141113924a63ae94988e47) (ReplayFast.packedGroup 6 0xc3c35681510352245c2b889608d5b018c186836302a21ab447f882b0fb651cc9ff8933037a25bc4ad482b8f22020cacc46ad82a2083c042987a8cd3018c19b81510356069c4fd8a11138a1d5c818980f14621786407883111a913a628e94d480430084187ca1514b223bc493830f09d2278c2d4c083030a054404d80bd0f1a4e9c294985489d306140318151113a0d84520896b02661454040983d28ce53e2187c9ab14b223bc493818502a218cc29e88bf00c60cdc1ba8367140222743ab830f148252fc407880710121bfc28a807b00fe1e944028831275a21fc432871d0e3e04b49db94ad197a51cc2d486690bc10e960479776804305440d38021133a232c274850b125a0e944c88937037a0164751450b82a218cc29e8907030a26d4031833706ea0db41b3899904660c3444e8757264a2694407880710121bfc28a8631100a20c49d6886510fe1c742c494ad197a39ac2d38669121513a646581510c6614f44838185136a018c19b8375025e1d44274836d06ce2664119830d113a4c944d2880f100e202437f85150c62201441893ad10ca21fc38e8589295a32f473585a70d5a242a274d3ff126e05e44b940218042005c2b983cb09d215ac2be86a1034e12dcbc480630af2069c415945f0a16611c1cb88c89057003c2b5932d2f1215e40d488c511f6020cbdc98471e9e25a2274c5bf001e15ac99697890af20074202857d0d4e1a84274852b10563d642df81a703523d3cbbb97db040a24ca415c5550ed614fc031857d0ad615e4956865910560ddca8d8925299920ae0318609066e069c102945f12a6291447d8947030e55aa274c56b0afa2332010c1ab002e15ac00e85790ae6003c27484052f124cb41e58a931ffe00844158579308e22ca010c1ab09d2005c2b983cb1ffe003c2b5932d15265e240318579004214cc44e836b2eee611c415c3d320c500862aa800f0ad64cb42be8021095a14aca22846289d31dac29f8021002e15cc00780ff032a5e241e585570a0e14ac24b8a4d2cae054404d80170ae60f2c074801d04c202d40318337034e13a450e8917141e240c0c288f12f5a016450c84b7128113a6031833702a228b4a8896e910564e9c425887f09d2613c49744e987e2018c19b81ab03521bfc1c284e927ee243c095892b06f20cd49a18508945b06ac48f8a2d01060ee47ca8f5b05463f4a526c1511182236c47b88e7149354841c24a458af2069c49e984728bd290e4df8120947f165c3534a3b80a64d9a51cc5152ff528de0418248946b1d4c34682f10e36538c4d94a3385e2062c4004a2f80ea18141164a2b817a1c9ca8b878a94530b443654a25a1ca0a9485c4a238162009250dd7c5271921463808850942f04cc0c4981a8f43165c24e86770dd21a92229c0cf08a505e62b9856b0bc905a62b985b10b5e015c012414f8bae2344382814280b7035c033817502e604ac01d80e90b7e01e405b85d30bba10ec21e865f289e59d41198a1705c207fc9a682ff02d24ffc0bc87a1029e137c02d8a1b14491e8664d8b411a1a334c346852906ba5a1c35981550f421b620bcd3ff1a1e4ffc17f82e10bba16fc0bc414f968631745028cf50312009428f8057029e0edc47cd6230f3905e666c8b452cca344a0b4ca1703fe00ec03380d7289e196c331865f087a10ec2ee85d30bb205cc05b88f9145600ec0b4817502ee05e417080d702e604ac03c9489144628a419b96910afe5cec2628455145e26d452d986714a528be3ab8383186e269cbb3892294570f1c4d1977f004928a6033817702ea05cc03195fd004a15fc51080570a860f1a511c03b02ee05e40b4817529120dfcb3a823301ae019c0b98579004a015c1e38a231452093451082211202050c25e84fd09460ce45158a2f21b2436c20590e2945f28bc77b93b30cdd28be1ef8efb1e0528ae8a491410816450a514c2570c0e289e191836694470dfc50dd3af2682050455b48f986fe00ec0ff96750466513c50d88f904ae28944298a23274528965128a27257e3c242c6866e944f164c3378f1d08163cba512ca1f21d9288e30393af02820d9a47cc03b02ee05e40b48175291259d411980d700ce05cc0d4824d139e4d04510805712020f1c25e86c10442050c27e84a306724a4c77e90dd11f219ba510c7050656050a50fd1110816440a50dc03b2cea08cc02dc1e31d524534844802f0a960f543dc91510f120f2c021805a942f05cc3c34a13988e324c63a82bb192d28365888b2f16760aec59f4a0b8ea6183caa746ef8e8a1ce43774a09892e117a0b5c52b0aae05acaac4a038a3a61d24ffc5b1034e165c37293530ce6180c2bf45b38b6660724fec2f12f6a5702008c0112d9127e6008987893eb0044a9d431380220c4a2d1c0110b4527ce008917e8bab00442ea469d80221a72382c0110e091b0600886c08653004419449ef80224efa4f5c0113069279e0088b3893cb00445ae49e1802253b24eec011210901de008807693b700449c149d9802254a24ebc0112b3d274e008955a939f00449c349cd80224b524e5c0111985271e008953293870044a1049c180224df2088c011022126fe0089328804b0044012457f802215fa4dec5c72b5926e61ab96af29c61c824dbc01126a6180c34e49afaf9e427a285c1a70a16517a454c66d115126a60d581a70572420a4d1c9a309be)) (q (ReplayFast.packedGroup 6 0x3c82107c1330a7202749aa83848407147461b41a1a6ea51fa046c0ad0162274a03fc0cf08ea114203dc1410e1a1ad41988a2f26f626c2010cb270a2a330200ec021136a007403d807f086e054404d8021134e5584483407f804226ac03f8021120d01ee01088ca80930204aaf4021803a018c0a881a7001e01ec31c8203004201240bc866528be10dc99d88c5129e252416084df074642fc499885706c24e9c4a988fb003e24ea024c021040601ec04681ab034e1cdc3b694a7041d008603d8203011a00740d582c30b0a10dca1a802100920c3c02c893d12921d8c32f81a0861f054446281bd119d0b0e101807b0eca007431c81a7001e517c3328437267625242c282c18406069ca2f8063066e286c49e420380f6069c25b807b27fe080c031833702a215ac0d3800f05822814479818b01360b0c1c08a4f101e1d8c3c8947129325354b2d83df040a4cb432f82d9883646ea160c07b27fe018c19b82c111ae0b0cc3388ea8587007421b807a85830e4c160807b040600749ff81a7040a16fc3599797058610dc52942c38d1a1d4436c88971022267c21b89fa858301ec00e93ff139226ec0318337086e619c4e2420380f606ac0d382e1040617749ff941f05860b0417889ba85870afc17382c193920b8c502419d8d7a1bc2080c5910cdd01ee1608101033a01ec462419d834e081416088ef033a0b8403183370606235c4d9880d10ee0b0c0a8419d85820404b9981a7126a2312080c2c1011a05440d59435119e00840ce81bd02020c2446242c38b7e17b20cec02103560672160c08d2f120b04042808320b223fa160c1ab04cf3d447bd82a31f1d083e1858b99020106761609189055e427a010c1ab034e0082024c1ab009104060d580eda33642841519176811b15f42b5808d033a1a82046c08d0b0a06ac0d3820f12e605e437480ed05b204044dd40ed92e603b43748178841f231449e868700c60cdc4a98757301e202443f81a10c121c6c37f8701128e227449d41a182a2018c19b94bf00f2026cbbb896c833b069ca898204825b0b9c3ba410182a2069ca8640ed834e15a417790a0811b15f42b586a080933a24aa58ebe8043448c84082a32269007e0c28529311d00760a88021003a012400f818d01361d7c41988290f26215443880bd0a9e106cae1401f8092008400f8a1d280600740a8875f011a21ecae1840f082649a2046c151143a063404d8791017a1d7c42e854f0822500a024c8f7003f008400e801f02a22304aa8885b10ee4d7c463830f11961e7c469401f804200740a8862d031a280a00ec021003e192400e978920b10076324856b003a15e40d4800f011a255c47f401f82a200843168049003e236c47588d3014223dc3a980ed02a2066c465896f119e09ecabb950711e61ffcac587d927262312076c13102a2028429e8063066e06ac0d3886911ae0e1c40788072a7e4eb4adf810104ce1aac16182df119d007e0a88021003e03b42f48a1c81db061403f8a5329b216144a98649034e340452d91310c5d03ae814901305463fd203fc5e902a101ee6808972803f00840318337003d01260108063113a012403d897100f623dc0c28151113a0204a7c878b10522874a888a4680f7008444e815100f617a43a98063066e054447388c70dfe1454308946526bd01ee010889d00c601261b084268043018c19b8021041e03b40d0804913be248c44e8361030a28f44fd8a53134e1bfc334838329d218242d440498466054404d8063066e06341fb84b501d60d844ca89d513d218cc29095512f36215442b93ad10524e9ca87812d2ac651cc03d807f117605440ce80490efa1f349f38e6a81d7063429b81510136018c19b8375117a27b44e88633113a27dc503850b02661434aa88755067e03acabd44b580c60cdc49f43f780c60cdc487889d06c224bc489838329a90686076820f004205440d0896713be248c040889d030a53e451e8a530f1a04cc1c183a5a74e60f20d0c01d001e0234076820f00c60cdc0d4818d034223fc487889d123e24bc25a957a834306340a881a1074a0204a7c862710b655444f4889d148d0e964ae889d12c906860c6853702a2026c031833706ea04cc28681a112c222e4319897112b255443aa957b0dfe03aebcd946110aa285cc3185ef10ca1a4407541a1831a018c19b81510102138ca7c40ed841e0084031833702a20dd446088db116e23ac46981890a7a0284319889d11ce04cc286830f118e23dc46595510eaa55ec37f979b28c2215450b98630c2a183443280eb8d1226a41fb80ed01d6169c0d0430f913a239c286813300c60cdc1b088d711ee232c3b18c3728c20ac4c31420f8042083c46084b911d5083e107830f003a003c2b8870306fe0e9403183370c1215443c693a710fe1ab449787010eaa147438f46ad80c60cdc09897a28aa306340a8809b017e02f435680830aa11ab60d386ac8e070c341b380628d5b197c89845a982a2026c031833705c60e044078791128a02f22b8c021124616a4529455192264ffc47d44b991961e7c47b420f8ae20084031833702a2230446d88eb118e0624098820f260639ac1f787db0fae2174418953f0ff632f4a6f87250df21c0c2a7855111ce141c28d84b909fa237c22a88e28ae300840a885711422259c491820f030a0204735948b29f115c600e800f011a) (q (ReplayFast.packedGroup 6 0x4d5a48ac91515260f7c74142db8d8e0b6a6f4c1932a35377e363949e9b7716b42d888b90c9a4f526cdc17b268e09da6cac7650dc624ac1b24d9180e259ba6c7ce83122a0f7ca278a92815702ac4e34d8b876604926a7c4bd0c29334e66982009a87297435697e69a8321b4bac8910917b0ddc0349723117934f6a11959a9a575f04495836a9a4700ec0924d218eb61d446a1458b8b1e164c2c5911c8e0f0cd43838a069a1b165c33986a093ff34f44ff4cdd80d610d2669c5b10ff53346339882b0959333672f94871f95330e01d967498031024974492d925a18525f8c7450e721bc25e2c5af11312d761bc8615143b1a4450e44c98e8e05f42644b518c0e1b02069c0d31e96576259fd33d269d22ee39f8b3e834b069445d4b4f93d61bb255dc60315752cfe30386c696771c3488b4b398b36231c3534b218b36573c30f4b119096025256ac67327bd15e62bc856b0c3d2aee190822a955f20aca004a5d82de05fc0634a5bae960db2169c2d3066929660c083cc921b006c05a44b7921a12da52bc10f288a212c4e9931294ab0a940ec4a519482293e4258142949b1c0c3fd4a479c560a3a522c6b32a61290606280c3030528f63638614947701340ef4a3193a60482516c63b04c205441be876513d61852512c70303bd2876383857e8a87150c362857e92df25bc6864a1b8d66085e1738216922b40d448a970922252866bc38e5e942f325465b820319612856aba965c942305ec0b68126941f525c39c9654940f1c2c2bf4a0583261df2500c0df280127fe6938d2b0a422d3a4fdc5b3079527de4fb90571cfe0f5482f49f793ee0f841e98e7893ef39dc1ed904e8d8f1b1c361857e93db1a74b1b49e98c0218524f1c6e10dce18524efca931d060f8483149d58d9618524e8c5fb0afd273e30a83350e761b2a0d2c31f0305011602281a493930df44df88f28983014c26049bb9376272494d86d3251d272636886d525251d2e39e874b0cc9271679c83d71e2d26ee92392450d9e490248dc069123608a21ccc5b9073126d606289b4936f56741a9835515e926d601d88d32cea0a924d9d247057240f24d7c0d9128d26ae2ce8624812300f404849a9aada3dba158c2b121c9269638181e0933f070c379859b13d526762cd862493330364012496192c226ba4cac3d71f052646315889e92e30ab415890b4850b0a14113802492df0b9c669496d98022f945f4896b85d604ba4b4d5231861259e0a181828e2b46947c391e123be1c548ea49658e86140a4b0c2b91ef125768b191c692b7560c8cc4959924a04ba2b8c69d0ae1240e359890292af0ae494949478e760a3a4a2d38f305e16b42f2414f802a005c00985d1029d13e627c890092770cac11749358e0a140a497c5e514d21d341bc8230925b1c142d3492b86f2234430a4927a15a4084150918081732fe457c8be917e602e45b3492589be135c65c491f86ee1db43a6491785660ad48144915a06a0ae41509232827b04f409c802492271bc435c828e921f2fcc2698bee89831304a77490b89324fca483c6cd2dba136c28c92fe920706f4176934a91ef0dec0868182827f006c09f93630a0923ce0c880a70305195632a8a251ff51c261fd870921ee10d2478c319279123be29595590e6e155a277c4bd09da13bc30a8181263d16a629385a8854b0144026818285030a9414048e78c760ddc0cb9757014e50c4473818310ca59e4475cd632e95239ea489757195618ec3b68377063e01c445e8eb5045e51043718a6891c701c40c148df813a18aca8f48dba16a47ac0fa8ed491af101420186010a01234e0628724919f1274af248919f163e041f08e58866305041998331268222444d848cd893e51aa465cb99170604bc1758b868303060451d48c9830227fa2d9c1810b65231e0c08914918b06044db43bb83020eea460c18130b922fe0c09688917b0604b2c48bb83024dba45cc1812de10b160c082c4916f0604c244869830249ca432c1812cd5212e0c095a490570604c254673830219ca3ffc1812edd1fee0c08ad48faf06045f8477d830252223bac18126191d360c0945a8e9306047cd473b8302542a392c181139d037e0c080de8e370604a7b47038302501a356c18127751a960c093528d2306049c0468983024d12334c181268518be0c0933e8c2b06043a641838302060a306d3592fb912de25b8bbc8b531d44b7b45a78302612cb1c457193d61bc22a8c18114760f2a07cc1bd01f115162b785670bc515062698d228a7f002c201450b8cd6380a271c56f0d4912e664b83b9192506060c08e6d1bed109e2cd842681a307fc06844b7978a2f4225ac22106cd11d62d885e2884f17ec127861e87ef00ccae9439389ae34821c3c18f09aa1ac44fe4181830214fc2a2843e830306042a28541070e10046f441818a8a15041c38401081e10240c0865f0726513c710418188121d2439d86651bbe14fc2a28181088100860108cca870f0e1c2fc8de90822362c2ba856d0af20e1c4f28fb51e8d0e1e39d838707260fdc2138e3d08123882213c415081e385a1fbc5650af215d4a27832887270e4c6cd84111c790e4e20d840f1b290e1e2b285410a8a4ebc2019365070e388420d8d8e870f105420b8d9a87071774105433f8d761ae43a289e52b710c3e1d883af0012158c1e542c38a3a22d2160c1f303e2) (ReplayFast.packedGroup 6 0x1a449d49f793ee52ca5a5c0b903c653244fbc0090026029404a94b486cb2fa43d58bf284df02e41c7819103c6065c0bc843d13ee030c137956d02e6019c1b249f7832e06441c7843d0172078c0bc965f018e028c052836582425f5c4e98c2284df26244368c312fad02e6306945f0376355c1c7819103c6065c5ef9873021a0b446159491087a029c0e988f3296a0d945a588d3162225a401e80b904de27dc15992749857517c5ef82d1071e078c0cb9375087a25a4be84bdf871e078c5ef88e706152f7ea2f81e30376355c0c88a5503b259ec964438f83c60e3c5ef85d121261e1c0f1838f17be174484981bb1aae06441808121299202941528cc329692f7e306838f03c60c045ef8c078c765fba5efc3010eca19945ef81e3071e029ca5a8d632ada077a5efc1e3071e0c0499187cf2f8d0e3e4c4945f071e174421d856903225f9c093944f00a659ca1c7d45f0cb60e3a52bd77f13a50e3ea2f86ad14ae065c21d843d0b0a50c4c1782e103c65f5c37185d10bae1d941b6806312561c141c74a57832210ec6af8974871f295c2698c2b182e301c1c78bde9ef31cfc2a14f75863a0a327b9c07308053dc615281dc9ed7147460a4f69863a21a27b3cc092c6d23aebf788eb03b53d8e3598f5f8ea202840de87012bdd3d6e0de8be48d231a444f34c239846136426e8c3a9eaf0bbc17a812e9e030d5c57c4ef986a20d3c5864b518e7e2d4205cc0b9025d36d678083d71df1357e2e883cb0d5a053c2a841eb812e30c20f2cd571abe07ac0f28d509abf355c6af81e71b693d3626a867116e1309e0dd81db0e07355c3814c23984e137c6114f43a77a3d0a7a5c56d0aea1b2c3484f47acba304c5f496ef18293d162d98a589e874dd4acd83c698131a749f94be18dc624aa52bcbe1183618cc52b41a1834240c252bcc3d181e2f845ba8c2d17fa30243ab81bd2a79065e0cb865f14ae065c79ccebb3041295e0cb823314ae0e9c2fd96d692cb05dc4b2423b9ec608ec84d4f2f848208d47ba4f17968a2c741aa8b2c868f0d1c58e4ef78a3a3bda19dc33b06a62c6a788d16f1f6208dc86f4d05887a14c267bc0a12bdd295e71e87ef14ad317e67b8cd91a0a263462f4e0d9d56478a695c3e31d8d295e0cb82331c7a10ec3b6965505f60ddc6b18d2b14ae23044d58f112ada0f2cbe34a579f4e358c95681910d963c14788956d1c1a295a788d4b5009e5f1a782c10f0b3a5852781cf030a2e2baa781c51b2b1d183630695889df7025cbac469f8ce61a7a77bc52915dd3aae76783db238539e65c28b8917222df41c78b8e916f22dc44c857e8d8b1b142de4d43a14a46f4151917a9a830de40c14b9982523b12121cb99048534ae32f81969a4700ec3be43cf805a4f02029c053021e0f3a564cf571ece08ec120909c89c7158c27149a99a4627824aecbad06a62bba0f7c37b0afe1b1c39d972c832f07bcb8781ef0eca10ec1198197018a2b243a594410cca18dcb9197d922d226a41ed895c95932b240cb823303de4c4432d87651a821b8c6954d41959208cc988975706d92b2632d8197046607bc0d495e115921ab430188d121a92b2611995e1134926d68ce83df1d85269606189a5024926a698f967b0aa12696b9488d292ef58dc33241979e9e26940f78765046622c4b2f94410cca25dc0cb836c934b07bc4d482330ba222c44da89a494b7004c0ec49b59592615c55d49a58cb6350c0f748cb9b0e37f41228db0917b40c4562947e8f2f3cbc3cb93008f9f076c3e781d88487232c09782f5242908a611582290aca4d920f7c43d087626a475589b52fee1d2c121949103de1db4b2a82fb0186031411989a528be3504ab6967513f600f475741ef84865f64a489311136a3aac06180c5135208cc0f788f7021a59d4004836314b65f94b92924a83df4c44119830b1cf208e40f788ca848726d43a594f51d56030c06289a904662d2c45e8ef711ee04341b28ea3162200f41214365863e0d9245ec9a90466239c3b68cab117a595277bc30b1dee18344654ef79d82463c1ed9196936b10ec75582332ada3dbc75589b5289e3aba4dac9a914d2196c33180c3018a08ccaf08f6121aa50c44da8ef703a623dca4683990656240277bd56d29912d2e034843b1696561c11680090ada0f2a76cd0a3235207d47614eaf92ba5a94be183d51d5d3ad62d686ca9d5726a411988b11e9e3aac2ff8a6914b53aae7a782332dad3aa6c2b822a9d1f376c6ac83e11bf139b65a59604935326a47478e6d1d76081421d8ac52f8d3a9e80b82b9235939b61028e8f1cda08cc21d9311158a01a4be3803d01293a8e8d48ec307b6467a4d4c65f04663a9c0ff94311cda4c44517843b1d1e513c4d48ea29d4f082c32f8e8f0416513c100843b158a39b498893411d473a8c121d6a5048659ca751d1ab2342102c8ce4e8f8466597c9648a5d1cda0e9c45885fb296a23ccb754b45869a0d641ad8b44874f559c1d38241047642426e4c23329d63722742d18b1efa090485048b19162428c7bf824523553a0e2fb86249cf753d40e14e79afee269439c8a5a934b06ec6ab89a52cf629326e4cdc92ad2361a069d0292026034c80f4037806e3fd2736d3ff1c7b08cc1b64e2bb0d204ba710c58d1d09385e84f90ab01a642d2701cebf1daa034c76540079ef6001c8c34df790964eaa549c3df07b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc03d825f088a0cbc031854700f6186430d8a5d2592597c32c843b0cbe19840c894b511e6048405180a5244e0ecc4e9853513e21c6ca52940913161e724f8c0a32c4a01ea4c5cf7927d91a7e298957525790cbe00b869f00f6094c1269491066e0b841978191060610ec1b38e49119e07fc4b288e7021e511402d8a4092cb01ec0c8843b01160224061894f288a016c436494f8322151cb6a89a304de26fc52b8a42919f064421d807b0116022403c94f5040a069c56289bf1486548c52080e911ce0504aba8c3718be137ca1c8b42865f01ec34f824d2922005c1298079066e0b8418285dd2b7210ec3a582050c6a18dcba996371482069c736869d02566094ab7832f186e233a34fc07b002e1a7c32f82592eee198c21d865b2cbe29740ff94310bb2177419b82e103220c0ca5a8121014602941b389d330be08842a1826f11cf596c62f8a130a3a5bbc62e8cd71a06263467a469f8876597c222801700f61a7cbbb94f5032252d409080a3014a274c3bf879d2a462b14102479d879209bc950469f8876597c9648a5d088a0cdc00b82e100f6182430c861b0cb239543309491040a069cb0288b703220c0ca5a8121149a0a94051836713a61cfc37c937f04de285462f851d014d111618480168203197c4734017802e1a7c080801702f216fc0c882e100f60cdc21d894f00f20224045944f049a26fca4888210cb6198c061830b1c9234341b08a41025604840748a050c5e274c0a1977f076e5b54aac84550d56129c283879d0eb6137c222479d8a6e1e7458a8b6316922cdc1ba86330eaa53723cec18902a650e43ce8d1f2c4631c24a7c1910202005c534807b296a512c32f80a311d524ee49d8e5d0816399249dc419081a3c8a475c25904620d84185478380e208c22a0cecf225e079c8574101802e0b8408081a700c6517c19b8953129e147426f96ef126d04060c8843b002e01ec08085410112022c4df878313a603ec18580a506ee1db49e183613066060c12981432fee53d4ba595590ffe5fbc02b478380f61504044808b137e3a922a0c101032252d4b2f80a3014a28c2080c19100f615043a587830a821d2c0c88017032e02dc964944b14aa151c29a86a30201150600b807b0a82094c34fccab0615150603d861b0a8e14d400b8191032e02dc52e8659296a512c33080a503b21a7c080d45f1e0661b47959157221a040497f426f89b2137c2a0401783220b8403d87650b0a09bc007856b002e018c19b88eb0dd21b8c996843b1ede25d432d865f2eee030c72483670c2a22741918d052aea169c33484af186e50544f848eb80c60cdc0d3858505c2517c4a98203127909be2c28765032201ec13785d70ba21b8c21d865b0cbe2d741b388e70186022404589bf1486095caa093411276274c07d88eb06fa2724510861491d7550437185d10a8e208402b83c71abe5564bdb89891b6255d4475493b8a8e14d43be837d131236c44b28f0311d7381473c48e784be01ea467c4d309b233e2137c26f0eca199431a874b29ea27e40c8854700f61bb4604869d0a6a0e0c3c1c0c30112022c3be8a42870752d491388b284df0b84137432facb6317c3c18a0c84df01ec30c861b13d61964304843b0b0a1d940c88b4f0d0e07ac044808b04a6094475d8a43292249744678ced07061be430a832f131209ba1c1c38328be4c8cbe34383aa0a09bc35a957500322e5c62f96b915e909be9388339174507ae0c88a5d296a597c33980a3014a04844e986a683a701ecb2f92eb04b1037e06f88be8173617c12c40a78eaa518cb7940198eaa00642a7407b814e5cdc0cb807b2eae07ac4b6807b0706029e05c81972e8202e40cb807b2eae2db40f5876304de5c34086837b032e01ecbab80b916da063c0c8982f08762dbc562897516e203c45b29491014e074c47994b50e4a503a137c0b9032e01ecbab8b6d03d62da41718b6683d710f4473819704de07acb9b8bfc83d7064421d843d032e09bc60d807b2eae303c4758c3b127607ac2df878f112a211ca628097185909be4739737032e24ec0c8807b11d610f40f585bf2eae27dc1378bfb2cca2bf2137c98b283a27dc490826e927701ec10588e691d701ec1c188e780f65d5c60143658e0a270c30a407b832e0b8403d81bb087610f456288e703fe0c2418182ff11d62f9c26f8365071e24ea475cbf31876303c5fe8c3d2d0e1acc1a8868d2ce21b64b4083e306da36d22a1c5430c29239e03d8c1505f6239c41088ea982b0b846014c138eca27e25f3cc131856310a4fbd0f3182501ee17080b9032e01ec3f793ff16ce2dec5bc8ae1087a5a3c5ba407ba8620b840cb8be7087610f460182ff00f62ff461e8bf31876303c35987510d1a27dc2df86d9112e2044b9a8b0693ef0814601407b80f62fec6098be9182a1acc26f96f3283a5a0203dc07b18862fe41c7966280f730ac26f966313160cdc1a889f710aa2f6c5f5807b10525b9a615d3b9025d300e21e80b9032e2f7a5f3c2e10172065c21e830917bf2dd45b38b7b27722db25a5cbf91e022fa24b0c0e912c127de6028be69277596c7b58f46871f3be4b8d8c1484df5cac60140b983c6064405c838f03ca09bc2d88b4b291a219466192c890cb424c0c882a511e607721c7c0b9071e06440f1826f0376355c5a582d114d2198c32d861513ee524405388652dae) (ReplayFast.packedGroup 6 0x22c04488b302f22782479c0e1030515a63f788b30ba2175c2b4837d286223cca649697129e28b2355c6150186031403d808b01122d7438289388ad315a43f780c5087601ec04480171352025c3558150927326fc4ee862f14a115a645987ef0876196c0628017104215a4a2789892ce617443b296d51ede154435e814f120123ce03d821d29210e4e1c98d2691d755d461b48cf8eca1bc2459c8b300c61fbc03d8089002e22de06289a8827304e452048b38fde005cbab80c50c1a22cc1218efb232522ce3f7801700f6094c73d48a5926e24e4171893c913b18644cf47fb814608c23f7d65f002e1e1a3c2c10f2a461d1c45b474ba9ea1bd2355c949127225044c68942875314942948d28870b2e745e98b9117a255dc5d241eb860a0d9a02dcc9b19962c9c010818700b5040680e84131e81016e3ab9316802f040421e801700f607ac1d480890116513c0c88303070a018c52189bf00b629041bc8def1bb62cd446745a198a205521c2c101032207ac1d485dd087a005c724865b0cc6030c68683850356269c6c7805b0cd10ea608081eb0bb210f403d965f0876197cbbb825926820644a5a8121014602941d9825b93a614d445941eb820210f400b807b03d6018c65581910876096c044808b148626fc2d0874b148204ac170807901d253d41848205158a548c1d445a18322040403d825b011607ac0318089148603a44df8079061232ac21e801705c2186430d8251040a52440dd96051aae3aec95086610cb2290445b812b0299096e0808191087607ac0318309087a005c03d94b52cbe028c052812113a614d43f3844504b64d044594445acbe0644031812113a61f9c21e85350d464b2452e843b195601ec30c861b0cb235e43309271166a1c6ca52940913160f240e992a087074a3c77e83db24f907ae080843d002e0b8403d819106060c2421d81eb29ea1d2c1c180790112022c0618205034e2b14521952301d219a409583a9afa205364ac83a92fe60534b43976c87532d7c26b8b52870707aca7a8101032210ec1848303087a005c03d94b52cbe5ddc05180a50242274c3bf8367040a0e0c56292a087075ddc4e985350d461dfc12c820526822b14a52952303a507ae080819108760c24181843d002e01ec30c861b04a6395432c8661296a512c52e92c92cbe081456a80a3014a489c3fd8121034e2b144e9856f11321dfc354853506ce2cec3c281d3afe25de44ff8d451a4e5b7496e4101802e01ec0e981eb19560404044808b0cbe030c32d944f2bfa0c2c0c8807b0202022c0318089148632ac21e85d10dc6175c479837d043a2724516862f144107ae0e9843d002e07ac0d38a531292248c29485410a622274452817883d7074c19b8191087616fc21e801705c201ec0f580790112022c1268a43137e524407488211c92513c061865b0cc62904317877d0706272c3f783612efe34340a183b72daa556422a86ab094e141c47c83a9088a168447588950ffe2f4a47ccc6f18aa31b4627957718b123ae1d484450b421fcc44a87ff19c633cc0de95b68fff1d4434686d88b431e944188155197a2d1a222cb5f1a3a23e40aa43a986ea32a4665812f191a14f43198cbd0ea25f820f5c1d30cbe064403d865b296a512c33180a303d60e0e1858be106cd07ae3f78a6911d5074e0e981eb19560e0c1d495b113e258dc18543a983a60e0c03d808b011207ac03189bf0e96290421d8cab087a005c12b9341088a18ecbf7954728be05045e98aef175a14c41ab83a8888b27c41c1c1d300f6022c99d982083d701ec0458089032210f400b824d04a6524421d97f70e96111452180c3137e18bc3be89f113961ce4bf7977f2e261ffc24d849d0b425cf20e9c01700f607ac0e9825f002e07ac0e98191087a01ec30c861b2592597c32c94b52896198409080a3014a274cb1289650e3659045a741eb887a11120e9c19100f607ac4f887390c6a18dc31d838306160d840e94383a9ea10f43768c090d3a14d41c149f1ae9619943b2830a83d701ec21e80170c32186c72a949103d625960c88a5d2592597c09094b514aa0ecc05180a5244e517c4e98bd1177214d426e878483d701ec30d86190eca2d3c32c876503d5253e0a78a4091e7018c3b2892b1bc22cd4301861511cf37bc6ed88cf87be3582222c1a728be25221c2c19100f6022c04489bf1486016c0c1432f89ea14c20e8ca17028a32520cbcca1070a326200bc8f3002e0cbc222807b0112022c0e880c300c626fc0c8812101d210ec03c8cab05c2095c0cb8def0306234c095805b29ea081456281c92a461a7c47381412bc60ce462f875526ed065e03d88f3002e07440c8843b065e095c9a084450112022c03189bf0242151c1708197016e233c0ff944f00b6253c4b287470e86355c6ed8db12f6e532c2c995750cde35d2467c07b04ae030c045808900c626fc0c88121087632ac2a394f50e9608144698ac50392548c4ac89f1119e27e41a7835d18bd27e626f9769168527c66f0856526a227c24fbc5750c061ad675a86148d3f151c34f41d180f623cc222832f002e0944a488ebb03a2197c10296052541074603d808b0112018c4df819102420944a488ebb0c36186465585470cbe030c32c8661040a06ecb028d57116e1df456a89d303a2279441584a70a621ad44f8c4df24e2134c19c8d0291e7)) (q (ReplayFast.packedGroup 6 0x4d044094a179e9e0c6445849a3854245e2409c9a3102528563a287392cfe5cfa4f4c5fd13d125ee119897a90a75d84429445d89d611724b8c9711fea0abc8144a138572429a506c2b7216927964f290b094175a749cb49ff8fae28924fcc21906cd27d675390a293e30d7c1a98ca093df195c14849e5a04a0ae48f5496186f61afc46047af8dce1eba075c96101d527764c587fc93931caca7449c18ece1bb24dec4c90a85269e1bd8a3c9347268ca8a8f8c934b549c298485390a618524d1c40b08263e020eac21d03a92636a3a93f92669262e2b685650bc526062e195271c4925ee5178f4e88df11bc97b492db03e24b48da848523b524b623f847b236d11f623e89090906479a495c5950bc615b431048eb92f65eec8cb86cf2335234eaae89d883ab07542bf455b8aea156a428c4af095a14ac231461da6ea16ec30e482f905e0acc14d9036905f481415090488ff7409485882a123091ebe37088c10d391e763b2892a850b06a414247098a4e5bd21a2c34510a10c8e19193d880230b7c00847038c2659a219dc33b18190e3e5a2838e8d3f0d3477c433b869a0cea2dec5f91355168e2fb87fc8ad3144450545038eb226f2230d5bb13e911162b285a284970d7c125443d8aea260221dc2df13810ea63408f7486871d64690433983124faa197c63d0e110b7eb82801c85b713ac2498565080e006c2b3846085af06ec38140c1806a0302162c51f1cd1038e0718cc4846f3fd480782371e81096e30d8017003a27944e185bc83af55bc1d48b4c83a70acc15a904082f342948dd82451f0105367fa9027048a3d0209fd019214a0a848bd411586720d0caf14111a37a429415c9018814f477c8da84191f0d005e21e801680f7262c4c6835106ae2c9a02dc2b5053e431200bc017022250d403d805b0cbe3ce203dc13f002e61cc0c8810d00b601e4088837b00f610eca7a81210f0e290445e82df01d20b840958959158a05340538ea313f20d3c1ae84df1a25029e19b8367028223ac26f977080f7064400b810d00f6016c04581110ad20dec08a82570876030c52089a50cb6198c45e8121014e1854b6a88d305a2015a09fc1d300c6016c00b837b021a2904061843b032201ec0458111024222f406b89cb0efa04fc30c861b0cc2196475d86c715aa2404162832f03ae24b4253413f802e0434088813f29ea0b7c21d8178827f01ec0e9806300b6005c1bd810d1482064409080d71396044421d88bd27ca030c04585690cb65b54053813f00ad029e12b940b14d2018c195870f014e55744f741d380f6016c1298017021a10ec088811529ea0b7c0bccac52fa1045603d805b049a524400b837b021a290421d9873032204442b4817902424f940d080d71e860d9c4e58323022a04fe168865b0cc62402053ca690f06095a02dc111002e0dec03d813f2cbe10ec0c89873296a029405182db0c3619643308ad500b6048445e83b30792268c4e9853504de11140e9824f16760d9a02dc2db0cc2196403d801706f61864b2f81110c36096c56a843b296a028c6bc80a5259261cc0c8813f0ad2140c39f86f905be069c4328ac50ade016c0909523088a274c34f845f105d016e1708609066e093c1b38b3b00b60b5cb62405b80b655d4b2d80a71941140e1bd86150d8e06a4bb1806285b752d405180a52592005c1bd965f032210ec09f81110ad201ecbbb94f52fee0b7c4328ac50ac615b42b792270d420b6c09095230766274c3ce85352d7a074a16dc1912cbe048416bc3b32541096e16d81a705ad09562828503092614d209fc1110ad2005c03d965f0876197c0bc813f0b3209649a08191296a0294051825b024104fe69e85e482231fec09f82550eca005c1bd86bf00f6030c04481ab01160444062818301c2272c0a787af01c2269a0a7c7650cb6053c30a49a78d7e39c437647fb827e095403d801730d6097c32b83668d57096432b82308cbb5df45a14255802e043409f837b00f61fec09f86ab29ea10ec00b810d035615a41bd807b04aa290407089cb052215bc9f282cb2862045488383c684ab04fc35594f50322005c086856906f601ec32e856d0aea4b2443282552e9d1aae09f8569002e01ec32d866314d204341bd86ab0ff7195c52087af86360c9412b46ab821a0dec32e9285148119760c88259296a512c3fd41dd8026077232bc2590632097a09fc01700f604fc04481ab0116044430d86190d8e0dec32b938f284e03644e581d70cc21964355465780f6005c09f80890356022c088861b0c321b1c16582c586f6198432c82c51481095606c812083df195c32e85b103dd04fe21d801700f6186c0d586190d8e0dec4d386610cb21cec30a89e50f5e09549c781d5027d095603d80170c36269c33081ab0c321b1c1bd86590c2a1ebc39d82cb286204fe09f832704a9269e03d80170322043430d81ab0c321b1c1bd86610cb21cec30a831d1d0204824c6cc9b06ba2d024c5cb611a1e0d3c665498999fe0d7459e413fa7921c3c09f96248d071a0cb5993c88f5f35e43d7801b26c525967ed9304929f1d44b0b49358a0a282449a49498a0a124c49a4569ae6e005e00b85692fcd250e649950f188d15a603d80170ad25ccc0c8808b011227824a0c3d9249124e641584c691671acc4fe433f867e070a3f7c3a916c2148c5a64569802e15a40c8807b0fde) (q (ReplayFast.packedGroup 6 0x17e40498eb10a6a17aa33bc125012a18ac379833d03ca12944db92708c5719dc31581e516f20cf45b68b7515c22d9c1a782f109be490233bc33d06d918ae19e809503ca0db44db862b13762e74097462b842e572c59088c727bd08e600b8238867b37a411cc623042f085c2c2836d042e161411c970f27ca219404a93f1024a1bcc92e833503ca018c1138b7515c22db45b5833d127d08e610b858506da08e2162cb9b17560b8c5c54239842e161400e81e511a2089e988862b1161085e10b836d044d085e0928227066e0b1404a8a1103ca03a49f28193270a4e94093810b042e52d4432807904722dd4570943916f508e6488916904721b5433b812e842f064c9ce87350d922dd45bc8ae116d2085c5b846c9803a1b24475925d0d460dac4e9833500d2560210bc4d516f61acc0c4821716cd1b265e88af317aa2a140d78bd8844f0794ad38227262223440f286c8844f569c03181e5024a219431582268f0f00fc4f0467797a22bcc5ea8bd906b24f8a315c1252a5601a445b44c1898210d2162cde906da37a4637801703ca0494113c0e911622dd45368ae116da2dec0418357287108960c989e08297089c1b54095812a19dc31140958cee08942df8a1103ca285c2c282c528ea0254a5a8f4f16ea2ddc5368b6d16ca063431685ed1a9621ec43e8791102251c4a4e814b15c102561628677044a572c508812527ca00ec0498787032225a40878ce319ba0252162c2250b0a285c33b85bf03ca25743158b7715c20b145b7462b86da4c42162c62b05892bbe6718434942f0494432952b044a16140f28a1692bb2dd45e78aef175a25744c88bb4976f06a44624ba397462f042678bb89747134c26c8bb6942f3314468cb7516da29b45708c8b16f519de32f8125044a175c2e8836503ca234433b4691802e00743b294350d7e1bc475686790d2119de2eb8c6f1e9e2dd45b884d30766029a1b2c017003a1d94092810f012e1af490b819d02de19dc1b294e691a304940f28225002e54ac468865b0bae0ecc50b8b7516e2134c0534a17802e00744658cf30c0a204a4afc0170881234600b801d0eca043c04b9217033a05bc628867713cd089611294550cbe0892364c787021a043c46842258bce1b2450881e5002e51dc1128c6f1e9e2dd45bc8a6d15c23d340418f86844b005c11286c903ca31bc7a78ae116f22db45b48a6d05d6020c7be48d191a22dd45bc8b6d16d22dc417584d523252346121823890cb06a45088125296a1e1c01d8069137d1b262f3865f024a005ca9582250b7e079436488652eb255fc5bc8b6d16e22b84358895f16cd219611281e505ba4da4a3f8a170b062dd45bc84df073a1bea364c125002e54ac11285bf03ca335c5ba8b7916da599c5b4422583264e743b685e683df2e3409784d51721079630686c903ca17cc0d385b12126049c0b682250b2a4b9c2f1876510ca51dc073896103dd21962fd8cf2844b04942f985b127ca1b242c282250a8a25a42f185970a122194073943506da5e92432c6c90b0a0db409285f3044a4f940f285b110ca54ac36485e30b2e16145d14225824a17cc2d89093024e05b40d386c90b0a4f943b2822528ee076ca1a86bf0de23ab44689748844b1b24112890f8b0a0db2112c1250be616c4849812702da33d40f28c1b0d9222c432d8765034e2324284819d0de21f5c1898821044a55944874cf38eca174418988c50de1338e2d78a5892d32fc42cb973e8d9318340f281250bce306c2f985b12846424ca158599024e05b40c98cf50cb6198c4b48ce318624da4364935d0ce218549e4832728ed338e2f9895b142e338c9b48cf30ac259ca4b4c5e70cb604942f985b12126049c0b68cf5032650ac60d940b14d24f9499194c901ce004c00a822f19ae25a439f828f2e8533d600b96352a5651dca594a179162285c1b14cf383e209147694ce39cb207c47a84cd78486256a5d1c8b1173a2fe45f98af91512322c5f44b9da6322e745d191ac998b0db445848c5918a28fa655d4bd0671306e60d919299531664a0d4c71810e021452f427f819a09fa637c017012531b674c83db21f1317e647857e98bb12b425784bd2f6d039e2d880e698b318542d986ca98ab004c0a182a482f305e41ef8ed31d12091472c4c518bfe180c3524c43864a050a61dc6110ea628e2615c80d10ee2f9a60dcecd03e242b260ad4b3002a4aba51fc6e50ce628fa607c59f181b127c1d74c038b8e47725fed35d2646130c26285b92d2d2fee1ef83d11ddd2f9e308864e913319c40ec937503b6045c44c4be18b5e178a5d2c299213d26ce4d990cc97470abc8514b9da632462a4c4c6132b9105160a2898919292d26373867316912d8ead18366969b48348764ac9969a43ba11ec23d15912d3696282a3241d2d2638789e29337266c15a829b2421266e87a829f217519564cd8654968b20bc8704b43a18e576488448bb8e8a22ea506c563288d23ce5068ff481bb03744794b41802e188a59ec6bf0dd927e612c89f904bd2cde4609396962b15d42004a57a95e15d490340df89f2037a509d01b1426472249bc0eb126d294ebc0867901c3038406e8d41051925c64b890a1202a0ae48cd4a3d825e1734c084a3193d2101a4d1c2b31345259e1bb838b06c2259a16cca311f020b648db4a319462105420b8f8c9463479420c8f889443) (ReplayFast.packedGroup 6 0x28fe3838366925f58cc989471b825e32541758c7884431c6c110892e93c357fcaed49c3a36e3b3c1ea91c2936f197c01746998c2e1a624b7ccdf05c6340a4a2c181030615440568024927325bc17182f119c11e3e3c78afa8d8f1b1c9c749358486374a471c06d11c524be38d8c5e834b5bac0d248c581b221a23f1c3c7079215b43f148b784120252222cef1088a493a360c75d297d1a4621781828b0726dcac9433d864e0cf2297cb97170a2e446558ae286cb045c1b244bf88323c2a259c06519b900be100802e888b0f5492c436581625e4211cd7952f6229920eacafd01062a2a017c02f06ca06ec6ab94f52fee4f9411c8a11024a4f940ea802f29ea5fdc1b28095088a51dc10d84b30ac24a82222d3752541075601797f729ea0d940dd8d5727ca08e46f48a11024a4f940ea802f29ea070cbfb8365012a24d4a3b821b0966111211cc76b032a192c11c41d5805e0752259c017003a2ff4a91805526460e744e9949f29960392222c60d2eb10d9601794f5038637a49c78243005e515a189c4ad097e3172162ca77186e2a020eac1d524a20f8c77641d587ba0f7c77940e79096023a017c6c10b06174404a82c50376355c32d8b21147e160c00b801d005e1dac16281bb1aae196c04a85d1164219cc4f388c901ce1b7c3ce85d70966155c60a816d03a90b16222802f072e1a442c185d7002e007404a836527ca049450895cb032a25143178ce30cb628fcad08313262617ccbea8259058a133c3029673171a0abc23643658b0617442eb8364888b00bc2c18c85005e1dac2c185d70ba20e5c00b801d012a15c422283650c6a10dc2ba85550a5612ccad095d70a5e1afc9f280fd01f60a3c4f0860b06ce488a348c6910d8300bc2c1809528d6513c2eb825f04b20e5c2e8876b002e007425a85708d2300bc21b95012daa528a2c1c02f012a1a442cc876b002e0074534940b0bca508c4e185ad075e4d4499685830016096412f985f125d1a46348802f072e4f94508819511ee090a348c6912326158c01784372a020f1c4a046918bca16bca5145838ed64f5445c8277043205b42ab852b0e1d0a265e2857f0d8224e2017c095024a2844ae5802f0b620a2434881db0cb651dc5db8b20851300bc2d88de91422049404a8583278e52cc0ef863b29360a242b385991d024da42b088b72faa61bc7ab8cfc851351dc31d949b043637a40ea8289007648e22c1c125005e37a404a80fd01f6160c45b824305ba4dd4bea8095024a03f407d8de9116e090c16e8934916f00bc45b85838b32508a16ec63b11a5075600b801d03aa51da017c12505ba175c1d98017003a0b7460985d706ca04942f988c5005e160c00a83cd2fa9160ebea83cd001203fa017c2dd024a17cc4628de90d22005c00e8c130bae1d9436695cb27ca0254119846501f615c42ba8635051e182c2c18ecd23c246048da90ad005e22a2462cde9024a1a4400b801d1826175c1b287652b964f9404a8ba301f615c42ba8635051e182c2c188c513772e442698b8c918b0d9c14a4785a1760a6487a46c38d860abc14c8e8a8d873bac14b8ea08b07231455b42dd9bd20b742cc85831376090a2c1c58323250b762c181251bd202548c98243271e507c16e86c30b5a03644f797d5002e57fc1e645838be6005c00e8b8b116e16642c1865b0cc629a43c29758971728449a68de912692dee8f890cf05464952110c2210afd2c863b28017003a142437887d706262c840ed494197f62504776450f8a1e477a5b9cb3b0a612c8610e80e69377508c4a24935848619c44ac975905e60bbcbb945778b3243c204ac577012a188a113c59d076502562bb8095002e1dac00e822713765774379968327e21bd44cf859b0ce61aec35e85f927ca049464284a3126a14ca113c0950ed615dc11389bb072e54049f281251422065409388f7086e155c9de8e750c1a2db45bc8b6905d64dca4ddc65f0aef26ec2bb8b2116d7285c3794b218aee26ec306822716f223ac50bd32b024926ee2bb98209307135c5b849698b9630fa2bbc57711a316646c54577812a089c2bb950127ca2844ae58195024e23dc671810b299217cc5bb960b2d4922de760918d0cef0f7c8c94577812a089c21b950127ca2844ae58195024e23dc671810b299217ccb368577238118aeb058b76844f025411387670c5622dc33b86f30dea1aec75d886512ba520c00e88d1181125762ce8c0c927f39640258eca91a317ec1b683a6916f608433bc62b0cbe24aa315c227012a19dc379862b181e3212432c59f181a45d2315c227012a1d9c33b86f50d7a1aecaee93e5024a28440ca812714b2042c1cb862b198919de1138095024a3214afd8a1127ca02540ca88f7024e042ca6495cb2a02338c09282270c563d3ca5a867712d209dc4bd86c9886a110a33bc437144118ae3928eae8c3f128c51f45eb94423d3a113c227012a0e5c1b645a788124742297c4ad10a25b2c2d3433d8c061c3a11cc2d71ee1089e04a93d327ca28440ca88f7044e090c742422784723ce403182268473018c113865f28a9085e06e828e83cb0274a8e4095824a03a40f28095042e182419e862b0de61a1c1b6823916ea2db43b1818f16f62b8446883570a4214bcb87898316e64974a938b6a847308e419e836d0cee085c04a862b0de6166c09285eb2d3a187a2f5c01d133e)))) (q (q (ReplayFast.packedGroup 6 0x2ff41b24e81ab463a042b3932c9d73614465f4eb19dce3cea753d0fb25c20a8c90d4ea587ae0f8c6368ea19dba0a8c78c4e9ba45e4bfc151910c9d33106c20892e89d0b455c795866f221939fe1bb92c926f2295273cc6572c321aaa602c5c730511a06ba280c6842f1a040c881210212085c031810b1396597a340d739289e5ce40c8821700c600f452180690242042c08483bd27d223dca228e25180a0c0c3408655065a0d1c01e932d0ac60f347514c05802e188c10b8e2503224fa41de88f702420424b9c8063007a290c03486810caa042cae39311180a2d9a340c68109cd39b6b838b789cb71e643dc4c6d98da0f8c1eb8e929aab3cec73f82b91d39085e10b8303032204840858109077a52d472d856b13960db210bce250322571c1de93e9024223dc0848e6d0216005c0638d55289e00f42b185670ad6424c10b8a431396517c034836d060e03ac73aca3d22d22d9a736cebb2cbd39a60b9836d06ce0cd40d4821f137d0ade69d82b69b6b36d41f183d924fd34c675c8d3109ae34e48258d2c9cb74d44a5a4e25894a167c9a89738956b1acc55a4e0596ba23126ebcb8729aa2e426e4d37f059a549a6c7cf0d1e0e104c72d4d3f8536404a484ce6f12123b5246cc8b70d522362239c99b08e527c64f88f169a1331f4a618cb8934714746844947a02e268c85142ab9a7e251a0e8c655055660040e848d7a3c2460415190ac83ab2e2c0ea8203152913fe46b84fe9a0b2a0428c8a86947751dc51d8272951b026c0508a8c816b019405a40b1816210d25b9cb7306cd33ae92a82a323e12f4e5e9812e937b3a6c79b82a31dc919fe44e867f137932c62808a5091f304bc47c84d51899304e533851d14d52d8616b81e08a2f3bdc28b8af494a32944aba8b610a222d62602c27528bd2f4e55584d5154d145e28f8bd285570aac658852319950aae28b851d196d0aa66c782a905560a9c88c4b51852e48f2599c89d2c19074eab281d294a3147c68243598e6a0d621a6c34d180909a602682688d8b190436243438a8e0d0a525c757307128d625186a2919737244654a058ae6304a4ccc1ab133127460d489d093ef007400b8a4a929b007400b894c939f0de44e740c5818a294237ec1850df927363a28b5092931c144a449b38bfe27da0a7c177029d0cc63868330841f0614107435b86a228d21acc7411ed10d061bb8a04856f30f46198515160d0a560e986a9052908ee15b823b1e210cee1ac833b06822cca1a6c34d06820d6c67543478676320c1a38be8853f0a7c84f42b79e5e3c42158c985055b273499b42a9a1be0abc94c41d383a60ab415482b11ff50aa615582a92011074e4d981d321ae0adc7fc489d8e6e22726e9c60d283617ca6c7d1ef24850ab615682a7055e4132670c21b19c1255e93392610d9e4992292c4970a49037606e828a91b3255c46c970b200534162948d049b17023c03380650d11197632e812e9aeb28dc4074957a08e255c86e490985723a22244c26b296511f623e890923c212248ed4d6181063e2a5e0d323266a2f0242fce6f10be40926afc195288909a613481d89a9f4b6479849d9839227626a3c9d903c13516985856f1ea519fe33f84c29a830b3418e86149a7f0de41454d3d843609c2694c317304216bc694983682730de409c4d2986122eb2690c43b2c090c5ebea8d2107be0c5a693c6b32ed5348676283d9235d11d60ff8474944f15542a98183144e185253aca7314ea55dc5434cff9bb60f7c6ac4463894e33fc231443ba8ea10ea68fd817015e02cc1e44d1daffa478a21dc43b158a158cb4d4d159e1e0a8c76d4d0fa16a44d40f38ed49a0b144c69f468185161a0419947fd8f621ff267fd78b095d33e691a8e2499eb1e94679c08302a92b965728af284e326141384ce18392009266fcbd917a214845794cdd88764dd236dc75b0db5335e5798083150932aeaa6940c921b4f1c3be890d01fd14964158524991700ec0734c7986f20d9a637c767169d317ea3a949708853176a9b921908853146a3a85c326690086aba8020983742948dc81f51d8902c605881e0853b0a744d1909e88b31164102443ba8ea2b1421d980304e130565e28dd6981b03ac4ac4bfba15e478c0fa8ece97c3275ca5a4bc586ee0de408a465daed21972514cbfd14512f069ba81d92fde013421a434386861d543af8d46944702b45114bb9a94e0c2a5dac4dd099e34da362c3c30d891a468ad869081e718b40794bad8b2a2f825d5d75f0305149668a84ed1a9e117a239d0d923fe0a8c93c4471802a3d4a22fc82b08bd11be292852315e9119e239846708de1214238446f88ce11bc96049b7936e5ef25cdcced26ba0c2a23cc737173511ce2398479258a11a497c4ba38b924e525cdc73f0e8a150a273c6a9051e0424090405b80b6139a5afcea1053e3a2a56cc3752dfd2ade04180ba936f5214327405b80b6446414d9236916f606494992010546437244ec73f0e8a1d1c2a140e181c20a3a1c9c26f072511c623892b28d8f2b640418b5e84134f74786841b1cb500be4db88b70412005c00e889d005d1416382850488835ea4689427d84fa1102104cab7005e37a44db8209002e007445b86190c361b1c12148b7936e22da02bc05713a52e2e5478083160d01260c68048964306543b58556956f26dca2b4939927204bc64d82eb18f9) (ReplayFast.packedGroup 6 0x40941f08e6e85a7205c40e884310b615246844071832201c4b94809705a50de6105809486872d7c14d82b51dd50cee1c7882e862b06f463e40718352016c0c88071021e511407e8b11021333fc6f7407180e206a4033805b03220c5408d80fd19862c441bb8379092e04240bb43158322048408582d380b6066618b95db304101c60d4806700b60644038811b01fa2c445e288e682ef26d48d2407180b60644a2281210216235c18b406780e203a40338337035201e40c88177011226a40d397330be623ec169858503320d841c2943912a50b4e0a89733034e17cc4a6862d127a2294760889f07c6464a0d5c1b30dee0c520bbc07100ce06a40c8836d06ee5ca4508812727ca025439289ad141e080439a82d306d5050e17182f119c904ae4b58c7e80e30494033c01700b634a40d4833b023601c41bb8a410676019c0388361071a0c1c18180fb01d206a4126808900f2005c09581432d2a05dc2f3843f28ea517c61384fb178105de0d5838515ca0d0c9bb40718676019c119807102ee125e08d830b03521b3402d84650322005c19185450dd2139c52083839bb637bcb1383df07050c8e7478a4082ef0cec0d4806702ee05d4038830b01f6046c126808b0112016c00b857d0dc605a42f1856b13a60c8c21c8c85144e125cb8983168c8f6164b398d15149e0a8c1e8978e86470c2c374801713165d740bb843f16e651d4253882106465dfc204c6470d5901c619d811b00ce0c242be81ff00e20f1e07d811b0352022c044823300b6064400b80b72116274c4eb977f0cd205a46ab8ddb1b62177c2c996530cde35f42058d6a80e315f40d48089011603ec0ba8169002e422c2ef89d30b02159c2cb977f2ca60d9c0d48089002e15f484589d300865d7412681e30466016c232830d02820f1c21c88b70962102424b8681016e01c40d987b90f120c5470146818e2e241474b8e8b1d0e1a0474a490587be287a38bd0eb21d2426485d8681a7ce3d54aec40718d02152c3d987b9106a1e2418a807108163c6caec8ede8813016c38b80b7220a06cc3d987b90f8e1e2418a8ecf120a10542048f22920b3acc9f38f068e2f02dc38b8905220a1a041ef841500e124165a6841518010f1e21f8365078d15f602d98208677019c19d8361060e0c0c0c881a92b8e022c044801701860374521856b0afa34044b986a1126d0cee0c881a900ce022c04480170676290c2b9856b0bc6005c0a881a7066e517c4a688fb127a2414a5b433b832206a403381658116022400b83091486069c845820480cf06a406181a903220594033833b2c8e19a20b2c1a902ca0cea340cd15005a4c52326d2a11886256219dc19127d2016c0d4944511ea571c19d836d060e0e34340864d00b606447a283168d030644090810b2b8e09d40c88121288a016c00b85e728be39d4340975908724ef4b528eaf1306341a340c5e712221a0491848f586060db246bd5db1a3e116245bc5612daa0812417c9f116951f3e37d897d08d906a60d497e68d0339b4b8389688af320bc8028b4483531a0418383032e7203ec07e80170bce0c0c17d8191002e39fc5f0945f035241642bc8ae689e713cc7b94681ae7203ec07e805b0d011c5e7428ac907be26f2340c01717c206a4031836d1a5209621e3c53108c50e0e6ae8d811152354219dc121021a10f4273431b8322005c340410986760d1a02dc3830636064402d8127021604244e5856b26a10e0e02d80950636016ca27820a8637064402d88f4842f1b54ba342078ac2081a0d5cb9117265dd457140719dd23a7c1518f3c80b7085c24d84a101f603f408d8191267606ac0318be113ae016cb16807104ae2c4202dc21701fa03ec0d5806317c24d442b285810ac6513c4eb8e2509424cec24d811b0322005c18d8e310cd2212c58895fd13a608cc02d83c71c1a3a9cb2b80212b460e0c6da8959060e04521c1c79707061c5c596851f19950f1e00b80b700aa0f1c2a08e85172e2e4c307930707c63cd202dd3510aca158ca2788b700b626ec1e3c01700aa1f3c9e883c68f9f10fc52895372b461e0a18dc0fd01f6018c5f089d70236064418482050376355c334884b162257f44e98ce10f060154ad19657188604bc7408e0c8357085c07e849b094203ec08d8e250322005c0d5893306364d44a27856b1d2638c44258b1113a6093446b8ea128be2ff402a87cf1d4f321451e91dd1d4b3b441ec91c48f9f10fca3a87cf060228f44ac91dc9d432b8c2948b9691af085c07e80fb0942126c0d5831b0322046c712944f12664d442b1856b1d2638c442589d31886005c02a945f11ae45d41e3c43917360f1a46bc43f1dba235cbac830716c62942749c11b03220c2418182050376355c42589d300aa595c1b395a3188604bc740d7d109ae3ae2621c9bb11ad293e7508e9293773a9475883d91d4d0c6e10b80fb01fa2f842b583b28357046c0c881ab2c5a0c6c7408be113ae293c3344933842e03f499d849b094203ec08d8e25032224cc9a8944f0ac616042b58c431c622c44119824d139626ec8ba843917360f1c70649bb802e02dc21f8edd28ea0c444dd87cf0c3a0c044ac92bc9377517c4dd8e8498870644b9b82050376355c588824d1a423832499cbe10352069cbbb8f4f0a820db4181893286370de40d5831b13ae1a22038d62d1d0219a40388c429dbb)) (q (ReplayFast.packedGroup 6 0x16141db8a77031e5e6a15dc76b0cca005c132897914f9099615d82d30ed6099433242d3802e2a1c00b82bb150a2a04132974b14ee0e1c53842bb802e1d94332863914f2510453785e1002e297c54380170eca199431c8a79288229bc31a8a0529ea00741698a730576133c376869d14f50b4e3b2801705a629dcb6896ae85a70bf46f44265802e2a1c52f8265002e2a1453b863b14de18e453c82d306630bc45384265802e18ec53783750c7229e40508629150e14ec2588de90b0a61cc53882e1150a29cc53a8ab50ea2041c19887db0fe6219c13294510dfe083413c8b3b14fd0cc600b863914f218a4423883112fd0b4e2f096ae84df04940ca878683a7105c20a8fe8836716bc77041a98dd6198c2f3416b8a5611540b585570e7e536a031d3ff00c631e40d485dd04de1dac0ca855700c64ffc32d843710561cec1b3853313624d0459d41a98bba09bc3b5806303520bfc9ff8017003a17642e9857f1e960d9a0d4c5dd04de1dac0ca8017003a17642e981a90afe049c2ee817302f605f408682d3136651da0d4c5dd04de1dac32d81a92b9620aa0d4c1a90bba09bca35876b0cb6197c9ff84370bb2005cae585750cce33f400e81e30ce61cec6ef81d30366238409784cf12dd06ce0b48cdb0bd6308412c93411f3a3d6423682e32ba206ca0e9ccfd09ba0e0c178895b184209649a087ce83530494091c017125d018e2ee826f0cbe06543b58017003a17642e980630afe06a4198839300d252ecae38123021a26ca0d4c5d9002e00742e980630afe1774137865f0ed60bfc198839300d226cca5d95c680c71774137865b0cbe06543b585d90ba6005c2ba81d305fe0cc41c9962b00d252ec09093e9077a366c03181a88727095c9888c2083a7005c00e85dd04de1dac2e985d9072615d4a3581950aae196c21b96d527fe074a1c1c4d7195d0cc612f88b11841074e29983310e0a04544d381d3025e11a41c18473247a0f4491f4473825e1b4c451871a88d338443698e0687271774351426f872609bc5da4463806606d222dccd110a110c699a843502ea05b40bd8f77149910268c28ebf03ea427a1f5cc5114b6101a1f2c6c50e090f0e1e18b3285a30b440ed43c59ea239640fa8f8a844308841eb83e31e31064663681911d390e164c4862a84434b841ec8f3a80c7018c4d982211bc10e0e415845b0d690d96396969286871fa4996433d8b3a34a2136cabb04da185218dcb07271a2bf20c8c3d921f505fe75283d71a550596b5a8c1081c72944c2640c7a52a4a341f18efe81871cec19e861481730e1480c40a9897a16dc33d86ca814b0dec1bb8e312b8a24d203bc4dd1489016e03b95c7014a016cb288a5c814b029411980771bde05f402d8191002e571cb1685771bb602a405c85e70d9a0e0c23f83df1b0102e609386e909c64e6a054cddb032205f409395c72c5a08cc6f78d5702fe1d1c02d80b703c652d498993c701b636c49f6854b0b261ecc33788351aba35bc234906b11ae359a052c07714ba016ca698e8e814753446ab407780ee0644508812500b6348cbf3407780b601dca69819106c901de03b816500b6064400b98210bce1514b8786e909ce029449580a3288a4fa448a8ce314025a94a0a8bed0c2632ca052c0a501523dbc18b40a39a46031a045d5af01c6595a044c5b3079901de0b2805b0322005c03b80c30112022c6918a43288a4fa42b9856b14b2178cbe34077802e34a40b2819128965ce408d98210bce59f4371831b0872321403b86ad04be289c05180b882cb016c1a194d30322016c1a180c31a4605941e2819100b60d0c0618d2311ea05960c88164878f0714af3434380b606441a18365acbe1f9a020c11b00810d0e1b28343078b0c0c19d817686cb0c0c1b683438636005c694825908722882195d6731526191a192c93b1b1d0c8e2e18bc080e310d4039807112010b4e669820a84d75b749788bf8818b031428d8519161906a67b0891b0aea03820b4c58b276503deb04935a81bb184457a40c5987a149c5834077a5a65cfa038c4fb080d0106020807680cf347c628405b80b6005c033970f0bce15f2033d73700b706a4038808900ce018c04589bf0466016c0c880171352290c69480fb13a603742be967d0bce262c24b82570dc658ac07b977f02d208c406295591a3d05a61958219081103de37486eb0dc6208410c826b18aa1ab427c84f5094d0376038806700c606440d4808b0112290c07d80dd087226a418489d7002e016c69489bf046602dc12b9341304207fc3d881c502d215fc2c0832301ee06ae1ef8ed308163b2207bd0a51d8a19bc89440dd80e2019c03181910352022c0448a43002e10fc4e9805b01ba0f1418b40dd80ce005c02d8071032206a4031808913520c240458a4301f6275c4df80dd304205a4b2140dd80ce005c02d8071032206a40318089135234a412b8233011626fc52180fb13a60c2421f80f703c6010c4eb80b701ba16fc0ff87b1038a05a4a9b83c72efe3784b1586a90bbe0edc21584310656549c2c08c5908c61d3c28381ab12b20d0c1ef899a8357606416983eb07ca06ac4824323a25a3b3433790ac81bb0c8c747820501ba158432640f783c6010c03189d7002e02dc93881ff038a05a41b286a90bbe16042cb832512b211cc1ef80f6864b437477e88d90355037619280dc870b) (q (ReplayFast.packedGroup 6 0x16c0ab830902e2298457e818b16120b84bde880f0f22202c3f887610032031447e88b512a211a404c816315fe0df413b82c9264618544c6870d1a7505c617080f915fa05c45858767161a0b0c583417180b6298407c8afd0316055c58497bd101a21dc58685c70975055e07c8afd02ae2c1c58684e901f20cea0abc05b14c203e457e818b003206543b58437161a155c57f85070a5602749fa8b050f161bfc1f88829109213942128449076e0ee4b2b8b02829703e457e82ef15f103e60ab80f906065364583838f274a2c0a07cc6cd15c217342548b0722ea5a545868507160a1d4437f814b09ae2c0c07c8b090c1e5c0c439887f06621c6207ccae1086e04dc57f8af707e203e40b88afa82972b8400c814b086e04dc57f8af707e253f407c83b915f62c0c0b8c2fb0ce1052e5868b090bce188cab8401980b629840a5812500320c0c1c9401980322c0c0a583bd27d205c4583819511ee2bec35b8b0d00b6298457e818b08da2c2c57c84d713f911b602d8a610296049418483928297052c57c80191606016c5308b0d00b22b8418483031616601457e414b82e2052c583417180322c0c269817082974f94508809508da2be402d80c511fe06544e388f709c62c2c3b38c850946142437886f30d7217742ea82950886188c1ff814b0c0d138e50893e5032a23dc57d846d161a2be400c8b0300b6298426b868d05ce4bb49318afd094645d21c7c4d502e10066236810f00b6298402c8ae115f2006458583090d7a54049d29559160e2bf41c78d3b28b90066236805b14c201645708af9021e006458493ff15fa062c17884c9032a23bc3b58b0d071e2c142ab868d0dfe141c4a744c9960e12a626f81708033016c530805915c2171c2548b0709be0062254c75915f2016c5309501161a0b8417f83030d1a2bec57e86b328fa261a236c05b14c22c0418d8b0708da2c2402c8ae109522c2c26e84c916065404170830308fe2bf2264c46d16122c0402d8a6100b22b842548b0b0b8e2c343458503112621dc25dc60f0c9d12a6580831b160e0c2424095010efe125e58184cf161a2c2431196ac88ff30144c3447387e2500a236c05b14c201645708b0d00b629849ff8afd03162c0418d8b0708da540418482ff16162bec57c84dd116511b6580831b160e065458184cf08da2c2c21b88ab0bba0c242408def27ca1dfc35d8551254111b65808b03099e4ffc57e805b14c24bb457c431b89b205c60b88afb161a016c530818d06362bf42c2847316150c6e2a3837f063505c62a3817106370cec18d4171803261cc584401988da2c2c02d8a61031a5adc4308811161a2be40b8801915f911ce50d8af888db016c530818d2d6e2184408875f0b0a016c5308afd0676603a234d32715ed10a62b48b04877f2c1419d956a87071d4c307865085f30314427827715ed070600b8a61018a1854325837709922bdc57e83b70a9903c637c8507002e298421b8aff089213b458283f109ca213431393f4818b031458580f109be135c5838383160503c60788b090c762bdc31c8aff002e29840628b0b0c521d1417c8b0707062c0c35883b911aa10a4416883315f621143ee8793097622bc0ad81bb27ea07041c9c05915c10e0e078970116110be60788b090c762bdc31c8aff002e29840628b0b0c521d143ad95971072216442a8059111e4eb44148ae1115e32f49ff81bb07b62bf40e0878e81e3031458586290e8a5efc43d883100b629841c19809072648ea062c0f100b6110c0628b0700b6321404980f10e8a10b417c89c10c46303c40942f985f2191457b805b14c203c458485bf280a11a217cc0c5160e10b4bc6863d0c82016c5308c850e8a23fc02c8ae106121204ad0968327ca573434e85970a0a14ca078c0c5160e23fc31b86350e8a196c4e08c093041031647f854700b629840c683bf05f22c2431c86350c7618dc57f8af7161a03143aa8b0101e227b4581969113cd0be6314805b14c2063417c43bf80b6298431483bf1612352c2df85cb2bd62b821dfc3bf0ec611a62c28afc877f016c530863915fe027431d8af7031a18a43a280f1287a0e4eb4f8b02870f25d4581438395fe191457b809b0c8a2bdc31c8b090c521d14bc68b032f7e1f5443a81bb111e263c170938f15f60b9c57c437585e22be217cca031619006602d801916121db458682f9287d006602d801916190be63ad833714c2063428e854f10b2215c447887f05f2182457c868d27ee1ca437f93ff160a2b8417983bf0ffe41d458085bf1606043ca7a955885f30cdc198872080330be4530851d031a183c501872b00320cc4a728b0a86631a3457c42f98c1e147402d8a61031a0cdc5ca872b05f10b4e5ed8f5b16cd08562f88214858b5b7c2f642bb8bda5214a4a426584b2488c10f8366831f063c98742078eae1c7a0e9d5db040d063e0e996ed257d028600b818f01422a120c7c017031e29ec15d8a810eb6099453e94f5021e556453f82d314e20b14a7f8193066e5114074896314bd0b165408a7714be0d3c28682c485a7005c169418f802e063c169c2e11bd20cc453b418f802e29c400b82bb1502136c347818f30e629cc35986db112a217468284a8831f005c15d8a8114ee5b6454340a1802e0aec540826514fa00743b28a050cca510431486390c6a29bc53c89f3014229ec6828a8712ea) (ReplayFast.packedGroup 6 0x161468693ff01fe123406d8437098a0c6a027cde930e60be408d858527fe064c22f8563092e119408d83770eda196c68681930152013c7b78009068102a623284370866060c29a84670152037a24bc2f9077611941bb8de930e61db432d811b0b0a3434246843708ca14d4496448d8cb61db40c98377002e04d404c9175091a243430a975f1d6a022c0c1445f94d211941bb876d0cb6343400b801d0bca0a2448f845f08ce12361bb80170a6a14cc09b843709ea2eac48643bb8b0a4ffca05431ba78e14d40eb94c90a8212dc74d42f98b0a0ddc3b6865b29fe61cc0c982f907760ea4bae83190e9a51144e742f98b0a0ddc3b6865b1a1a03aa16bc03f09365122038c65f00e2161432c83770eda197c56a94ff27fe61cc00b82d7091a0d8417c831b07762b944ef8a8517422ea45ec818501d214a4bbd448d8b0a19641bb876d0cbe61cc0c98d631f4e055cc108e831e0a275218dc2d70b0a197ca7f93ff30e6005c1b0825314ea2b9417c808311210be63b6865930e60ddca7f83610776186c2c28ad5076603aa16bc65f30421614097865f27fe37a416b94b085a331c400c808314d901c63b6987327fe517c60394ff264637a40c9837705f207640ed8a5505a2309c0098015009a042c2b693db12ce13d4038917501310be6c3993ff28be301c99194ff05f20c6c4d597c68637005c1279475026909a604c943f06d661cc1bb93ff0b0a37a40c9866504b229a41348cf92a6e1e0c118806d10da2bba134ca69281602649a385b110420c6c1348bc12646238c16384f7145201c2240c37517662e5c1a78af4839f42dc2bf81cf051d11e687881248797131c26285b7079511c6356809488db0a5c8c444698856581a22cc4810f610f969688f2707b64bd2058cd631f4e18944e885f91a4251d4058427587ca150a0f8d47704ea07c40f0443f882a169a214c4152339109608d80a3023a039a1e3c8bb293d0dee051803b1b1505f602d80928147016c0518c152c9205f2051c05b0e7a05bc0518557014b016c250892e8147111c6ab81bb06f608141bd80a301490dee32f8017289e05f66ed89191bca102c6fe40a3814637e46ac83e31bdd028e05186e92b95028e05195cb06f649746ab81bb0e8e0ddc5dc40a3a6563a3c9958ddb014637bc1ef83d102fa1d1c24e84c71ace016c4f040a38e8e58a46f780a30dd21e841e393ed00c510768578f89048a47921f8ccc7002e2aaa1f6c12f19020bac650434d80b6110a1a3c34d068d0fa692e891287473bd41518ed685af2e5c17d82d7172204dcb4a8b7d15c610dc5c78a4917110b5e3b6943f002e29c45cb87510a8e137cb79885710fe0b5c5be83a316ce0d8429742d78a3a005c538818d0a8e1db4a1f833703260ddc161860901322e54ada94752a6e1be45c2831f0ee90b4639f873705ae0b421f3c737059a0aaa1dfc88911590ee616a8200876f11e426141f18ba6082a0dbc591005a0abc0f881b687430944311439396821aba1c7c05b12310e1e08e811b1bed0df622c820a86eb0dd41ae8357170d0dd6571835115d10cc639b876d17710ca64fa891711e50c6e15294c885f315b42fd8a3a85931d7436c40d581aa2902161c76d288109de544805916cd07060bd84c082e30e9c0a4c1490031058e2b3856308e24c2a0abc59d0b2a60820a5c017003a365207cc3a10a1503c632f8620818b303ca358e90817f155c3b584428133257c21f401980b6298400c809916020c6c58380c516121dac07c8b0b190a10dc57f814b017e342c2678b030e461af46768afd0382062c07840bf817e052e0628b0901322c0418d8b0701f22c2c21b8aff076e0ee41c340f981f22bfc04c8b0106362c1c26e819500320eac0a58d0b07722c0c08787e71e11052e0a5809916020c6c58383ab01f22bfc26e8819107e02fc1dc8b032cae56bc2248507091a1a2c58640bf903e1e4c40b882900b6298407c8aff013a0264580831b160e03145848019197a2bdc09b8afd031602fa0a5c09916020c6c58380c516120eac02d8a6101f22bfc26e876b003223fc1db8ac507ce205c40f88290f2632f457b813715fa0be402796610ac615bc6b1832881f30264580831b160e031421b8b08818b0264580805b14c2031457e80f9161613741ba847e81f303e43078b0c81f30264580831b160e192407c864f0b7e5c0c57083090de648849f9849681f30264580831b160e3214283805b14c2031457e818b003221d443d887d10361e44413881127ea11a44c38aff05c20eac20e83ef266a0edc1f383e9099e16fc9108b02818b0264580831b160e03e4396872700322be40a58b0b0b8e1374062868f103a224c36b414b832a0c1cac5809481f30264580831b160e03e45928b0a81f3171c3ac8099160200643298875103603161d584dd07d9026657c814b018a2c2c04c80f915fa055c58485c705e2465a0a5c0c5161603e457e81571612016c530818b0b7e2be41788a332f7a1cb4405888f0ffe2c32062c0c502962b840ab8b0901f22bf43b0805b14c2062c00c8af905c60cec57d980f2c22203c3c88468818b03e404c836d0676462a04cc0c501322c2a062c4c902e2016c53080f915fa062c0ab8b09032a155c586852b0c1e0efa04cc05b14c203e457e818b02ae2c2417097bd101221fc04c8b07190a2c3419d852b085102661808afb01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x145437f8133030e203c40487a5100a21fc0a994ab0826081a1a4caf101022dda196c9db0ddd0c3e10c832d02ea0efa073c0a3007a039a0b7c58d0b0e47a2084c63b2c9d02a6054844681f3169407c40a3ab8e04240518dfe82134cac08440a39b62028c465816f1bf2361cb168dcf02120a8c3368def0d9e0fdc23d805f1be505be0848def2c5a373c0518d870e7a05bc3a3830f08ca126c25084a527da37ac2ab8dff0cd60a8c49283f6861f15dc08442db810a0b4e0418018856317e4c23429380b62aca146cf35260e0f8c97e426d87c6477a120c05b14e108de5fe861c81ef198c32d8d0c8143028454140cf819e03da11ac2cf14a9067e43893ad0fda4e220bfc17f01fe409432f8ff51cde00b46ce88cd205251acb8c87fd08ca407c366866b2ba61d244b8417f9fea16740bf8f41007a0ac41699017046a403a0bfc079048208dc72a9016827310647a040ffa0420f8c73740e580b6111a06ac03f1ccd03261a0809e814b001401891c480df0b6c24983b50016003452b404380de288c20240058c12010caab91cf0816104c0218fc1266203542f7800500be3d22002cfe7000a303c7f840058572220c1a087b30f723f8440a93e10926398c9b88005019a3e6407284e107f2108c1ec830f1f9d010e8e7840b23724cc402195f523d5010e8ee817f23ba029424180d5057200d401e93310b1a067c8e7839f26a2534c2b18493019215841e68043002603fc1a480cf06820fd43bc888310de185c8a340ff9e5245540f3808f016e0f3a064d33129a6124c9a88567014a477401e80d5239e12c49ae80ff1e52016c15c81390f661ee43e393e126e20324066922b011e024c149806904660c349f391728273220c119809281ff120c15c858d019e19ac1a08451110620d430b888104d9029699880a52049000eaef8003079d03568e7840f222a03548e7840b2371035674e91cf08263d9401e81390942028c06a80fe8273473c81284131eca57d41b785672236443c241837121f6534c2499109019e04e4aca93710f2a0e1c41a84b1168504e6a698493070e4d74147828d2baa04e4b194387807a0d0c1bbc05b2bfd0dc61ec910e86df104c9a88f6486b3017c092426d88d6451a06bc10f109609b206ac0d701aa58ca1a4c2b90b1219ac23b815f107a20d43dd88810d32220a1a0c7b9006a0ae43cc433d857200d472d88828643197c4cf431bac5a26ba18ac0a3070d07be72481ee86231d141f341c18e8a0702056c0ad07f90be63a1835885a7016c80342b184a60e4a156c61b067907660ef856f034e158c15681d8853b078c6e9426d80b623b2134c2df056108ae19b829c83df187c51a40df8a566052038c1611fd5014e295940c809f013c038974b0c6e18e40c980df0242014c0dec17f2fa1037e06f987327fe01c4027858529fe37a40c9811b0379075ec208f8e837b5d2c60386390c521db4a208377002e06f41b092eb191609620ded45f014253d4a20801704da37dc7a78b7916d22dbcb7c8b7081bf01c4027974b2e0202a631c8098809f06f402783770326043c425801711d9013ec3994ff0eda4ffc6f48585009e02a41b08269037a093417c8079025e16fc19b82e106ee005c0f78437281629a475a822b0a76037c3148615289e58cc387969526262abca0a8cb703ae321a115cd27171a322465f8c7b189a3d7c65241ef825e005c11581ef0e5e1cc41698c89154e2c8ca7d8cb885a704bc1698aab18fa2c9c6278107030a026c3d4813119190b4eb108189031a298a0f7c12f1a4e0b4c29d81ee85f318ec6dd8a3a85a732245918cb906e21c04098834883df04bc3a881ef170a31cc6468c4509aa240a0f7c12f0ea2349c1b887012b7e1ccc44587d90dba07bc5e988f909aa0c5445740dfb0e6013c2c2812f1a4e02a4a7f83610b7e37a417093ff002e04dc21b82d305f22e346448c7b01be329217cc75109ae1b7444595bf170a31cc4818c4485a732045588cbf2df232b2115c017045509a69ff940b289908ae5968ccb156232fc0c29620837b02a4a7f836100e21db432d8269015253fc1b08585009e0cdc9ff9873002e04dc21b88210456075c5968b9719022ac40de8c52845731145c28b1b18e62a7c0dec1bd01063db20ebc12f0ea20dc438081d7171229c45c18ae316fa14f400f86b30c663ada0ebc1d701be2a7458c809d010604c429486fc83af2a8c58f8c490a52026c04181a582621bf206fc0df152e2c3c02c809d030a020cbcf801e81bf3d8c09740a9802e024c32d8de929fe01c42c293ff2816037c534876d30e6064c1bb8f4f1b2202a419086151d6a043c43681a5016604dc04c40df8b0a013c097987317ca1acc5fc8751002e2a249ff8b6700e2502ca26836f17e604dc41082d317b644d48998711086e33dc5f540a9845608bc6cd88e2809f16141bb876d0cb634349ff804f0b32179448f80a929fe61cc1d480ea81535804027c3771bd20be408d80710b0a4ffc0c980171916013c2d785e52ca6204a027c37705f237a408d804f077661cc3b6865b135e161468680a901fa037c21b848c81bf075c29a83108153005c1bb819305f237a408d8c8b0eda196c2c28d0d00e24ffc00e8a690152037c04c91750a56100440940df83260ddc046843503061a4403984a709ee101a054c04f07760ddc6f498730eda196c17c89af0236) (ReplayFast.packedGroup 6 0x378c1ed98471bf5024600e8d89046602446ee840d1bce17e405882b902fe367a058c233012237746c4840d1bce02c41d0865f1bf619243da87770b220cf46ea86d103e6173c1d585588743110c2158de307a237c219ec5f9003a14f429d8537055a34a432c8661067a13d465c843719490cf629c8537022613c421b8cc082ff0ad415782a31bb237546e882ad1a52036417c817e816317e40488ddd0b22118c3e5888303c60abc1518d9f1baa3744c2380b128bd05fe32c86610ad102462ce83b32e3205fc6f8833d1bd900b670080910742094c6e58db31bb2356c01688790f6620547ae8de708d2378c75d83d51bb90f263b3819c8743188c0488e01002e197c6e58dfb01263aec1298db31bba376401c88790f6620547ae8de708d20f4c6f140918742016c12880690122197c6ee8d5b07c237ea1aad57d08610d469f69523032a1d9c2638c84867f1c0c5fa8617199d0bce0c5980a85df32846678c53279e2ac20fed48f302507ee2338a6883cb1dac33241af83020f220a8c4f7169d02ee61589548117022c02d8a9901760b841838c5b031606bc1c0833702a106be02d8a99011602ec1848b7f00b2203c3c88ab71625054604580bb18960c1c62d8b13069e016c54c830916fe016476140bb8116161462d8c6b0eae016c54c818b01762dfc02c81510b7e06bc1c4880b0f8207f489281fa835f02ec62d82f316fd054605d8c4b18b62dfc04582ef02a2070c63385cb232d05469f887370d7e309c0f640bb81762f7402d8a9918d6054463281af18ce4ffc21b8c5b03ca31820d7c08b190a141c5ee805b15322c4c049808106be09240d7887b0b7e2f9a0d7c6f3181e22420a8cc6b01762f7402d8a9902a206bc633415181762f7404585dd27fe316c1aa938d09a6070c35e8c628177022c0a880bb067e319a05dcb130116161462d80bb18d50bce1778c4a835f06bc58940bb80b61dc454c408b8176022c027834c817731a40458c5b0eba016c54c818b18c202742c38389101e1e4405e80831625022e63482f309ae318c26f8c6500b62a640458c5b031610dc63385c72a020b844c388011896202c396888f0ffe31aa045cc6905e6137c632843709ae318c08781950fce022c05d83032a0102ee6348c670b8e016c54c8b7f0bce0164002970310f61e4405d80792d31022e0878195085610bc045818285e731a402d8a990b1631940c6835118ce164c2d28b7f06ca0bcc62545a598d2319418195a70b4a2f741b08c4b18d6315c3cf8b128b4b171c02d8a990eb6565c42d887717ce31aa2c9cc5b0b0e1eaa1a8c58b18ca31a40278c5b06a2316cc338c4a8b17162c21b8c668b17162c62d94d90c92179c6018c688b17016c54c8c6908fe161e1788c4a8b031a0c0c1435198960d44635457d8ea65642271c2a509c5011684090ab1ea242a484f80451d1106c615081b08ae7477c7c3856b8826472a2b4c9a7055515467f783e31fd1035ec068b888147028c06b4235814608d207bc0a301ed09d6051827483e3028c0f8454f8146238a1dbc0a3076d0226051808888b7028c22d4431814610c2061c0a3018515360518d408a97028c7b8454981463812292c0a30a49150e05186908a83028c462428981460a22297c0a3128914b60518b488a33028c5db450d814628c2285c0a310a5141605189e88a07028c59b44fb814627fa27cc0a30f5d13de0518b3889eb028c2a144ef81462962274c0a31a19139e0518ad489cb028c4fd44e381462892264c0a313c5131e05184ee854b028c15244c3814615420c0c0a30301130605188c88977028c46344b781462302254c0a3117d129e0518868894b028c339449781461df2246c0a310d911de051874c88e3028c39d446781461ab2230c0a30d49117e051868888ab028c3174451814618520c1c0a3030510ceaac845520fd108e02d94ba87fb04bc5fa8beb30122fba17bcb6d186e2dd2141c00b05050a1ea1a8301050e0bdc196cead02490bde48794e5050e0d1ca1a93c906021b345ce918b234a46b485191a30b2211ac3358697110e1eec0db8ec2850f0ff418086f3286a0a1c180805b003a0bdc2ea809485ef0ff4196890f29ca0ceca1a83010d7e0afc366870b17e20f9c9f281e326c20a145ce91ab2316428c01382f70a5a5f221fed435050e243cc17830100b6007421984230b6211442bf85ff07f9114605185b1140e1a92142c285191d10ce2cb842386020de2196d435050e60bc180805b003a108c2da832d0bea166c2bf44238602108c9f887d70eca188a211d435050e243cc17830100b600742d885950afe27441fed3e5191d0fde8d58f7f083246721f3c0a308e10efe39f8a1c86cb33242e3836485bf002c00d83be8397002c1f341758c32186c31d82df0432526c9ea8175039615fc5ae867d0e0d0fd6105865f27fe18ec02d8125142251dca4d821b297648e21f3c01b1a790f3e0ca89c6877f276423043bb80ce02621dac76b00a50cfe2ee833e829322c40a443a9802e186c30c87650cbe00745a7439f854e3b020b1c42b0fc502c606c82cb02c61aa46a2828b0ade004c02681db1af22474a4d80b087275d94623430f822a0c3c19d40ff81fe40921c3c9eb06e3013c185436f8146165c32f93972f5658742fb86a5306d081e103836f18ea0d5c640436f86ba0d3c66c4207965e2c641a88b3082a7)) (q (ReplayFast.packedGroup 6 0x21402d8a66810b362429b80b7010a2e2c2238d89008e10642068537124614f45a3853b16a6051c01480db81b618e42cd86610cbe18640bf4147808e36240728417009609d432f8e4e81e314f429b8b4701062b0a06dce3b085638bc1e88e4c819f1af41a8402d82d61cdc01640c19b12105c13a8e4e813f026427981130aaa154c03ec18109c9012e0238d890832105c72840479b123774023807d009600a42cf83af093e242c655809f1af6393c1ec84111c5a058c71c409f87c60f5c6b48163028d01f6014859f075e127c6b98e471c9610441ed8e350062389a025cd890a7614dc0258b530106016c566404b9bba00a42cf932d001e00241d7849f12163624025873f113a018428084fd02e60fec1e540618a7214dc5ac808300b62b4a025cddd0052242c9f6404780523774023804b0b3e14f429d83af12164cbc24f80090016003c03e8061013e18147a78259067a0fec27f8c1702e60f2a04fc0291bba167c023804b075e242c24f932f0016003c03e8061002e362429b8407080a568c21b809f1e9e09645c5409f880a18e467c822f0b62097ca089871094901f637486e50dbe1a6c282850d0afe1754ad185b1012a33e412c40619bba4cbc007800b0052167c1d7849f1216011c025932b0a7614dc2ef87b10b5e16c420383b72c3e568c4bd8cf904b230b4432836902e1012e32f813a808f37746c480471bce00a49958d9f0052303c025846509321044720844f106e208c2098f5d1ca2373432f842680974fcc0144047805237742cf932b1b12303c1d7890b08ca011c20885391b46382c6de80c11c65011e29c8dc11b52383c0608e40805b1cd4219402b8bee1182014c0291b12011c01e802b08ca0ec2015c047007a0ec46f880470056124c02583e3008e00ac249804b07ae35a4023802b092600b40188d771ada103c6bf404b808e513c0168e531c96393c2078e39006238b41ec8d7a8057012c023944f1c0214e4030807d1b56390c01580cf0572370a03ec04b1c020f8c6d38e3f089a20f43dd85c11b7d01866b88e01089a20d44408e010cd6012c023944f1af635cc6a6807d0572354a025c05b008e513c01e8e010096018404f8e4b1b8611ac226883d0f7606dc2128e08813f011ca27804b00c2027c1f183db1c4d027e023802d0062017c1f18e351c8e103c72640619c0219ac023802d1af635cc6bf846b0d9e113441a888100be1a546bb404b808e513c0258e3f1ae20f8c721404b808e126cbad40479c02012c0239053008e012c6928e00808f012c023809f07be00b406d8e46808f016c0258029005a38046c68e1f1c3a103c70a80470f6624640498da104660182023c0291b1a38040168e1f009638742078e1500b624640498da1008e08cc4438db90f76220a023ce010ee600b470f804b1c3a103c70a8713013e14f46d080471c2610ac2578d16808f14f429d8047078215749a782b91b71027e6b2804b013e35da06dc4151c99027e01684151afd012e0258ddc80c3220c6dc404b80c235cc02583d507c2389c04f8e4a81630f7c1e88d7b1ad210ac2d784f30985027e21581b309e602642aa818080c30f7c6ad404b805a39342058e34805300a420c802900c23774025809f0162036c72380311c520f646bb40db883600a2058c41b1c6d027e037849328d638e46b683e301e1012e6ee8061009600a470080b11c66113441e87bb083638dc02f8da3013e36f2058cddd005200c406d81e906aa595c29d853701610d5601883a106a907a6a3587bd1c8607a46b843a1aae61cdc0b54355805a00a403c853d0a760d549a08d1b0c2e096460b43558a7610dc21c835515a2183c56743558a76020c5ab860f16a9036e29e85390a7614dc06d8d2d1a3210dc697860f1a65036e0189656816334e45a9860f010634d400b8acc80c3104c014404b9c021194030804b1a4a40b43bf8e1c809711940148e01016210641aa805f01b6104c70a8cf10096117433d952286ab106407884831b4201bc2098da281e3386c03784131c6902c60788419016103c6232805f0f7a03c42418e3e83d30f6c71140f18f7a3692030ce0108f6121423290010efe386a014c02d1c9a00b46bf802d00c2387c078802907b238ba078c02d1c02120c23d8dad00be3942014c02d00c2387c0188e3b1afe00b40308e1f005a0f8c72985990052380429c8411075e0ecc7288dc51b5a124c15c80cf1c89024624d90f080c300b472683df1afd012e21593b5162a33c2016c02d009603c40488e151c6a0f74030402d805a012c6c4840d1bb901860f48e388097024402586230cbe37ea025c2271b3e380401680f129621674048804b06aa051c0308dbd082237020a3cd6d082235da030c2b908ca17043dc93e100c238dc0a3800080c314e43d987b710de205429e806107f210442af807d1c8d0d566c98d831a9217043d988151eba2d6c6c2404b9c0200b4078933b2e32012c6c18d991b2e0d546a4404b8b3a380429c804b07a6057c1d0883d1ffa36f21e9c3e31c7d0e8629c815f107a20dc3cd87bb10463af42e08f5d1b6e39546d7435586821702078c5f9012203c46fd8df107c6356a19ec53d0a7214dc60c84371865012e0258d7084eb0f74723417f89ea09d4278870509da16ec1aa40b199de3862048c05b005a38046c48db3012237d420884171bce37742fc80311ab6) (q (ReplayFast.packedGroup 6 0x1efc8dd4091802a0812044c1d928bd011e02587650112199431a94f5140a011c00b801d0dda1a74a6997c68113011ca278316810b1afc61340698eba0bca02ac04f1771011e00b80550eca01a404480150cb60dec0234069a89e4cac37695ff00d101560258a05002e015421b979280ab012c50280850eca005c00e80a904fa56e42eb944f008e1ba423384af0e0a14c2023c765005e011c02a873f09f5021604280172c6502163b28017003a021404485d10bae196caed806908a21c1425493ec811302140258765263e1992042c0172bfd01a639f86bd0111018e4ca8fcf07b2398a02bcea9045d011e2eb80150eca00bc37884c119b901161ec90a72392471c064901a80430d9c32b836c802b176432f85d3002e0074080802107660b64409865b002a198c022809119e2595a022c65f0bb200841d98101102601a4091953712f610bc00b801d0ba60b6400a80a3010a17740318c3101fa096403a89bf00ad0086080865f0ba6005c00e802105b2060440940218cc60494091865b077a4fa49ff8101014602142ec85dd0cbe174c00b801d265e51ac0048047129210d4aed810f00425edc0714021824a4cbc00483bd0cb6048c00b801d0ba6197c2ee85d9010a028c08093ff0cc651ac02384352bb62ccc25893e912920bfc00682ab001607fc0f189cd097a008425a825e8043001c2329493061a0084c26849f01d6034c70b80cd1c42577a010cf3f00420adc02282a10299011e17f932f001a0aac00593e9006205c402385750c0a036c36582590e0e13141b1806f0291011e44e8047181905c622887050a19048e05180988203040409181250202048c00b9633010a018c05185dd0bb24d4417f86a3047e38ac075937b06224fb2080c5d900f2028c04285dd0ba6005c00e864927fe024cb19817f03fe0bfc1bd93e9077a4d340808959025e5a44599828f0c16137c59a83f119361b046274101802e17649a8817f27fe174cb198093003a0bfc1bd93e9020210f414741018182093451f40a38202196c0db80a3002e1dacb1985d926a21774274845b06f605c2051c1011642155405141b7810a040459085550146018a080c65f0202204c00b801d0ba6060459041018cbe10dc59080850bb24cbc1d9946b093e124c004800b0a563dbc201893f02020f648e3410182020f6485391c901933e0c06491be810b197c04291df23b6105420d91b5289e3e1a042c085036e14ac0e680850cbe477c05384371f0e104c997853f2395073604285d90cbe4d442878437275d06de32f85d3002e0074a35850f0303005418b40858bb2197c04293510a1e026408bc42b062d02162ec865f03c6477c7c390ad014e104c20d8dc7076651ac8e591db0f664084232806f093e20d48ea808523c100560b181b30856002400a8117013213cc2aa852e82ff04940b8c5d926a201a401740918aea19fa042c66b0f46114a03ecc130a3e14a456d406980d2176432f807d2afe0ecc0bc407d80d2197c03e8577010a024437d40858bba1764c2280690cbe174c03195011846097c12c83f5010a4f1c0f04091873a0c5a042d35d11e24da203ec0690bb2197c2e98017003a01f44e980850ac22b1459983ff0766204a042c091010a005c00e807d13a603ec07e8069009e17742ec984514224f942e9865b02fe51fc0b8417f8bba197c132896d1862065447b40918bb201a432f8091076605fa0b8cd4712d90246562842b07661bea042c5dd0bb261148c98017003a01f44e980fb01fa013c2ee85d9308a28449f280690cbe174c04288f7021a0654048845716664da414889ef06da0a12048c5dd0cbe0994618408583c207c431d82df04460d8c08a918a80fb013c2ee85d9308a01a432f8017003a004c0e481cd00a201541e7807d232625049958091094213144ac8c3104be39e45b18d31010901f600b801d0bba1764c228013079e01540e681c9009e01a432f896d1272097c12c8e79066e617c0b8817f28a601f48ed938d134505feb5291b5083233320b8c4df09a604bc4b79657012212741954069802e57fc00b94bb0bba1764c22806500d207c432d806900d6176432f8017003a22ec2ee98450ba60f1c331854882d70b341dc41478822106c7914113a15e0a9c8ca40f182360252014c02915b1036e18482ff021e3ad436585b9040900de01c8037214900e601c8035203103064a3822b1a7e3fd205bc715204102c615281de810b499c86882a323f501f624d93e50a01018602d8a8e80973aec03e865f00c2166c3b2801700961b8425b862504a2094c0278301010a57fc0ec806529760ef2042d45f090249c2025c017003a012c30c83208097018432f86590b36005cb1a86250bee012a03ec017003a01f430c8309064101f6030865f0cb2082c4ce85f70991018600b83a90125012e3b2820b09f600ba023c597094a15fa014cdf11ab60f7c0148ddc805733ecb0e89db0b2e60dc015857e8053011cad88028808f011c02580b701620f546b9404b810a012c03085550aa610ac279811300f902de71380b1810a012c0308555008e0f74058404b808e030404282b1009502166c48047010a103420c8e3b00520dbc05b40859b12011c2068e3480c302140308d88810b02140a380471b1200a429d8537081a1064041808701ca192400b89f701e22b3406d8b8a816f0f7471c40858a6e) (ReplayFast.packedGroup 6 0x2f641158ba902622f54380834b0312088a098caf304562ea40988bd906961d5400b8feb150908ae1158b8117b22bcc02d8a8501365582115cbd90a8e337c5798b2b11d22ec2111c51d2f0507be5ec8af300b62f545d887711509027e215809e83bf183c2be4149849a26020a1c261296502f6316809b134202f43c8887b0bda194c3ac8d12825704ac66a8c9d05ce3442095c143025504760c3818b14c500ce01d81df04b200fc019811b023a052416c41df806600fc694819d8cbe6082076d1db1d9e0f7c8db40338066016c11780ed072e111a076c03b03be27e40768033041608042d8803f001207849b4819881db00cc100803b03be00340058657051627bc0e3822a806700ec0ef8259001203b430685f329661224a64819d044600cc2f3419d81da183400485f30076077c4fc94b281db091c01d81df04b200fc00480ed091200bc50a40ed8076077c12f833704b200fc006800901e615144f7825101da07bc16c40ed81e6179c2df80ed1726066418b819d07923dbc3b48b912a6e2e1c15d8b7c84a3002401f80f30bce50d4a6440f381e600ba0cec199062e06742d7851883bf077c01f82470cbe2eb418b41df848e016c2ca822f300e08042d195ab005600240ef4247807e608211dd0a51d120f8485841498292204a076c0ed029a2e9485a40b7816e4dca117c015041508b60488330845715d43554229873a3c4a111c76907224e843eb831d0a8105c6216817083bb18ec31b863903ba5d8210ed32311a64dd20aec46502ba11f210dcc11002e2a2a0f8c7572aa6265a089c113234d07ae3a8888d0e39008e3808cb5004507a620a8ed2839b09ac61441c5854239ba0a5c1c5289905269a086050a85041602d8314816f02dc22240f3806652ca05bd5db128101460289347021e3b048c995db07b2463a02ac3a31d1901160c5809d145652e2016c52b0059009e2b685650295003e46881e90b324cb400583b3289e16fc007814b308a15b42b785ab004e3174350805b008a0cdc02a88630d5602dc0758a63163a2c3c594818b058902de013800f0b32513c0f4814b0ada15bc2d5984518ba1a8402d932d0016011402a8259041a1aac431833705c20ecc07582ef039a020c5568aa1152e183c0794055a89e16641d9932d001a003c0a5856f0b5616b401381e90ada611462e86a100b60114005822d016e3d3c0e680eb00a902de0ab838d06d901561698a88808b009c0078599289e07a40a5856f0d42016c22383b304be4f4419d91ab06520cfa013c00f01ee005400b81e90b320ebc99683b3289e009c12f88b1016d009e2cc800f0296198c23b932d001a0be400a8599029616b4c228054801f07a42cc83af08ca4cb4013800f001a0ecca2786cd0dd21b8c3758105008a005c50280150022196c5ae83e704523d3c05b82f9043a03ac13b40b782920ca42498277127d01162cc810503e21ba40f4932d075e0ecca2781eb0292124c49f8045016d07aeb3e836c820b08cc37586e90d9a07a42cc83af08ca4cb4013800f00160ecca27825f04b2086c23b84670cb617fc123857f03c60c140f580210cce0c3407582231fea427c08290b48447574c81481b12311086e3a0985f002211d462e41f18dd607a42cc932d001e002c004944f263e576c23381f104be0964c2f86031b360a220f8c599265a002498f84671ede576c0f8821b0e160daa10ece891daa22a475f421ba65a003c1e183ae83e3166499680092bb607a41d783b3289e05242498cec83d3166432f83b313ba116467441df888e110cad0876728ea1afc5b041cd8b32052c7c385af1f060f6472c41b794a208ea0bfc005260d055e228831d094d054668f8de0829b0abc236414b8bca00542ef408f807a024c0478ebb2445015e2b082008067005404a81250cbe18ec00b804f142251dca4d821b297648e404a40118c76005c00e87650022005432f85d10bae011c02b80330ae205343eb860304b20252019c0110ba2005431d8467006604dc17e8a3b0c060542019c0110ba2175c00b801d0c76119c38286e30f3a1ba402b84650cbe011c3b286cd02ae052c1a388b11efe46b4851817f006622a4106917927aa11c4792417f91623dfc8d690a322be00cc45480c322f1055e0088017003a18ec371879d0cbe011c91c4151802217442eb8017003a18ec23387051b361d9414483ba80af004432f80470ba2005431d8017003a054437184670f3a055c51d860300ae013c91c41578602054600885d70eca18ec0a686bf0fae233c33a86a6829b00442eb85d1002a18ec00b801d147614642848a2d043a0532008c7650c7651040a881b70c76005c00e87652882055c37984a5002202ae0b680aa82af06dc31d87652882005c00e815709f22cf4184817e836f1d94a2081b71ac61d94a06804f2882158c31d80992a6e02cca3a85bb293639540e5c1151d4506de3b29441002e00742b683210612013c2b18b4f0d7622e431d899d092a128c5cd8d1f036e14b41de949a836f014c2789335013105460a8856d0bf6258451d83090eca51040a8969d0de5054600b801d0eca055c0a8402b8ab600aa0c0c1cb2c3d05fe3b28665147617ec34e8b4e829b1d942eb85d107ce28ec1df860300ad048e1d596fa820314a42d0932481c70ad414f40db87d62f02069c72b227d032613c95268153176c0dd945e8147)))) (q (q (ReplayFast.packedGroup 6 0xdb417b8531036d041e3308015009e0434099833b022a05d400a810682673b0c8d483e32349043600a836d06ce05d4083c37d037903be5288e0c81d3089c0ce40a3a7ca13ba015c0150055008e243843f0145006657880231776016c5418185020e02bc0778ba700322f3c28d936b10ae4e9c2bd8b928033041c05780192c36041c0578019175e03a45e186b100462eec268971f17ad03be0748bc3020e02bc35880231776134402d8a83030a2e4c34780ef00322ebc1a782f12c9503be08380af00462eec5c9868f01de03a45e184d100b62a0c0c28bcf0a364dac42c8841091e1124225952d1791041e5c9810700462eec0748bc302662f3c2668bd702ce04345e484492a59041e0118bbb01d22f0c0998bcf099a146c5d38b9301de041c2c28bae826704cc00c8baf099643fa099cc85172600645d7834f00462eec077850700b62a0c0418155274e2f5c40496ae81d3008c5dd80e9032a00645d78bd70a4e0d5c0998ced0892025c17096af1726202c40780ef0d2621043d289b9092210640aa413381d200645d780af267204cc02d8a8301d200645d78bd700462eec29383572d5e33d4407413380462eec0778b9281d32f5c5c98bcf00462eec07480af19da112426c810d8672610c38440e980462eec077835d0a36016c541818526d6215c9d38cf28047008c5e78af117ae016c5418253172502ae07480ab293503a631f8bf10c861a72024c5210091008e0698af1003203a45e4852b00462f5a074c05b15062ebc5eb835702660592011cb9300b62a0c0418019175e0d5c64280af05e25abc124880e8033016c541802300320d242c280af01d22f5c3a880930c460e140698a391fda14ac5e440e997761614057802300322f5c5c980ef2d9d008e9e8876f00b62a0c0c2833706c22f5c5c98ba70b0a02bcabb8b9f05f60434a0694130a0e03a40114165975e1d5c069916c82a3061404180bc82931ae43424107a85e4ea4a1940c3802a0dc40618149002a0dc432f80f7021a0654911825f002e2392061c01506e203dc32f825f059a0054a05802701ee488c12b80c30ed6005c32d84512c660c9c14840c3859a041c11886630cb637240614149802a502ca2680f70cbe097c0a88655002a041c0978149034224920a4c107289e03dc32f82570292143a0a8c16501ed041e027809901ee041c00880270cbe097c12b944f03e2054410c82e1002a54dc29a9845269207420a8c219095e12b49c88099266a0c4c0a841f181ee197c0b2c25f2446005ca5d41078c76004433184e881ef005c04980c98cbe003c16c881300cf027c18b40298dd203da00cc05b1522006404982db184a032461784cf1f0d006602d8a91188209d461f875100520594608980f101e00642948a36805309d461f805b152209ac00c818518820324617969505b630d409981f10ef62ffc1b98107041e00a460e806717c509d602d8a9104d600646208c850a5630d416d8993164a3042135c05b00322fd46208c3904a62a42064c05b152209ac61c8019019230940168c41186a09d460882db132509d61358c39019230940168c3518820064c158c3f1abe07c602d8a91030a03a4bd68bf4819309ac61c80c9305607c2132c9790a4907c61358c39032a51141358c3901922fd461f839706062ddc17d868f08ca4f1c3518d0f2992236a064c05b152230440648c3f190a0a1c5ff8bf50a0e00640c2869f05c60e0440782db04910326608805b152200640c28c4102ca149c992868b101607c43f58c3504ca2fd41b680ef05e2032415e426b8032016c5488c4104a62fd2132c019188230443ab818718160d145fa425386ba01c2128d56f0fdd077e0c2808303bd093617a85c912960e24396947c81a7016c12885170a0e093457a851101a62bb2126c2510a52144c1268bcc84a311bc5758529177d093628b8507049a2bd4069d17514be2ba40c58c85076a02bc578860f15d22b8c1ba80d306b5093627085170a0e14a4543824d030a2e5c8ba8bb3090232141da80af17ae0bc4bc2880b111e263a126cbcd005a2f1a125d3252d5652b2038c75500e25582123c2cb28bd02260f18088846b14a4b578357193d08261048e61097e3cd2115c22f0129088e36a80ae84430fb422082e305e2339a0f7c14d10d5038e071931a8293052451741cf8eb22e8a0b9c1730469069e0d381ce83130534675406380c6286209bc2211a9d04c62948d74819751d41919536815f2f64579805b150a07bc5bc80af17aa184c043835f0a521d4c0c48249177a229cb6d812e815f07bc5bc8af3010e02bc0988bd1002e04dc5428b81030a53e404d878d274e1f44412887f17b2185c1af852904965b4c39081550dfa10842c782b90196577a0f7cbd902622f44057805b009e2a145798bd5030a1d4c097835d03122ef41a297ff175106263a9813117a22bcc02d8a85030a02bc3b780531796183c66b96a6815f02bc0f741018c1e148c4e4913e815f2bcc5d8818916f22f64111863b0a52005c66b83570eae04c45e8876b0202264c8b880e917962ea410c949b26fe4f540578399298d088e5ec801719ae2ec41ab8757150a52fc5c0418997622f6400b8a850316292c407808106a614a4124413182622de42a38cdf17b22bcc0c48bd5002e2a14024c0492aa205841d2885683132f64579813116f20d7c9f1413195e6) (ReplayFast.packedGroup 6 0x52cc06894c903f2098484f82bf0f860a0440287e50fc220ec3e4889b04260844854841f00ba0fcc0af84eb215500d6011810d02fa0c140748377006a00e408180f300ea39bc80580ed012103ce46d8d0f01db093c076407580ca08cc44187b30fbe01d412780ed2fae0d0489581e71d9503b62cc803d29660344a64944305ba09a43a08149195101d6a2f8089057e0b2c03a403986ee05f4119810d004600d401c40cda0162e642458d0e8073010401c8ed31d8a0c5c033c40b013e3b2201cc23f01ce010471081f5025200e43dc93e1019a019c28740cd806e0f7c60d8b9901ea0344066917a81cf39bc80c83df204100d601495f52f8a5f2a011c10d02fa08cc18280e906ee0104079802303a2040c03280ed028600a42e2849928be05bc044823720c20afc167885f01ce102401a838b054206e43d987df1ce609fa0a1c041029e07d40f3815d0286409a0aec00f0009053ebfc8ed2828747b48b5909723a244cc0a1903881db010485990af081e42a2011c04101da008c85984152149008e020814f18362e642df802901a204a4011414f81da01040a7841523bd053e02083df03d104a613b89e501a203aa079c0f301a603b2079c0d3021a00f40ae810300ba05f4119830501d2010481190af22ce47942c681b12d46460c3d987c7042a0c3473893c90956534a011c02303d203cc8f280d3212e06ccb5240f3825203cc0b34129a37a10548f340f381e6270c0d98d1c81e7034c20a8129183645eca6482bf029d016e02d80f2804b0594012410380b6040a112c165044902ae0b280aa823b016c08e417182ca05c218dc05b20d102d602d80b485a3016c168410980b6042218ac165079d039e02d80e68087059402140a180b6028209ec16502790c4e0b283c6817f016c05f426f82ca09ba188c05b151901f602d807c861f016c363430982ca1c1a11cc05b047102360b2808c860f05942ea413580b604d2182c05b30a50c060b289ea85fb016cbcc42f982ca274a17bc05b15490bd602d8a9e85e7016c55842f180b62a82177c05b15390b9602d8aa685c7016c54a42d980b62a22169c05b15790b360b2857e8593016c54b42bd80b62a6a15dc05b158d0ade02d8aca8563016c55642ad80b6298a155c05b150d0a9602d8ab88547016c56f429f80b62b7214cc05b14d50a4602d8ada851f016c568428b80b62b02144c05b15ad09f602d8aa884f318e4ba5414f8cda2cfc14040f380322e5c5388ae303be2e12008c0170e96004400b8a05001e0054017854b01e6208435f814e83cb10dc0178ac51281070e00b81e4810b1d9400b81c327e2510404242779a1e242415c900a84eb1a2c35884d12c9509ae00b94f4826304c4992425b8a2a061c4c9824b06ae104c3184253802e39ea127c4932be108d62df82e10daa070c0574231802e188a083c08317ed038600a9440803b204c00bc0170082041c04a40178cc2196432f8041045e183430c8017003a0c8405784e711d503560068c8501c9003611a80d5077a00341188235001e0c0402d801d049e038452985750ace31bc072424f80b600340ca8446801b093c0068395001e1d94118804112ed093e3b28235001e08c418082ab0c7201b211ac05b003a08c411a8253049e1d94020800f0cc9094e373849f0b3e1294b4e96e50afd093e02f80e501d608c41848307001e5fd4127830100be06543b393e909c6517a127c05b003229c45c38ae30ee22e5a11ac00f181e58da10fce7904b2087cb184231846257ec09242318de6127c2cf8478844f2c5c1c9417982f255fa107c09f2f8d07a676781e91d89080e36880ae83e35b7c327419f833e073a08cd35d117a04642c041d588263c7a0c8cc6d0322443a047c05b011d074602d90e6836f27e41b641af806626620d0c6f328be067647580ae831b196c216834c82eb086459d4025804a153c1384039807206e207bc04104be03da0b9d0c30532444a0b2c05b0039052e359816480531ba4014814a82cf408c20a901882cb0b24b1f963c82ab34dc45a8d02827739dc1508eda8267005caff80f2821b016c1bd40e980b658ca06dcd75070102b60c682e48127020c11a40878a9a0c6a020c041012634a409d82ad010e065402d961d2f560ecc9968f05077a00241e686c88127010431140919fea07d481240878082039203ac281081101b600b801d013201040f286350c6e3d9c3b59441032a013ca06805f02425e7404881fc809701b403a84348083021c083804f0cbe0104049866101d2517c025830b059606f4099830f26e9012e31c861b0c32016c00e8301009627ac008937501b602b49bf962481d31204099409381d24fa432f80870c361864083804f00b6007404c819503fa0484a228c6f13d600440b981af0976096a020c661020e021c19b861b0c3203a4027805b003a010431c843706ce024c386831d0a6229448c18bfb215e408c1508dd680831964043824f00b61abc083861b0c3203a4027801d01320d9c049870d080207f40ca805b003a31bc642812112ba0102049c9a7070e1142043c0e901264fa404340938cbe065407493e9086e51140d781bc810f016c32f8107009e024c170810d078a60842ce8b5b1d06021c1b68333068d021e16d8155010e07520aaca6514ce080c535410d9ac6024c170801d0b060b44448859d075e16f45ad80d31292)) (q (ReplayFast.packedGroup 6 0xc1c27d80710be6016a038c32b00f901960ca81270216013455f93e5069a5404038800f0766017c16b932b007e0d0c137940d0ace45d439a87392baa1404734804b0966019412e8295047a61445fc4071832a049c0858abf2a020e5c03885610146576c50681d3034101c602680b72d4a04ac307822080a3028c2d785b70de9010e3b58090803f0bc458e8185003e012464e8083013a328200fcc93003e012407282f1163a32840248c9d0ece035403c81df0bd2033c0298c83188e325c64a9503099e05f4091401f80a20b84024801f192e5404072401f825e135c1788b1d003e010c041804d1fd101460288c92808701240218c9c80a304bc0248c9d05e22c740c2805106ca326a028c2f1163a06140248c9d025e171c0ca807100f2020c05680b32a6e026c0288c830282060a056c049193a0bc405e8c4680e32c740248c9d025e171c038409b963a012464e82f103be3282038c2f1003e3582024c049163a328417884371926007c0418529019a3e243c588491f0e065c1da8c95075613742678f81025e031464b4049963a326c650955110b6189c178804917d253ec64180712ac202b419b809b29e6311a056c0d105e2020c28f8ab7015a016404d8b870122311a03cc07905e2327465080b5163a17a40ef80e0816b326464e8ca117d20bc461d8b1c80f30bc464e8c99192611cc414887107063282021c60f1941007e00f8c9d02fa0bc40c28079008632840ef8c83013a540c649409d813a230a021cc9d05e2311c2f48ca0803f05f41bb82f1030a01e46508043086e324c5fb878b0f1a4eb44148849274e065c00f8c8301da311c4a180b5197a39ac1f7820d294a26c459d855526f612e4016811881db1c343b5863b0432192c04f809102ea09cc16a94c8808732841788c9b2ac2026c62381092886108c64d804305e23284a7d8c830432526c12b816d02f6000408f40e780020492070cc832a06311a068c755194103360c28106810f021c2a040a7802e09e204fc0172881025e00b86648123005c070408b802e5fda044c35702a501fe3b2822c80eb03641f4406782e2142a030c2331a0d0156361805480bb04f414240578c92018402e821a809b010c03a80170ffa01d402080670792005cad086bb2f9a015c1008595060217e435c89d10d7e1d9c5f8850918be2d840268435069901f68c981ef02e501d6033804100d71bcc105860d0339019e00b8c1f002e010c2cd8a0b0ece140caf981950ece005c0208557069a128c0e0941280cb0aa4097801b92ae085c98486d325f5004e009801b034d010e00b80e48073005c1614037a44606ba012c04308bd000e0328039072e0a8c01c8065009e0a7c3ac819b006e225c43e82a500061acc18182f30556172436c82fd22ea5a5401181cf057a00944c78d5f051d009618180fd01f6046c250898500ce004c2a781d90049019e02082c71025019601c8037112e0a9400182a30522137c490804f053e17241558303232500e6145803905220a94001833700bb01f461b4039866e0a2c1518299030e0d9c1b68039086e0a7c2e382c52a060af201cc2bb054a0a2c151803909ae0a3c4bc833700060a6402e829f0b8e264202ec0170ed61994007801506e2079201cc2a3054a000c14580370eba225c8c9960f126201042df829f086e000403680a6806f0a9400182a3066e204401b828b2f0a061c14c4037854a0a8c01b829100720d8417982d3009e04b414f4039806e0a44152800305460bcc171803923260c0c15581ad215900e6179819305c61f743e287f5054a136c26a82b7051e025c181804f05560a7c0d685c9271207e415e81bb299e511424680fd01f6261201bc2a505321dbc40187f50f4e000c151833705e60e5c181803706c20b4c13d954328a20a240ad805322ea0adc2839726806f013c14f82ab05321f4c17181ad28d9000e15182e705e5000618280230002513c10281bd05fe3482000d821021a05f40118233060a0ddc19b8079008200a40ff831703c605a401b805d036a1ee49f087b30f8e08fc0d98039236246ec8b09019237a04448948ec520724f9c20782630006069400040398356143a01ac04f2cf9008e0329821008200e4032816f006a008c086817d04660c1401e839500ce01aca69849301fe5a8c3d9807f00ea3b541a08eca80ff478489691df22ca477407c91d480eb0f8c8f5834123ad01ae21d937480cf06f4032c00f062e00d40be82330072043401b802301d20ddc073804100ca3b4c0338ec480cb01040148e21036a1ecc41a983f2bb612c4020802900ca01ac25e823f036206a498f815722f501ae8d994152c2501961ef809f0a1d00e601c800f00bb429474483df215900e674490b107c642b201ac023006a3a2401c90b52bea42b41ef90a48073043401a8ff5060a0ddc01c805d020608ea02ed0b128be019404482bf0596427c81f90ac807305f40208035216604347fa83052122008c1198377007201d403590a900fe513c02e407f849e102c852407582fa00d41bb823300460c14848810d1fea00e402090b30206429402e8075081642a203ad391075a17f40fd405da14a0e6c3438e89019a420402090b30b1217c40d18ff5046642ac335805d0f9a1eb40df889b21520604256808a80bb429441d807f081612c4b398163215100e62df8041216617c428382e10376) (q (ReplayFast.packedGroup 6 0x64c1cb8585273a0dac3518a350e6a0c7c24e8cb1083900360ca8015001a0044090810b03310036087800d1abd0196020810506da0cec00283f680c7183c00b4015802a035200cc0150031018600a806080bf00541fe405b802a0e1202bc0151479014600a8544809f0054b98404b802a179a024c0151651011e00a8c7e808b00541584043802a32ea01ec015199d00e6995803180526082007cf87008e3e2a002c03d0086003c0188045000a00e4023c3e31cb100c6022800507c6104c0238ec900623b1a023c04507ae0012022c005008a104c8e5803123820f6c76640458086003c7c38039abea00e2002c00f0009010e00780432b6200e2021c0431f12103c7c2803100c5010e304841b309a478c0188eaa807300e4035402f857200ba01ec04d002d00be01791bd065225c40208017083200047c7402f801e3b544b88041002e0ca48f580011f1e0f6c50980310826474a012c0150539008e00a80e4803b038c46e801b8536462200bc01b002e3b4a00dced3001e09b48f44017a3be0f7c8dd40158046006c00b802f0eda3314017876b0eda008c00e82e1002a2f7c0118025005e1db41b6833b1db100be012826b0116114431c801d00da00ba011c025003a013c00d801704be09640118015011600bc0368639086e025c01e836700420c7c03f825526ea14c4077403d809e006c00b81b6805f005c00d80231025009600d80c88017002c092401d8046007400d801700e900760118025003a07dc017801d0b7e094c00a8025003a07dc05786d5004600742df802503ee285c01e401d8046005c00e800f0095007600d801c805f16fc017801b002a005c37d8085044500f600d8015002e25943798202804b008c00b801b064a003c135801b0046005c192800f004a0b0400d801701363a7a012c01b0046005c192800f1e42005411a801b002e0092011c0470046010c00a8437008a029c02b80491d8200f40f6842b16d65d64057947f09be489201ec0430046011400a843700a2021401e809f0e6e1834bf6403d8086008c022805700a2064400a808500923b04053843711325d64092803d03e64cac1578f3a80af08a40174045808a5f1c028c42b008501160218015008a034c21592bd00460d62022c60d0047010c31c804700461d9404b4023802a0dc4021842b008e029c022843705c2006c00a801700c651fc011975912b20124028841b1389014602885cd061e134c0aa40519e2a016c607805f1aa901261f183d9014a0192011c0430856011c0c8801b00c6011401180170f2e106c95e8c0f00de017c09b83e5114241cc73e83db20b9011e0078045822e010e9a080430036005c12c822a8087013c00b934100360964021836d01ed010e0278015002e4d0400d825900460fbc32480430eca0a1c04b8c0728be02845b782d116da2d9c34f80448087013c00a80172682006c12c82e100461924021863b03ba517c0508b6505a22db4057831100d1010e00d81c306da0cec02b82db1efd008e011801b002e3d3a011d5f90036005c0de800f02f1006e00d80010046011c061801a8047011c024801b009e005418581fd004600040218481022a091c4d240438036000404792708047008c024801b009e00540fe8043095e014400090a31d8646a40fa80c7002a034a028c1d109020454a528a5117f5008e024801b009e00540fe804305c2008c1288535234e01ec0a2865d09b6241c3d5975125fd0126086801a808756c4c10401b808e005400d8094807b3d5c024401b80360054099801b005e010c00a81252f8e00ec07d93210439006e0218015007a513c3068159024a02bc06984a10035010e09282830845005600a8043021a08ba021c12500ce005401cc001011d005600a80710086005c04c80791025005603880150072014400b807d006202442b983e300e5026e3c08e56812300540388039002e27e203ec015037901c603880171da609b4028407180fa01c404884131d91024603e805100e20f8c2b5407d80a239641f18f8680e30054038801506fa5f1a03cc01508565f1a03ad1991efa104c8c8407386da0cec761405180ce00540288005800a01c601881bc80cf0054c104065802e0f6401892de80b73ccc1ec92fa80a3005400b91e8809700148f4403f846608c2013c397009e0392012cf1d2d8e397a008c00b00820044086804b00be5804012802707c600fc74c8885051900fe2a88fd7081e3f92013c0271cc239742078e64804f051c0ea828c804b00147c5817f08224bba008c00b02360e3c008877f0766017c16b803f2c0200c407d856522ea0094039840702822d8c0e5401180a201040ca8027002202fc0c7820908560f7c1ec92d72546106c7db4027990a083c0c684668023083c013801080a3065439a860100225032025c041102500468ad85432c9a060a006cc850ece6094132921680170034005876b032a0042006c00b009e1daca808195281a049c55f843700be042c9de80b704860054be3400b832a28440258497001600cc1bc400b832a28440258497001611549898065190a00343b3804d00a215bc2b386b900ce204a028c1951422012c24b8065190a14cca80876700a2049c1a68a09065e0c1c01980f080970654a8080650ece014455f8075190a0034093810b27ca0d3425182f92b421bcc5f885090d720704025833507fe) (ReplayFast.packedGroup 6 0x50002001c1ef8002800300048524007800242b2001ce89000301340008011024900060018001002e002c0048039021a099c00280128003002c00b800700b6000412f810d004d00060008005001a00e4011400d80020082004c01f0052000c016840903ea0712003c00b00120014003801b002a0f7c006829b16a1003600191ff054e47c2003c00f001600241058201000a0034015800700760c6c2cb85b1000605f4074838f06ee4f941898d4706121ce44d68366800f006414b8003000d003e0048124801b002c001814d00aa19dc00740098016000c0068025001200a400e4009800615e48d48039001100960008041000a00bc01c8024805f002c006802d800603ac01487fa8043000c09f80170832008472c400d801a002c001802d00720072016c00d0016009e00180c0801b00040068039000a0104012c00b0047000c00b8267002710646a1400d800a002c011801307ba0032011c00500160086001813f07be249a00fc00301d5006e1cf8ec2802b000c8c982a7052e4802009c0030275003600180151cf9002600182b50035000e0028009000600a401c800c8007002c00180128013002c0048003009a007c04a825704320cb45ce401f8006002c0048201038e2e7492e81248013002c0048003304200a4009c177056a60fa006c00b000649c415980b88013000c005800d173a04947568095009a002432b400d8006082c02682010b62002c00686790b2e291c166816b26c20494756803700ba005c01d8013050e579a009c4a328b2044c1538428801b000c5ce800a8013488c21140038026002400f800d2eba4974001804d01b2008401d803301fa01942c281cd03ad00864c2845e8027007c006954106320024354856724ba036400980950066404413880ab284600940ce40138012007c00686a90cfa4dec10081c927da0662004c01f001a0024354867d2eba4dec009845f27da00849e3819880430414026808d0042013c1c6808680270024006804d0002087a004c01f001a1aa492e80090ade076c02881a08013007c00686a90ace15d42b79541009a08040f08013001208941bb8020801b008c9c2800c80470bfc55f8022803f007c0188124803f039c092801f0016010400b802f0271007e088800a802300440114019800a516200ac2a11dc50036011800d002207f4092400f96f606243c2400b8046003c00a801f004e00b402c800b06060062016c023004e004400a801f164a04bc0cd800b288a0c0c01a804300ae135c7964027809a018c0138023002a007c592812f0ede003c01e8cb70eb20e5c5968185005a2e5cc1188df18a632b402982fb019500b6011801529b2007a013c023002a007ca6c8023002a007c592812f09ba009c2e3804b23b9009e0248023007a005400f8b252dba1194351800f27a20e5c00080831f1d00560118015001a04ba00ac047008a0054013837f001e00b401f837501ad00b61bf800f005a1fdcc0682eb040d00b602f80610b8e003c0c5802318ee2c7c175807702960d5c99289b719461c4c407802d0492329c209824a80bf003c26b980908fe0bac63b403f80460054023800f0b8e02ec02286cd03160bfc01f805f00c2602458f8357264a0b1444f880918921cac314887f05be16a418a8ca280c3003c6528b2306ae6032023c0450d9a003c00a802706fe008c5cb8cad0fee6024110803f197d0116366800f002a0dfc02285c7165a011c19d81152a0605441134047808a00542e3800f002a062c0f88613002a1d84007980f100e1fe4596889f0c521cac0c582c518a62fe4a8180831922535cade4045802a003c0c580450b8e183c0f8404586ae003c00a818b06fe008c2e3833b022a540c113862d10020b841758abf163100fe17f9500802b00f4007801502620122013c03f008a003c0c58023190a005401380490a0e0ba406d4045801e016401e818b025e3d5c49481610126012201fc00f03c6062c01f812f00963d5cb1e880b0f820164054403f801a008a013c0230996011a007c00f05ee008c0138b250472007c08e804502020bca007c02700462c941568195003e0bcc06f800e804f0bcc01385290559009e030803f05f6009a030c069048204bc02282ef00c2067c1644061807e008c9e8803f00460e5c097806904820bbc17686b300ce008c01f82f300c20d8401a82f528be1c04991806b05ee5b7426e81ea80d71dbc0298c51026901a601f8303004f009c01f4067807e60c4011406180060b6201fc01f025e0bcc156811d007e0bdcb6e806100ce0bfc03b82ee80cf04bc00f811d00460bccb6e80610472494c149950104ea0b92030c01f008a0bcc3a9824d048100fe00f8023055a04bc01f82e1157e0a4a01fc023008a0bccb57880b0112223c13e802d131e0b9200ac03d06ae0122007c25b04f9000e119817d0466003c01f890f002e018400a806700064c74abf80170da600d4ac1406780064c74abf80172b0a1b3c03040159c7a003e02688b0800708cc00188b1074e166c5ad40038466243c02680150052005c0018245001d000e7a782332b9e364450680171ea2000c014823306da0c0c0c982fb0162517c06e801880072834014823301020db4181819305f602c4001945f0c22006200ac233009a04941b68f4f0466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35606 : (runProg 6 (evenMask 217) (s35606,get4 s35606 0) p35606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h76 h78 h82 h88 h90 h100 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7045 u82 82),(R u1 Z5 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4542,(R Z7583 u108 108),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1918 u102 102),Z5350,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3842,(R (R (R Z7174 u24 24) u82 82) u88 88),Z261⟩,⟨Z1259,Z4780,Z7703,Z1259⟩,⟨Z2151,(R (R Z5520 u90 90) u126 126),Z2151,Z2151⟩,⟨(R u113 Z2956 113),(R Z6746 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z4128 u78 78),(R Z7266 u82 82),Z512⟩,⟨(R u76 Z1430 76),(R Z5081 u78 78),(R Z7846 u108 108),(R u76 Z1430 76)⟩,⟨Z2344,Z5739,Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R Z6836 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4346,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u79 Z755 79)⟩,⟨(R Z1627 u24 24),Z5220,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,(R Z6026 u68 68),Z2541,Z2541⟩,⟨Z3328,(R (R Z6949 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z1058,Z4652,(R Z7607 u108 108),Z1058⟩,⟨(R (R u38 Z1950 38) u40 40),Z5397,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2802 u102 102),Z6564,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1296,(R Z4815 u90 90),(R Z7736 u108 108),Z1296⟩,⟨Z2180,(R (R Z5541 u90 90) u126 126),Z2180,Z2180⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6763 u68 68) u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4172 u78 78),Z7305,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1482,(R (R Z5108 u78 78) u90 90),Z1482,Z1482⟩,⟨Z2364,Z5839,Z2364,Z2364⟩,⟨Z3202,(R Z6860 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4396 u90 90),(R (R Z7514 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5245,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2593 u82 82),Z6131,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3454,Z6974,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3710,Z7117,(R (R Z87 u68 68) u82 82)⟩,⟨Z1093,Z4698,(R Z7638 u108 108),Z1093⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5416 u126 126),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2849 127),Z6659,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3978 u78 78),(R Z7221 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R Z4858 u126 126),(R Z7762 u108 108),Z1343⟩,⟨Z2235,(R Z5577 u90 90),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4222,Z7343,(R u79 Z660 79)⟩,⟨Z1505,(R Z5144 u78 78),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5868 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z927,Z4450,(R (R (R Z7534 u24 24) u88 88) u108 108),Z927⟩,⟨Z1791,Z5299,Z1791,Z1791⟩,⟨(R u36 Z2655 36),(R Z6219 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3510,Z6998,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,Z7143,(R u1 Z201 1)⟩,⟨Z1129,(R Z4752 u78 78),(R Z7678 u108 108),Z1129⟩,⟨Z2134,Z5481,Z2134,Z2134⟩,⟨(R u104 Z2899 104),(R Z6727 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z449 65),Z4024,(R Z7245 u82 82),(R u65 Z449 65)⟩,⟨Z1394,(R Z5057 u78 78),Z7795,Z1394⟩,⟨Z2295,Z5648,Z2295,Z2295⟩,⟨Z3101,(R Z6812 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z732 15),Z4282,(R (R Z7401 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1528,(R (R Z5189 u78 78) u126 126),Z1528,Z1528⟩,⟨(R u49 Z2524 49),(R Z5986 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z969,Z4500,(R (R (R Z7560 u24 24) u88 88) u108 108),Z969⟩,⟨(R u36 Z1834 36),Z5323,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2695,(R (R Z6366 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3557,Z7024,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7052 u82 82),(R u65 Z19 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4552 u126 126),Z7588,(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1929 38),Z5359,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2753,Z6483,Z2753,Z2753⟩⟩,⟨⟨Z276,Z3854,(R (R Z7183 u82 82) u108 108),Z276⟩,⟨Z1277,(R Z4785 u90 90),Z7711,Z1277⟩,⟨Z2155,(R Z5526 u90 90),Z2155,Z2155⟩,⟨Z2972,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4136 u78 78) u90 90),(R Z7280 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5085 u78 78),Z7850,(R u76 Z1440 76)⟩,⟨(R u38 Z2350 38),(R Z5746 u126 126),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4356,(R (R Z7500 u24 24) u88 88),(R u15 Z762 15)⟩,⟨(R Z1631 u24 24),(R Z5227 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R Z6955 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R (R Z7094 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1070,Z4668,(R Z7618 u108 108),Z1070⟩,⟨(R Z2002 u40 40),(R Z5402 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z6587,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1300,(R Z4821 u90 90),Z7742,Z1300⟩,⟨(R Z2184 u108 108),(R Z5562 u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z6774 u68 68) u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4180 u78 78),(R (R Z7310 u24 24) u88 88),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1492,(R (R Z5112 u78 78) u90 90),Z1492,Z1492⟩,⟨(R u38 Z2368 38),(R Z5849 u126 126),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3237 63),(R Z6871 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4408 u90 90),(R (R Z7519 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5256,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6155,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z6982,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7125,(R u1 Z104 1)⟩,⟨(R Z1100 u24 24),(R Z4708 u126 126),Z7643,(R Z1100 u24 24)⟩,⟨Z2083,(R Z5423 u90 90),Z2083,Z2083⟩,⟨Z2859,(R Z6678 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z406,Z3988,(R Z7225 u82 82),Z406⟩,⟨Z1366,Z4887,Z7768,Z1366⟩,⟨(R Z2240 u108 108),(R Z5582 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4238,Z7351,Z690⟩,⟨Z1509,(R Z5170 u78 78),Z1509,Z1509⟩,⟨(R Z2475 u40 40),(R Z5955 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),Z6898,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z949,Z4462,(R (R Z7538 u24 24) u88 88),Z949⟩,⟨(R Z1813 u100 100),Z5304,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R (R Z6294 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3773,Z7150,(R u65 Z226 65)⟩,⟨Z1167,(R Z4766 u78 78),Z7687,Z1167⟩,⟨Z2138,Z5492,Z2138,Z2138⟩,⟨(R u49 Z2914 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z459,Z4032,(R Z7249 u82 82),Z459⟩,⟨Z1399,(R Z5062 u78 78),(R Z7810 u108 108),Z1399⟩,⟨Z2319,Z5659,Z2319,Z2319⟩,⟨Z3112,(R Z6816 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z742 79),Z4300,(R (R Z7408 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R (R Z1550 u78 78) u126 126),Z5195,(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u113 Z2528 113),(R Z5995 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),(R Z6916 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z974,(R Z4510 u126 126),(R (R Z7564 u24 24) u88 88),Z974⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5329 u90 90),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z2699 u100 100),(R (R Z6372 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3563,(R Z7029 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7080,(R u65 Z23 65)⟩,⟨Z1045,Z4634,Z7596,Z1045⟩,⟨(R u38 Z1933 38),Z5370,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2768,Z6530,Z2768,Z2768⟩⟩,⟨⟨(R Z296 u102 102),Z3861,(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z296 u102 102)⟩,⟨(R Z1286 u90 90),Z4796,(R Z7725 u108 108),(R Z1286 u90 90)⟩,⟨Z2161,(R (R Z5531 u90 90) u126 126),Z2161,Z2161⟩,⟨Z2983,(R (R Z6754 u68 68) u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z550 79),(R Z4144 u78 78),(R (R Z7285 u82 82) u108 108),(R u79 Z550 79)⟩,⟨Z1468,(R Z5091 u78 78),Z1468,Z1468⟩,⟨(R u38 Z2356 38),Z5750,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3182,(R Z6848 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4370 u90 90),(R (R Z7504 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1654 u88 88),(R Z5231 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2550 49),Z6065,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z6959,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,Z7099,(R u1 Z40 1)⟩,⟨Z1075,Z4678,(R Z7624 u108 108),Z1075⟩,⟨(R u104 Z2009 104),Z5406,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2824 63),Z6598,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1304,(R (R Z4825 u90 90) u126 126),Z7747,Z1304⟩,⟨Z2189,(R Z5568 u90 90),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z6780 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4188 u78 78) u126 126),(R (R Z7317 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1496,(R (R Z5126 u78 78) u126 126),Z1496,Z1496⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5855,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3245 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z885,(R Z4415 u90 90),(R (R Z7523 u24 24) u88 88),Z885⟩,⟨(R (R Z1760 u100 100) u102 102),Z5266,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z6988,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7131,(R u65 Z128 65)⟩,⟨Z1112,Z4716,Z7649,Z1112⟩,⟨Z2107,(R Z5429 u90 90),Z2107,Z2107⟩,⟨(R (R Z2883 u24 24) u40 40),Z6695,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z4000,(R Z7234 u82 82),(R u1 Z424 1)⟩,⟨Z1376,(R Z4893 u126 126),(R Z7782 u108 108),Z1376⟩,⟨Z2245,(R (R Z5586 u90 90) u126 126),Z2245,Z2245⟩,⟨Z3086,(R (R (R Z6803 u24 24) u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z694,Z4248,(R Z7365 u108 108),Z694⟩,⟨Z1513,(R (R Z5177 u78 78) u126 126),Z1513,Z1513⟩,⟨(R Z2479 u40 40),(R (R Z5962 u68 68) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3265 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z953,Z4470,(R (R Z7544 u24 24) u88 88),Z953⟩,⟨(R u36 Z1820 36),Z5308,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2678,(R (R Z6351 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3528,Z7007,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3826,Z7162,(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z4770 u90 90),(R Z7692 u108 108),(R Z1176 u88 88)⟩,⟨Z2142,(R Z5508 u126 126),Z2142,Z2142⟩,⟨Z2935,(R Z6735 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R Z481 u12 12),Z4040,(R Z7254 u82 82),(R Z481 u12 12)⟩,⟨Z1407,(R Z5070 u78 78),Z7817,Z1407⟩,⟨Z2329,Z5700,Z2329,Z2329⟩,⟨(R Z3120 u108 108),(R (R Z6824 u68 68) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4310 u126 126),Z7442,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5202,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6007 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R (R Z6932 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z984,Z4526,Z7568,Z984⟩,⟨(R u38 Z1873 38),(R Z5335 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2707 49),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,Z7035,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R (R Z7085 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1051,Z4642,Z7601,Z1051⟩,⟨(R u38 Z1943 38),Z5392,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2783,Z6547,Z2783,Z2783⟩⟩,⟨⟨Z300,Z3866,(R Z7192 u82 82),Z300⟩,⟨Z1292,Z4806,Z7729,Z1292⟩,⟨Z2170,(R Z5537 u90 90),Z2170,Z2170⟩,⟨Z2990,(R (R (R Z6759 u68 68) u82 82) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),(R Z4160 u78 78),(R Z7289 u82 82),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5102 u78 78) u90 90),Z1478,Z1478⟩,⟨Z2360,Z5823,Z2360,Z2360⟩,⟨Z3198,(R Z6855 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z793 79),(R Z4378 u90 90),(R (R Z7510 u24 24) u88 88),(R u79 Z793 79)⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z6083 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,Z6968,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7105,(R u1 Z45 1)⟩,⟨Z1083,Z4688,Z7631,Z1083⟩,⟨(R u104 Z2065 104),Z5412,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2840 127),Z6619,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3911,(R Z7216 u82 82),(R Z375 u40 40)⟩,⟨Z1308,(R Z4837 u126 126),Z7758,Z1308⟩,⟨Z2198,(R Z5573 u90 90),Z2198,Z2198⟩,⟨(R u127 Z3045 127),(R Z6790 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4202,Z7330,(R u79 Z656 79)⟩,⟨Z1501,(R (R Z5137 u78 78) u126 126),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5859 u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6881 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z889,Z4424,(R (R Z7528 u24 24) u88 88),Z889⟩,⟨(R u36 Z1770 36),Z5294,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2635 113),(R Z6195 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z6993,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3760,Z7136,(R u36 Z160 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4726 u126 126),(R Z7655 u108 108),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2116,Z5450,Z2116,Z2116⟩,⟨(R u104 Z2888 104),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,(R Z7238 u82 82),(R u65 Z440 65)⟩,⟨Z1389,Z4899,(R Z7790 u108 108),Z1389⟩,⟨(R u36 Z2253 36),(R Z5607 u126 126),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3093,(R Z6807 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z726 15),(R Z4258 u90 90),Z7393,(R u15 Z726 15)⟩,⟨Z1517,(R Z5183 u78 78),Z1517,Z1517⟩,⟨(R u49 Z2509 49),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z6907 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z964,Z4488,(R (R Z7556 u24 24) u88 88),Z964⟩,⟨(R u36 Z1827 36),(R Z5312 u126 126),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2686,(R (R Z6359 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3540,Z7012,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z247,Z3830,Z7170,Z247⟩,⟨Z1235,Z4776,Z7696,Z1235⟩,⟨Z2147,(R Z5514 u90 90),Z2147,Z2147⟩,⟨(R u113 Z2947 113),(R Z6739 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4048 u126 126),(R (R Z7260 u82 82) u108 108),(R Z485 u12 12)⟩,⟨Z1425,(R (R Z5074 u78 78) u90 90),Z7839,Z1425⟩,⟨Z2340,Z5732,Z2340,Z2340⟩,⟨Z3124,(R Z6830 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z750 79),Z4322,(R (R Z7490 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5206,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6018 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z6945,Z3323,Z3323⟩⟩,⟨⟨(R Z992 u24 24),Z4536,(R Z7573 u108 108),(R Z992 u24 24)⟩,⟨Z1897,(R (R Z5339 u90 90) u126 126),Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,(R Z7041 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7048 u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4544,Z7584,(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5351 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6414,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3847,(R Z7175 u82 82),(R u38 Z262 38)⟩,⟨Z1260,Z4781,Z7706,Z1260⟩,⟨Z2152,(R Z5521 u90 90),Z2152,Z2152⟩,⟨(R u113 Z2958 113),(R Z6747 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4130 u78 78),(R (R Z7267 u82 82) u108 108),(R u15 Z524 15)⟩,⟨(R u76 Z1437 76),(R Z5082 u78 78),(R Z7847 u108 108),(R u76 Z1437 76)⟩,⟨Z2345,Z5741,Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6837 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4348,(R (R Z7497 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),(R Z5222 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2542 49),(R Z6035 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3342,(R (R Z6950 u24 24) u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R (R Z7091 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1063,Z4656,Z7608,Z1063⟩,⟨Z1977,Z5399,Z1977,Z1977⟩,⟨(R (R Z2803 u102 102) u126 126),Z6579,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u79 Z328 79)⟩,⟨Z1297,(R Z4818 u90 90),Z7737,Z1297⟩,⟨Z2181,(R Z5559 u90 90),Z2181,Z2181⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R (R Z6765 u24 24) u68 68) u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4174 u78 78),(R (R Z7307 u24 24) u88 88),(R (R u76 Z614 76) u108 108)⟩,⟨Z1483,(R (R Z5109 u78 78) u90 90),Z1483,Z1483⟩,⟨(R u38 Z2365 38),Z5841,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3203,(R Z6861 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4400 u90 90),(R (R Z7516 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5247,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6139,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,Z6976,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7118,Z88⟩,⟨Z1094,Z4700,Z7639,Z1094⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5417 u126 126),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6663,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3980 u78 78),(R (R Z7222 u82 82) u108 108),(R u104 Z383 104)⟩,⟨Z1361,Z4879,Z7764,Z1361⟩,⟨(R Z2236 u108 108),(R Z5579 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4230,Z7345,(R Z669 u78 78)⟩,⟨Z1506,(R Z5146 u78 78),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5870 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z6892,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z936,Z4452,(R (R Z7535 u24 24) u88 88),Z936⟩,⟨Z1808,Z5300,Z1808,Z1808⟩,⟨Z2656,(R Z6223 u82 82),Z2656,Z2656⟩,⟨Z3514,Z6999,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3765,Z7144,(R u1 Z213 1)⟩,⟨Z1141,(R (R Z4754 u78 78) u90 90),(R Z7681 u108 108),Z1141⟩,⟨Z2135,Z5488,Z2135,Z2135⟩,⟨(R u104 Z2902 104),(R Z6728 u68 68),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4026,(R Z7246 u82 82),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5059 u78 78) u90 90),Z7806,Z1395⟩,⟨Z2300,(R Z5649 u126 126),Z2300,Z2300⟩,⟨Z3106,(R (R Z6813 u68 68) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z735 15),Z4284,(R (R Z7402 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5192 u78 78) u126 126),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2525 113),(R Z5990 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z6913 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z970,Z4502,(R (R Z7561 u24 24) u88 88),Z970⟩,⟨(R u36 Z1838 36),Z5324,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2696 u100 100),(R (R Z6367 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3559,Z7026,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z7054 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4624,Z7591,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1930 38),Z5360,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),Z6503,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z285,Z3858,(R Z7185 u82 82),Z285⟩,⟨(R Z1282 u90 90),Z4788,Z7722,(R Z1282 u90 90)⟩,⟨Z2156,(R Z5527 u90 90),Z2156,Z2156⟩,⟨Z2977,(R (R Z6751 u68 68) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4138 u78 78),(R Z7281 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1442 u90 90),(R Z5086 u78 78),Z7852,(R Z1442 u90 90)⟩,⟨Z2351,Z5747,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6844 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4362,(R (R Z7501 u24 24) u88 88),(R u15 Z766 15)⟩,⟨Z1644,(R Z5228 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2547 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R (R Z6956 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z7096,(R u1 Z37 1)⟩,⟨Z1071,(R Z4672 u126 126),Z7620,Z1071⟩,⟨(R u104 Z2004 104),Z5403,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),Z6590,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1301,(R Z4822 u90 90),(R Z7743 u108 108),Z1301⟩,⟨(R Z2185 u108 108),(R Z5564 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z6776 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z618,(R Z4182 u78 78),(R (R Z7314 u24 24) u88 88),Z618⟩,⟨Z1493,(R (R Z5113 u78 78) u90 90),Z1493,Z1493⟩,⟨Z2375,(R Z5852 u126 126),Z2375,Z2375⟩,⟨(R u63 Z3238 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4410 u90 90),(R (R Z7520 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u36 Z1723 36) 38),Z5261,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2621 113),Z6159,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,Z6983,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z113,Z3735,Z7126,Z113⟩,⟨(R Z1102 u24 24),Z4710,Z7644,(R Z1102 u24 24)⟩,⟨Z2084,(R Z5424 u90 90),Z2084,Z2084⟩,⟨Z2860,(R Z6679 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z411 1),(R Z3994 u90 90),(R Z7226 u82 82),(R u1 Z411 1)⟩,⟨Z1369,(R Z4888 u126 126),Z7773,Z1369⟩,⟨Z2241,(R (R Z5583 u90 90) u126 126),Z2241,Z2241⟩,⟨Z3068,(R (R (R Z6800 u24 24) u68 68) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z691,Z4240,Z7352,Z691⟩,⟨Z1510,(R (R Z5171 u78 78) u126 126),Z1510,Z1510⟩,⟨(R Z2476 u40 40),(R Z5957 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3261 127),Z6900,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z950,Z4464,(R (R (R Z7541 u24 24) u88 88) u108 108),Z950⟩,⟨(R Z1814 u100 100),Z5305,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2666 36),(R (R Z6295 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3522,(R Z7004 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,Z7151,(R u65 Z227 65)⟩,⟨Z1168,(R (R Z4767 u78 78) u126 126),Z7688,Z1168⟩,⟨Z2139,(R Z5493 u126 126),Z2139,Z2139⟩,⟨(R u49 Z2920 49),(R Z6732 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z465,Z4034,(R Z7251 u82 82),Z465⟩,⟨Z1401,(R Z5066 u78 78),(R Z7811 u108 108),Z1401⟩,⟨Z2326,(R Z5662 u126 126),Z2326,Z2326⟩,⟨Z3115,(R Z6817 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z743 79),Z4302,(R (R Z7409 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z5196,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2529 113),(R Z5998 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z6917,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z978,(R Z4512 u126 126),(R (R Z7565 u24 24) u88 88),Z978⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5332 u90 90),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2700,(R (R Z6378 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3566,(R Z7030 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7082 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1046,Z4636,Z7597,Z1046⟩,⟨(R u38 Z1934 38),Z5371,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2769 38),Z6535,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3862,(R Z7189 u82 82),(R (R Z297 u78 78) u102 102)⟩,⟨Z1287,Z4797,(R Z7726 u108 108),Z1287⟩,⟨Z2167,(R Z5534 u90 90),Z2167,Z2167⟩,⟨Z2984,(R (R Z6755 u68 68) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R Z4146 u78 78),(R (R Z7286 u82 82) u108 108),(R u79 Z551 79)⟩,⟨Z1469,(R Z5095 u78 78),Z1469,Z1469⟩,⟨(R u38 Z2357 38),(R Z5752 u126 126),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3194,(R (R Z6851 u68 68) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4372 u90 90),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1655,(R Z5232 u90 90),Z1655,Z1655⟩,⟨(R u49 Z2551 49),Z6071,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,Z6960,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7101,(R u1 Z41 1)⟩,⟨Z1076,Z4680,(R Z7626 u108 108),Z1076⟩,⟨(R u104 Z2010 104),Z5408,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2826 63),Z6607,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z346 79)⟩,⟨Z1305,Z4827,(R Z7754 u108 108),Z1305⟩,⟨Z2191,(R Z5569 u90 90),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z6783 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4190,(R (R Z7318 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1497,(R Z5127 u78 78),Z1497,Z1497⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z5856 u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3247 63),(R Z6878 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z886,(R Z4416 u90 90),(R (R Z7525 u24 24) u88 88),Z886⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5267 u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z6990,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7132 u108 108),(R u65 Z129 65)⟩,⟨Z1122,(R Z4718 u126 126),Z7650,Z1122⟩,⟨Z2108,(R (R Z5430 u90 90) u126 126),Z2108,Z2108⟩,⟨(R (R Z2884 u24 24) u40 40),Z6703,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z4002,(R Z7235 u82 82),(R u1 Z426 1)⟩,⟨Z1381,Z4894,(R Z7787 u108 108),Z1381⟩,⟨(R u36 Z2247 36),Z5604,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3087,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z695,(R Z4250 u126 126),Z7375,Z695⟩,⟨Z1514,(R Z5179 u78 78),Z1514,Z1514⟩,⟨(R u104 Z2494 104),(R (R Z5963 u68 68) u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3266 63),(R Z6904 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z960,Z4472,(R (R Z7545 u24 24) u88 88),Z960⟩,⟨(R u36 Z1821 36),(R Z5309 u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,(R (R Z6354 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3534,Z7008,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3827,(R Z7164 u108 108),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z4771,Z7693,(R Z1177 u88 88)⟩,⟨Z2144,(R Z5509 u90 90),Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z6736 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4042,(R Z7255 u82 82),(R Z482 u12 12)⟩,⟨Z1409,(R Z5071 u78 78),(R Z7833 u108 108),Z1409⟩,⟨Z2330,(R Z5704 u126 126),Z2330,Z2330⟩,⟨(R Z3121 u108 108),(R Z6826 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4312 u126 126),Z7476,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5203,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z6935,Z3318,Z3318⟩⟩,⟨⟨Z985,Z4528,Z7569,Z985⟩,⟨(R u38 Z1879 38),(R Z5336 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2719 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,Z7036,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R (R Z7086 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1052,Z4644,Z7602,Z1052⟩,⟨(R u38 Z1944 38),Z5393,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2792,(R Z6551 u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7198 u82 82),(R u15 Z308 15)⟩,⟨Z1293,(R Z4812 u126 126),Z7731,Z1293⟩,⟨Z2171,(R Z5538 u90 90),Z2171,Z2171⟩,⟨Z2994,(R (R Z6760 u68 68) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z594 76),(R Z4164 u78 78),(R Z7291 u82 82),(R u76 Z594 76)⟩,⟨Z1479,(R (R Z5103 u78 78) u90 90),Z1479,Z1479⟩,⟨Z2361,(R Z5827 u126 126),Z2361,Z2361⟩,⟨Z3199,(R Z6857 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z794 79),(R Z4380 u90 90),(R (R Z7511 u24 24) u88 88),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6096,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z6970,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,Z7106,(R u65 Z66 65)⟩,⟨Z1084,(R Z4692 u126 126),Z7632,Z1084⟩,⟨(R u104 Z2066 104),Z5413,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2841 127),Z6623,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3927,(R Z7217 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1310,Z4847,(R Z7759 u108 108),Z1310⟩,⟨Z2214,(R Z5574 u90 90),Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R Z6791 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4206,Z7331,(R u79 Z657 79)⟩,⟨Z1502,(R Z5140 u78 78),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5862 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6882 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z917,Z4426,(R (R Z7529 u24 24) u88 88),Z917⟩,⟨(R u36 Z1771 36),Z5295,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2636 113),(R Z6198 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z6995,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,Z7137,(R Z162 u12 12)⟩,⟨(R Z1126 u88 88),(R Z4730 u126 126),Z7661,(R Z1126 u88 88)⟩,⟨Z2130,Z5457,Z2130,Z2130⟩,⟨(R u104 Z2891 104),(R Z6721 u68 68),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4018,(R Z7240 u82 82),(R u65 Z441 65)⟩,⟨Z1390,(R Z4900 u126 126),Z7792,Z1390⟩,⟨Z2254,Z5636,Z2254,Z2254⟩,⟨Z3094,(R Z6808 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z727 15),Z4262,Z7397,(R u15 Z727 15)⟩,⟨Z1518,(R Z5185 u78 78),Z1518,Z1518⟩,⟨(R u49 Z2511 49),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z6908 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z965,Z4492,(R (R (R Z7557 u24 24) u88 88) u108 108),Z965⟩,⟨(R u36 Z1828 36),(R Z5313 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2688,(R (R Z6362 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3542,Z7014,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z249,Z3831,Z7171,Z249⟩,⟨Z1236,Z4777,Z7697,Z1236⟩,⟨Z2148,(R Z5515 u90 90),Z2148,Z2148⟩,⟨(R u113 Z2952 113),(R Z6740 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4122 u78 78),(R Z7262 u82 82),(R u76 Z489 76)⟩,⟨(R u76 Z1426 76),(R Z5075 u78 78),(R Z7843 u108 108),(R u76 Z1426 76)⟩,⟨Z2341,Z5734,Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R Z6831 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4326,(R (R Z7491 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5207 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6019 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z6946 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z995 u24 24),Z4538,Z7574,(R Z995 u24 24)⟩,⟨Z1911,Z5341,Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,(R Z7042 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7050 u82 82),(R u1 Z12 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4546,Z7585,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1920 u102 102),Z5352,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6434,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3848,(R Z7176 u82 82),(R u38 Z263 38)⟩,⟨Z1273,Z4782,Z7708,Z1273⟩,⟨Z2153,(R Z5524 u90 90),Z2153,Z2153⟩,⟨Z2961,(R (R Z6748 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z530 15),(R Z4132 u78 78),(R Z7268 u82 82),(R u15 Z530 15)⟩,⟨Z1438,(R Z5083 u78 78),(R Z7848 u108 108),Z1438⟩,⟨Z2347,(R Z5742 u126 126),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6838 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4350,(R (R Z7498 u24 24) u88 88),(R u15 Z760 15)⟩,⟨Z1629,(R Z5223 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z6043,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,(R (R Z6951 u24 24) u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R (R Z7092 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1064,Z4660,Z7609,Z1064⟩,⟨(R Z1999 u40 40),Z5400,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6582 u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1298,(R Z4819 u90 90),Z7739,Z1298⟩,⟨Z2182,(R Z5560 u90 90),Z2182,Z2182⟩,⟨(R Z3015 u90 90),(R Z6767 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4176 u78 78),(R (R Z7308 u24 24) u88 88),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1490,(R (R Z5110 u78 78) u90 90),Z1490,Z1490⟩,⟨(R u38 Z2366 38),(R Z5842 u126 126),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),(R Z6862 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4402 u90 90),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5254,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6147,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z6980,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7122,(R u1 Z91 1)⟩,⟨Z1095,Z4704,Z7640,Z1095⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5419 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2852 127),Z6667,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3982,(R Z7223 u82 82),(R u104 Z394 104)⟩,⟨Z1363,Z4881,Z7765,Z1363⟩,⟨(R Z2237 u108 108),(R (R Z5580 u90 90) u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4232,Z7349,Z688⟩,⟨Z1507,(R (R Z5147 u78 78) u126 126),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5871 u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z6895,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z941,Z4454,(R (R Z7536 u24 24) u88 88),Z941⟩,⟨Z1809,Z5301,Z1809,Z1809⟩,⟨(R u36 Z2657 36),(R Z6227 u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3515,Z7000,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,Z7146,(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z4757 u78 78),Z7682,(R Z1153 u24 24)⟩,⟨Z2136,Z5490,Z2136,Z2136⟩,⟨(R Z2907 u88 88),(R Z6729 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4028,(R Z7247 u82 82),(R u65 Z452 65)⟩,⟨Z1396,(R Z5060 u78 78),Z7807,Z1396⟩,⟨Z2316,Z5650,Z2316,Z2316⟩,⟨Z3108,(R Z6814 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z737 15),Z4294,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5193,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2526 113),(R Z5991 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z6914 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z972,Z4504,(R (R Z7562 u24 24) u88 88),Z972⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5327 u90 90),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R Z2697 u100 100),(R (R Z6370 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3560,(R Z7027 u108 108),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7066,(R u65 Z21 65)⟩,⟨Z1023,Z4628,(R Z7592 u108 108),Z1023⟩,⟨(R u38 Z1931 38),(R Z5362 u126 126),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2762,Z6518,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u78 78),Z3859,(R Z7186 u82 82),(R Z294 u78 78)⟩,⟨(R Z1283 u90 90),Z4791,(R Z7723 u108 108),(R Z1283 u90 90)⟩,⟨Z2157,(R Z5528 u90 90),Z2157,Z2157⟩,⟨Z2978,(R (R Z6752 u68 68) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4140 u78 78),(R (R Z7283 u82 82) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R (R Z5087 u78 78) u126 126),Z1447,Z1447⟩,⟨Z2352,Z5748,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6846 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4364,(R (R Z7502 u24 24) u88 88),(R u15 Z767 15)⟩,⟨Z1645,(R Z5229 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2548 49),Z6063,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,(R (R Z6957 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,Z7097,(R u1 Z38 1)⟩,⟨Z1072,Z4674,Z7622,Z1072⟩,⟨(R u104 Z2006 104),Z5404,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u79 Z341 79)⟩,⟨Z1302,(R Z4823 u90 90),Z7744,Z1302⟩,⟨(R Z2186 u108 108),(R (R Z5565 u90 90) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3019 63),(R Z6778 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4184 u78 78),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u15 Z619 15)⟩,⟨Z1494,(R (R (R Z5114 u78 78) u90 90) u126 126),Z1494,Z1494⟩,⟨(R (R Z2396 u78 78) u102 102),Z5853,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3241 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z875,(R Z4413 u90 90),(R (R Z7521 u24 24) u88 88),Z875⟩,⟨Z1758,Z5264,Z1758,Z1758⟩,⟨(R u113 Z2622 113),Z6163,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,Z6984,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7127,(R u65 Z126 65)⟩,⟨Z1110,Z4712,Z7646,Z1110⟩,⟨Z2104,(R Z5425 u90 90),Z2104,Z2104⟩,⟨(R Z2880 u40 40),(R Z6683 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3996 u90 90),(R Z7227 u82 82),(R u1 Z414 1)⟩,⟨Z1371,Z4890,Z7774,Z1371⟩,⟨Z2243,(R Z5584 u90 90),Z2243,Z2243⟩,⟨Z3071,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z692,Z4242,(R Z7357 u108 108),Z692⟩,⟨Z1511,(R Z5174 u78 78),Z1511,Z1511⟩,⟨Z2477,(R Z5959 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z6901 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z951,(R Z4466 u126 126),(R (R Z7542 u24 24) u88 88),Z951⟩,⟨(R Z1815 u100 100),(R Z5306 u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2667 36),Z6335,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3524,Z7005,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3794,(R Z7158 u108 108),(R u65 Z232 65)⟩,⟨Z1171,Z4768,Z7689,Z1171⟩,⟨Z2140,Z5504,Z2140,Z2140⟩,⟨(R u49 Z2921 49),(R Z6733 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z476,Z4036,(R (R Z7252 u82 82) u108 108),Z476⟩,⟨Z1403,(R Z5068 u78 78),Z7813,Z1403⟩,⟨Z2327,Z5691,Z2327,Z2327⟩,⟨(R Z3118 u108 108),(R Z6819 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4304,(R (R Z7410 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),Z5197,(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2530 113),(R Z5999 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z979,Z4522,(R (R Z7566 u24 24) u88 88),Z979⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5333 u90 90),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u49 Z2701 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,Z7032,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7083 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1048,Z4638,Z7599,Z1048⟩,⟨(R u38 Z1941 38),(R Z5372 u126 126),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2771,Z6539,Z2771,Z2771⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3863,(R Z7190 u82 82),(R (R Z298 u78 78) u102 102)⟩,⟨Z1289,(R Z4798 u126 126),Z7727,Z1289⟩,⟨Z2168,(R Z5535 u90 90),Z2168,Z2168⟩,⟨Z2986,(R (R Z6756 u68 68) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R Z4148 u78 78),(R Z7287 u82 82),(R u79 Z555 79)⟩,⟨Z1470,(R Z5100 u78 78),Z1470,Z1470⟩,⟨Z2358,Z5821,Z2358,Z2358⟩,⟨Z3195,(R Z6853 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4374 u90 90),(R (R Z7508 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1656 u88 88),(R Z5233 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2568 113),Z6072,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3412,Z6962,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z7102 u108 108),(R u1 Z43 1)⟩,⟨Z1081,Z4684,Z7627,Z1081⟩,⟨Z2029,Z5409,Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z6611 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3886,(R (R (R Z7214 u24 24) u82 82) u88 88),Z349⟩,⟨Z1306,Z4832,Z7755,Z1306⟩,⟨Z2192,(R Z5570 u90 90),Z2192,Z2192⟩,⟨(R u63 Z3035 63),(R Z6784 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4194,(R (R Z7319 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1499,(R Z5134 u78 78),Z1499,Z1499⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5857,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3248 127),(R Z6879 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z887,(R (R Z4418 u90 90) u126 126),(R (R (R Z7526 u24 24) u88 88) u108 108),Z887⟩,⟨(R Z1763 u102 102),Z5288,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6186 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z6991,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7133,(R u65 Z130 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4720 u126 126),Z7651,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2110,Z5439,Z2110,Z2110⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6713 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R Z7236 u82 82),(R u65 Z434 65)⟩,⟨Z1382,Z4896,(R Z7788 u108 108),Z1382⟩,⟨Z2248,Z5605,Z2248,Z2248⟩,⟨Z3091,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z696,(R Z4252 u126 126),Z7385,Z696⟩,⟨Z1515,(R Z5180 u78 78),Z1515,Z1515⟩,⟨(R u104 Z2495 104),(R (R Z5964 u68 68) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3267 63),(R Z6905 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z961,Z4482,(R (R (R Z7552 u24 24) u88 88) u108 108),Z961⟩,⟨(R u36 Z1822 36),Z5310,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,(R (R Z6355 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3536,Z7010,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3828,(R Z7165 u108 108),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z4772,Z7694,(R Z1179 u88 88)⟩,⟨Z2145,(R Z5510 u90 90),Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R Z6737 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4044,(R Z7256 u82 82),(R Z483 u12 12)⟩,⟨Z1412,(R (R Z5072 u78 78) u126 126),(R Z7834 u108 108),Z1412⟩,⟨Z2331,Z5730,Z2331,Z2331⟩,⟨(R Z3122 u108 108),(R Z6828 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4314 u90 90),Z7488,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5204,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6014 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z6942,Z3319,Z3319⟩⟩,⟨⟨Z986,Z4532,Z7570,Z986⟩,⟨(R u38 Z1880 38),(R Z5337 u90 90),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2727 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3579,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7087 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1053,(R Z4646 u126 126),Z7604,Z1053⟩,⟨(R (R u38 Z1945 38) u40 40),Z5394,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6555,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R Z7200 u82 82),(R u15 Z309 15)⟩,⟨Z1294,(R Z4813 u90 90),Z7732,Z1294⟩,⟨Z2172,(R Z5539 u90 90),Z2172,Z2172⟩,⟨Z3005,(R (R Z6761 u68 68) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z603 76),(R Z4168 u78 78),(R Z7292 u82 82),(R u76 Z603 76)⟩,⟨Z1480,(R (R Z5104 u78 78) u90 90),Z1480,Z1480⟩,⟨(R u38 Z2362 38),Z5833,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3200,(R (R Z6858 u68 68) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z811,(R Z4390 u90 90),(R (R Z7512 u24 24) u88 88),Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5243,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,Z7107,(R u65 Z68 65)⟩,⟨Z1085,Z4694,Z7633,Z1085⟩,⟨(R u104 Z2076 104),(R Z5414 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z6624,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3931,(R Z7218 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1311,(R Z4848 u126 126),(R Z7760 u108 108),Z1311⟩,⟨Z2229,(R Z5575 u90 90),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z6792 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4210,Z7332,(R u79 Z658 79)⟩,⟨Z1503,(R Z5141 u78 78),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5864,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6883 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z922,Z4428,(R (R Z7530 u24 24) u88 88),Z922⟩,⟨Z1784,Z5296,Z1784,Z1784⟩,⟨Z2645,(R Z6203 u82 82),Z2645,Z2645⟩,⟨Z3500,(R Z6996 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3762,(R Z7140 u108 108),Z194⟩,⟨(R Z1127 u82 82),(R Z4732 u126 126),Z7665,(R Z1127 u82 82)⟩,⟨Z2131,Z5462,Z2131,Z2131⟩,⟨Z2896,(R Z6723 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z446 65),Z4020,(R (R Z7243 u82 82) u108 108),(R u65 Z446 65)⟩,⟨Z1392,(R Z4902 u126 126),Z7793,Z1392⟩,⟨(R u36 Z2256 36),(R Z5637 u126 126),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3096,(R Z6809 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z728 15),Z4266,(R (R Z7399 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1519,(R (R Z5186 u78 78) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R Z5978 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z6909 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z966,Z4496,(R (R (R Z7558 u24 24) u88 88) u108 108),Z966⟩,⟨(R u36 Z1832 36),Z5320,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2691,(R (R Z6363 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3543,Z7015,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3832,Z7172,(R u38 Z256 38)⟩,⟨Z1248,Z4778,(R Z7700 u108 108),Z1248⟩,⟨Z2149,(R Z5517 u90 90),Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4124 u78 78),(R Z7263 u82 82),(R u76 Z500 76)⟩,⟨Z1427,(R Z5077 u78 78),(R Z7844 u108 108),Z1427⟩,⟨Z2342,Z5736,Z2342,Z2342⟩,⟨(R u63 Z3126 63),(R (R Z6834 u68 68) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4328,(R (R Z7492 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5208 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6022 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z6947 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z996 u24 24),Z4539,Z7577,(R Z996 u24 24)⟩,⟨Z1912,Z5348,Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z7043 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7051 u82 82),(R u1 Z18 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4550 u126 126),Z7587,(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z1922 u102 102),Z5357,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,Z6450,Z2750,Z2750⟩⟩,⟨⟨(R u38 Z267 38),Z3849,(R Z7177 u82 82),(R u38 Z267 38)⟩,⟨Z1274,(R Z4783 u126 126),Z7710,Z1274⟩,⟨Z2154,(R Z5525 u90 90),Z2154,Z2154⟩,⟨Z2965,(R (R Z6749 u68 68) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4134 u78 78) u90 90),(R Z7270 u82 82),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R Z5084 u78 78),Z7849,(R u76 Z1439 76)⟩,⟨Z2348,Z5743,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z6840 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4352,(R (R Z7499 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R Z1630 u24 24),(R Z5224 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7093 u24 24) u88 88),Z35⟩,⟨Z1069,Z4664,Z7611,Z1069⟩,⟨(R Z2001 u40 40),Z5401,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6583 u108 108),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1299,(R Z4820 u90 90),Z7740,Z1299⟩,⟨(R Z2183 u108 108),(R Z5561 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6768 u68 68),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4178 u78 78),(R (R Z7309 u24 24) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1491,(R (R Z5111 u78 78) u90 90),Z1491,Z1491⟩,⟨Z2367,Z5848,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R (R Z6869 u68 68) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4406 u90 90),(R (R Z7518 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5255,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6151 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,Z6981,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z7123 u108 108),(R u1 Z92 1)⟩,⟨Z1096,(R Z4706 u126 126),Z7642,Z1096⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5420 u90 90),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2855,(R Z6675 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3986,(R Z7224 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨Z1364,(R Z4882 u126 126),Z7766,Z1364⟩,⟨(R Z2238 u108 108),(R Z5581 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4234,Z7350,Z689⟩,⟨Z1508,(R Z5168 u78 78),Z1508,Z1508⟩,⟨Z2454,(R Z5872 u126 126),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6896 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z948,Z4456,(R (R Z7537 u24 24) u88 88),Z948⟩,⟨(R Z1812 u100 100),(R Z5302 u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2664 36),(R (R Z6238 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3771,(R Z7147 u108 108),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z4764 u78 78),Z7684,(R Z1154 u24 24)⟩,⟨Z2137,Z5491,Z2137,Z2137⟩,⟨Z2912,(R Z6730 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z455,Z4030,(R Z7248 u82 82),Z455⟩,⟨Z1398,(R Z5061 u78 78),(R Z7808 u108 108),Z1398⟩,⟨Z2318,(R Z5652 u126 126),Z2318,Z2318⟩,⟨Z3110,(R Z6815 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z741 15),Z4298,(R (R Z7407 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z5194 u90 90),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2527 113),(R Z5994 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z6915 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z973,Z4508,(R (R Z7563 u24 24) u88 88),Z973⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5328 u90 90),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R Z2698 u100 100),(R (R Z6371 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3561,(R Z7028 u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R (R Z7068 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1025,Z4630,Z7593,Z1025⟩,⟨(R u38 Z1932 38),Z5369,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2767 38),Z6519,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3860,(R Z7187 u82 82),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1285 u90 90),Z4795,(R Z7724 u108 108),(R Z1285 u90 90)⟩,⟨Z2159,(R Z5530 u90 90),Z2159,Z2159⟩,⟨Z2981,(R (R Z6753 u68 68) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4142 u78 78),(R (R Z7284 u82 82) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R (R Z5088 u78 78) u90 90),Z1452,Z1452⟩,⟨Z2355,(R Z5749 u126 126),Z2355,Z2355⟩,⟨(R Z3175 u126 126),(R Z6847 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4366 u126 126),(R (R Z7503 u24 24) u88 88),(R u15 Z768 15)⟩,⟨(R Z1653 u88 88),(R Z5230 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),Z6064,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z6958 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z7098,(R u1 Z39 1)⟩,⟨Z1074,Z4676,(R Z7623 u108 108),Z1074⟩,⟨(R u104 Z2007 104),Z5405,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2823 63),Z6595,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1303,(R Z4824 u90 90),Z7746,Z1303⟩,⟨(R Z2188 u108 108),(R Z5566 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4186 u78 78) u126 126),(R (R Z7316 u24 24) u88 88),(R u15 Z620 15)⟩,⟨Z1495,(R Z5116 u78 78),Z1495,Z1495⟩,⟨(R (R Z2397 u78 78) u126 126),Z5854,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3244 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z877,(R Z4414 u90 90),(R (R Z7522 u24 24) u88 88),Z877⟩,⟨(R (R Z1759 u100 100) u102 102),Z5265,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),(R Z6175 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,Z6986,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7128,(R u65 Z127 65)⟩,⟨Z1111,Z4714,(R Z7647 u108 108),Z1111⟩,⟨Z2105,(R Z5427 u90 90),Z2105,Z2105⟩,⟨(R (R Z2882 u24 24) u40 40),Z6691,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R Z7228 u82 82),(R u1 Z415 1)⟩,⟨Z1375,Z4891,Z7775,Z1375⟩,⟨(R u36 Z2244 36),(R (R Z5585 u90 90) u126 126),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3085,(R (R (R Z6802 u24 24) u68 68) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z693,Z4246,Z7360,Z693⟩,⟨Z1512,(R Z5176 u78 78),Z1512,Z1512⟩,⟨(R Z2478 u40 40),(R Z5960 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,(R Z6902 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z952,(R Z4468 u126 126),(R (R Z7543 u24 24) u88 88),Z952⟩,⟨Z1817,Z5307,Z1817,Z1817⟩,⟨Z2669,(R (R Z6350 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3525,Z7006,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,Z7159,(R u65 Z233 65)⟩,⟨Z1174,Z4769,Z7691,Z1174⟩,⟨Z2141,(R Z5505 u126 126),Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,Z4038,(R Z7253 u82 82),Z478⟩,⟨Z1405,(R Z5069 u78 78),Z7815,Z1405⟩,⟨Z2328,(R Z5692 u126 126),Z2328,Z2328⟩,⟨Z3119,(R Z6820 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z745 79),Z4306,Z7440,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5200,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6006 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z6931,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z980,Z4524,Z7567,Z980⟩,⟨Z1871,(R Z5334 u90 90),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,Z7034,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R (R Z7084 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z1049,Z4640,(R Z7600 u108 108),Z1049⟩,⟨(R u38 Z1942 38),Z5391,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2773 38),Z6540,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3864,(R Z7191 u82 82),(R (R Z299 u78 78) u102 102)⟩,⟨Z1290,(R Z4799 u90 90),Z7728,Z1290⟩,⟨Z2169,(R Z5536 u90 90),Z2169,Z2169⟩,⟨Z2989,(R (R Z6758 u68 68) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),(R Z4158 u78 78),(R Z7288 u82 82),(R u79 Z556 79)⟩,⟨Z1471,(R (R Z5101 u78 78) u126 126),Z1471,Z1471⟩,⟨(R u38 Z2359 38),(R Z5822 u126 126),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3197,(R Z6854 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z792 79),(R Z4376 u90 90),(R (R Z7509 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R Z1657 u88 88),(R (R Z5234 u90 90) u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,Z6965,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z7104,(R u1 Z44 1)⟩,⟨Z1082,Z4686,Z7629,Z1082⟩,⟨(R u104 Z2064 104),(R Z5411 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),Z6615,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3895,(R Z7215 u82 82),Z353⟩,⟨Z1307,Z4836,Z7757,Z1307⟩,⟨Z2193,(R (R Z5571 u90 90) u126 126),Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R (R Z6788 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4198 u90 90),Z7321,(R u15 Z634 15)⟩,⟨Z1500,(R Z5136 u78 78),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5858,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6880 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z888,(R (R Z4420 u90 90) u126 126),(R (R Z7527 u24 24) u88 88),Z888⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6191 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z6992,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3759,Z7134,(R Z139 u68 68)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4724,Z7652,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2112,Z5447,Z2112,Z2112⟩,⟨Z2886,(R (R Z6714 u68 68) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z437 65),Z4006,(R Z7237 u82 82),(R u65 Z437 65)⟩,⟨Z1388,(R Z4897 u126 126),(R Z7789 u108 108),Z1388⟩,⟨(R u36 Z2250 36),Z5606,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3092,(R Z6806 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z697,Z4254,(R Z7388 u108 108),Z697⟩,⟨Z1516,(R (R Z5182 u78 78) u126 126),Z1516,Z1516⟩,⟨(R Z2503 u108 108),(R Z5970 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R Z6906 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z963,Z4484,(R (R Z7554 u24 24) u88 88),Z963⟩,⟨(R u36 Z1826 36),(R Z5311 u126 126),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2684,(R (R Z6358 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3538,(R Z7011 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z244,Z3829,(R Z7166 u108 108),Z244⟩,⟨(R Z1180 u88 88),Z4773,Z7695,(R Z1180 u88 88)⟩,⟨Z2146,(R Z5513 u90 90),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R Z6738 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,(R Z4046 u126 126),(R Z7257 u82 82),Z484⟩,⟨(R Z1418 u12 12),(R Z5073 u78 78),(R Z7836 u108 108),(R Z1418 u12 12)⟩,⟨Z2339,(R Z5731 u126 126),Z2339,Z2339⟩,⟨(R Z3123 u108 108),(R Z6829 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z749 79),Z4318,(R (R Z7489 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5205,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6015 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z6944,Z3320,Z3320⟩⟩,⟨⟨Z990,Z4534,Z7572,Z990⟩,⟨Z1886,(R Z5338 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2731 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3582,(R Z7040 u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3660,(R (R Z7089 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1057,(R Z4648 u126 126),Z7606,Z1057⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5396 u126 126),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2801 u126 126),Z6563,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u15 Z317 15)⟩,⟨Z1295,(R Z4814 u90 90),Z7733,Z1295⟩,⟨Z2179,(R Z5540 u90 90),Z2179,Z2179⟩,⟨(R Z3012 u126 126),(R (R Z6762 u68 68) u82 82),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4170 u78 78),Z7296,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1481,(R (R Z5107 u78 78) u90 90),Z1481,Z1481⟩,⟨(R u38 Z2363 38),(R Z5837 u126 126),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3201,(R Z6859 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4392 u90 90),(R (R Z7513 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z7116,(R u65 Z70 65)⟩,⟨Z1086,Z4696,Z7634,Z1086⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5415,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6655 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3963,(R Z7219 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,Z4857,(R Z7761 u108 108),Z1341⟩,⟨Z2230,(R (R Z5576 u90 90) u126 126),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4212,Z7340,(R u79 Z659 79)⟩,⟨Z1504,(R Z5142 u78 78),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5865 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6884 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z924,Z4448,(R (R Z7533 u24 24) u88 88),Z924⟩,⟨Z1785,(R Z5297 u126 126),Z1785,Z1785⟩,⟨Z2647,(R (R Z6215 u82 82) u108 108),Z2647,Z2647⟩,⟨Z3506,Z6997,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,Z7142,(R u1 Z200 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4751 u78 78),Z7677,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2133,(R Z5463 u126 126),Z2133,Z2133⟩,⟨(R u104 Z2897 104),(R (R Z6726 u68 68) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4022,(R Z7244 u82 82),(R u65 Z447 65)⟩,⟨Z1393,(R Z4903 u126 126),Z7794,Z1393⟩,⟨(R u36 Z2259 36),Z5641,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3099,(R Z6810 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z731 15),Z4270,(R (R Z7400 u24 24) u88 88),(R u15 Z731 15)⟩,⟨Z1520,(R Z5188 u78 78),Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z5982 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z6911 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z967,Z4498,(R (R (R Z7559 u24 24) u88 88) u108 108),Z967⟩,⟨(R u36 Z1833 36),Z5321,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2694 u100 100),(R (R Z6364 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3553,Z7023,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z258,Z3837,(R Z7173 u82 82),Z258⟩,⟨Z1256,Z4779,Z7702,Z1256⟩,⟨Z2150,(R Z5518 u90 90),Z2150,Z2150⟩,⟨(R u113 Z2955 113),(R Z6745 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4126 u78 78),(R Z7264 u82 82),(R (R Z510 u78 78) u90 90)⟩,⟨(R u76 Z1428 76),(R Z5080 u78 78),(R Z7845 u108 108),(R u76 Z1428 76)⟩,⟨Z2343,(R Z5737 u126 126),Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R Z6835 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4344,(R (R Z7495 u24 24) u88 88),(R u79 Z754 79)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z6023 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R (R Z6948 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1005,Z4540,Z7578,Z1005⟩,⟨Z1913,Z5349,Z1913,Z1913⟩,⟨(R u113 Z2739 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,(R Z7044 u82 82),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35606 ok35606)
