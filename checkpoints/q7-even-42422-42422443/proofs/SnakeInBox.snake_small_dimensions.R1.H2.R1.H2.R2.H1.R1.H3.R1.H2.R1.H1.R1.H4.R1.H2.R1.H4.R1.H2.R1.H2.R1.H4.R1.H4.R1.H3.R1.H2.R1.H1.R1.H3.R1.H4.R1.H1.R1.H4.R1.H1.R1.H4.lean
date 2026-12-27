import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s31240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 107756703318052) (lf 57349)) (node (lf 1826959) (lf 6420223621556246741008) (lf 1826959) (lf 1826959)) (node (lf 5436432453) (lf 9298240000213807661152) (lf 5436432453) (lf 5436432453)) (node (lf 1974501) (lf 1044943972181205062) (lf 1974501) (lf 1974501))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 93463857463338) (lf 79791760605864921497911300)) (node (lf 127554691580040) (lf 117660629778456) (lf 127554691580040) (lf 127554691580040)) (node (lf 14698569875) (lf 105012756086796) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 990866690986508296) (lf 8121147479) (lf 8121147479))) (node (node (lf 82208726765350394861289480) (lf 963877533110681628) (lf 990895278289190972) (lf 82208726765350394861289480)) (node (lf 134153036513428) (lf 7896026211044618059816) (lf 134153036513428) (lf 134153036513428)) (node (lf 6241869853) (lf 6375735332) (lf 6241869853) (lf 6241869853)) (node (lf 16980353213) (lf 7748299120674179547148) (lf 16980353213) (lf 16980353213))) (node (node (lf 6107144219) (lf 117660630409302) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1116998273187381306) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 108864469516336) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 81369229459476) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3490135) (lf 108857020432420) (lf 1204363)) (node (lf 303139) (lf 864793392700669968) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 1004379691844468744) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 120952453726271) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 756694357259911184) (lf 97861903990832) (lf 9597722763)) (node (lf 1433647) (lf 1117024657037197336) (lf 1433647) (lf 1433647)) (node (lf 1613973) (lf 945860934504169484) (lf 1613973) (lf 1613973)) (node (lf 1693419988264583272) (lf 8560054936911655288840) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570224147) (lf 1008898686447255592) (lf 1098986069003206724) (lf 5570224147)) (node (lf 16711606441) (lf 1008898681950765096) (lf 16711606441) (lf 16711606441)) (node (lf 16980353181) (lf 14965932068) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 7231871351402665394188) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 113260637044808) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1117005970171428942) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 882803389875388466) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 891794094777827348) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 8117333095634495160358) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 8265069165716397735952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223439) (lf 846751503112175624) (lf 6510223439) (lf 6510223439)) (node (lf 7986896979) (lf 1044956066809110620) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321394720907) (lf 1008913528579162128) (lf 108857020432432) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 9150404801462079504412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843415) (lf 860280997248581652) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 846751502105542664) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243008891927830546) (lf 1080959579020197934) (lf 990907372917112912) (lf 1243008891927830546)) (node (lf 138001260109995) (lf 9298167911833444024360) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 882810541465698342) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050873) (lf 1044912086343614476) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730843) (lf 1135020368882270286) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 1135043458425127032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129453998121) (lf 1098981670956818492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211569) (lf 882786896194338836) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 882796791798988838) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1008892084880637976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750363153) (lf 990896930509520904) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867109) (lf 6272559592575707807752) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745239183) (lf 117660831105048) (lf 9002920932959310135346) (lf 11745239183)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139091) (lf 81370236452884) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 8560199052099731406856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 93464864096298) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 8560199054298754662412) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 1135030264486920288) (lf 188431) (lf 188431)) (node (lf 57729796874309) (lf 8265105228598277226574) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1044942878508122180) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 9003001981259928535060) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 127550328537124) (lf 155655)) (node (lf 2214830097) (lf 7600815242275805528080) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 105013293342740) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 111057050402890) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3359103) (lf 882798990822244394) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 136352327729176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 6936723444023752441864) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724190736521) (lf 1080971123422527516) (lf 9003002003250161090620) (lf 79724190736521)) (node (lf 11437512784544503578646) (lf 864793394311282728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057693) (lf 105015977410596) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 747674506507878412) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 123158188548192) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1080966172667084858) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 5369225264) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 6936723450620822208532) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 990902974870536228) (lf 7158066364012550996100)) (node (lf 1368227) (lf 963875883037933584) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 105012487553032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 127550328922192) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 891816085010481200) (lf 11476787339)) (node (lf 61026184060967) (lf 756690504137375772) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269451923604) (lf 990868890211549196) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130793) (lf 882780298319101960) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 8117477228414757322822) (lf 10403094675)) (node (lf 16711688361) (lf 8043708250025619996712) (lf 16711688361) (lf 16711688361)) (node (lf 778331) (lf 120959097602084) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8560036924712169029644) (lf 2023663) (lf 2023663))) (node (node (lf 33537319477269) (lf 123156241842248) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940559313576148996) (lf 1080981571198910550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1004413779524010034) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1044916484390125588) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 909818389160394790) (lf 13221601413)) (node (lf 100617059377319) (lf 8043744265628499492880) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434569) (lf 891817738707189768) (lf 62127843434569) (lf 62127843434569)) (node (lf 7718199347) (lf 1099005860212703327) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 1135014318145765392) (lf 990902974870536240) (lf 9731940485)) (node (lf 62125695639569) (lf 981890282352754716) (lf 62125695639569) (lf 62125695639569)) (node (lf 16644833494) (lf 860285395295158292) (lf 16644833494) (lf 16644833494)) (node (lf 16980599019) (lf 7305793433487435923464) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 1135014320159031342) (lf 1099005860212703312) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 864791195690647598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 909832139229970470) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 846753701128798220) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044231) (lf 1080977167783411784) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751456828358694338600) (lf 909834889686761540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227955) (lf 891794095449096212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 909818389563260966) (lf 13355835527)) (node (lf 57727112241189) (lf 105564390883352) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1098953083654234120) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 7453151213295266594824) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11745222791) (lf 131954482479128) (lf 8117513246216660074546) (lf 11745222791)) (node (lf 16308920467) (lf 9150593952646429409308) (lf 16308920467) (lf 16308920467)) (node (lf 138003407855819) (lf 990873288056496148) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227422780) (lf 1044909887320621064) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642887) (lf 107215270133818) (lf 14429642887) (lf 14429642887)) (node (lf 1581245) (lf 963875885588070454) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 105014769614890) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1098955282677628940) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 702640708586242064) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 8855446074954330406990) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575352874) (lf 1098986069003329604) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3195205) (lf 882796790993436708) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 103359462211620) (lf 1138821)) (node (lf 6509830161) (lf 9150341744470226436112) (lf 6509830161) (lf 6509830161)) (node (lf 6241787917) (lf 12818571312) (lf 6241787917) (lf 6241787917)) (node (lf 7449960495) (lf 1044946177043005514) (lf 7449960495) (lf 7449960495))) (node (node (lf 92368641532036) (lf 3506559) (lf 8117477213021594533930) (lf 92368641532036)) (node (lf 15772016811) (lf 131948912115736) (lf 15772016811) (lf 15772016811)) (node (lf 1728661) (lf 891789698409218060) (lf 1728661) (lf 1728661)) (node (lf 16577781943) (lf 747672310303211528) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724123619464) (lf 878297596123529256) (lf 8560181070686570725444) (lf 79724123619464)) (node (lf 12282290327) (lf 963875884648546344) (lf 12282290327) (lf 12282290327)) (node (lf 139103322218715) (lf 108864469516324) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 891789696731217932) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 131954281152579) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 119859653066824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 120959097602096) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 7231889370199221420052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3342685) (lf 127550328799268) (lf 2483101701)) (node (lf 1315106069458231330) (lf 1116998270368808976) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405532717199) (lf 747672311309844488) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323012656) (lf 134155384815696) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 13624500363) (lf 89619861930000) (lf 1044938474622779440) (lf 13624500363)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 1044957718492545036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 990866690986606600) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161207443) (lf 837765199141748782) (lf 1098987168514834502) (lf 14161207443)) (node (lf 33539064487963) (lf 8265105207707556298792) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827035) (lf 134153237332004) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8560054939110678544396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 138551552344136) (lf 51131384569877) (lf 51131384569877)) (node (lf 43435608825863) (lf 1080983770222166106) (lf 43435608825863) (lf 43435608825863)) (node (lf 9076870068535266164902) (lf 1098983324385181746) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 7231970434992514236436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1098969576328527910) (lf 1006706695)) (node (lf 100617059360903) (lf 8855446040869469945872) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 1004413776705437704) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 6936606350433440595976) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 107214061027352) (lf 127550328799280) (lf 1171471)) (node (lf 1369155862660497424) (lf 1135012669683630108) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 51133398212635) (lf 882810540257738772) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 9002893888271801679880) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286293) (lf 107214598111286) (lf 9003056064037875679324) (lf 1286293)) (node (lf 68723570860061) (lf 927847088032170030) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 1004418176765280294) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 7453367388276404027404) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615939732) (lf 1080983770423492698) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575395639430) (lf 1008923970718318664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 107758515519556) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 8117477200926966628372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 990883183661285414) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 1134999473395925016) (lf 26940786647049) (lf 26940786647049)) (node (lf 12470404365078690807826) (lf 860268902083624972) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 747672307484622856) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854093) (lf 783715955829489692) (lf 7453367414664683094076) (lf 26939175854093)) (node (lf 1548467) (lf 6715398561528040243240) (lf 1548467) (lf 1548467)) (node (lf 9224371956933029675162) (lf 1044916484390510612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598973) (lf 9003001974662858768392) (lf 16980598973) (lf 16980598973))) (node (node (lf 18143619751945) (lf 1008913531397734458) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980123837) (lf 1116998272918945846) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1044940128319766570) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 8560280119092047478796) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 1008885487810838544) (lf 1826977) (lf 1826977)) (node (lf 6107521035) (lf 8265123247394833252438) (lf 6107521035) (lf 6107521035)) (node (lf 1925291) (lf 108864469598278) (lf 1925291) (lf 1925291)) (node (lf 3162439) (lf 1044926379994693668) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 909834881834975268) (lf 1138823)) (node (lf 12953329809) (lf 783705504831881232) (lf 12953329809) (lf 12953329809)) (node (lf 1495245659191148556) (lf 127556167467103) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 13087801379) (lf 8560280135584721895466) (lf 5033271307)) (node (lf 1548459) (lf 1008926169741606936) (lf 1548459) (lf 1548459)) (node (lf 1810629) (lf 76971183169548) (lf 1810629) (lf 1810629)) (node (lf 66528440393833) (lf 765686706665242632) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 107215269986344) (lf 8560199085085080240196) (lf 1204243)) (node (lf 1499305) (lf 1116998271979421736) (lf 1499305) (lf 1499305)) (node (lf 139103053766813) (lf 111057050353700) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 990868890009763852) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 138551351017507) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 138551351017544) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 134153237332016) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 8117333085738890510356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 1044956066809085988) (lf 4630618117)) (node (lf 1368103) (lf 1080943082922901520) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 105012487651336) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 1044950575089516626) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946263563) (lf 963877532305375248) (lf 945863679390810160) (lf 1946263563)) (node (lf 855780147877691534) (lf 864786796436111388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134423) (lf 81370236092436) (lf 14430134423) (lf 14430134423)) (node (lf 2105593) (lf 8560090965708674318344) (lf 2105593) (lf 2105593))) (node (node (lf 7748434236364146507923) (lf 107214061240366) (lf 990902974870585418) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 9150566937645734903848) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695248) (lf 105014500917286) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 909804095509233676) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 1117015865776078944) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731273269289) (lf 1004411581171810364) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244331) (lf 7748479269057321205780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3441009) (lf 846767994779959334) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 756690501989793816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7584096337) (lf 945860934235734024) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 8117197971152999383048) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 13087801368) (lf 882803388868755506) (lf 3154239495)) (node (lf 63225878470707) (lf 1008892084880998428) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961290) (lf 1004411578487455764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 8560181037701221892104) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 1008906383028650038) (lf 1677910023) (lf 1677910023)) (node (lf 12953559227) (lf 1116998272382074926) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 1098983323579875366) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 1080987068958376032) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 1135030259721961544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 1004418178778546244) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 1044916484390387732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 8560280133385698639910) (lf 40133852274697)) (node (lf 11342766217) (lf 102259413696536) (lf 11342766217) (lf 11342766217)) (node (lf 14698602707) (lf 76972189581324) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 882780298319003656) (lf 2040053) (lf 2040053))) (node (node (lf 44533509398541) (lf 105564056289308) (lf 891816085681651772) (lf 44533509398541)) (node (lf 16443138197) (lf 8264925063722461151272) (lf 16443138197) (lf 16443138197)) (node (lf 6510321755) (lf 105014500835364) (lf 6510321755) (lf 6510321755)) (node (lf 17249050813) (lf 6936642381429482881036) (lf 17249050813) (lf 17249050813))) (node (node (lf 1261025489527668744) (lf 12885491779) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16980091037) (lf 927847088837476410) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 105015977410608) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 81367081975828) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 7895909104260166680592) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 8855446081551400173658) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 93463857414180) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 111055640854564) (lf 90117)) (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787979) (lf 9298276029010826690656) (lf 6241787979) (lf 6241787979)) (node (lf 2072817) (lf 1098987168514957382) (lf 2072817) (lf 2072817))) (node (node (lf 92918464454791) (lf 3441021) (lf 990885382684278826) (lf 92918464454791)) (node (lf 1400875) (lf 119859653066776) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 76972189679628) (lf 16309182611) (lf 16309182611)) (node (lf 8121147447) (lf 1044909887320260616) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 981891931620196380) (lf 1044938474622943292) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 105015306240036) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 8117234002149041668108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107127827) (lf 117660831973462) (lf 6107127827) (lf 6107127827)) (node (lf 516143) (lf 1135012671696896058) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 122608834625584) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 990873288056274964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3539287) (lf 990900775847247908) (lf 1335435)) (node (lf 319523) (lf 8264979093723850162192) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 860268901815189512) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 120959097602128) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 878294295977984016) (lf 1044932977064558640) (lf 10403029131)) (node (lf 26941189349415) (lf 1135043453861691416) (lf 26941189349415) (lf 26941189349415)) (node (lf 2007189) (lf 945832893937762316) (lf 2007189) (lf 2007189)) (node (lf 1693423836756623464) (lf 9002776794681489833992) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570256915) (lf 1008913530189774888) (lf 8560280149878373056580) (lf 5570256915)) (node (lf 1581225) (lf 1080956277062434856) (lf 1581225) (lf 1581225)) (node (lf 1135030266232520860) (lf 115461539381284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 7453232280287582666764) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 113262784528456) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 1135020368680943694) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 891817741525762098) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 909808493555744788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 801731996492890150) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 8855364976076177129488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7583965263) (lf 882810539452432392) (lf 7583965263) (lf 7583965263)) (node (lf 7986896947) (lf 1044957723861254236) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940491) (lf 1080953530431176720) (lf 990900775847247920) (lf 9731940491)) (node (lf 26941189333009) (lf 864793393505976348) (lf 26941189333009) (lf 26941189333009)) (node (lf 2040023) (lf 1004396185324437524) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 8117414143935113560072) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243006692703223812) (lf 1116988376039227438) (lf 1044950569250865232) (lf 1243006692703223812)) (node (lf 138001260109979) (lf 9150666016837537234984) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 882796792805621798) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 1098955282677366796) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 981902379597906006) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 963883575726948424) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 891820491177246788) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244337) (lf 7748515297854340235284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 1384489) (lf 1116978477548142616) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 990866691188293640) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936103172250681444) (lf 666607514862911496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 119859854393368) (lf 990889780731052082) (lf 13892722831)) (node (lf 16308953267) (lf 8265123215508996046876) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139083) (lf 122605479264276) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 9002920909869565952008) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159251) (lf 105565598990371) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 864793395250806838) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 882810541734133802) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 945832893065330700) (lf 3326211) (lf 3326211))) (node (node (lf 516119) (lf 1117024662070427760) (lf 516119) (lf 516119)) (node (lf 44535120437257) (lf 8855401038958056620110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 1044942872669577284) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 9003056024455457079316) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 134148203610148) (lf 155659)) (node (lf 6509830173) (lf 8043537100045640073232) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 12818571300) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 122609103142986) (lf 7584211023) (lf 7584211023))) (node (node (lf 756683911430455428) (lf 3383707) (lf 8560172049193664806954) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 138551351017496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1810643) (lf 882782499154460684) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 7231871349203642138632) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 9003056046445689634876) (lf 88520417976457)) (node (lf 11437512784544503480342) (lf 9150422822457658785832) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369885) (lf 107764957872164) (lf 8389369885) (lf 8389369885)) (node (lf 1056831) (lf 76969035464716) (lf 1056831) (lf 1056831))) (node (node (lf 10537361555) (lf 123158390112352) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 8265105217603160948794) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 12818448432) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 7453232284685629177876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1044946171204288548) (lf 1089541)) (node (lf 1400995) (lf 981890281547448336) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 74773166325768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 127558314950736) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 909830483788398640) (lf 13624270987)) (node (lf 25841409253391) (lf 7600815248872875294748) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1004423672578670604) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 891787497708060680) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1134999476013858856) (lf 945864778902536262) (lf 12013707411)) (node (lf 136352328237224) (lf 8265069178910537269288) (lf 136352328237224) (lf 136352328237224)) (node (lf 778327) (lf 120952655151140) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 9002758782482003574796) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477261) (lf 123158389325896) (lf 33537319477261) (lf 33537319477261)) (node (lf 125357547602052) (lf 1117010368217940054) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 105015306485810) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1098959680723877908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 91264834207782) (lf 13221666949)) (node (lf 96218610196615) (lf 8265105194513416765456) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523123217) (lf 891787499385962504) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 107212852920344) (lf 1044946171204288560) (lf 10537279629)) (node (lf 1369121227842846736) (lf 1008911880117026844) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 882780299124572168) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 878304194132918326) (lf 8560280157574954451026) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 864793394713935918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 105014501179430) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 7748479264659274694668) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730829) (lf 1135024766928781398) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442498) (lf 1117005965339246664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 909834883244310596) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277107) (lf 7748524305053594992660) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 8117477210822571278374) (lf 11208417415)) (node (lf 26940786663433) (lf 92363808899096) (lf 26940786663433) (lf 26940786663433)) (node (lf 63228026216531) (lf 1098983321566609416) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768868) (lf 666607517010395144) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13892706439) (lf 136352529055768) (lf 9003001997752602951730) (lf 13892706439)) (node (lf 133602945163411) (lf 9298167905236374257692) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498824769596) (lf 1098953083654373384) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14429905047) (lf 927848738104918074) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 981890284097585206) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 93464864358442) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 8117513225325939146764) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 756683904919994384) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 9150593980134220103758) (lf 6107553867) (lf 6107553867)) (node (lf 1958123) (lf 1099000917779185732) (lf 1958123) (lf 1958123)) (node (lf 3260741) (lf 909818389160312868) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 990895278289027108) (lf 1204357)) (node (lf 10805813393) (lf 9297915697060171284496) (lf 10805813393) (lf 10805813393)) (node (lf 6241689613) (lf 107764958093380) (lf 6241689613) (lf 6241689613)) (node (lf 7449731119) (lf 1044946171204460618) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3539327) (lf 990885382684540970) (lf 1138699)) (node (lf 12550758539) (lf 138546787188760) (lf 12550758539) (lf 12550758539)) (node (lf 14832787653) (lf 1004411577950584844) (lf 14832787653) (lf 14832787653)) (node (lf 16577650871) (lf 8117315064743311228936) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 878301994170105896) (lf 9002902928456405270596) (lf 87970662170764)) (node (lf 16577388711) (lf 981890283158061096) (lf 16577388711) (lf 16577388711)) (node (lf 123709890977949) (lf 108858027065380) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 909804095509135372) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 131954483134576) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 123158187999304) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 120952655151152) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 7305676346494193844244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 134148203872292) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 1135012668878323728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 1004393985495842824) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 990907372917112895) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7453250302387237781643) (lf 107212047974416) (lf 891820483057057840) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 1098983321835044876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040053) (lf 1044909887320358920) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 878304193596047406) (lf 8560280150977884684358) (lf 12013756563)) (node (lf 67624059232307) (lf 8855401018067335692328) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 134148203995172) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 9002776796880513089548) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687899719) (lf 1117012567241195610) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 1098976173398679602) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 7305757411287486660628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3457387) (lf 8117369124431514189862) (lf 2617319431)) (node (lf 127005875364007) (lf 9150593946049359642640) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 105012487913480) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 7231754255613330292744) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 107214597963800) (lf 134148203872304) (lf 3154255887)) (node (lf 1369155862660448272) (lf 927827290380369948) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 67626072694859) (lf 882786897200971796) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 7453376393276635529224) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220741) (lf 927848737836482614) (lf 1220741) (lf 1220741)) (node (lf 173726931304476) (lf 963875885051199534) (lf 173726931304476) (lf 173726931304476)) (node (lf 942183) (lf 990896932522786854) (lf 942183) (lf 942183)) (node (lf 9482761497348356702400) (lf 882782498147827724) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8117414157133615939724) (lf 1117012567442522202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 1135024762163740744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 122608700489796) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 9002920916466635718676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1044926379995037734) (lf 1122313)) (node (lf 57727649128485) (lf 105564793585688) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470512451469747699730) (lf 666609717040283660) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007283) (lf 765686706262540296) (lf 2007283) (lf 2007283))) (node (node (lf 26939175854089) (lf 878297595318222876) (lf 882808886426894396) (lf 26939175854089)) (node (lf 1466517) (lf 6862972514117985091624) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029609626) (lf 1098983322371915796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 9003056017858387312648) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330320810210796666888) (lf 1116999922454822970) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139101174472861) (lf 1135012671428460598) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 1098971775352168490) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 9003001976861882023948) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 1116971880478343184) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 8855419057754612645974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 108858027147334) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 93461709930532) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 107757508788260) (lf 1204359)) (node (lf 15100813457) (lf 9150368766067990708240) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 134153237332063) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 115461539381328) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 113262784528419) (lf 9003056036550084984874) (lf 2885804043)) (node (lf 1400973) (lf 1135026961187029016) (lf 1400973) (lf 1400973)) (node (lf 2007261) (lf 105012756348940) (lf 2007261) (lf 2007261)) (node (lf 70926621122665) (lf 7231889363602151653384) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 927848736896958504) (lf 945863679390908484) (lf 1812111379)) (node (lf 2039991) (lf 1135012670488936488) (lf 2039991) (lf 2039991)) (node (lf 16980386013) (lf 122609103093796) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 1044912086343516172) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 138551351337084) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 981897981350068302) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 134148203995184) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 8560054943508725055508) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 1098999263142838308) (lf 2483200005)) (node (lf 30239724216359) (lf 1116971880478736400) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 74773166424072) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1044950569250971730) (lf 1990771) (lf 1990771))) (node (node (lf 1140957189) (lf 981891930814890000) (lf 990899676335603760) (lf 1140957189)) (node (lf 1071961176664260774) (lf 864791194482688028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650887) (lf 122605478903828) (lf 16577650887) (lf 16577650887)) (node (lf 2040041) (lf 9002812823478508863496) (lf 2040041) (lf 2040041))) (node (node (lf 1220629) (lf 981891932828155950) (lf 1044946171204337738) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 9298140890235679752232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 860285396503117862) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034801) (lf 76971183046668) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 1135030264285593696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 945860937725395004) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260715) (lf 8117414150532183326740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 8117414160427787976742) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 105563585478680) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6510223377) (lf 945830694914506760) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 8559919828922833928200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 13086818328) (lf 9002893911361545863218) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 1080949679992668188) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 909832138022010900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 1135012670891589678) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 1098969576328912934) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 891789697402585100) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 1117015863829921888) (lf 778273) (lf 778273)) (node (lf 57729796874311) (lf 1117024657037197384) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 990899682979577924) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391803) (lf 1098959680724140052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 9003056034351061729318) (lf 40134926016521)) (node (lf 15637749927) (lf 1116994970222805016) (lf 15637749927) (lf 15637749927)) (node (lf 16309215443) (lf 860278797688422412) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 891787497707962376) (lf 16980549861) (lf 16980549861))) (node (node (lf 26940249612297) (lf 107215269888028) (lf 8560181066288524214332) (lf 26940249612297)) (node (lf 1548437) (lf 9150368779262130241576) (lf 1548437) (lf 1548437)) (node (lf 68725987057755) (lf 122606686879780) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 7231790286609372577804) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269787) (lf 13087801416) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 981890284366020666) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 107764957872176) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 846758097832935444) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 8264843985735028801552) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 9150593986731289870426) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 990900782491205702) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 990885382684229668) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 5369102372) (lf 155653)) (node (lf 1318945) (lf 864783497095872528) (lf 1318945) (lf 1318945)) (node (lf 5436432397) (lf 105012488036360) (lf 5436432397) (lf 5436432397)) (node (lf 2072805) (lf 1099000917913403462) (lf 2072805) (lf 2072805))) (node (node (lf 92918464454789) (lf 3506557) (lf 1098971775351783466) (lf 92918464454789)) (node (lf 10994520702000933650442) (lf 123158187999256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 860285394758287372) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1098953083654012936) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 1008895937198424092) (lf 8117513251714218213436) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 8855256902879259574312) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 97862910623780) (lf 8389402717) (lf 8389402717)) (node (lf 1056887) (lf 8559955859918876213260) (lf 1056887) (lf 1056887))) (node (node (lf 3959644171) (lf 119859653664858) (lf 3959644171) (lf 3959644171)) (node (lf 1581247) (lf 927843783054786618) (lf 1581247) (lf 1581247)) (node (lf 1908965) (lf 111063492804656) (lf 1908965) (lf 1908965)) (node (lf 3490073) (lf 1044916484390027284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1044943972181000228) (lf 1597579)) (node (lf 352291) (lf 105562780532752) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465414) (lf 666607518017028104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 120952655151184) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 1098976173398310960) (lf 11476770955)) (node (lf 26941189349391) (lf 6420223628153316507676) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443482309) (lf 990868890009985036) (lf 16443482309) (lf 16443482309)) (node (lf 1693423836756607080) (lf 801715503818473480) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 9003056050843736145988) (lf 5570453523)) (node (lf 2040001) (lf 1116985074618269736) (lf 2040001) (lf 2040001)) (node (lf 1826911) (lf 115455096930340) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 747674509326467084) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025421) (lf 117660831105096) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 981902379396579414) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1004411580500721714) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 81369229557780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 846767993437683750) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 9150512881256066826256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465169) (lf 882780300131205128) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 1098999263142862940) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246859) (lf 1080971122617221136) (lf 1044943972181000240) (lf 10537246859)) (node (lf 62125695688745) (lf 105563585839132) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950551) (lf 105013292957716) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 8560136001704948105224) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891726479364) (lf 1116999921649516590) (lf 1044956066809086032) (lf 1243008891726479364)) (node (lf 7010609527555859234970) (lf 9298239969427482083368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 1004410480183771174) (lf 15101304993) (lf 15101304993)) (node (lf 17249050817) (lf 7748434228663000907788) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682637) (lf 1008923975214694486) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393151111) (lf 981897974504865864) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 891820484734795844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 8117450179329202356244) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 891803991053746214) (lf 13355786375)) (node (lf 26940786663461) (lf 1134992876326060056) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192721) (lf 1044940126038065160) (lf 62128917192721) (lf 62128917192721)) (node (lf 1675407239156768882) (lf 6936642379230459625480) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11745222795) (lf 123156241842200) (lf 1044932977064804402) (lf 11745222795)) (node (lf 12550824083) (lf 9298140883638609985564) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 945860935041040404) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619388) (lf 945830694042075144) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429642899) (lf 105565599850554) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 105565330669622) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 1004411579963850794) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 990868890010124300) (lf 3482023) (lf 3482023))) (node (node (lf 778263) (lf 1135039060579942512) (lf 778263) (lf 778263)) (node (lf 57729259970569) (lf 8265123242996786741326) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266859) (lf 1044957722250641476) (lf 8255266859) (lf 8255266859)) (node (lf 3547567) (lf 91262686642212) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 97861903990820) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 8264898028930557345808) (lf 2214797329) (lf 2214797329)) (node (lf 6241787973) (lf 122606687084582) (lf 6241787973) (lf 6241787973)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368171745412) (lf 3408255) (lf 8117459198623085019178) (lf 92368171745412)) (node (lf 12550791339) (lf 113254932742168) (lf 12550791339) (lf 12550791339)) (node (lf 1728709) (lf 1004410478438940684) (lf 1728709) (lf 1728709)) (node (lf 16577880247) (lf 7305658325498614562824) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 1135014318951071772) (lf 891820483728162884) (lf 720655664502898824)) (node (lf 12282388647) (lf 105564391145512) (lf 12282388647) (lf 12282388647)) (node (lf 12839492374438441861148) (lf 107758515421220) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007735) (lf 846753699786424332) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 131954281152547) (lf 10537361547) (lf 10537361547)) (node (lf 12953559201) (lf 113262583201864) (lf 12953559201) (lf 12953559201)) (node (lf 1876165) (lf 6375997488) (lf 1876165) (lf 1876165)) (node (lf 3440925) (lf 8117315071340380995604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490139) (lf 115454224498724) (lf 872488965)) (node (lf 1466531) (lf 1008911879311720464) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 122604673597448) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 134153237332048) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476885643) (lf 105564056190992) (lf 103359462211632) (lf 11476885643)) (node (lf 61026049777679) (lf 7895963154052764991516) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003847) (lf 1044940126306500620) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 909801896485978120) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 990900775847329862) (lf 14161191059)) (node (lf 1531963) (lf 8855364989270316662824) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 127556167467044) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 765688905688498188) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 131954482479176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 1135024766727454806) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 945860937054306354) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 801722102901522452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3211625) (lf 990883183661023270) (lf 882786900221427845)) (node (lf 127005338443943) (lf 8265123208911926280208) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 1004411577682149384) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 630578717038575624) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 107213658325016) (lf 115454224498736) (lf 10537246853)) (node (lf 1369155862660497448) (lf 1080969474155085852) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 51133398278219) (lf 846758098034458644) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8117450172732132589576) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220755) (lf 105565331415094) (lf 9003002015344788996178) (lf 1220755)) (node (lf 9224227823600260169882) (lf 7600896323561772761134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 91265841102886) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 8560136003903971360780) (lf 17248952545) (lf 17248952545))) (node (node (lf 6936696433977169445004) (lf 1008926174237950042) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 1135020364117164104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 1004413780731969604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 9002902902068126203924) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 8560199068592405823526) (lf 13355901063)) (node (lf 57727649128487) (lf 1080956277062172696) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618214931) (lf 1098953083654496264) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 8117233999950018412552) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892968591) (lf 138551552344088) (lf 9003056040948131495986) (lf 13892968591)) (node (lf 133603213598867) (lf 9150666010240467468316) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 1004423673115541524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 8117513223126915891208) (lf 16980599029) (lf 16980599029))) (node (node (lf 963870385950048390) (lf 963877535123947578) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 1008911881861857334) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 990896932791222314) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8560235083095773691916) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 105562780139536) (lf 1319055) (lf 1319055)) (node (lf 7181295691) (lf 9298167932724164952142) (lf 7181295691) (lf 7181295691)) (node (lf 2056427) (lf 909835989198389318) (lf 2056427) (lf 2056427)) (node (lf 3293509) (lf 91264834125860) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1044938474622779428) (lf 1335429)) (node (lf 12953329821) (lf 6862972500923845558288) (lf 12953329821) (lf 12953329821)) (node (lf 1495245659191197764) (lf 122608834625599) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16175194347) (lf 1044957722653294666) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 107212852977692) (lf 1044928579018293290) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 981897974504865816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482323) (lf 909832137485139980) (lf 16443482323) (lf 16443482323)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87970662170760) (lf 878304193193394216) (lf 909834882237677636) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 1008911880922333224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 122608834625572) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 76971182948364) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 136352328081528) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 131954281152584) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 127556167467056) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 7453250299084138692628) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 990907372917112868) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 927820693310603280) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998051014) (lf 860280996443275272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 990907379560972370) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 927831143100301328) (lf 909834881834975280) (lf 1155085)) (node (lf 131403384971407) (lf 9150341751067296202780) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134471) (lf 1098955282677751820) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 1098953083654111240) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 105564794544174) (lf 9003056051943247773766) (lf 14161240211)) (node (lf 33539064422427) (lf 9298122875837170237480) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 134155384815652) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 846753699786522636) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 981897981551394894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47833655336967) (lf 1135026965750710362) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500755017) (lf 882810542942093372) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 7453331363877431509012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 9002812839971183280166) (lf 4764803079)) (node (lf 127005338427527) (lf 9298167898639304491024) (lf 127005338427527) (lf 127005338427527)) (node (lf 7583965257) (lf 74773166686216) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 630578719991365640) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 107214866432024) (lf 1044956066809086000) (lf 5301739535)) (node (lf 1466419) (lf 963856087936204828) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1004410478975811604) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 891787498379329544) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 173731159187514) (lf 1008911881324986414) (lf 173731159187514) (lf 173731159187514)) (node (lf 942187) (lf 990883183862710310) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 8117450174931155845132) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 1135026965952036954) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 1008926169741606984) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465828) (lf 945863686705791044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506487) (lf 945837291111841812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 1098969576328790054) (lf 40133852209159)) (node (lf 57727112224777) (lf 105565330522136) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668770955282) (lf 1004384090159480844) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 74770012209160) (lf 16980582645) (lf 16980582645))) (node (node (lf 26939175837705) (lf 878301993364799516) (lf 8117450201319434911804) (lf 26939175837705)) (node (lf 2007219) (lf 864786797241417768) (lf 2007219) (lf 2007219)) (node (lf 9224371956382669815962) (lf 1098959680724262932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 666609713080860684) (lf 17249050869) (lf 17249050869))) (node (node (lf 1261025489527685140) (lf 1135014320964337722) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548445) (lf 8265123229802647207990) (lf 1548445) (lf 1548445)) (node (lf 8929278100447367282850) (lf 105015306240048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 9003056020057410568204) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 6198808649475800924176) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 8855446079352376918102) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 122608834707526) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 846770192460890148) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1044942872669356068) (lf 1335431)) (node (lf 15101075617) (lf 864791193677381648) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139655) (lf 860264503768612872) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 115455096930384) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 107212047581200) (lf 882803388063301680) (lf 5033287691)) (node (lf 1548429) (lf 1117015860944044056) (lf 1548429) (lf 1548429)) (node (lf 1810581) (lf 76972189941772) (lf 1810581) (lf 1810581)) (node (lf 13872528070710259515496) (lf 765686708812726280) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422724115) (lf 963877533915988008) (lf 990899676335702084) (lf 3422724115)) (node (lf 12953510057) (lf 927833887450136616) (lf 12953510057) (lf 12953510057)) (node (lf 15101304989) (lf 12818448420) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 1098955282677268492) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 138551351017539) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 1008919579114340430) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 860290894866645042) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 846758097833033748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1099005860212703268) (lf 4630683653)) (node (lf 30239724199943) (lf 1134986279256653840) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 860285394489851912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1098993765584724050) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 1008895936393117712) (lf 1044942872669356080) (lf 1946296333)) (node (lf 1071961176664260750) (lf 819740898920677404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430036119) (lf 860278798225293332) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 7231970428395444469768) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 1098989367538090058) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 8855446054063609479208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 1004400584578973734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 945832893065068556) (lf 8658034785) (lf 8658034785))) (node (node (lf 86322065875085) (lf 1080977173353726030) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 1117024661869101168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 990896933999181884) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 8560136008302017871892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8560136018197622521894) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 85766739034136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965201) (lf 1004418174752014344) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 9002641686692668473352) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 113262784528408) (lf 891810588123512882) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 1116978477548503068) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 1004413777510744084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 909801896888844296) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838675991) (lf 1080971125167358006) (lf 5838675991) (lf 5838675991)) (node (lf 1548475) (lf 8265069182209072152622) (lf 1548475) (lf 1548475)) (node (lf 1990885) (lf 1099000915765919782) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 909804095912099852) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 1117015865977405536) (lf 221207) (lf 221207)) (node (lf 44535120453641) (lf 1135039055815114824) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465768) (lf 990899676537126980) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506491) (lf 8117513229723985657876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 801734195516145706) (lf 40134926082057)) (node (lf 128104447402121) (lf 12885491736) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430134419) (lf 1004393985764278284) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 909801896485879816) (lf 2072821) (lf 2072821))) (node (node (lf 44533509398537) (lf 107212853280796) (lf 909830484191166524) (lf 44533509398537)) (node (lf 2007229) (lf 864791195287994408) (lf 2007229) (lf 2007229)) (node (lf 53332555816989) (lf 105014769303588) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549853) (lf 7453151215494289850380) (lf 16980549853) (lf 16980549853))) (node (node (lf 1946378259) (lf 113262583898190) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 1008911882130292794) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 107758515421232) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 882786895388770324) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 9150287701274697891856) (lf 1564823) (lf 1564823)) (node (lf 1053962173196812426) (lf 9298167939321234718810) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974507) (lf 990900776048754758) (lf 1974507) (lf 1974507)) (node (lf 3375437) (lf 97859890708516) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 120952453464100) (lf 286725)) (node (lf 2214830105) (lf 756683907067609104) (lf 2214830105) (lf 2214830105)) (node (lf 6241738821) (lf 105012756471820) (lf 6241738821) (lf 6241738821)) (node (lf 138554573144292) (lf 111063492853834) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 756683911430455428) (lf 3539325) (lf 846770193803214890) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 131954281152536) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 860290892316508172) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 747672308155727880) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072136) (lf 1008913529384468508) (lf 8560280145480326545468) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 9150404808059149271080) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 122607492284452) (lf 6510321693) (lf 6510321693)) (node (lf 1056879) (lf 9002677717688710758412) (lf 1056879) (lf 1056879))) (node (node (lf 6107127819) (lf 119859855229018) (lf 6107127819) (lf 6107127819)) (node (lf 1564859) (lf 963872580610621498) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 122609103093808) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 1098959680723779604) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3391835) (lf 111056043720740) (lf 1597587)) (node (lf 417827) (lf 927847086018904080) (lf 417827) (lf 417827)) (node (lf 100948774286038799349235726) (lf 1004384089891045384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855513644349823500462) (lf 122610311200848) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 882808885621522480) (lf 13624254603)) (node (lf 26941189316623) (lf 864783497901178908) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832672917) (lf 990896930777956364) (lf 14832672917) (lf 14832672917)) (node (lf 16712130805) (lf 846751500763267080) (lf 16712130805) (lf 16712130805))) (node (node (lf 10134659219) (lf 1080971124227833896) (lf 909835981749305414) (lf 10134659219)) (node (lf 2039977) (lf 1134999473396187176) (lf 2039977) (lf 2039977)) (node (lf 794719) (lf 122609640030244) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 8117315066942334484492) (lf 2056383) (lf 2056383))) (node (node (lf 18143888187405) (lf 119859854393416) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778593349) (lf 1008923977160851542) (lf 6778593349) (lf 6778593349)) (node (lf 16040911047) (lf 909832140035276850) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 990873288056373268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 882796790993518630) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 9298086833846011674640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412361) (lf 1004410478170505224) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 1099005865245966440) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720901) (lf 1116999919636250640) (lf 111056043720752) (lf 86321394720901)) (node (lf 62125695688721) (lf 927847086824210460) (lf 62125695688721) (lf 62125695688721)) (node (lf 2040033) (lf 122605479002132) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 9002857859474782650376) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891927830532) (lf 1135002774548742190) (lf 1098999263142838352) (lf 1243008891927830532)) (node (lf 9224227824150620029098) (lf 9298275998224501112872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 1004411579695415334) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 9002812825677532119052) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719763613) (lf 1008923977362178134) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486173319) (lf 1008919572671742024) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807456308923179341512744) (lf 1004411581708681284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195187) (lf 9002893894868871446548) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 8560181054193896308774) (lf 11208351879)) (node (lf 22542605918217) (lf 783718697226534936) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901350691461298454544) (lf 1044909887320743944) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1675405039932162148) (lf 7305577260705321746440) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892706443) (lf 123158389325848) (lf 1098976173398556722) (lf 13892706443)) (node (lf 16308986035) (lf 8855446047466539712540) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139035) (lf 1004418175557320724) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 990866690986868744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 105565599064122) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 927847088569040950) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 909832139498405930) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1044912086343876620) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614215221262) (lf 1135043458626453624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729796874249) (lf 9150566958536455831630) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 846767993437601828) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1098976173398310948) (lf 1106053)) (node (lf 6509830169) (lf 8855193839290336739344) (lf 6509830169) (lf 6509830169)) (node (lf 5436383245) (lf 105014501302310) (lf 5436383245) (lf 5436383245)) (node (lf 7449960527) (lf 1004423676739420234) (lf 7449960527) (lf 7449960527))) (node (node (lf 92368641532038) (lf 3441023) (lf 909820588586516522) (lf 92368641532038)) (node (lf 11745452171) (lf 123151745351704) (lf 11745452171) (lf 11745452171)) (node (lf 2007251) (lf 891817738975625228) (lf 2007251) (lf 2007251)) (node (lf 16577781975) (lf 7453232278088559411208) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 783718705078321192) (lf 7748524331441874059332) (lf 720655664502898824)) (node (lf 12282388631) (lf 927847087629516840) (lf 12282388631) (lf 12282388631)) (node (lf 15101305051) (lf 122608700391460) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 882782497342259212) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 131954281570416) (lf 12550643867) (lf 12550643867)) (node (lf 17248559293) (lf 117660629778504) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 115461539381296) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 9002758786880050085908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 120952453726244) (lf 1409359877)) (node (lf 1315073083908046852) (lf 1080969473349779472) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 113813078204559) (lf 860278797419986952) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209264) (lf 134148203995216) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13624369291) (lf 107215269789712) (lf 990895278289027120) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 8043537106642709839900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834326425623) (lf 1044912086343999500) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114409) (lf 74772159791112) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 1044943972181082182) (lf 12013723795)) (node (lf 33539064487979) (lf 9150512894450206359592) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 127550328922148) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 7305676342096147333132) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 136352529055816) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 1008926176184107098) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 8117369114535909539860) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1044926379994775590) (lf 1105927)) (node (lf 100616656707719) (lf 9298140877041540218896) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 909832137216704520) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 6272523563778688778248) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 95668450738200) (lf 120952453726256) (lf 702640716170477700)) (node (lf 11216124826914795094032) (lf 1116998271174115356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 67626206978123) (lf 860290892853379092) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 8560172030501967134728) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 107215270101046) (lf 9003056058540317540434) (lf 10537312389)) (node (lf 1548349) (lf 105564793798702) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 945860936248999974) (lf 827459) (lf 827459)) (node (lf 17248952513) (lf 9002857861673805905932) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117288054694580748428) (lf 1008926176385433690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035941177349128326) (lf 981902372551442504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 107764957970500) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326259) (lf 909808493958610964) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 945847186716491814) (lf 13356032135)) (node (lf 57727112241161) (lf 1116985074618007576) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668972421186) (lf 1099000913752653832) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 9002677715489687502856) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 878294296783290396) (lf 7305793462074738245692) (lf 1187857)) (node (lf 8929061901273685835922) (lf 9298239962830412316700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1044940126843371540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 8560280116893024223240) (lf 16980599005) (lf 16980599005))) (node (node (lf 13745439023113) (lf 981891933633462330) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 1080969475899916342) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 990885382885965866) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 9002956940865608237068) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 79169669234704) (lf 1564833) (lf 1564833)) (node (lf 7181393995) (lf 9150666037728258162766) (lf 7181393995) (lf 7181393995)) (node (lf 1925323) (lf 1004413780866187334) (lf 1925323) (lf 1925323)) (node (lf 3342661) (lf 990883183660941348) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 891820483057057828) (lf 1597573)) (node (lf 15100813469) (lf 864786795630805008) (lf 15100813469) (lf 15100813469)) (node (lf 1495245659191197708) (lf 115461539487826) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16175194343) (lf 1098989367538212938) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 107214597963811) (lf 1098971775352045610) (lf 2885787659)) (node (lf 12684976269) (lf 1008919572671741976) (lf 12684976269) (lf 12684976269)) (node (lf 16443400389) (lf 1004413776973873164) (lf 16443400389) (lf 16443400389)) (node (lf 2039929) (lf 9002758780282980319240) (lf 2039929) (lf 2039929))) (node (node (lf 87970662154376) (lf 105564391890984) (lf 8117477227315245695044) (lf 87970662154376)) (node (lf 1581239) (lf 1080969474960392232) (lf 1581239) (lf 1581239)) (node (lf 14832853149) (lf 111063492804644) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 945832893064970252) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 136352529645688) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 136352327729224) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 127550328922160) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 765693305882492948) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 1044950569250865188) (lf 2483134469)) (node (lf 1315106069256880132) (lf 1008885487811231760) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 765686709819359240) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 990907373118521426) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957195) (lf 927848735286345744) (lf 107757508788272) (lf 1140957195)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650899) (lf 105013292859412) (lf 16577650899) (lf 16577650899)) (node (lf 17249018089) (lf 801715505831755784) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161436819) (lf 107215270035502) (lf 945866977925791818) (lf 14161436819)) (node (lf 32439015923739) (lf 8265123222106065813544) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 860280998456541222) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 882782497342357516) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 1008919577168183374) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 1080987068757049440) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500754985) (lf 882808887433527356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 846758099175309332) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 7305757421183091310630) (lf 2617368583)) (node (lf 127005875298439) (lf 9150666003643397701648) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436416017) (lf 122604673957896) (lf 5436416017) (lf 5436416017)) (node (lf 16846315699) (lf 7748263089678137262088) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 12886237208) (lf 1099005860212703280) (lf 3154239499)) (node (lf 32439284424723) (lf 981870486714122268) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072629275) (lf 891817739512496148) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846119099) (lf 8117459179931387346952) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 981891933365026870) (lf 1677910035) (lf 1677910035)) (node (lf 173731159187484) (lf 1080969475363045422) (lf 173731159187484) (lf 173731159187484)) (node (lf 106994141370981130044981282) (lf 1044940128051331110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 1080987066810892384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 1080987063388209224) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 945863680263340100) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522871) (lf 990873288056635412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 8117513239619590307878) (lf 22541666230281)) (node (lf 57727649128457) (lf 105565598990360) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 105012755988492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 846751500763168776) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361882121) (lf 878304192388087836) (lf 8560172059089269456956) (lf 44531361882121)) (node (lf 16443220147) (lf 783718698971414568) (lf 16443220147) (lf 16443220147)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 666609713886167052) (lf 17249050845) (lf 17249050845))) (node (node (lf 1261025489527685128) (lf 12886237256) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 2072765) (lf 105565599105082) (lf 2072765) (lf 2072765)) (node (lf 1876069) (lf 97862910623792) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 765693303332306964) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 864776900026007568) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 9298167937122211463254) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 945864779774967878) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 891806189405683748) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1098986069003108388) (lf 1597575)) (node (lf 1008911880453062800) (lf 819734301850910736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 61028331806791) (lf 630578720997998600) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 122609640030288) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 878287698908119056) (lf 909824986230177840) (lf 5033517067)) (node (lf 12617859212) (lf 1135030259721961496) (lf 12617859212) (lf 12617859212)) (node (lf 2007237) (lf 122604942393356) (lf 2007237) (lf 2007237)) (node (lf 1693423836756623476) (lf 8117333079141820743688) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570207763) (lf 981891932425502760) (lf 1044942872669454404) (lf 5570207763)) (node (lf 16711688375) (lf 981877083783888936) (lf 16711688375) (lf 16711688375)) (node (lf 139103322218653) (lf 6375997476) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 747674507178983436) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 138551552901244) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1080977173152399438) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 882810542271004722) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 882786895388868628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 765703199339659302) (lf 4630814725)) (node (lf 56628540203047) (lf 7896134284241535614992) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465225) (lf 801715506838388744) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 1044956072647655516) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 1008885487811190800) (lf 1098986069003108400) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 8264961085922410414108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1004393986301149204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 7305757404690416893960) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944596496389) (lf 1008913530592428078) (lf 9003056054142271029322) (lf 15944596496389)) (node (lf 102816351084699) (lf 9150593959243499175976) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 860290894061338662) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 990868890009862156) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 1117005970372755534) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 1135039060378615920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 990895278490615868) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 7453367402570055188518) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 981870486713761816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192777) (lf 990866690986729480) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867123) (lf 666607514057605128) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 117658683621400) (lf 9002902918560800620594) (lf 9731956871)) (node (lf 12550856883) (lf 8855364982673246896156) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 105013293219860) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558077) (lf 8117477194329896861704) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838659591) (lf 1116999922186387510) (lf 5838659591) (lf 5838659591)) (node (lf 12685107357) (lf 9150512897748741242926) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 105014769352746) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8117477196528920117260) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 1135030262339436640) (lf 778267) (lf 778267)) (node (lf 57729259986953) (lf 8043744299713359953998) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449384) (lf 1004423676336767044) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522875) (lf 8560280123490093989908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 909820588183650346) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 113262583201816) (lf 15637749897) (lf 15637749897)) (node (lf 16309248211) (lf 860280996711710732) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 74772159692808) (lf 2023543) (lf 2023543))) (node (node (lf 44533509529617) (lf 927848736091652124) (lf 8117477222917199183932) (lf 44533509529617)) (node (lf 2007189) (lf 819747495990444072) (lf 2007189) (lf 2007189)) (node (lf 8389369947) (lf 12818186276) (lf 8389369947) (lf 8389369947)) (node (lf 16980549821) (lf 666609716033650700) (lf 16980549821) (lf 16980549821))) (node (node (lf 3959660571) (lf 113262785462350) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 1080969476168351802) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 122608700391472) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 909808493555646484) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 9297861653864642740240) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 9298276025712291807322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072811) (lf 1044943978019749958) (lf 2072811) (lf 2072811)) (node (lf 3391821) (lf 103358119936036) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p31240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21142ab48439086155a3cfc84b0aad1e76424855683cf1e740f3479b8f36079a3ccc79f03cd1e563cc81e68ec71e540f3400d8ec600323b0c76100191d763ae800c8eb31d6400647558eaa003219cc37f06710cee1bf833a867b0dfc19e44db8a52136a258c52b096112ce29584b2884f14b421344258a5a1092215c52d085511d61cd8474a497149c29e45398a4e14e229dc5270a7548761c3921c812314c40485211845248427c6c22b1f19482e1c3920aa39f16bc8e751e38422478a8f9c5e723e547361d091cca3a719648e951b9874246e28e0c3a1238146ce1cb91b287570e741d551b78a6246da8c3c38b230d49260249170a2fb0e1c8be516b8a3245aa15dc38b05750b061c582c0887b14d421e44ed8a6213b21ffc3a107fd0fe61d083f887ef0e841fb44378a6a10da21ac535086910ee29a843a862b0e2418a434d870e0d321a3c387068d0d161c3834484bf08a412f425b8452096a130c22904c112261d1848884b308a412c43d1873e0f4225fc533097d0bbe11682ee852b08ac14a43d3873e0f4a1e7c39f079d0f2e1cf83ca879b0e7c1e643fb87420fea1fec3a107f913d629884f489e314c427844ef8a6213ba279c53109e5151e2978546a4570e7c9154373842a0dca923c04922e946061149180a48b186c31c5243822a019c12e524182ea48fe41c878390e21e0a15ec25904be16a415e523d857203a407080868f2f1e5c0f3523b807a0ea291cc7d5104320fc41047d390e21f4a91bc067040548d61468344a467199c918c3a90fda219a8f7c11d23dd48be10a8390a45b1df443342b78e620adc101522b80de16bc1e95229845a1b3436382eea44f03a4072802887530e541d450af9f4e42bc0d68f3ea44b0e2c0709186a44705fc0dc522181ba080a90fc5850bb51e4e3f28792a43b1b341a345418a4e150290dc5a50bb5486630b86150ae921be438886ea42f032c0ea4e519ca2485c0d881b31c95485e73681ad1cb139467328e51035e3b0a8f7c395007a050c8f783a8a42b063406281cc9f1b0e842fd85749e4f3e3479381ad20b50d261c38348a427005c00f8086a423018c12f520f8b5a16a439842db844e0b6a906c2c716b1482e3668348909f213c3b5c8330ed54826021808ca40f0e7c2d183ce8ff708a42d2825a8f7f1fec3df42af81a60aba1a5c387069548161c386cd0695480e0c781d2a403084c0658112857f0e2c15f51ff8af617228fec225012e0a128fdc2bb0c3f188c30f8574a3f3089404b828aa3ef0f942bd83a8a3eb10442078405222d47ce112809f05151fb641987eca3e3047c01d919b2326050a3bec8330ef947be3f7877f8fc61dfa8f6c5630aca1b628b3c5af22cd10e629780e3087147ae232873f0c1a1d928f4c751043a0e428f3c0e102250dce1b991e58e8a0e428f1c5270e7e119429f51e184320e420e1c0cb018a070c0338028a3bf21343d051dd873e14d429983d2a38b086c8e251db813e0a223e2c28f05220ff208bc8790f89044608b81ed022147661628a16a3af09c41358fe8a3ab40041339046a3a704dc244430987020c228e8c7690fd1473e1869166a39b029c1fc51cb8a6605a4014818b040547260f781ff021d471e41b878b91021e2a364c6c90d8e15d28e2c0e10229470e802904b04ce3aba12ec22904b9470605383faa2cf08a48b351bf8bee0fec1fb80230d9e15d28dec5870d62175a8ddc18109b945ee29a80ed22f546e605383fca36f1b3c23f84f0907b20fc41e46d5870e1b5430a87308757012c1d541d781c2086408641d583aa07a40eb51b5823a051211ac57d046946ce2ce805d077d46c605685690ace158c14a8193005146be13391ad846646ae04091a98f461da643d8768a34f206c4458780a34b09d411951a384e608ca11bc221006e08da8d0c221046d1ed68d087b48ebf1d7c4328668a34321e43f3519f8c6e18d4398519d823e05128cdc581046d466610581e70a7a1e544458834a32f0e6c31e811f08e946560a291938f4e1dee42a877aa3231b6c2ff86630c7615d28c7c15d0d0246360bb918b8d4646263c2883f10e9461e30d82bea30b0e040ad868306161a8c35ac7d1111621b2048c6cb09e1023e048800f011d1aa635486b50e61460e05385ef07f614d421d871d0e4a18d43818606a2ff0e848bf51818b4a09ec188806b04bd45fe2fd80b107f545f636a8346825304a40938202a2f7189421c517987160af28a9c5350c4a10f20e1c1bd0386031410181270452033c01481bd0386454a42bc53508711fde41987f68ff7222c42b47f190f21fea3abc7570fe1001e00380010b320912400c85d1001213643c87b4902b1d7c40a47f38b2e0ef23adc75b10991f2e3af87ca8f8f1d6c3f947af8f5e21ec3e3517790f61eba8bac39d0b120eaa15cc38b057145ce3d7887b0f6d1eb643c87aca2e30e741d5516f8f921ee643587b8a2db20ec3bac85d0ee905a60b281690051058e0b3816300510e461c28390a2d71b2c0c884f0a2d3161431c516780de097a8b2c7d9111621f23b2c83b0eca216c318516381060214014516183da07d40e94233844208ca8afc993115e0b1c49b515da2ae45648adcbd708b628e28acc45308ae10fc520515788aa11642218bc6a2ab019c8a9c06b040539367269153005a00c477a51539c9a397c01b8e4a9c9b00bc01a803b1c99) (ReplayFast.packedGroup 6 0x4d40988202a69311e42644ae58a0a141c27c8ae4a68f14142838a64a68b05440e6534384324d061b48390a67f004400c808ca67b1cf4957c20f255d4cee8bc82b90c460c8c18b9210a6730db48f24bef831e0d7c0e64bdb870e063c1014bcb831e0d2a522ca4517de2f6c2288bca97df112c2318bee948b295c522844914754ba603c92e8a66f28c42278ba0a5671894076843aa5170584959523f86ce48fa901c6c5251528d6220845b08a628d22efc51f042e480a2eec5dd0ab2177a99ac0d50412113c9609333a2da04128e5c18f23951f16312925d01da0afc3e2824b049a0f4421e51db82c21a140f387d5061106d6293815d23b61502078c17f06fe082499981b501e203d43ca878302e54cce3c687890f061d8c0798172a633189498c533185724cbe0fd8314a65b01e40bb532b8d821ba2318c2c70c614ca60bb87850fa94c9e282850b15d14c960218088a647201c41d532186c6480a926d24b249a1b9a38bc7d70e2d2d7e06a80d316bd4c7e24484a8a49f1ce4927531da44e0afa98dc3a3074213ba98cc0ed057d4ace3428308900b4acc40248098f32202298bc19504054c563a88546a6271c6438e931189e64c3e0fa8856a61b1e4c0dd530b8f221f72443c17f0d86221c0dd530980a616648eb5307851e45e2982c1f509e54af61ad92bca4bb03b492e5303842e4ae296dc38725b54c0602191d900514bfe926924aa5fb07d408a52fb83360d2297cc0d10ec54bde7748e7f04d23a4297ac827106d4aa695483a8a5e70fac86352838e864a0a95ed2bf051a0e440f481ed25794bc640d88350a814bbe3a791e0a3970a3490240c7818e472a0acc15902ae0b6c3e5875ca5db04ec0ba433d82fe0cf2975c07302ed06360c5818d00510cf61a8833ca5d3056c0bb51e584324792973c7750f3548fe0c7920482f3150491f8178a5cb168c2ba52e39e7e3cdc2038f38a5c31a2c39852df87d64b763098428a5b71b441a486538ca61cc296cc21525af1d3c1c852d58b924b4e3ad87a2a5a31c7415f52cf80ca0222966d2cd0826102c85a52cda176102486452cb8bf20a52964c755258f1e848d052c5851a4a440fa9204a5870824960929786a24a5a960c5090e7214fa95fc28d0e321c741a581f5252147ae16391eaa57b4a44392834aa57705fc19ec6c306794ae63a68546a56f02d420b52b58e9e18e2424c8492567207c25952b1842201e4957c541247e05da956c07304720a02955c23325531eac3f752a78d8a0fac26e52a5810a032408852a381b610aa950c6d709e94a7e14e8110a53b18042ba529b8192030c014529988f213d294bc17f0a12082c41b878b017a06ea94ac047019d4a4e0709291851a45e2947c7370a16060436083eb0dd249e426e48878dd21e4e3c98886a51b099c080528b83121372944c0e124014a1e031825ca49f493c29f52858b4a0972941c2170a3e151a940c19109e549fe3058428a4fb16bc1e8410f83ea043a93dc6c109b949e63f18884a4cb4994318527783361b5c27947878f0e20ba93ac33d050645e2939c20b0a7d49c60709178a4df06bc7d4525f81c2497a936c5870bb549ae85d840f1e7d471e0dd91c70a7d49a636584f2a4cf182c1d7842aa4cb217c2a0526387d60ebc893485f907a217a930c0e1051a497e30d9178a4bb18948bc525b8b46176a3bbc1070eee18ca92cc7750f1d495e40a87eaa4ab1b0426d52538812406a928d24b249f1ba4926c865106d48d68b68106a3f709bc80451f790ca1ba28f8c8471069476e3b18834a3b3017c0308202a3af1d843ce51d583ce212a430c1050c621dde3bb8860a37f186421d51bb8afe48ca8dac6c110d546be30c8638a34740042bf900aa3371424925519981ca0ae28c8c61b0575460e3ef8840912716148c148918c0a46420e1c04703850ade1c582b6911f149c8cc42bd84520af2446c38b23f5222e01891ae9113475c8ea453d8e7a14f2440c387246921fe01991f6855f0e0c157487b8592476243cc22123e121c62f391da8f8b0e843e2486b8a5246ea3f9c3970fe5217601d919a907f16048d04235844208d2419c3a1237d20b601e91b48fcb15f48d1422f844208ba143c225050d0a2e112828a8513089414443f387320fca29fc5270a7d0ee61cb83b8877f0e5c1df430b87020c2a123c223048d090e1118242848b088c122424184460902118c22104610a16112828485bb089c16e4473873611ca1ddc39707750ef61cb83bc87830e5c1e0446f873611ba23bc39b08ed11c61cd847089bb14a426e44298a5a10a226cc52909b11e663f287988fbf1f943ef47d78fca1f5a3c3c7e50f0d1dde3f2877683cf20fc0f34791907e1e423f1c83f10591e1641f8784801b1f8c00647ab8fc61eaa3b6c7e30ed91f3e3f187ce8ec320cc3b0480f9066203a3b8c8330ee1205e41988168bd321742f4485b90ba216a403c85d100d207e438881e90cb220443f48279102209a3ffc8810ffd1f6e44087da908f222c423476391161d8a412c88b1049206e445881a9007222c40147d991161f623e8c88b0fa1215642a88648fc321543f0480d90d620323e1c86b0f851dbe435876e901721ec40547c190f61f02421c87910851d5643c8754902321e4408471791261c5a429c88d0e2d212e44887169093223c38b484791121c5a2f4c8530bd1155e4238556908b)) (q (ReplayFast.packedGroup 6 0x79a630c11d23250efe69c838707120e2c0078011002600ac02580450092096413082630ac615942c885a505de323c1df8dff19ae34446d1857d023a08cc3d4877d028a06bc24c8dfa877f337c1c3838905de0efc6148c3d023a08bc3d4877d028a06bc24c8c60877f0e1c1c482ef07160a5469d83fd1a96102c04c8d59077e0f7c24c8e3e877f088402a8397070e0e241778d4f0eae1d541df811f023a12ac2448dac9ab312646944c958f421ea43aa877d01720512647c38707160a546568c8f183a31dc64a83df00aa0fec11a841b1aaf1e843ab87f29aa7205c3d44d4f8f424e2a6a5ccdb1bda359c6278d171b4e0e5c112809700aa04746a4938a992b32b46388c8f190a325460e8c7718fe0e5c113811d00aa027c11a8d498ec21ea26a0c1ff0e5e34e421d872103de45c40228049239228d469fc4990a8d28d651a9159178e111451b44978e4e07dc24b84a509e134ee39381f7091a12642784d3987120e2c69bc5af00de098267cc5ef237132f60448c7b8032033a607c7ab23411b7e95491a08773165c1dc44a789be46e21abc4b5066701941e842a5854a34fc14e84a71a82126463d8cf90666355c2be8357007646843d4877d275e354c0d78144894f352c63d42a599f20ccc6ab857d06ae00ec8d087a90efa4ebc1528c7b035a0512152c4a71a760a94197829b1a6d0a961ab84a71a760a946ac8cf90666355c2be803b23421e9c3f087a1022e4ebc16e83530c9206c46a784951aa5129e15282f51ab10a961a78cf90666355c2be8357007646843d388550f521df43d08811275e04ec607838706fa0e241c583850cba129c18082d5275a353c8ce8473035a068c0d4866918f60d445b18b4b0536476c69b82a51a710d5e67c83331aae15f465e82fb05e634fc69d86df04c608c43d387e1272e352419783571a6d35261c38389070a2d8c53b835326a6056c10387d50f0a05d21abccbd05f634fc1c3838b0be20a6c14a8c7b016235241ab81b3093a354a1abccf90666355c65e82ff1ab215f436f826304621e9c3f082fb1a7e0d5c37084091aa612646a0539799f20ccc6ab857d0dbe098c11887a710aa32f417f8d59094e199a36fccbd05fe35642538cf90666355c2be86df272e4e7c11853b190aa199a9cbc3331aae4e5c67c46638f4e215433146df87120e1434b832a866733e419985830b02350424f8d58866733e4199803b23421ea436f8d5927621df467c803b275e05140a182070442303c1c3837d07120e2c1c286790cfa2f044ce8b8316e62d6c9a9817f02b61f540f380d901ae1d829d8c6df1ab233e4199803b23421ea43be93af028a126c2858d52894f18fc2538d3aa75f047c08e8d4f275a34ea36fccf9066600ec8d087a710aa1ea43be87a1022e1b7c69d811d0c7e0b6c3348cf9007616cc33381430e6a461236fccf9066600ec8d087a710aa1ea43be85b3070e0e241c282f1094e4eb469f8d4f233a21e433486670dbe0d448c28b62a75b0e1c1c492e5826e19641774d4b881e352a617c5ef0c0d1c5e2c4939a894f0e1c1c4863b0c7a0bbc09b8d4e866732f417d833305e634ea199c38707160ccc14d85f118f60a540588d49081610242538d52866734fc2c28333008633e41c381ff070a34dc197896512d20a7c38b91751a82160c01f91a10f421e9c42681170fc247cc14583551a92002c36d85ef23820b74303863b25ca46fa001c003000a0a2c8b782dc8e2f0cbc2c28cf90a9615542f085e71a92029c1fe8717234200fc9d647178f421e9c08b87e105ba0d4c1aa81250a16353c26f8d52866734e467c8c2f006234fc607838703fe0df40f7838907160e14138822f0f4a1f0c9d78c7b021a03d45028a21143a285c16983330c1a0c9c4f68a310d064d4c39d8716a75f33e4617803104e208bc3d387e10f42213469f81ff03de011c14d8d37065e0d4c8f9819f1a92029c08a80cea75b45c46a044a7894e35023b7c76f0f494eae9cf8232a327050c8c98234a7530f7c2cb8055077d4e9e01d8143232608ca8ffc3d70b2e47fa9d2c5a307a14e8e324812508e54e868d0939f8cce4e7642a87a6a73701148b853998c7e199a9cbc2731a7148e691c84b2a72b0e241c5939380c60962318c60d0c614e461bf86c3108d4e3e2b283cf090d195e11582290575121e24384be8ca7195c329538d8d861ba2983c029244e4c1a9c5c03b045d4e2605e820903754e1e2c79248a70b1d349c1c21b0a8d4e06337867b0c3d4dfe8bc82bf052209342ba44638c1a118c1638632a6fb17c430352dd81b64b729bdc8150aad4de6340815d096546a68d48232a6ef066c36b84f0a49b1ce49265375841e01e42308178a6e7037406f8028a6e305fc361833aa62b087498a536f8d220c529b6c73909f614fa9b5c4f907d6110489c536986de0e429acc68502c20c2a0ebc21901c2075c9ac9178a6cf14240dd536582ba1a0425853638a16221a9b0c2d50cba0c029afcaa3110e29ea0ebc29b03ad4d761b492ee910f0d444434713907220ec437885b0d461c4c316535b8a821f5e9a987d710814d6638e9340a6af0b941a45355891e12fa0ebc32303ad4d4e0ad868306154d462de8b46a69f05ac25f4a6589f629929a6c351249d4d2e1078176a6871a0434f533b82b64cf20ebc1d726861d3c070871d057e4cec99c8291062e48442ac86068263) (ReplayFast.packedGroup 6 0x7422a7c37d18ee153c9db8cfc8a9f0df49d68d230c7a153c63b8d0b18464e7c65b838707120bbc08c801b0aae19a43338735007a0a9439381f707160e144358cf9099613c423a84f710321dfc0a28143040e221c67f8cbd85462d2a435cd17080234722abc63d072a0a94111886310aa2134408847308ea12ac26585572372345c43588708aaf0a9411185e10ac6155c1e8859d1a21308e9d68d230c7a15ac66f8cfd197a33943348863102211d426591b91a2e027c2f38c2299cb15ac66f8cfd05d215c41528cff053a0a8c68486e11a52339404f8d1719f20e1c1c5838516960d4428b8ab899cb0a941518395045a088c1c3838b070a2d2c1a88ab9039203140668cb7005200f40a2804f0eaa1de265ecdf105e632da611c84d19be33f4152828910d70a8c67f47878f5a09122a7c37d0a9e15fc685454f86fa4eb41c383891a1634c432782ef05f204646918cb7007a15ec2a6854f054a088c1c383890c9e0bbc00d82f71a1234b463b93b719fa1e1c3bc881108e611d425584cb19f2345c04f875500ba4e946884787828a06c424d8d2886fb0df42c1858127610df63c382f3278221ac9df93c105e61e1c4358c71275a3284603803f06fa0a941328c8090d74eb41528c2310d638e465e8ce504ca3652672cc19007e0df265ec2f51c8d21ae35d886a98d7010465e4c5980260084067486b87120e1462c832b05ea098c13f8c6b05ea00fc11987a90fda21ac1d44c5987120e14195803f275a098c13f8c58984700fc1ca93ad054a088c1c3838919de339417a8cf30c7a4f3417781190d764e5c131827f0466308c3d0805310221d5423a84cb07e233e466d53cd8d7633142b58cdf198215742b2803f054a099411987a50f8617543148dfa9c3707fc0f7811298b308cc3d487ed07524f3462c83e31c354f3611987a11022047c1be863d279714ac239437d86fa08ca9e4c27f278f0e241c293c58d760caa9e1c3e31a814f061798787275a0a946098dd519a200ec9d8837d04664eee1328d7a86fb18f408f839b054a088c1be87a10f521e9c408877d10aa11cc23a919d0286199c334868102ba1b042818181040e1cd4351918f10ea014c3f181e70eaa027426e53b185ea379a6fdc2a30599337e1c3838b1bf521ae1f18e2c8f0f0bcc9d8803f054a09a43c382350f461d6c43582a50b32171c66f862b198921ae1f08cde8f0f4ec401f8395054a166413493ad044608d43d087a90f4e1df43f68855277621fc1d483e11c36204408f863d233a050c421847308ea19a4103815d07de1b04280886b0f0e05da9dfc2f519654eee01f82a504d208d43d487ed07520f8417a8e2ca7630a94134823119121e843d287ad0f864eec6218041276e358c9d88d7b054a166413482a3048a0b3c02793bd81de02229ddc7a10f5a3224152859904d2014c12293b72773358c1518d7aa76f0e1c1c585f11bf54e562cb83db183b18ac2e34039807200cc0168c888073310c01c8c1ca5ab165c2e351ff858e29ca1dfc11f233a19a42818474855f0e1c1c58d38854b0a941df82aea3a318a41694dff8ad60a523b4c7690f4608ba6f8c11d023e340c9d68d229bdb1a5c3334dc387b20f8c6f84d4180660ea48e880809a730a7c2f88294877f0e241c5827b0ff50abe1df82af18cb31942be857b1a1531966f085831a590abe1df82a51a724b541578de11bfe00fc8ff8c6507b2350471f4da78fa61e526a0cc6504e2365261ac72f0e4218e23f9c4bf099117262b18606855f0a941df92d5055e17241ca803f0fe608cc3d487ed10fe4b543f991ff186930f61bb8606986b37b401f82330f461d6c69c8c4907ae171c61c862b18a51fce01f839504420e1c1c4838b04c609d412c825b272a35046f680190ac630f414a863f186a46843d087571086179c3f945c9877e0a949db8231054a34e41df8dc30b2e1e8c3ad85c92772171a2e4c7a30eb60a9469c83bf1b86165c6d385c927730f7c8ff8c429b4f1ea43b587a10eae0a9469c8dc30b2e16f48ff8c43006201540408da707794ed633593b510d10abe15283bf1a720abc9dc8dc307b6373a9dccd3907ae0f846f842af854a0efc96a82af0dbf00fc36f42af877e0a946f3858b0cfa0abc9dbc26304ea4e5462142af854a34e41df8dc30b2e08841c4838b04621e843d487a3109a1d5c3b5875b0b92171c314873b0c0e158c2f785f104c237246b1804f00c621c41de8c430c1a107401882af01014ed63d58230a76704943aa53b19af618ac6e7539f870e0e2409582ee8f7f46240ba42af858e18c43df82aea5ab342c69692d5273d4ebe2f791c0a73f34e4688939704c64e7c8ff8c28a73f165c02a83d7072a21fc3f38757077a1fa43ad87ef0eda00cc04085c708a234729cbc389070a0caa96acd391a2234b41eb869723fe0c9c6148d410066340c33c83a91a621fac31f93b0a32700fc8c98232a3ff09e49ca51938f461d6c8ff4e3fa55208ca6a0c38707120e2c12c825b003635026fdc0a50529313e3ad85c68fe734e41c4838b04b2096c9ca804f0032158c6248c4f07f60f5c20d87f29bdb34e41c4838b0b22165c13080631891369e2288dce9b470e1c1c58d678bf602c414a4d598f5608d26a7cd5308e5352e0188234877f16341df4d418aca0bba1dfc2a51a820efc8b84d3b902a1fd266bc57d25aa08d2647c52d01b6))) (q (q (ReplayFast.packedGroup 6 0xf340328c26996312642048cd4905f20bc6584cbf8a6614d42cc8597197e48ac66c482f894233b4209882e9a2f1e040bb482f8816373226dc5330a6a16642cb8d452456371a268c399105e049426d44cf89a2133c8ea4d118086342613c8d0380c6023267ec5330a6a35749158e0498bf14cc2988c5e99db383c25084091bbd33962978533099132c6676840b19b908de2be8236905f133461146798a5e14cc33c84c8905314c429a91cc8ebb18f442f919c86770cec6f28a5f1c2a1004715433b9c561d74658840506751d762988535239a385420184991c85136e40a875c895b067c256433b94be3852006c63f0efe15fc1ca882d023a19a4333820703020cec16e82db0a06136c1a8815b105220bc3e987df0f324d4c00692ba99bf18fc3344cbd82ba083c39c9241249531a6297853318d1325603291dc9927014c3aa4c7d8a6614d43d844af8b1a4922256c6db0a45108e25784ad084610848ea4c699bda1322383c7070a7d2a7e34b84c8953714cc2988a6490bf48b4334410f821e217c54c85091535217e27e8503153d18ce39f846523c6217c3194c5f825a1222532c3a323a52986649922b18f9297e29885350fc717bc1fb47b180ca0f32375c7390dd5191e36b819b069519161a88a76876f4b34971433b8c8e1b0c16e41a780de49f20afc3612415043e52f8a6514c103660f4810e80b3036419d8059008a012c72f811f0c7a00ac00881a71cfa0ff4265847510321dfc0af41a7808a19120afd19d035e057a02cc02b0f6203642c083b71966088431e80450736217443c87a10f521e9c408877d10aa11d4239919d0cd2199c294815d034e06840d787350d821a043748883110a207c3f184b309ba02643b0805903ce126462f4c0f80ba09121dbc7b101b2160419d863d008a012c015801123421e84408847509960ff473484cd076d205e60788188f63012c022811f093239b42088e6a8677011402585ef0676047c734840b076f1264736433b81b217bc31e8045009600ac007833b1cbe39a4110858101324b1c2b185e107362044421875508e612ac1db8816867703640228cbd18d21ec46348581008a32f42f0863d00560e6c40c879f08e60cec1db8c9510b90cee007856309560f442f780451da6102c19d4c69808a17bc6344cbd844208942f88e7298d339f4322c40b02bd0cee24c8ed682bf126474040d9808a19147718e850442012c737811f18d231b42c6802b002a00441ce839b0bde0ff42658ce5109a204423a84710aaa153431d8cb30aea3b1c14c8ea3012e47e4144875501b2337c0af8ef3197a1ea43be8145034e06840f387dd06753396022804b1cde047c015877919fa0512322c0450816339219dc6450c920cea67ec1af19cb12647784cdf8b4a168c74b805d1db5336e0a2847510221de240bc3d11ccd1f3640b87cc999f34ec2374cc9835a4672660c6cb09d932f62be91a0996706b48ca91a0994317bc1fd4c878bf60ff2091d2d3046502561cd8123012a1d52642c7470e6131c60c884f48f9f09d46a547cb84ea18f40928d4f1a951f262cb83df00aa0ef23ddc30d04bd1d668bb87588f73088440c87b18f5621722efc693269d0d9e1b385de8f5f00dc0188e52892b0a4c0cb8344866f049416e87af23410b6601d832f023a0a2c3dd884d0f961e8416e854d23410a5e12282cf0f861ec2143c265046508f604d82f7050e00fc2c18297060208f46428c71190e04748d087a10f521eac08b877d028a06c416c8ca705ba12543248ca0847b1ee42c1803f047a333c3e7811d0f421ea4408877d028a123c24d8dbb066e36f211ec03f0b0646843d4877d0f4221343d587b9047a4edc660832f23e6336c39381f7091e126c2788cf8847b19f408b839507160e1408e81450362126c2478e350c920b7416d832f06a235b411e8b5a8f73160c01f8cc91b3a46843d4877d0f7206c43e44c8185ba20b463fc3510cd11f2624d8dae8f73051408f848f1b590cde2808c22852f026c14382f7053a32146388cb30c7e04741a78583007e0a9414c91a118fe32043d087a90f4e0cdc13281170efa215463082dd105a19a43338207196d0a1e04d82f719120a746cf82a519a20a5c08e803b1b6a32f48d0854b0a9a4edc6b1832f27160b7411d87c90f720a1a65ecdb51b3e334408e803b0f521df40a281b11bb6126c1804297854a4eec08e803b197a379c14b8db5045e04743d087a9022e1df416d81450c9206c46ea84951bb50a5e01d811d054a0a5c1be4cbd8b0218fc11982db0f5f045c3d0437d86fa1e84119854d0a920b6c3d7824286fb1eb408b837c852f0a5c9dc4cb385fa32ca65bc50b0e6a221a19bc63f023a1e843d487a7022e1df442a82db05ba20b40a186690cce0c1c19b82070a161cd40dd86a310de1e32611c125184531de2c1803f2341308e324847490d7323c42547cf854a08cc1328d7885b30cbc63f811d072a0e241c5838503620d4465386fd16e62d6c16c823d854a088c1c3838b047e08f43cf87550bc2024c14a454f80160b7204dc2f718ee026c2a78d028aaf0b743e7879e8a9f3424152838707160e149db8cfd19fe0cbc65e409b853a31da006c2230136015c006437d8486154c16d42f786fa31dc2a78d3105f20bdc68493b719fa155c67f82a5070e0e2c1c282a316962ae41a8867d16b5155e0f781f70936) (ReplayFast.packedGroup 6 0x18418a52e39e2a03d473f52df8e7a083c2a052cd82b64aba8b9d173048946ce3d987f723654b1e188825ea58301bc1e752bb843e080a8f1c01123c540861ec9020a56303f49e152aba4821502953c84d10e1213e4278080a4fb1a0c351527585e60732933c19b09e948ee0329206a473063c1a452338e761a0c31686a310b321bc42c522d81c20ae2915c83b10b618b28fcc6bb0bb9134604c84d0a3c70064044476780a634ec3b38080a3bb084c0e651db807a474e31f91baa39701941e751a9823a31d23ddc55d0ab20c343dd801b05dd070e11481c29cd30d3c73444d1844e134219bc649066d469632b9306a32b187c9bf51938a56476a0bcc20f02f106d610781b48b6b00fc2da4c61807631828b5c57b232544d61059366a2630834974512f88c24ac26d7c59f1b5d34561058d1499ef084467b5111807608ca62fc57b18bd332601a8cc8991f0e0c6474ef181b64b7a771c189254d3b6e22492668a7b149c29e4d318d2634c23d7c03f0f5d121e34584869db30d449b84ed586ca472a751c20b258121fe1ca887e90e30894438485d8442217274bc0e3237d3a16298916a9cd34bbc0658e3e9ccf425415190729cbf07a40fa81129c8725f421f89769c7f25944cd835111f138e61ed83e1202d38d626f83fc9c5701949044e158b3e16843984e05842a4da26f8c5171be10c2634183089bf3144c98140a5814a02848bc4df58a7e4c8c2154df188f237b60c884f09bcb01f49a54ddb8e521c9432d92189bab159c2af85d49b7b01b41e64dbb83e607ac0e74db9803605949c74daf8bd616142ba4dad84fe023a6b2c5a7079d3576034820294a3114c22b845514a1109e06a844f084d35666d68d591aca0f7c6ae4d599b5a356476583db1d9d36b66d78d651b5a35726d7cd591d9136b66b283e72219369618d832704b535766ae911e9acb0f8c6b24d9d87ae0f848104d839b060f5c1ea91489b0744d41f091309adb16641224d6587ca0f648974d5d87ce0f748884d599ab23ba41eb8ed49ab30f841ea8ed89aa346a403f4d4f854a099c1328c389a9714d407182029a8f08a41cf85af0d9134c6247934e9a2b13f492548df91be23842ba4d098c720a0430b826099fb18742ba4cfb8a8e07a40f684f30e4a215a67bc2c701a6119499991e299cf02bc27283fc99b314c498b4ccb8436044a663c17b03ea49d265fc20b037132ce39e9342992b0e5c3ab884307da1f2263ac63f05b531a639e820f25e24d9262fc3d7247530ce4088472820f0b240834c0d807646541194a619ab22142422c81b10d916e6110885d23be21c22dbc7f70f5116562ca85330a6a33ea2caca611996165467e863d0b6e30cc01882750afa30322cac5b318ea16e45308ccb0b6e30cc01882750afa0bd42ca8c61046605bc3d0811710222112626d1df23e52986530848f19f9298629985310746474c2ca85b7186609d46a587a710aa18fc2be8c68908b192416d847326b21a1491c45b9823e04744228ccb0cb216522dbcc7d1bea31f468a8c7d0b7236e46c1862b0b6e156426d857d189a09cc530823100821e8c3ad85c71a6245c46e345b985fa16e2626c5b70aca15f44178845182b00ec65948458a6614c408c811f0912332a2dcc5b70ace33f44228c7d0b71211629985310c7a18fc66591d30b2916e668a822119fa15e42db85650ac6136c2d985b9182a20bc4228a6118be339c6658def0736210c2f3829b1ac9305668a8cfd007615e46c18273181b08cc3d3885518d121262e186668b731e846a38579182a08cc01f85b91b8d16de42485b70b29212664a8d47198e34544248d4704f2018c29985310afa00ec6c1827304661e8408b8c0d0c76192466584890026023260ac2731b05048e2be827302463072424cd470b66344442245b7992a33da2cac5330a6a336226dc5970b3216442d985b709b631346a385b91866165425088448b73011468445958b2e166460a8cfd0b6e136c2dc85950b2615242a98525005e32fc8d287a10f521e9c408877d10aa21242468cca9093047c239814308ea199c334815d0d361b044244d3d83621b843ae4c158b6e127c26d45b78b2e16642db867919f93036181830d1b4a047416d45b78b6e00f42da8cbe8b7314cc29a8c15245630322dac5490aa616d22dbc5970b3215242a985b3108a32fc251803f19fa16d62da9233075216dc95545b58a92154c2da85b9275534a69ce823299ef351c13c80630f7533666d2922b1a79332e29985351aa248ac6fc4c4d8a6614d41e54c338a6614d4626922b18652986299853514c1331e13c92108ecf1eb43b34cc3807e38fa65fc5330a6a34a265dc225054621c23b6c76d0ff131d62518845905e0cec63a8cbb197e21142be8cbf270e335401f83a90fde1eac3f28cc6997f33642578cd4908b33dc6658531105e31d467c8cdd07320cec65d857d044232fc6718cc3108a1d6c6638c1d8afa09cc60e4cc38a6220bc63a8cf919ba179c14d8cc299cf14c429a80a707fd332e29985310c7a18fc6738a651995080610081f102292ffe27c8bfe99db0a8c14b488b80a6222a66ccced07ae3362417ca5f105d32c601b87e4905f20bc24e8cb09a8b049416e4d3b8b32014c13782449a630f941eb83e11bea31f462b4d298b32165c67dccfb24563452691c3d7075132c64178cb119b933b6299853507ca)) (q (ReplayFast.packedGroup 6 0xa7ca488e5f2946482a9fac32327762ef297fc50925fd4f0e1ae82df09294eee9dd837501960a7c109872524ea50d40cb5275831e49d41a453bb86463424039860927760c649fa8b9308aa4f0aa51c22d05260b948b153f5a90e4efc9fa8b64a9430bc41729485053d527e2c58606a93b17ac397872d0216042414e8607292215842c5929b0252488418053bb9a120c8c5dc807306322e5c9dc815b16e14886397872d025e4eea0cbc72f0e5a521460192208327065c0c9549b843652660718112a92f09e418a4c03815a52125ffcbff18055256116813322c552461cf9490a9272b2c5be83511775300e9938c0297ff4c9c5ff547b891e13c2a33c7250e3a1454a23c67d0e05342668481108c5b16f439d862c9a131cbc392872d0e3a1ca4a1b94470c3218048cf8281045251f4a38821b06323422a23c29d0e4a0a6c97e834b286e17ac397946728d2352c140821b0992524c11486210bd61814a3d839f078a33f4a2b9473288e4a6aa49c6070aba162c140872928fe0c6400d806f05de4a9c18043d38b4e0f4a240c48109e952461d09431291f038c21b548d8e7a2eda038c0df00e1511e39287290906511aa45c031235946ae01891ab045d52260359456a90f082c1078a5aa90b17d414a54838b4e0f2aa32c55928c952065df8acd06a22dfaa3fc2810632515aa3ec06f1ac951ee39484bf28860e8c67e547991b610fc46e547792f610fc4bf54758c2a185c2ba944f05d24a6aa39c22d0aea0bac94d5471a8de1322a1bc1eb286d51be39484bf28860e8c90c546b950a081c56554678c4e519ca35546d8b3e51ae2d48280a8d31614a1553c3976e2e4c2de93c2a8cf1cbc392872d0e3a3854a1594658ab6189aa30c4f528c1518e4dc843f135550c62b3943088572e5c5d58ba108562dc2a2bc72f0e4a1cb438e9456a26717cc1fd51238b7a3bbc89983d92245518629184a8a8bf1cbc396945d81460284101545b80d20f3aa2cc5c3162d515e9078260a5fb07a497e52a7a54e13229aad35509915156a0e8b9d087e2e4aa29c47b09915146a0e898aa89f126c2458ddaa4cf0e8c1d0898724ce25a2a26c4410a75512e28e9384a86b07aca1a5165a2ca4e32a24c36d23d1511e337865aa38f141c8e354458d861b045be92fb175d0ce6105817f27aa460c19c544388f612fa9add33b16dd1d9e107940b107221bc39e815b26b61d9c99d523986be48e2a20c5b324f948e61739238a84f145ca13543f8a2a0672998c22b045208b49984e919d2209c47f653e781b6111c2154d839b064f9aa1ec4850cb550ee108844f0a8150e62b2856b0c4d155e1b591e882fb1a0c0ad83830e6a081c3e88763108e4d4c184817d0aad4fa633e93e8a5f70b9c97d543783f60452a1ac1fb022516de3e785b7275150ce0f48390836f04ec0db54318ada189aa17c455246550b60c7835f05be0d22a15c59f0ba933f63108cfc89af135c214542985ce0d22a13c47f1bd95096392872908f619cc32d47678ece49f2a11c22d074619642ba542180820232258c68502c21c94394881f0fa612c2352c22b045248b2258c4b1251611a416a865a8d431a9438286a0a83f1a043514de58e72141429c47db82b637923c9c0db0857058421541b98f2606e23cbc7db0f2d2a3622084531519507622084531719506e2208df4a5ff4bfc9c64d09822a037c684442b875e1a142155411a8221322a0cc15b0d7d505e13982651d2950560ae86bf8e724aba2abc6bf047e155aa09c11f1819503e8e58280a227123425f4d839b0644941ed9112a81b5034a07541188f2177aa07d03104ca41ca921d28724855036139826d1fd93fc613b826b04e23fc2960cd5925820a02940c441144d146628c92808f7f1efc34f540b8e7a1502a04d09507ca4222a03c16b0629501624584f4a8070dac96c46eb840e1cd428492ff0dd5500628393ff817a3d929fec07726751d9e3b392aaa55b4ab499d4b0182ba2c029fdc20f041a28323b6c05527521db404052338b7a48ca9fcce551ece0f947a9462d8c5a216435253f787aa40729dfc45f277d46ce8d98c0ea7eb056c39d933b269618ac9f9c78510ea49f2402c2df060110ae402842aa7e3146c38153ef880e3d4a9f6cd9d20614fae0ae93e5234f469c0bb53e98a421c0a9f3cd83224136766ce901aa7cb057425953e385be057a9f0c2df27be057a9edd3db04ee09cc73f53df83e60c529eec15b06114f6e81882711dd14f6639e93d689670ebc34084b2a7af083c9ad53d58e7e15029e9c15b02e94f4628884f2a76f16f49db53cf9cfe406c1f29030a77f16f49df53cd825205b29e1cbb924662db29e0c44917394efe39f922b0a814eee0998202a7731cfc22f92aea54f124425f5189a54e08ca798c0310f9e0f7c02a91aa9e5f05dc8c4869e9c9f393c79783df1e614ede39d9184a76300fc11947878f0e1e829d5c01b01114e7e2798a2aa54f4a9c3d05397842215048b6d16d0205303e2ce8c0e8f831f043d18232a61b0604986932aa71f0f3c07482b8a70f4d6403786251ac94dfe25584c8a6e3132424584be8327064c8b1536980c212fa9b3c31904c14d66037825c9ce339c41368e82a69f2e7c2238bb6a58f01ac963518b8d06462c89850219cfe408480d53438646177298bc06d097a0f423b3c02f0ecd4c1e39a92f18d06056c8ea52e980c6) (q (ReplayFast.packedGroup 6 0x1c747028319085651049564b7f90da2dfc10b8a8d03960dd414f85eb29720a5400c94c50b0a4efe8f1947e96ff21b40e58375151a1c747028ba9241a47fca5693bf297a52d41068b7f063210aa5bfc73d0c122dfc92584f7296d2dfe341873d0a4e20d49c88b7ea97b21b41ba81cb053e08ac546871d1c0a47fc90694ad041a457c392818f247250b41a48daf08560b540ad92ad27ba03f499453bf841a1c747028609277e51baa56c71d151a21b4702920d23fe072ca568ba906ea085c14f94b918064d12a5cc72524e952b638e8e05295a28baa5bc15103a952b638e8e05041e1824a5e54a58aba5312a3ad29723371cd48cd486d863221b29cfc33d0fb221f49c684f70a064e7a4c6c9f706a22882436c323131a2a3490691ff085621b41a7835d06ee5294a5a94b916fe2d5c0bf93f30f1251d2a52c20d0e7652e4a5a80bd296d4fce3e887d926a64596151833c9323459419e498d951a47fca64842b145e2a3490694a528d228942de918490db52b4a2381cb295a2a348f4920d23fe10ac43694c7053e0a0c5ab94b9131a264406994b50e6a1a0c392860928de4fcc89885bb0f021e143e887d910ea4f7419e869f05aa18fc5bf817d069214a40cd8bb0a98f11748f48609246651ba436c1cb053e08ac54694ad23d24834a6894c70c5647fca6494a50856056c8af918524fa36bc43a886d0f0a1f440ba93dd02760b543398300a9a32a34a5691e9145d531e54694ad23d24834215860924662892a56c32328d22a349068ba923fe521c215873d255a4614315845b145d51c63388300885752b450e41cb8396531c2258a8d039610ac30086190c2e51c2215c42b0e3a531c70281cb0c32185ca54860124924b045c954cf81aa034c5ae54cd83d60e42a65cba3110e2de2975ca2b030227da0e5d4c70e3a2a342158e051752085c2a381cb039206fc94194a9042e1c9414d94c50b160c645e585590aba0c0491b82ef0502006ca59518582b6461493e823910ea4bac14054478e4a1c7428d9446a993081c4fb54c7951a52a463d8c6b28fd53162f58606a9870d741a554c18422502a5b5cb4916ce3bc45b554bf942e289c7788a2a88570c6421554af93da4ab450e442b8856186430b853729522a3430094af28e352cc8e5801d00c251c2a57c601295e0a02215c323085552c62f5940f8c0a15d2215ca8d23fe10ac05a94b10632503aa5ed3bf144950be43286e2a81f2a348ff842b295228749568459145d4ab639e92ad27ad4c9e9108028a46f1cbc3969489246e0982215c323151252f4a548319264e0334062842aa66f0e0c4238b710d0a2eaa215c323132e2654546920d0c32185c304842b0c0250bca3e940ea64f0c8c546920d0c062f0439c861916be083c29b94a9016a31ec993947f00e64cdc8b6d16d0a7d52f65468323146152ee21f8a26a95b52b45b74a47887e291aa5ccacd058e2ae2a5bc2c726c62d2aa5acbbf058e2d6a975c78525d551d62859388a7e751bca3a82c727e552ce0208088a9634e5ca3754af8c3208a4a3e948928e152b61638b4888971474981442b96be10ac5d0844b172d52ae0f48546a95318d4a3454a785e2196aa52c73b145d4fce5df93f316dd4e5e39e807908c244bc0f09396a8eb51d45ab5479854616e29f9d1310e6a4fcaa37d46f172951d639d8b4f23162d225a9cb5314512ea6a3a8a2c96a72d4c1638ba8a8eb51d45db520d946248345de51ff950e47fc4f65475858e2d52a37c2c7169d46c600a8023019d35162de8a1a98f7003c63d4d098c7e3512546ca8d23623424a3c80cb28ea020c30c8d650c0250d4a375479a8961322a3ac22b06ea0a7aa31c375029207329aad4630882114c4d148e191ba51e446d88e124c6238a546d35523622a34684808501060c8c9c2860112f651d46658977289e48641749372a8eb4e1424e849b0c020a74a539474a6ab46c45468d09294a0c8c30c80832952390c30c947726a952a69c2849d0936180430c829d060208b4a3b9474a94b46c45468d09010618646b2938509361264392872f0e5a1ca48cf8d8327da160431480ef04c608c4a50c7a50f860b4a9aacccb01ba18049c2944f2942458a546c319151939a61eb92d4951b0c8ca528a851a1246c4a52808328ae18646b28085151a180c30093471cd250d446b94709cd3132430086030c2a1864392829d053647049aa81f3253239a42919100a6ab1ca4a3892a726a939a630a86192382030c392834b253239a4291942f212641c415188d0a94b0c8c68491b10c02020c30c8d65010a5294a549435295a1324a388023295552b60398619295a114c99d894d28e152a66848073236218640418085294a1804a56829d295152b65c98b6528aa4ceaa54c61901863594a5484c9295726244c5942ea953114c39e8729267a05e42648155027651bc9aad355294f08b418054a58c0218646b28997294e50d4a52802328e1529e30086191aca030ca52c4c9132a50baa51c735177550be0b4946ea777038c90051b1863246c49dd91b10c120c8c5448a75285e29f2a18ca87277e29f29ddc323150d46c69dd8d0901065274a4d94650bd630f42f58083293a526c3139431043650d48d8549d84361c74a4e93f58a36151a8d8c08501061c9414f81972362528c1a453bb86464eec5db8d0900e64eec9fa831926b6114c5ca520b86ee) (ReplayFast.packedGroup 6 0xd9e4c68a3281531cbc39685f5052a300c054820283a7157417741cb84221c120bec17d03a6112c38e817d1c0a074c30c86170c2a1c94301860108d2072c5458a8914fe236439a88d714e62a142ba821108b6141429f883510063bc4a138a82839711a40e986010c0618d438e817d1c0a186430b8615039608342428bb9131626245dd85750e3a38145ce852d29461c941ba9239053e2df4a42801928fe01cc18c860906ce2db2242c46903a6186438e817d1c0a18d422d86010c2e18540e58375053e1c2c24292ad0f2e5214012857506320834a05883510064ab4392942716d51e5e3929239285a253c90c448583a618640be837503960a7c8bf870b08d21c74702845b0a4e083430086030c2e18543928609132e2f045d08b590aea1ce428292390a7e2e0441a86c310063bc45d9831918e2121499b44698e3a05f47028a8d13da074c300871d02fa381430c86170c2a2a343928a2d142e289c4578a31115a083c940940b0aea20d440194bf25ba0fa46388469090a31a45144795888222da3b9cef126465132382c0bd238d05f60be860303a505f60be832314b62a340e581d310da05f430087050f2a0d3c1918a8906322a2c53b86c30c3229fc29687350c121dcc9c8868314e91dce54587350ee51e5614f8635290a00649df47058c32185c1ae870b0c6a202400b839d003e236c04492c082fb0c8c0be43ed817a221a11fc089050105f60be886d03a6072c11f8acf1572034c300820d07da0d74561831915a21b0c30c8ac70a5a2ae41c188f90c2e185447d85750e6a182455d82fd05e24bc46ed818908fe2b221f6c619158e14b4568873511f623e431a8609053e2024a428ac3003251fc18c807315760d9e341815b2722345a11fca8d13ee05f63828367040e21b40e981cb0c0208fc39a817d0f2a0fb43cb835d0f3e25a23cbc619143a25fa3cac619045625f414f835d0f2d0fb60e581d310da0d9c3828601047e05f41f6835d0f2a0d740e587978e6a081c3cb879f817a4d8a3cbc735040e02f428584451eca4c342878b7a8f2b074c39a82070c3202f428594ca87db05f430c880906320fb450e873516ce2de436193f30ee7142c43e86e887db2024103861916962d445a483ed06fe05fc29680d502b61e5a0bec6190e4a0d3c1a8829f22fe05f44bf9267017a1114258c3eb1eb905f61a7829f045618d41a882070c32185c30a8609101215d45a5829516f2259c4b1863b01a6006429680bd088a51fc18c8f151ece01cc5b1857d020605f43b943ed8c320a7c1418809067a28745a6423f8c0208fc1ae8b83288a18645d180d50a5a05fc1038b5b07061e5440f899f0c2e18544cd85750ce613045d69365096211a45b982e31bb508fe4cf86170c2a266c2ba863b16b626744cc86191746098c14f863522fe2024a4280bd088a00647b38f151eba0c642be823107da2dcca2b87ab0f3e08fc7924a1d817a11147a4470b84560a7a382c367040e21b40e9861903962a3430486010e0a1cd43858a17144e0e0c06d852d143a0d745bf8a20943b22bc45686190e4a0a7c141917f10122884601939e9013185c30a87250e3a15d4173834903d2513c2a3470b8e6a081c30c86170c2a1c94304834f131a0c644568a17144e22bc50e85750706036c29692fb25d628ac36092f08e0b074c3828a8d0c32291c51e470586ce074c5468a330e0a1c2c54681d304c6072c103880906ba2d7c29687350c12285c510838316ff05fc36192f1063228725afc0db142d2026314863522063d2480894a119611c2e30c8a268e0b081c30c8725069e263418c88ad142e289c4578601143a0e0c06d852d2432056c97d94bf25d620221b3c36703a618645e08ba1088a074c30c8b5f132a2e842968997040e072c5bf91f106ba180490c831917561c143858b5917022dc40bf815b03ce1f543ee916506152eae103860916b20e0c5c08b7102fe1b0c0ad81e70fba212c76c868505aa50945d551f1817a3d225bfc9950c321c941a78351053e2e04300917f243202f497d8f5d07d62eca436c32310d9091e02e824690db47c45428b7f23e22eec0e98619299e21b4a5181cb268e18241068b7d15962e741bf817f0d8614b4978831916d947c60e581d310da2dfc9a3861923e22a2c53f8a5b14ee4b0e22792c2a3e3521c436873d0396074c5bf9347295e074ca4394750c32182418c91f0a97302f48b651f187061cf429394b915862aec56386c30d0647c4a1d54b98e7a466c41c883510de52e49f9927d16f216cc22792aca9734a5c5b15475957251d45a554af8a4e18645d18b8315a20354a1d837f02fe20d43b1944582b60c645b953478c32185c30a872506ba0c6414f86350c0208ac9a394a313162db42ba868325f60b9c1a4817b150a2eec1c087250c1208340ad8b55175e2e74a22852910d552b6285930ca68f0d7439e948708b652b49a3853f106a200c53f88d914e615d477892fb150552b6a0592ad106a200c4a78b6b25f615d25bfc86d03a618645468635063228b494094ae90db074c5dc8367159e2f044368b7f08b63a8a5bfd297170121b65dc8acf178214244ca89970c2e18540e5872506ba180422d8575017a4bec2918f6486cf2a3451841d383962a3438e886d1c0a48348ff94ad16fe0deca5c8ba9042e0d9c28f81d318060a7aa5cc20d08b6502c41c886f0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4e1598ad2977f1cfc39c8bbe98032fe4600850315cd22464488b14a0f31d0c9fa50758e7a528a839c20d2991419639d948ca0bb1b2c9e8504f8c264a8a6dcc68b1b7114663658518890f16bc9ac416582ca121a449c3a11125133e29484ce884714b42114c958b2e32520acc15b02b1411603293688b3f18d42cf4fed8026006c04641978c06065a767c40d080642d2755cb2308b22c8274ed40d1d9d39c6436861e970b005400e808c943b01946b245f5a00a39f485b45b98802429a0cbc67d032d0de65868b95058a2d3a0cbc377288e065c2dc87250e3a0ddc38184991d3a2b4c99f859f170a17ac039872926720de424e8a1706020b542fa829f052a4f8419584c31d5517d60cb85b90e4a1c741bb870309ee4ce42f5933f28ce0ff4738849d0602181424c8e9d15a6167c36d86092922413c31385a71b0617d434b8be9143a4fb47f68581208a31da827c22d0b72065c310948f19fa0ccc17184c3065539c63048e709d3b03845c28ccb1d393ace1ea83e121f53a762dc86230c4a472c0eb87250e3a0ddc38184f7032e167c5c286db0c121ca414f94351d3a0acc9b886971d66360c5f493ed281a16049da5045a73a19aa5f4c45508a610fc5f4503d8b1a4e6a65fc5a7085a472a569c063197d291e2038f5c90cf291c56947f78fee219a789cf1508023c4a7f8d1e7197d3fb680d906104d2447a5c4cb8921613bbe2088413216d2e162dc871d02164fd45c24ecfa00a4344134904a97133ffc1349044970b16e40cb8041011a018403280630216167c99c810900e61c9438e86090cfa2e2418d837701961c0c5c28499142e13dc16a84c31d3a3aae7598eab14d22bf40ad81770f021f449458b3127722cca759cb0d1d572164a064e9d849e39c642c8e7097131ca419593e10cfa1cbc392872d0e3a080ca2f831502660bc438181bf287d2e16392871d060212743814adb970a110c5c44ad395a6110c56d4e8781c20432740ce811d0e09d413390789ce329f45ca8b93041e1d922d4c5a904b52da60ae8b688ecb1cfc3b24b839ce22e0a50ecb1514d2287458b4e9b8e7e48ac29f4e9385ea0c52747c32f066d3a067498e8104d23bba2dcc5b902213a1e81c826f1fdd39c67f894171ce139f663b8583007e4aa2128c251065539de2bf903c9ccf09c48d54ddb861a0c0265fc5a904b932ee01991ba976f468c2c08583217d2e0e5db8eb3170639d25dbcbb723f63f925dbc27504ce413a5c1c27504d23a1a5bfc63d0cd12d665ac8ec51cee09a47444b5996b240541378fe696b3099c13a905c95072a0c85b8b591d512a0e5418b5907aa3aaa541ca831d5d2d661ee83e3216516e630181970b3e0ddc2dc459f8b3e16142ec45f5891617d25a8ca87058a29ca448cbb7058a2d522fac32b0bbe13222dcd44728ce16e43029249032e17ac14d8b7f1ab24ce42fa8b0d10b24f6a2fac6052492356467c885917224bcc5c645b98c0a492414d80c301921c9438e867d0e06519c67c9437288e065c99c80ef0c4a18845b39491270e17d434b849d060208b465f8b8316a22d649e785b90afa08c43d087a7109a2154448909720ea32ec89e4b5196a2114c58a45b9a79e44ec7ec90952292399c2dc4cbf980632fc42c8eaf200a412c2be888a997f432c86884012179300e6018eaf21a20f9485b4c0398060f841f38ea898073acc1f190bc8beb18849c3872917ae08b42fa83c509912f5e18a832a96ff169c9c38b7e975750dc97e81151a96516a5c1cb0d16a33fc45a84b7fa45a189a5bdc45308aa275a5b5c32b05e2501a5b3c61d2372523a5accb5925ed2d7e2208bc896a34bdc5a88b5f04d239f42008e7896bf3a3c2008e8a96b32d6413782751fd92d66818826720e52d4676784011dc126764ce8e9b1d420f8474e499da8120f9c4ce4b4d969a3b1475e83e11d812d365a683e707ca43ca5a6d0f707c6440a5a5c22d264d2b7e01e91ba95870154029906495070f64860424f9506093c85e83d521892a0e85b90c107ae4342523c455087e2b7a515d32325b9288688984c8943b1cfc1079264942f521ca3549f7a2ae2f5a470c18109fa32fa317d34f08be4f020cbc1970c5e0ddc14f86a50c460a3c31280e10222021404185f50746472c3948327199650d43f9462f8c5e065c14d8279245918be2f581970c4a470435286230542098c07787250e52471497e94370c0a492495280c3053648b4124824b28fa17d41d1935509ea12fc470832704f64b044d789ab0ece25420cbc603032d0de61bc87250e3a4fa2127c3db07c242ca0cbc5eb032e0de490080cb01ba044414f920b0529065e19394910632181454683230bd61824a34824f00e618bc04183770436527414f94352416065a127c72928fe0a0497e943728da0074127806f246e15d410d9443099126761f1908a8c5f18bc5448bbd1772083c22c89998e7e4992317c62f290e50c442c873d24ca4d6a317cbb716da2e4c39d85bd0c5d1d963b2853a90b3216422a8459172521665ca8453176d18be93e88590c5d26364c6840d080643c24c6d0ff080243d223ec47d0991259e1468963831e0d8c1a541b98d8605fc0dc486d86ee0a34173921c901302d414f41b983721ba23cbd22105dd1c1617783008beb0ddc3928729005252c433882e9060204b432d44859d46460c19e4481832a1202234d4652989) (ReplayFast.packedGroup 6 0x307c3e3880b19060ee43158c9108ce01949de450d9cfa34621f9c52d0a52027c2f383f288ef186421c4081818e34342868c450f9e343413a8031025615e43d087a90f461d5c3b5875b0772371423b8dd7096a069c6a1859900a6171c22e808088ef1ea43b587a1102214a4295863d08ee002460580808a1b3434063812b0b6a375c1d1849119a61fd43d08757077237140328357096a16bc2d3848b1a8614346ee47f5807615e411982731af916d609585290a5618f44248cd30b6a37141dc87f5102a11dc09282f31b41212631e85790a5a149c01d8cf51032204c40887ab1016218c119866704c616fc047883181de119a2dac065025618f4294852b008602242da883108ed16d6077852d0a4e204c40585b4906338ac13180051a662122063c3e107b603041f3880d1b8a3114032839f0256031c6eb848b09220d5c25a8ddd19a616bc2d38d430a1b15a4060812b0a52149c686803b04d208d43d5883110a221a460d863f1b4204dc615850d0822100c0cf8c8b1b9631aca1080a722c530ae2c885630af21b6c32f86070c52171260dc5630af216cc33486670db61a5c30392670991031e6868cf51022218c40c87ab0c7a15e40638cd3183638aa406d17124924e6c60f8059101903062c680c0901b123462d4127896a38da063c03b018d03060958127196a16146f18d0d0182322c6be852d0a4e18ac65880f91019203e14e8db6818334344078c450b0a378c65a85771afa09cc11887a10eae0ee40608dc4901f32d44078c0b81fa35f2407c5851bc634343e787a9101e14b429385b588ce18ac6be4127825636cc0938cb5081a34ac01f85b50246364a093c40f1bd236cc0958cb50aee31e47018dc119ea00ac019803d10261f1c1dc84010ac2157c2ad8525181630ac65c8d131a3201940e480a7238200a40938c6c9c0737a463c855b1a4a129c2008d189bd304ac65a85770dbd36ce0958cb50aee37a401f8dc1081a36ca6f4c5851a5d36ce20784011b6537061d4925719e936ce2ad8585195e390470984a71c7533d6294852b0c7a11ba65ac55b0ab2161467a83e307c20f546338e0123964c5c0328db31832103c2068401195e39047098cb509ca46e26d9d4b3081e32ba699cd53046933d62c28de307b637141f38c450182322c2ac8333096a375c31e8d7d109220643d58cb11a192126294852b08dd031e42482348183156419991cb00ca304c2b0855f19ea52cc07180c10426031a67ac0410ab2472c0329317182615842af855b0a4a33d46ee8c6b021632d4a2e8029032a100c8dc8dca99eb01042ac83332396019498b8c130ac2157c2ad85290a4a149c6368c6b01c6042c65a88571afa517430c862b005206542608bf8996b042c6a54c6d808246e421780a709ca080c08580ce9837098c11847b98f72356a095c12b183636cc6f483e10b0a392260dcc1b1b6637a260dc12b183614941f183e107aa103c206840118da39247018cb51c8a385c2d1923b085a0ccc2f78cf90976138c398919f0dee181a095c12b19ea14a42958db31bd200f4207840d080232d47228e170bde129c71e811f08e220543f58d33075136ce2c69249093232d42088e449b3702840538856877314b429583b89ae7495c6ad4d338b0634ca6adc5290a56047c238412d825a00a2095d3471a66160c9ab8c6d269e04ac7018055081e10342008cb51c8a385c6cd80470392029c13891ac825734cc9ab8c6d26aa356c037839f045200fc2c1840f081a100465a8e451c2e011c0538cf90052137c14e829b025638f46e08d731d1e36ca9abd357081e32d29abcd9b26ae39249ac83d51c0609fc71553599cfa34ca9abc0431a6600fc2c1852d0a4e09cc1f0862b081a10047228e170392029c06780ef04662036233880d0f494d566cd8583269e03f4445534f87c64d1e2508de885b7192416d42878b060a1a99bc02d010146b601880cf01de46b2996c73f0a7d4a762fe929c990f02c464351df80de477a2e5c5d10b9615d2993c0e30e3a10ea986c74d0c32151c0f6843aa2ab455413051df8b5e0f3a72dce831dc2396c7508581006e21c48ef91a08627097c1898730a61705fc19e930b27114bee2c093a0a5ef083403b918ea5e703a412f52eb84be461a072d17f01ca0fea328c6550ca21cc296ec68b0e62195425f52c18b1a45c2956cca122fe039607291788f83481c2d1945b00de461a166c7c10599192e326864b0e614aa613d921aa54705240a79226a443497c14d92208d1316142ea46878d121a1c2ba528b8bfe503a940c1fb087549be30c92678e9a18e2932c20d265948e639f821108ca150291bc02307f9073e0e7922b816a08f242fc57f105a18fc42f522181c2332a8e3d1c7162d482e1e5948323f716ac39851f19c2a17528f3d46f1449471e57a82c7140946ee0d382bf0c4a520a8d1c6570052489c03182be858308a4160514f802a0074045513fa27e4544266914e9f933f247ec51838b7a1a8a8b2c56528b5455e045805f00ca10ea034c3d100d2215a889c1ed03ea032c8ee9463029e4dca87fc5f707ed1da62e981478e8e18e203fc0f50ed201fa0a0c147000a050287ac22104ce014c878cd49045d432e0d781b31f393d069378f40a18b1634303509586d247a27e4cfc107ae3f22845c0b11ace4d5c0144ac7958e2de41a88ba296132a9c58d83511611)) (q (ReplayFast.packedGroup 6 0x130c060803308ee16d409585272692020442b843503ea0e7c27786df0a2a277a040c5b508ee4d2401980810182149438e87250e5e186427691f10932205a2dac47700660204060852d0a521494295852717e22f948bd84c317aa2a645fd87f50d6a2cdc42b871d0e4a1cbc30c817d23e2365a095c47700660204060852d0a52149c449812b17ca2f542618a9917f61fd459b86b5086e12d42da46b58a4e14a42968be501c6293403c8b7a8b6b149c29489cd0a5a2f944e78709086e215c25d872519fa0c6432d8b7505aa120693e86b527b904ae060803308ee224c040812b0a5a149c2da89b7178e26e42618479152e2fac3fa8661090213bc27681f30332065439186cf097e0f242d180291c7634bc0158cf51aa608ca240c52708ee14b404084c317d62a5c3fa8b2b08f226e44db8033018212645f49159102e173436784f5090206648b192fc8b6b030401984771126149c2da8857086a038c1cf86df135326a422b88bc8b6b030436d85b4912714ac2938477006614b45f08bd11126215c07184571495224e29585270a5a2f8430c8c04901f1d0c40748179c2610046f14477898200cc40b850f0a5214ac5e7852b0a5214b45ef845508ae2fcc23b8a48902f1304294852b102e2f3c22a845717e64e1452448178066205c9898cfa902f130451f480f8a2252ac82e46df886a215c25a83c303ea13d4367c6cf0da615d22dac6192989049e30c8856806716d426080330102049c7208bc3024e02040608c1b0066020409384111c81049e2da8033018204ac2928527024e103420886df014e491c60985ef19f2328440784b5096e13a4959919f0c0e0a7438188931afa1d140718ba8901f375c67a881110c6343440787b98b021b845bf46df991645c4015848d18f2328c2c0881719e9049e019812b024e1284675848d1a561ee471b4127806604ac6ee840f1952302c095857f006616d40938dfd07aa1b7a605ccf510321eac695803f107d2f8e6b78d550546364a5e1c40d1bc516d65e185290a4e14ac5f18bf107ea271401983a1010203045e885b508ae292c60585750b46390420684111bc6306e9248cae981715948db833325f92f8e019852b262a2e3c5e18033262a0304295845508ae2f8c9c18a2897c714a4295874d0e862fcc1fa8606978700cc51fc52d0a562f0c29585270a5a2f8422a845717c64e1451f48499c020f546f147f580fa2dea25cc0e3087500ce25c852d0a5214ac01985b50a1e2f7c5e7845508ae2fcc74b8a488b6b14b4295852717c22f4422a845717ea3a5c525403389720e84296852b0a4e16d426f84e31092143c5f08bd1085a00cc3fa8c0588aa2fd23fac52b0a4e2714060852509921a1c6424033810204ac3908bf909320ccc60987f5006630125fcc5250b4616ac60c87309093158c1fa83ca8b6b12e4294852b179e115c52485ef0a5614a42968bdf085e149c5f891b9199512e61d08081018214a429285270bde16d425c8c0b07ee0ff40088023015645c46f18c13102a306c21d88490a8a2f5422a845717f22934109919f0dde148a60dc5290a4a149c38e87250c3247c42628bd5182f11545fc4c0b8b6a301e2f78c08897316d42f78c070972302605783fc980f149c2da85450a522f541f1808109862a645fd8b7b8e2a076c0f28709231920c6394842d097d12e62da85ef07ee20c425a84b903fe1cbc21d44b9906212e42f78525040602ac71a4831893a20c2424c4bd085e080a418c12b0b6a17bc8dc83fd01562dec207857f0a4a31cc603803d0406370425e83d5192116d626085b490170f8c63347f58afe305c60283e31b8116d642480c10bde202c27183a1093a145c28a87f5106216d46048525081e31cc8cf84bb102a3a5c8d845b5906217bc405812b1092127428a85b50fea145c2bf83a509c600f46e0840f07aa0f8c6058e97192231ac6254c0b847a12ec292919e906304ac2da8517093a212404085ef101615fc2928c1919e200f46e0840f07aa0f8c6578e0118ce12f463647f58182181a2dac5170986212440584e509c6137c2f783a10102030471d8c0b0b6a1754a1585a30fe916d61d08c0b182e14942da80ef1061302e29384bb102a37dc1ea89a8906318643fa88310e6116d660b85b496f7103c6514849818202042f7880b09c60e8429283fb2382008c2078caf180e20548cf85150c0d20365bd89a89017138c2f783a10102030429685250a4e130424c8de31826202c4db8bc7102a467c5f4480b8a2a17bc060860701820e842f7808109c6139426084991bc6149c40689a9102a304c28b84c30a4a186440587310fea03bc418c74f097a10bc95d48158b421a2c2ba480d8a2a17bc06084570c0e202e27184c10932304c0408de30bde0e8406085b58c6e16d23fad28126e116d630c85250a4e3854398868b097615d474b88bc818f0194a594081818e0202286c5ed0bde13b2233c5ef0ae9031e060812b018e45c40228499091a318c6958e370f9e354c67a40c7818245c40958049018e33d4208848d1945031e02480c1101a20643d587cf082231e2040c0c7010204ac2bc84010a1a103c2068467014e16d436fc7f50dbe34aa3fac5ef094e1b7c69245b58af214b42938dc119ea00ac01f803d102634ac6808cb9101607243158831019d119e2bc852d0a4e32a42458ca31b8233d401580331026) (ReplayFast.packedGroup 6 0xf946a047f58b521fec31c42db824a0b6a3f2c7e524a6409a3f2c405081e40623dbc5ef07f91e4e87b90f307b643ba3c3d3cd04051dbe20784091c0d1d662b485610ba91c562bd8e768e2300dc8d0876f017d1c262b485610bad153e2b785610c0d0df62b6855f0c0d0b5e2b1855b0ba90b0611582c0859f0e2c3a6861b0e610a162c4925a848306340e640398eb20912003cd7b000e1c2414d8c891af60e1c1c587091ace37242028dce800f342c0038387071600e46b18d670be20a6c6e4829519120e6404c8241069e07bc1c5838519a248540d68ab88483322401b8d7b054a09941798d9f050a08bc1be87a100121eb41204285991200dc6bd82a504ca08bc3d087ad022e0b3c14282ff0c7e379a167c2a504ca00dc11782d721ea310c16780ef23c50b3e3d287c305950a166448d7b054a0e1c0ff81ef07162bcc16e80091ada378413f8c43021a03d450a40399af60a946858265069e0a0c14f80b505ee08f46cf832f05fe379c2c0863f04621e8442681170a9e0a12003cd7b054a36d414c8d630e12001c621805304d60a746448039094a342a003cd7b1b6a001c14c87091ac60a9414e8c891a161c4401b82651b9221c442687a1045d001e6da8de1000e0a746448d7b05321c246858cb10f4a1f0c0ff81ef064e044c152826d07160b3c07c8dce859f28646a282ce800f35ec1528de104da36d414c87091ac61c546e488710f6e21348bb87a11a16001c3f247159af60a946f0826d07160e146d1870915e91c466d180b51a160a940ff81ef071635ec38482651b9e044c13f80f914011c2615282a31ac51b9e357926c8dbf184c3c9464da1963bdc0d88f34844b089404b87548b6b14cc29a81da8a97152c2da84af1bbd16d629a854b0a6216d48e68e0e8b6b1004713454b9956297c70784051c4d15262c08d2916fd149622c932c896f163461744a5812e12942a5854922e60a22252c233092e1e842a8884d0511125e3c3823288f31424105924c83cb064410b851303a106661c586230e61024690c8638806714b40cc80910a5200cc2958bdf178a13145f38a950fea2ca41918b9a83bf444c90041db8b460f2a0ccc033033213040488a3e8333143c019419583320652019c49703be14ac293852d01222f84019865d0e2a076c0f28709178e11e425a849b09862a5c5f584a5101601cc79744a58a5a14a42938be526ee477c5e389b9136e48ec2d186cf0baa13c427692fd0f8229045ae8d6700f230dc61882a31875125e29380910a5a2f1c019865d0e2a076c0f28709152e125c5f5849f18163cba24bc527012214b429584c317c111e624f8032886312d49bb41df8066161c2c78559012214b42938bc71092472c40540918066024424b847908621c7438c8527091e126c0ef937709e237b41d083f503ea162c37a949f0e9e12945f989890ae91296293849701221d3ca49852b15c21b9c5fb449788f20244019874d0e86150c98983f5293d11e6294852708f22f5423c80910a52149c60b874f175d11e604887510e9a14a45d88455172110c6339803283bf10d45e1885683731b7c21d40918122126c019409183be024401985290a4e06e44e6847908620f0c3398466886300cc3398091037214a42938497139a273c67e84310875125e01985290a4e163c2c3884917a911e60198673012206e45f685270a5227344e78cfd0a4e06e4048852914922f52218c89317a906e60ef8431037212d423b443183be024423c81f50862306c39184b709e111e60ef80910066149c5f984790c9a1b2c24b822b045220344d489df24be24f490089050a162f8a24bc467006511e60ef852508f213c40f981f710621cc425d843a83bf024401985290a4a14ac2938bf1138e27140ef84a517ee19bc365867b19fa4c441fa85750b6a10ec2d58bf917a21cc41f08497182516d6293852b012200cc2528bf70a522fc40ef86cb03ea51ea252c1df0122149c295852917e21294570819102a216d41ba81d08b6b149c29582130b69129601981df0122149c295852917e21294373c6e70a1636fa373c52b0a4e0da45d341df8122149c295852917e200cc28a851717ee2b840ef84a5869e0d445c5819b0dae0bd41a441df80660244293852b0a522fc428a851713f219cc5708bf7094a13dc4e2865d0e22077c0ed87090dce22143c893890376292c20784051d2e46bc6e585a308cd27e6048852b0a4e2fd2048c033093602423fac5c30fe9024626093150a5214ac5d2938301224c542958a288123151c0f49383042e27e405e84570066076c384852b091e02449bb8bd326c62e1a4fcc52b13f2115c56a4bf5983e2fd2615c19b0dae0d2260fc45517a1302e1f183dd1b89202e605880b1bc5306e07181ff03f614943988c1b073e0f0c29389a917da1b3a60dc4bf09d210d2605c3e107ce3112602ca2517f711745ca4bf38c420f0c21d484990920f841ed8dc488cf0e842c5846697db162c0194bcf8d9e1cc442b868b07ea15d20cac19500512f0e0fa842f09e92dee91b857496eb4e6c0884a9986da0e42524c8571127038c22b8a4c902f10d421b87290dbf07ec25f46b583ea13d22daca4b08ae2f4223bc435086e1c9498241b989da13bc392930e8257168c25f40c183364a82040c351037100ce23b80330a5a14ac293812b0b6a02045f08bed08f2145466040819126))) (q (q (ReplayFast.packedGroup 6 0x12c625889e08e0f113c23289bc8c1f23d42ef89008b371c641c844b189fa27520f8c32319a20e741d081f106260dc48f484d9096202f47ae93ef1ec90c4e1d083a3198107c61be83690e9e186c95e838b0ae2007c2b6856725ae07a40f681f12636461c36c831289b3116c22289b889630e8447f890726d6240a05bc0b70a0614244e740b7920e13ec481407b80f6186c258407b99a225fc45783a10746111403d89690182261c1f580b70b3602f447d836319b502de668897f096202dc4c5807b12d2136401280170a3a033a2cdc3a11eb913661d183a10182261c1f588af088a13647ae8025002e033c3018183133d136605a80bd11f6085c990407b896201ec214c603133d01ee03d80b7131622bc668897f004a005c1d086c3030623ec0678209017a142c1a884271ebe1e241f587d9198e4c6c4c34183873e0e84289898712f60fac27f912901770ebc260898280f702dc4c588af0a36267c03d82090a3a23ea03dc4f706fe33444bf844501aa14b41cf83a107461b0c28e88fb017a05fc1a8930b084e0a0c3c4878f0fb220943b187751dc605540818987198e0aec27a8723097e260c0b0894f0492246403d897a816f22bc668897f088a0e841d1821119e213dc05b8987018225a40c1899f0e7214fc41b878b0176109e05e81ba87630e7c1d186830d02253c2ef89828307180c25840bb8a2e23ea05bccf109ee22bc1088cd112fe111425880d511320e4c1f58707082e105405b80bb0c06267c39c936d0d8220d441b89a9100620944328183084e10a426c86e30b36183c31e857f0f3a1fb43b083b107511c1e3fe8801100620ec383842899e333444bf88af088a009400b83a126d6261c65c88fb019e5002675c1510951336e146829e8963264c4578cd112fe182c22884b113161cfc66d837d19a225fc1d18e851daa261c4b484f903b1336e39f88af0422182c22880d5004a0e7400b88fb019e141c05e916d1bea3d4c407c3d912f512c6457897f132611441be88af004a005c1d09283101e23ec0678987017a12c2289c513197133463128cd099a725a436080c1130d33461cf83a101da10f2667c39f0742186421e4cc38c3210d265cc191263532d6977933906f932be07691529957062c0a481d0995308541b581d0994711643b24c91a2ce4c62641cc8300ca0e7c047808d170a03840218c8b23be16bc8b3925d0532376c3398c8499174c646b282be99131bdc3778730990b162c609499186a22642641c62f011d312e6258638986f30dc59e462f80ca50843178219293218bc99c8065079e15642b1935d0c0d31e616f831498e712d42544c678b561a4c1994b6b84325262317c065267e5084317848716d61ec4a4d84c896d70cac3498af316d6318e16f8d3898b7113458e4c4b8b46487a622c5090416493a270c4e10db12f3e1368bd108122d5e5e7826516ad2f3e79482731e1118be63e8065073e18bc3a38c3b0c7245a42d1923b0666038c5c385ef28424cfc5c2811303de2f3c1fe462f8c5e038c032920918fa0234a10933f008a044c0f786b30d721aac26183d10ac6169c42b873107fa1a1c621c4e9095118be24383ad247618bc3d84af595ea413c587462f898a0c94448862f1d3a29a41078b1715ea2c3c9ea9323209d30ee30c8a1c8c5f18bc1bc4c1f841e307a61bca0d058e2be2618c5eb0bda1cc2614c15b2695307e06d86132835299e53382c713d5306e0f581fb25a20e422e4c5590b91305e53482c913d9304e30f85750be245e2605c37503a92fe617d829e97ef263488090f308263d225fac5eb0be249c25f6d31922662fb25f9c20d145d2fb68bf82ba97d7359c1ae908a94632c645de82c914612f9e8b382be97cb4c648bf4be395f60b1c5084be1a46219a25efc747012109b65ef8fe904da40725efc27304ca418a5e8cbd104e609948364bd1a05609b47f54ae18ad62b825abc26d1e3521ee43d8bd116ad2f4e0f682be97a30b0c5174bc581c603741fd4bc38c7e0b725d8c61b02f92ebe0d1811b02892e9e38d87290c712e962c18cc2973705748d3937887a718641e94b8b81c20afa5c3c0e3024d2d7606a8edb264648e2524c45914912ca62de945895e71a4ca034ae185222232551cccf27511a1e2fb84e307f917462e886869543321c92e83f880730a8c01c4a9d8d02460a54bc15b1b4e4f720ddc17f06a206ea546c619078a10ea544c21b01c610e48bd948f022a18840328333098a2a34a104a6384ea3cc250cc2a31a7527ce103930689bb2a2450c84dd13e528665318a1915412a261bb89f28c9719e43254a7b8a664b82531c60313e529062b2855d0bb528a61b892d693e72a2451481d713e528a65518a97153a1ce495e8a7b15c220dc4328a291482298a570d2bd152e2a745708a2914c52b861088aa30e72142475180f926bd2b5632982ee90c31cdc4304a97a12a2a2254ac55d0c0d292e3028e7089bb479454441d987d61b140c48ee309ba20ac0ec88070851292628387649483142451fc351271928664f982c914322a22514c21506de4b5c55082c914330c8c5374a15823e30542a68cda825b010c0964a018702056c3cc49f986ee53124e6c2a5185209ac67f49a989f20fac26e49058d1a224e171831489bb14fc97a84dc909309bc3514831889e3a8a406c6d12851072e22d81ca90171cdc9c647fb8af6) (ReplayFast.packedGroup 6 0x60c4c5816103e2147c0ec41f180f606d48af839d07420eda0b0c0bb133e060c4c58161130e01ec0da915f07420e8c0f88f39099a3cf20f8c1831316079c03d81b522be3cfa0f3c0bb0a36267a0ecc0bd11f5060e4578183042201ec49b81b5132618348af8998836b02ec2144105858604120c1c465089e07c44c940bb8832264c0c180bb0116514205dc1831316141420c89930e7202ec47d81b500f624dc1cf81e71972261c2588835106e200c4328ef10dd225fc1a78e97199e22bc4bd80d122c2084405a81d922d9079e21081e7090a12c60c18de5131512160c1898b0a0a10644c98739017623ec0da807b126e20d441b880310ca3bc4374897f069e333c0fa81ed2689079e05d88fb016a079c06588ae83cf060c4c585050e7201ec49b80d30422079a210c0bb11f6145c4c344198c5210620c1c0bb11f614740c144198db60df20c1c0bb11f61b6c1be818303e3022c4bf41b587420e8c3618cd281771b6c1be81b5011625fc05d81f1115e143c9c241f187460e8436d837d011625fc05d80c112d201ec49b80db0a16082405e8445084e1e243c788030eea20048278103101e10620dac6db06fa142c1cf898b036a1ce41058e97199e22bc06880bd08b6079e8b6897b03b301e446c41b59316082c39c850b00f624dc1d083a312fe514429f8835106e200c4328ef1130e030451f89688177261c285807b126e106c1f591b51056201ca3b8ef081170e7c1d08cc280f702ec1be808b00f602ec0eb88fb2442262c92f8283133e06d4242926112d106d603d81d724423344a284107816e12c448640bb80f6075c05d89870d960e841d184f503d201ec070819724e20a6c08940bb8c06264c668897f0176514404588fb131613f403d860b0e7e076408389688177022c47d8cd112fe0e7c1d08161130e0fac280851b225202ec4bd41618a220c4a083c1972525022e944807b80f6022c0b081b5060607c466881e7020e4254a0188ff121a241c2278739064623bc46580772599041e18181e703e23344210820d020e23fc48689090e6e0c8c477807709b20c94485410783e213dc1b5832502b608341c0830319a2007c2b3839f07420e8c8f4922f0ffa0c8c38d87190e3a097c6388c1b057e12fc068879d0a4e1c1c29f88351076200c3b18775020e249c9fe89e2820f041c48d891d123e24a493f84d518d1041e1068077020d10860f884f719a2232c192836b11ba23a4475860b23d2239c19188cd059210820f3c63306e6079c465463386da1d1400f856707220c8c0f692ea83cf07c427b8cd103cd0dfe39d84d883cf0db43a283910646079a0dac16100f6022c0f8837f0c660c5c0da4633862e18ca0f3c20d042a087447f88ef120e242406a80770e0e1cfc0f3853e8c67083466888f512a6258410a832506d6257c39a8323122601dc26c92d712b9136606a84510c160b242df877686ff0dfc46944218b7e18ca1bfc31700f50cf61b9890a836b0dcc47a416180f6022c0f881b502c20cf418b8960867b334419e831712a50cf619e909525860c5c4ad433da57a0c5c4a541e7859248d20b0c161257a07c41048cd1003e159c1d083a306060e040ad8369212a0dfc0f3896b12e214b406a844f1d4620d43b1817b030225bc27a87190e4a0c8c1c8825f17a5079e10484f719a2079c4dc8739252e492a0f3c17f02b60e04104852d01aa1d8c0f387890fba06ec19e80b505060a7a1bfc209138225d44f0852d01aa05fc2278a0110824b7c19289e682c307c4668816101aa23720b0c1f102c20c7e18b88d282c3334418f92bd02c205fc46a431f8a5a23720b0ccd102c2210446e88ed212a20c4473416187020c0c95e82090ae2007c2af856d0ace0e7c1d187df0f3205540b0832304be23b446a88df067a12fc1418729057506d6301819f004a005c067807b036a022a102c95b0bbe271a0dac74506e20e440f492bd289207c427b8cd1073e0e841d184d9017a3d6c64c8f5d1ec63cec37e86ef1ed213d431e81b5137a0b24191891a836b02f410480d507d610844e889cf12de238c39f916d1d3605fc0da8aa283e307c484a88c083e313dc0f8889f063e231495e88ab040a0dfc1058603269a23221bfccd10f290c7e0f8889f0416334445b84f70c161cfc226853f107a1b14463874b19a222dc296839f07464af4455837f040a212c33f8369063e0e4445481eb0d0a12fc45c46c58e7e13dc0f8889f0416334445b844d0a7e20f4305852d073e0e8c95e88ab06fe081442586830d0222a42ef88b8840b0e841d186bd0d861b1446488bb0e8a0dc4a1984f483e3334445b852d09ee0c5c4548381064a231c39e868328062314305844d040a20d442381f1257a22aa102c73d0a7107c61d083a30d7a1b1463888ba811701ec0f8832501160e7c1d185df212a1322045c8a9040a0c94463808b06e60c4c44f88bb06da4254460873d25ae07b444e918704721f5c68a420591520c94463808b212a2304464836925b24b5c44f820503da22748cd9187107208e43e993528117022c6ea88999166007c1ce8017073e1d860448d58811722cc00f855f073a159c00b839f0652022c2ec8d5883e301ec0f883730ec11ff63fe89dd0e7e278a3fec73b0e7a27623cec92313ba276447389c70b7e4bda3b0d40306f913ee49389d113b213ec74041f180f6009400b80cf03e1)) (q (ReplayFast.packedGroup 6 0xe4c1ce839f0746061425484f7249620e441a886f027a2094614817711ea225c0aa81dd03c605740ab851712aa255c25f86c124f6495433f884707de06d434f86a30b2611cc330937a830b04ec0a8817502b623d209ec20f0e72149c1c9839d07461f4c09e81b5030a056c34193dd24fa4d4c0ba869f044e04742bc826f0b32014c09d802f233a12a43bc84f70f5a045c421924b1ada091441a86112721061639c813d036a207c107839d074623d444b8151095213dc28b924b12ae20dc3ff8185023e00bc0a287790ef61d5c40887eb08e64de4659941f18be19843e48c95088210520dac6410cbe1a7a0c2c20f0e72492c41a8825073e0e841d18175197a05540ee895524f612fc1f589510e52254c03c843d01c622a209ec7d3041e0e741cf83a3027a05d40ad88f502a23f0c7e583d912a104f610787390a4e0e4c1ce83a3027600bc25484f7249620d442081b5023605143bc8117030a04f40c48187048a225c3aa807512a1091634193dd17861a7a0c2c39307420e8c060851711ee225447a818519264d4a0dac82509ee00bc1d083a324aa04f4060851711ee183c47a93910d464f745009353055a164c08e805104de09140a2877d0f6504f61ce839f0746255c93e89a707be0f948874107873a0e7c1d188ed13ce083c39e81b5063e13dc92588390f061f4c437813d08f2177c4b089b127ba30a493e8423020e05d442f83df221d108e0da873d041e30a493e810702ea00bc2bc875c827b23b410789e70e7a0c7c27b924b107221bc3e98783073a0e7c1d18423027a11e425585df12c226c49ee8c2924fa16ec083863f07be0f94334910f1866218a23cc5370991108e107873d09ee492c41c8783036a05d218fc8ed036a279c10780db073a0e8c254813b02a224349208422836b0e7c1d1815d02b606d206dc65d01b623b44f3820f0e7a0c7c24d8cb913aa11e427c924a88f320e44378106863f036c4f388ed0cba243424d807b12920c7c43a810688471cf4107850724950c7e39e820f073e0e841d1883d1a2a275498d84ed08ee05ec0f987231382323c25f815d1395041e39e839f07461a7c65986830369036e03d84230946126c29b83a1074611e4276810701760e8c1d084ed0e72197429380db0e9e13ec47588e31196234447486c11a2a0e0c3068835108e1a0c18f44fb87460e842768739041e492c41b886509f6274c36086e289f7083c925883910de1d3c350869f0d060c5c4ae85bd12a1036e32e86eb0e7213ec107924b107221bc06d890b0c1e1a7a06dc65d0dd613ec1a787390346478419192130f7e036c451891101a60e0c44740dba4261efc107924b10721e0c06d88a700ee05da06dc383041e492c41c886f0cba484c3df888f01a2034c06d88c7116e1a8466785bf11891efe09d8025002e05bc0678e5089f70d3c46588d1035a1f5a23cc65d0a6e1af438c84fb2636041c23c834f0f7e232c46881ad01761f5e19191e1119a2274161933519ee237404588e88f7f197435e8739041e1f5a307c39f07461a04341860e89f71c9435e87230e72149c1cf83a1074605ec0f981f5097e10f427d85091196242c479890111fe083c1c1815d0d021d2a27dc1e90e321af432e847901760d3c00f8567062e0c8c13091e125ae484c8de8e811252233445188ef1222083c8cd84fb06a2245227dc53707420e8c06091eb09f51d2e309886a8dd70e841d184790d7a1b0427689d312061bac47144a38846197424d8505197204ec39c8375242e128c471889d0d8208443eb44a38276128c39c820f249620dc4328cb9031e1d2a251cca90175108e24d842302a2128a386c9c30bbe255a251c505073a0e847e28fd108023f5a211c4a305fa108a23cc479249a083c46544238e7214dc1cf83a107461c347da8fb3199a3ee47dd8509016e232c98d84ed041e05ec0f981f50e461af439284bf087a240421188fe8e1b1ce432e85370f7e041c38688cb1206083c36087d7a49650bc41b470d8e721974105924b107220dc43788650dc61c34360869f13a51efe39c839f07420e8c060931b09da07cc39184bf0fae0d44465890b0f7e24023ebc73912e623544b687bf8d02057410787be8f3b1d1454c4795873e0e84226948f13451e3e32484a48eef038c21e474b8dc61b0c360896e8e0f099474646c5870601ec49f46858c161834319c9b919a224fa28fc51d11fd146628e890a89b3147447e44d5817a33da267c3eb2369133613382651d4907e60fc87308963160c9d844a5824a0cbc16e916f23e512160c783448853088401b8099259110863a591e0883300dc25243b1a80602ea189c07b1271091e27b850509f2279c18989d283e3167412341e787b23d6a0dac9610bbe272a0b0c381070624ba05dc1b51316058405d899f073e0e84a47897f03ce23ec28c89870a424daa0f3c1b5131625ec1cf81610742523c4bf844700f624dc05d899f0416141c29d883510063bc44c381d98a2a0c4a0dac0bb133e05840c1c21b20f105860f38183131607640b081b51326007c1ce839f098e52cc4cb8dd5224625ea0f3c0bb133e060c4c581d90626261c0b0807b126e06d44c9860d115e034c1c1801f0742131c26089971baa25ec46c94b313060ec439d85bd00f208340ae84cf1dc107660b080b5036a264c457807b126e13dc0f38cf71315058645780bb133e) (q (ReplayFast.packedGroup 6 0x76400f92df0a7213e4471401f8e7a149c0ec839d073e0e841d18839106a1e0c00f8d5900e6055447188d301b623a446e83810b7a182c8a1913b09a6211a0aac1d91852255c4ae815512a5007e41a8803107221bc39e88db12a2268c0ad868327ae49f499d8157109200bc3b3876d209d005e39e8527003e0e7400b839f011245740af88991ab220d410888db135a269c0da89511346200c0ad86830c1603543b184d7108d05861b6870282bf4b7ca60889c82af083c955415588b24b7c41a880307d649fc0f0933c820f1324082c0b70c06009405b84c1134a375483c801f073a005c1cf821b0ec1034601280b7040a271c30187fd13b2091448380d10f0a21d435185bd135503464738207073e0e8c2ef895b02b60e740bb8073135637546ac4027804e1e544d64027888e117c4de4025816e07641cf83a104de009c47188cb020e200c412802511ce13f4068819702ae04143bb88dc820b3b8c77888d525262342068c8cb113a02f422d889d03b2238c46580d110761dd4105807b0176234419180d3020a2332012c02704de232c05b81d911c6009400b851b11b614040c1889d019e115c9ff413d8e864e0a083c0b703b2238c41a80d111ce512405d40d18e7a3452013c26f016e07641ce83a302ba19f40138903040e03443c08835063e076427b851b0a7a273a068c0b703b209bc0138903040e057429587d11036034408389b519a224ec1c1876302f605fc4b793e302be255c16a8308820f05740ec84b3134d034605b80270956034426481d90abe0e7c1d089a727ca26d4045843d13f2511a013c0b704de04f40c482ad020e057468b80bb06da1d141c2807b020e19f40ae852b09560764013801f004a0e741d187d102c2241c36288c1030205543b14189827a09bc05b837d0f020ab408387d10cfa057429584ab03b2009c00f8025073a0e8c03d80bb070a1d141b6831302c314bc28d821d09521c0c18b86cd02c206740db878703124be21bec13d016e19f40ae826f073a0e8c156810701760c4c28d831fa5da12a2189c8c100ee0c8c49142ad816e4ce405d426f816e0916290839d074619f4675415788a6236a083c207041a227a06dc5710abe15b42b3839f07461a0434188df0bbe234a05bc0db016e041c0ab89d90762241a0abc0b7020e055a102c39f07461a04341820482af27744d58685073e0e8c22a92330992177c4ad410781b6041c0ab837c83c716f48c541dda98a10f20dac3830625055e1cf83a10116055c0ee889f116622dc289851d098222ec0da88b883bb022c1cf83a128964e1447f88fd0a1e130421f890324c624020abc08b0ae2157c2b68567073e0e840ab88cb11b6237426085130a3a237c47181b5875e0fac27f912882af03bc045801f07260e7400b839f07420e8c04484c102ae147c47f89b31136268c289815100f226d427f8edf1dda3b5c7368ecd07e20fbc236846b07660ed401e83a723ad055e1ce83a102ae23f426c8513134e0fac27f91171dbe01dc5d2902882af0e741cf83a100f206d41d781571d923b4c28c84071dad06d626083a11202144c28e89c307d613fc76f415780f208349f5410781b6007c1ce8017073e0e841d188ed13ce243428981510a3a2754254865d098226c44e5810713ca022ca2589c1119202241d7807907d63b4a083c681073e0e8439d85bd0d3a21d4439882110b64f944e08cd11292118ca4788c881b702dc08389e101b602ea0aac0d501a618ca083c0b70176036c4ee873511ce081c0cf80db07460e8428581070a4603044b8836906fa4bbc1f688c0820f036c012801706d2041c65a80ce820f0da403d893f073a0e8465a88c106460edc161892281b708741b492d706f902de1ce83a1074614dc06d8107016e067c0ab81dd0182148c254813b02aa06d20eec157020e02dc05d85090e72082c925883710ca20e43e98a3f12e606de03d8933062e0c8c4a5891504764d4a0dac5090e72082c92588390f060e7c1d18175197a056c386418586a2488a0aac5090e72082c92588370f1623841a780bb10721e0c0aa818527a64dd44a84185862e02ea0aac739249620e43c18155062e4f4c45441558e72492c41c8783073e0e8c8f0871b062e05d465e815502b612fc4aa4157820e02dc06d85090e72082c92588370f16067c29b839d07420e8c0ab889d084e02f446a80c111c6148c0c081b70951055e1cf83a102ae523c46e41578a121ce4105924b106e219441a882507420e8c26788e3018228fc46a40b7820e1ce406d839d074602dc4658151095213dc28b88e30d82055c46e844107d614e441a8803104a3bc477188d111aa0d7c39c8539106e1ffc14692b7053d055e66888d1070623ac29b8527073e0e841d188db0992114c2ef853911a620d434188470c1210f40fd84bf0e36381446c40b7820e1ce406d839d073e0e841d1820f016e242c0a884a909ee145c92589d3107220d43c18803027a27242ef895f135e1f6c4948157137e33440c28ccf087a278c304817d194506161cf83a30bbe257c0719131118d055e2298ef100f6251209ec53726fd02de10781070e72036c29b8527073a0e7c1d083a3027a1e043c1881b10724b7c92584f70952054430780b701824c6c276847711ee07cc39188ff272212fc20f9379120104f608380db073e0e8c09e85df08f104f610787390a4e) (ReplayFast.packedGroup 6 0x34c08081b512ca0cbc19a8d77064e0c6446b8995129a083454b41b581de06d4385410181de1c2c08081b5830a46c2080c2c1045608b483e8d610e1602d44b283310202235c03c8976820303c406983830632235c4a6820d060a4b9c080418f858203c400e822b002a063c0da891712ca1c2c0dd8e3f019622b4161823b06b20cbc7f98267010e3a621acc22d003a00547fe8087099908ee1168229045640fc197904283770b0448b83e901e20a8411481bb058a0b0c4c788ad170e25f411d8fe704e23a243179057083a416211dc0f104560a8c1328ff483771c2c160891704522e2485692470b7106d616081b5037623e4160891701e205cc45682c304521c2c2a7914f1bf20dac1d8900304ce3ab20ddc1b5058203c448b899b11f2262428281bb05861c2c06588ac83770b044cd873904560a7c07880b5019622b4069821108b64ccc29f41b5831e0b040da817f12c906d6160818f033e38fc11d81bb06b222144b289890d861ce40da43598f220b040c7819f1c7e08ec0dd822b1312202489a41bb8476063c2a782c1033e38fc4b282c1076a0d64285891703760eca1dac2c1040e235a1d9c22920b6404c9c28267229e3b0a0ddc17f03761e24412927b0a1e261211dc2c11335063e160899b045a08ac1a2818f058208ec47c43b199f241221d3c561002a45c211dc0f1058208b41158345031e245c1cf894d04760d1c39281d9130a140c14f81d9130a03c41148cf9074e41ac82682c3058a22b44c78b8707d625f21d3ccf9045215a429191b10872131c721921f1d390dae00b85730ac215bc2b48b7a85830dac160439f845a08a41158347068a1c8c9ef42c186460e9c8a7839f0ac215a416083250bad0e9e1cf91e9074e03c4450892512560b1c108860d08ca14143b243a7917a24844728077073e277c19289db124222f400e801513ae1cdc04388e5041a1c2411480f1045a16fc8c78e95138a08ec5798958873f1d3c7028188858308a45c140f181e20e9c1cf86a507620b0422783b511850e7e1d980f1073e1a944508415864622b21cfc3b301e208a4115865705721c740f6839f2682245a1cfc0f10cae1ca4998822b04521c94396871d232203bc1c58561082a2534194839f23e20a0220ac0f1074e08ac11491910646263c39f83ed84520c9c46b899526764b7c0398839050221bca2042c1858208a4115919113750e9e1d383b312420c8c4c443b5845208ac8c843b381e208a4115919101e20b0435283b3076a0ec4461844f13750ed62b0856904c608a42ec8e9c876703c43528263074e08a4115801513ae22f416483b1247a470a1d8c3a701e20b041d983b111790ece1d380f10582119422889b68763113445a43af9cb63bca06ac0bd041225f430580d510c2266a160c0ed0c4a0b021d3c22b045203c415c865703da1c748c885470a36153a078c0f112690e8e115829f016a52b21b1c6cb0e050d6605a870a830b08b41158363090905ce065870a81e303c44a38603128205cc1d1873f043a24f20b9c35912620614478817f01e2251c99c88a502e60e8c10e81cb12790e8e078879d128d06160c280f182e60e8c478836f042a4b5c4a0873701e20d6449886c30dca220c467836b114a083418b892d064a0e4c4a143a386d2067c1b6c22b06d646c414f4173869e08b41928323062e24b41b6894702e604ec33e830086db0c8c48788cf064a250c1a78359126208b400e822b002a0d44478821506d64b5c452808712821c2403b85bf1d420cbc75c40f1864603c41a7865d045a0c041928317027624b40b9c8cf02b6250c487834f06b224c400e822b002a0dac452808700ee05cc3c087d127ba4d4c1978e7304ca3a621b5d33925de153a0b9c20d00ee05ca078c0f111e21974116836b02a20c020c2c373128d03c632e822d030a251c467836d06020c8c18b813b125a056c8f2890f119e0d64498801d002a22940438077188203c47534185864a1974467850b12860da4103873506b224c41168301062e04ec496818507261e321acc22d04560d641a281e90b360d1a0ecc19b03b10d86116822b06c248721d0c01714950e7e00a801d01110e765f2922c83bf005c0ef43938d06056c3c187d310de05d49ee869f02764d821bec62522650d36a0f884526f107260e4833d814e4a5218fc0550b3a09ac676431397b22b642818bd4855b43348698fa510f24012137c619048f1d1c35d8638848b091476790c9080242ea122d0c7219e101c85b42058c9a42ba0f1c619028d07867a49101035e3eda0ecc22d04561b5c1a641b78416141c22d94b8836b14243744189a3621c2a0afc87b238d055e0d68a1482ab05ac3499370820f305c54340bb8b0a181a00bc0bb064a005a082d29103ea2202081c61327cd036e01f92fa81a3065c30340b7a00a45ac85b408b8e4a1c0a03dc7392495009e3918702804b14b43a5401f8e76078a00bc0b7002e02ec00f944913b9007e00b82ad118e007c4df844f00f62514475820d016e07644e982470ee5007e29b801f0ffa02ec05b8ccf03da28a200fc017055a231c012943b2472007c4df40258176005c15688c7016e20ec3ba845b004a02f419e4025802e0ab4463807b128a034c475820d020601e44d7401f8116278a00bc0b70c060e7c1d181070bbe04140688025016e07641d08dd5102e005c01380ef0e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e92336c44f093a152a100c829089e152c24c820118a2373468d83e30b0619b419d84db0b2a09d43e7948b0f461174627466d840220a46288d1b089e152c24c8dcd07c616d46f780550d46361a100c72d0e3e14bc29a82010cda18e48ae466d889e152c24c85b50802311c6878dc700aa19b46bf86a381fa399a34fc7a30eb64b52256c4ad16fd1a762bf91ee80730e64111809f00711a1635d92a88d03113c24c854a8cff09ac95845d98b4a1762336c66d1ba60f6462b4677806e4bea336c3d507ba311a330c52f0a661aec264465f8b02337a322c63d0c7e1914693464f8a6614c46d48a651c19191654d8d068b8316f42e08ab489ab0544654444f94be113c26a8e0b095e104464b459580a601542ca44d59b9a1034705444f880e102c2018dd3095e327a213c3870a5e1d0c36685d6882b138c621437b8c0202442e6853c84531ce489741f78c8a296a0efc6770cda11aa0b9c37503bd03c62c1803f17c1038e17782f10c8d0076001865f00060da41ba88f900060dd48d880e3089e000c1b4837502e6007407882c301a608a405e837b24b23c2c9468f1e82e7082447c401d803a038e001836906ee266a00ec1f7082a113c0b9801d00060da41ae80e312ca18643b489950e6a23e4104879e882b07dc20a8003084e115c1b48976884f000c011801506ea0da40678f3b017a23e20fbc00306d2245a00ec01d03ee111422b89a086f70824285842683ef22d400e843f1161035628384d4803b0074001837101aa0dec47c40d5889e000c1bb864f01e207dc16380d48cbf0da4001835d12c90dee1bd800283ef07dc327898e8adf0ddc00141f78c06007622781730c9e000c00e835d12ca03c447c899b00060d3c11491b10a1602f498582a31e4900760fb8173003a008c2b7801507f646c40448263000608b4114822b05f63cec82590812142401475790c71c9a3e9402980970732047430741f783ee193e1b4800283ef03c41148917229e0b0c8e141cf83ee07bc0e7464d80da3572321c73f24e505863a2867d02c1190607580288c67033406281688c5f121c8bd91de8c3f09cc2be803100aa03f442793948c2717bc2c685a322e2003c00883cf07a20ff4216856d0ae2467c39885d50e8212da000c0010012050a308c11f08e9183e11090f08c130dec0ea45d78b4e47ea241c4830c9e04e200bc01717bd174600b8bea8b97005c60945bb802e32122dcc0172639166e00b85d08b27005c570412d802e04b22bac017251515c600b86ce8adb005c40a4195802e0652120c0170481024600b80908ad3005c8d1418d802e06322b3c0172225158600b92a28abf005c2e5453d802e4a7229cc0171695064e00b81928a3f005ca4a4519802e51ca289c01719f913f600b944e89f7005c6d744d9802e4e0226bc0172349134e00b9372899f005c8ca44cd802e187a259c0172601128e00b929a890b005c90c4479802e22320e1c017038511de00b86c882c7005c0b14169802e05a2236c01722c500a600b802888d7005c2ba44639cbe02ca228c03b0c7e4bea227c00306d222b20acc64302b11136392863883f307dc0fc44418ac215a42ed42c184160b0221cc3652589108e39d8a9c850f00fc143441f9a9e27321f6c0eb15190ed601b883e8767160c38a42cf8a5e0b3a019c03319c10ec60198d8c874f00cc6e843a3806631521cfc0331c510e4e0198e2486db00cc6a6436b8066347a1afc03319390d660198e08868b00cc70e4335806638ba198c0331be50c2e00b82a101e2489a006c52900190c261c092f0860f08448b642c18e724bfa0acc22702b108fe5f489f684772d9c25c41d986be49d20c7ce391b39062e1c091928313062ca31417386ea000a071c0f1115a0b1c4c74003800605cc0c4408781c6215a001c0030c0606240018373031e021c00e8229002a08fa043c917003a08a400a8087170506ee96f83931071063e35d8758831306240c7821b20f2000a0c7c36d031e07644c4898f0e7e06ec48b845907d90766001823b0c06076211dc959062e26220ecc36d129a0c6448b81bb81e223e44c7820b0c1a0b14524418f8c06000a0c2caf3099105ee6a487ce820300c487a4003831e0b044cd8003020225940ec8185130a23e419388d7132a081c39a83a28203040416083191299040619382c1132a0b0438588d70202083410388ad019623e2080c2c113361cd438580b5020222b4065936311f10406160899b01de05ec39a86c30e1608b444286e50cba0c040a891b0800708ac160870b1336063c07883830202000c4b28e3f0d86032c45680d3064e0c6446b8995129a056c10687350d0605ec3ea830b06120aa4151833125e206d60198d6a82f71e14898897680070b044cd818f04c603c41c1822d04560cb40ec8347068a0e7c0c28cf9130a1af40bd894d11f214a428181b500060aa4153832711ae27cc4ca4003845a08a4115906b1fde41042f391f3109a1e84118822f0a9a000c82941b599f203c429191b1151213044be8e4312ee1b7c4c0410184560b04385818f04c608a40808fe5207e08ec4b281d9076247cc42687a1074e12c4823410184561c2c160899b01e20e0c1168101115a032c2a78e3f11f207641a3839f0a1633e44c286bd129a2e1c294897d0c260fac267909f2192209c183852310a6131c39a899482030b040788383045a) (ReplayFast.packedGroup 6 0x127c6ed48bb87ba405a227c2a5089d0f2e6de848726de0f2a45cd11d23ea3d5245bd0a7215a1004855441d883a42aa45ac4e723d922ce3468c789163404c7618275220d22be27c8507155d22b69a484ee9137141444d46a78cc20c020efc6a703bd0d0e1a1813305dd22ae1c4816300520684099831491533c348088411202506560ca8c08912b1f9444a8f0e914f0c045f782ee914b130c98f410397322e8c5b98bad02062d6a451c73924a1212e53e884b150922861e18e969133226486a489f8822100c2068f508dbf2c0c57c8b31165610fc36f489d966e1404558489b8a162ac244cceb107be430a44bc413081e388a347c68f0b6122563f28f12911f2224754488d806235420aac1550991220e1ed83dd1d05220673983dd1fed079e7a981e71ca9163e2c7917090f720347c6431395ca0c4a439c6e5081e100479c4129821604a2437c1fb23020afa435d1ed269212fa431ca1100f22c92413d32f230d20263258808826311fc2914129821204a4236412d825a08f40984203870e0804101882690c3053401447cd8f9a4e8a0efc68103bd217e3c18c28909f10047af484b94ea2a04539810314fd212697284a8831f063c9f693f72049211e5ad8a8b183e2e8a226c719089921165728c008df71b5412c46f38de61bea420c68d04011e2e00c878a90630bc418a40c18a46122c060482f9e2a2e947a9482b843e0cac18881a0905317b4413c6d108d51e2e007878a902f29ec347846a902b2d945cb935314f9203e10789ec901316d425448078ae250f237dc6fb04011a462eb83ce8d1b1a44346846a900317dc10047fd88fa04e23f9c62b17291fbe37886f904011fae35586b904011dd63ba87eb1d7e0f5475e47eb87ba0f8c87747e983de07fc08a47df8cfa11f40a684a88fbb04540ff8baa8fb711b426980b28faf31cc26447938f263acc88183d721f11f46001819306950f261e484c88f930b9409c47bf88fa1fca3d9c7b31d8a1efc76047b38f6643ec1ee91028f671ecc3dfc3db07ce3afa3d9c3df21f11e7e42b91df1ab11e762d884768f2b03648ee4791815e32822b0c1f503da15840e6478d8a4615c4a024777931a1ddc879478b803615a23c4c1f503da07423c3d3cf0f0e39e41f3901c8f0f0f841f18e82838b07140df81a08eff192c29983008eef2634880840721f91dd687c8ec107b243ca3b9c6f50c951db613c9286808b01149674767863234da091c59902451d9610c81128ec30c3469b44fba87213ea3aec6350e951d5622782608e97000c2e685850c6e14bc23543ff8ae20ffa398d003200e102c785472d8ae213b238fc19d03411c56097816c8e231ac42ed832b0b423a4a386c58122210ffe2fb83fe8e1715c427947098d960672375c1131cbe04e426946e982220a745a646e59e6e42dc20290b48dc7093c50e8c028da712bc2c68b748d6b28ac75144498972455a223c4470892281c59084b918b5112622f8449141a12e4595444796462cf4507844709722cb21fac3f50da61ad421e46d7a65649e492a46c58d8a09c41398ef28dab01ac03381a08d9f15e469146c9806a06bc8ce45bb8ce616ea362d00b21ae09d475a46a987f60fe42fb84f08d3b0acca42464d810e0f3a006c00d0c99175e00685d68c2700343094681801a30c233cc00d191119b600687868cc3003456a4199801a0662329c00d18d9194600692dc8c9f00348f84645801a51722dac00d0ca11656006920a8a9700348aa4535801a3852299c00d0ca514c60068bda8263003409844b3801a12ca297c00d25b5136e00691d8856f003415b444f801a483a0e1c00d03850e0600686a8867700348cf4203801a1b52094c00d02510806006873083430034101417b801a19341e7411b823606840a2400d801a20bc0bd88290cda0804006844f080233720bdc44f040214c429a87e30802325a006ca5f04020034227867908023862006c44f040205ec2008a5f001a193a0bdc2010a9614bc299863d153e2b7a006c2010afe152c01e83a90fd621543f7877f0fce045c19d85b302f601cc29785330a6218fc34e811d18ea20b416e8adf0cd20e0463f82070e6a00348c782c117e10cee100833b0af6136c2a5803d089e10041d487e90eb6297c2ca8c1d1b0d16562278201080214c429a87e31a35152e29a853302f61ec4227820107aa14c420087e31bdd113e33685330402113c2a5852f19c619e401e8e310916387c31e84c90d2e4bec69044ad80c609f494242018d020802110c1ad0e210806100817b18fa371c6e98a5f1b9a1074297853517d22f1c6e9817b18fa371c52f8dcd083a080429a852f17d211645e442018e5a1c7c330863881e318f4078417b82f608043408d0e840305ec6168ce50d2e1aec359833b1a6a0f943228cba82f712b40bd8ce500621a5c35d833b09b609d41f28cd682f705ec340866d19a905ee256803104420804227854b0a6214d43f18681191a37341cc80990936122c6f58dd90b02047c2da833b0b2a05ea2dac5350a621f8c6e683990b6a371c02a8428895b113c2a584ad0932311a256c2011842102452f8c508403113c2a5852f0a6212641008c2d188e160c01f866d184e126c2458c6f18ba047c36287a90f4e1df442a84ad02891b16100844f0a9612646238c7718590806100844f0a961264330833b1ba63484351c3e504ea)) (q (ReplayFast.packedGroup 6 0x37427a8024883b4ba4455417782ee0c6c01243c9a152107485641778792030c064817709ce00942fe860105360a7492f800302c61a3418a84871d2e132457991df0bbe34c42488dda8bcf433c7738271205d165683a873917810f261e4811088c742b4808827322050fe601484d308c50f26273933f170a0fe41e48177004a50d45d386030bfa40f418a84871d2e0fec0b9815528220d2e28f887b06262ffc1a585c32276101c88f451f913e213a1fcd22509ce340c021925f244a009412980e10d4a05dc14c85bb06010f2608884e7286a05dc01283c9095a4dbc90f43c989ce180490d9224861f0fdc1fc856304af006412e4177804a0c6c1878025018608b406481630c0217f4346860307120b8417182df094614f42428257079218dc2d1817687930f242d844f585e231e469c430f804a0c34912830f0c0208b42fe868d05e231e469c84e7267e0442273c31900491296a1a8ba7292d124e27a84930e1504ce09981a087ff21ec1a5cae511390d1e99f8fed011a132426d9045269206720bbc4c9102e1c8c43540258c06005e00b93850e9a086c01281770326139c97e87e9286e0454136c0c9053a18d4001837b09a614cc2da849d0271064e3a6821b270a03240619267119e0a7400182810106042429c826e82ef05dc00b405b831e3a74139826504da0f5483340239d3a2f44200826c802f009414e92ef0046032c2fe8193002e09fc97e86350e96524ca1b87e90c6e491c35d85cd0006180406184c9102e15b402d83ff094a1dda0c9c017004a0a6c14e844d03261f4497e834a8327009414e92ef0046032ca4986d3002e000c2fe80c901862e4c3c98b4d00ca042c0848c3b08da1da431c84c90e4205a40d08cd9032a148c3bb4017804a0a7497793c5089a009414d829d25de000c30080cb0046212c3a380170c721864176949309861b4ca41819285db0b9c1a341938f262e4a012c0252442332c0888e5f01ba139c933844d0c2e064c001853d0a3e0a7c1768d388a3f0444273860119960374910884b0a3e34e2273c27f0d76212a0c9c025270a0444a4d92210932064c13f9267064e05f4371909505e225dc137c60109f9064e0128177898e212a056c6e901824b2a012c025000609bc193829f015a0a4c08884c9010a064c236816908fa05343e440ad804a09bc01184e702224bbca4986010bfa0a7c0018279207a48940568d67000605dc5fb44e78f06009608883750c0209bc011832706460d7417882fd09922624012942509090096137827f0992008c4c484e7142e2a1413c922504fe008c31c873317722d545dd8b6d15962e745be868307061b0c0ad802489cf3a5c25d844d11a909be08884e710961acc3a38fed04de0e2c30d9261244a198435f451f8006397c406801689cf234c088826f90960c94300903d04dd12963c684e703f109be42584c327262e1435986bb0e8e1a5c011844d1c3618e413780170b2a18ec5c9818f0dc6360c33b8b570dbd0b661ba8782815b064c05641038ae2196a01cc23d0efd008e30180230072211c14d85fd02064bf416c875d089a530a16cc039286e4bf401192ef108e032c468829b24be180400181030a6e12bc264805b275e22b40bb941d2272440484984a5205e3f5c2f3809f09060b6417a90e2894b1244179851f06f618ec8a084a521c5147e38d86370a7612fa241c849060105de3c686e90b9a113202dc4c90c022e1c74b83c5114233e425d84a30a7a15c40a682e909061f6a01cc8d1108e0a6c2fe80c90186032c05a802325de000c08182630a6e01cc13f82790106042c084903d08da13245d3844d023204b40a681690fa208f40d08cd9097e147c0ca852315ca2e1c1e78591283a232c12290712272424c7eb81770076016c01c44e789ce148a456c53709ee22b4572484791a2211c0818023000614dc0888e5f254a1b4c13f827901061324226829f244a1744374929915ca21ee427885fa27244742048f64908f008c3c1c00302e50bb6001829306920bb4236470f90f6359a29dcd37050105dea43870f0a7620e43c1817703ef07dc5454023853a040c011827f0221008e01181108fb7514c32d40238532040c4688279244a0d3c19182fb06ea0bf41ae82f100451c3e29d8839106e1e0c432842502ee056c5b88b7316c61cf49c64425951629dc39c938c8047521c29b84c900e62e9c2268e1b1cbe50d43fe84250046390c45c4023804611342fe8b871d2e18641fe84b50c7213c439984f7249620e446b885f129910962fe85370992021404187db07d223541fb9349097e13c41d6869109ee1ccc9259455108e20d445188030e1e1b0c2128b7891ab3a5c45084b50cb614f2469c29924bd234619381029173235c4cd94191299040e3018102815b02b414a41038206212e9ae832a8dd35014291456786ea159a35fcd110601040e3a3810300062e141ba86be82071d1c0b981030d7f1aec08886d325fa491422687f505360a745c192ef06962c3458486e882071aec1378747248a4d74039853728aa130c29b810310961ce435f92cd16d1213e45c91f5109d233e922863900c6515a40bc8170401018e11c82a500c64bf436a48cd85d21ff2160c3510581232e806902d204e3fe43c79010804b05fc01248c98c3616a2463d22b1c35231605783f891871b5412e48c18292053c01448bd8942) (ReplayFast.packedGroup 6 0x524a1ded0b3208e42fc84e859d077a1fdc9cc4569811a0104146923c8acf2d445344133805204be0978132867f34e419f829e8ab709cc5d2453f883a4b7a20bc41707f913ce1c2838d06b61c7a259cfff174a429a212ca6714d9105e2f9880087ff44cc419439d8be617dc3f5434ba27a10247b442c59ea6102c88a42b78812449a136d11f0fa244ea0ccc199258e0ada0ebc2a3083102a621b8435256607b40fd80a8811b40f404641d3807e1d2a046c1d706364cfc047855b0cea02340cb874103a64e4c13641d39fda4cfc047838b0ad22e2c938804305321cec180408d83ae131c046417988aa10fc596408d8ab6075c33a832506360234641933f011e01cc0e983791122114c5df82c5053e34e42f88607017605e464383e91096066c8ee867f142e141c29f88370ffe105c7e481ad0f2505e62ae832506f22244229831b27263fb499f808f00e62f3c0bc813b060218541a091dd0dd249dc45242c591222efc229834f06ba0dd433f8a170a0e14fc41b8865084a4b343b48b49058a2bf20e9c55b03ae0c6c0468fed011e2fd4070860701761564908839d057e48b45e7872505320a340e98e5f2402127427983fe83af023c0eb85ef178a1d94047933f03ae3284a4d87b7011a320c3e441d78ab61774046933f170a023c1a5831703ae4ce43b293930ace2f3c84a83690bf634e21a5c895011e50d472f808d1906523c70d855b0bba3fb499f8b85065605cc1a583790cfe195c5e7876d0436332c25984d3005621cc11782fd0f42360c3d681170fb521ce1a48d388fb70cac18182f1161e10fc7e48847235207c486e476d82aa2244283887a8caf2e14047855b1a221db42b1861f0fb6376a1a5c173065617745fa80e10fb6332ca08815509920d2c2ef83770c0a12446ed86568fb70bf4a4f86f50fb61c4a425c2fb05e63444435829e8f9350441954713865613f48f0426d86ee1c4a0b1c7410e050236047933f05d232842f7855b0f921a5c18d808d0972167c0cb824f293e058c14f884b05e609b20b1c2fb02c5023699f82e90f92023c70d87b70ab6019465f808d008619d420a87ea8f93023ca1a8e1b267e0ba46508e5f1a960864a4d87b70656504404794351c364cfc1748ca11cbe352c10c832b0bde2e142ad806518ce32fc046804310e61f6c3e44873853220c4938848690830e2442045d1a2fe12e495987250ba121ae5f6872c8fa310247b345fb818249dc1ff41d38b96181c0e983008a3317ec14a8c2b190d09b63e885191e6e42dc245841104d9213e63b874b045d20ce419820090970a7c174917f0162321c4248c2b1a71146617487d1190e3e7c265851882c70bc40b18e7d1ef23ff48ed900a90933244959467f8cfe2b32423c3431e4a1024834480d832e19e23edc3890b16172c37a86ed0d1a065c10047d19cfa3c2c20790048f93376c180931918c51e0e34382008c2b0cfc6ff82ee89d713ac2544291852218523b4c377177e2a1c9668b6e8ebb2c449f28b0e8e9700dc01d8efa8e5b321c6158d6688ff11fc3964179962a29a45df81788e772b4c9c992930cc11c4e157819717161b3c3f5470b8be2527a149d2af259a2c0209bc22b026e4b9414980288ceb19d4356c2fd0b95077e35681de8b83170457685c315651b9638586e4858f0b1c578470b8e160b141648a1a8e172d841618a568dcb2f8c5a146df96662d1459e941514d9144e289843a8da3133415f46cf8d9a34e235fc369053d03465fa80d124e11a9624890448cff2a9c1628ab88caf000c72f9435120a0d2469c84cd17150d2616f83490e4631e230fc5590ac630f230ac25308d5172ea4f85f1053d16e62b58a948b2715ac2ae8c3c8ab7005c04745199e6e40048538157217113f61b4832a89f7014c33f444f889e172a120c003048101fe138807e89eb00f436744e78c6a13ea08dc03502350e861f3861e86c30d841d044cf8cae16e2256c44f09b112962ad859288f3113c2674451889e11e2176c6d105d90fd630e83f4889f1a9400e44418472113a214c3990851107639d871280ff00c403f41578076055a1a1d06120be101479042eb8c02005c00e853d090a16c2174c87304df1b9486384091e7509b685d822d9cfa401a0c9c151252905de3238a6482c742fc84e900108a23e7a064ca2505862d3a00bc603002d0096a108fed033a136a00bc177270a086c3a6816324ce180400b8111022a4a7c06f80030946024417484fc802f05dc0b1860124ce185430b9385002e0a7400180250326020c28c826e804b00940bb92210436058c9338617248618043a68017053a000c0488109018603245d382e30839005e0b18017004a05dc66580dd0c021d34252822d01220bac236401782ee086c0b192671996017c7f894350c022e9c3a68b850122224c00b41638d7605dc9c2821b0e9a058c08a87e902224bf4a1b826d02ee058c10d811501be4a7ca1b87e90c0248843a685db250a14d41a181770222032410d81150006134c9c2850f05ca47b20b1c27f02ee48842568601043611042ed85a102c6139c06480c30212107401244e78c02176c0bb9221095a50d41a1d36f0049058e30085db0b4229040bb9221095a1b4c9c2821b09ce02d406480c302120bdc19d81630686136ca1041638bb6168422088ab02c631e445a84da89cf18042ed85a102ee48842568ccb286a))) (q (q (ReplayFast.packedGroup 6 0xef2338c6ed0dea19c43e441c384720a940e147678ece121a457cfff21623a9c85487cf00aa355a231c2a124ba45749d784632022421c760910321fa00c42be9188915b0a7c1bb835d06ea05a65cc8b9302d22b12455c4f90a0e2b5a164c2c91729114692e91df08a2459415c48a78aea11dc32d48a590b217d2450c0f5105d227e7858ba51e6d227618987fe9127479c44846098a421822448c89124d6433a448ceef1e6e103479d41cd83ea07b40e6487b8b920972439c5c90a9521ae9ed900521a209d47574861974a401242ed00721aa09d47584077964e28f45498bcd00ee2f72425cb9916ee0d44562460b8c162b1a41bd0151cfa43da2d4ced107ce449221ece7f1cfa3b2a12cc48704b216a4033843c88cb281c591846516411186230883388be283a402cfc1174a3e022cec59d290106260c488a68cab1954100464181ce1902400d14922420f9477547ffa23a2e9481747f78876039c3db408b8e3a022a3edc12f0cc11b1e457889c804f1b1c01387db0336120a3edc49105e6196a013c71b004d1f461e1868e8f9311042ba47b582b644ba313c6ef0cf2175c31346558882189a270c6ef0caa13823cec45508ae283a349c3810c9d0ef640b83bc85831bec4658ba50d2505a61608b76816702cc0b4478f86b60c023b6c76d07c20f8c770476da2760f9476e42b7881e0ada3b4c847081e10047914765a23210147ab474b872a0e6c88d44978b32125a3a4c0030c0a11dc381473b8006181438187250f391c7e0d68f708e270ecc2c0857d22491c2651e845d17b91bee8088e7d21e51b7e9a88b448db3201c0ce46b5835a1702337c66f0dda175c2ba4693a112436488a878f223505de18084a902ee120a33fc7230e521cac40b467b9942016a33ac25b08821b3411c82a504b6096437d84410032006c384417b954e02f4502400d801a06840bd80e70051079e22b80bd03cd19ae0fa843a83b7076c45d8e7883b70f541f18e7a81d7076c1e8801901d61edc42b44f3868213ca332c4b52905195ea608b968bf73abc80290d10d4642da2fccef701ee3e922fbc20f037517ce058886a8b7f4d240dc456988ae114c50640ab815606822b3c7b523e5082610489f08417084410589e88a3f19bc33d846a89eb087c32280ce8193032458641c38292070a0a5c047014a033c0a584d680d301a40ed437f80360dfa279c5f90db1136e22088c2889310ec0759284888f281c22d8b20883703dc50343eb974a39d21dec2010bae1a521bfc019033a1b5203bc077041a0dfa1cec66b0a9a19920a9c15310c10d6e33094a505dd0d5659f846514210d1e5678b8106a22f02162d0dd21b20f5c87242938b7e2e5211dd2290e0508b63db823b185d06f61ae880480b7147c43d805b0589066e171947082f31bd43768840811b527c3a9868080b7104c5234025838e07040d04023811e005c011838b004a0e14046942106f20194020872f08920e2405a832b0d2e12bc152800705ee08f404d8583050e0bfc13287a702f221546d593991c5900960118cff011a50840328d81011e362c152872f07120e14085801701de0cac34b805b0e2e00946ca8269088d016e67f80b5000e0bdc11e83d5007e35d417f91d31b31008e01184a105261aec047808d002e08b4a1080410046042c149832500ca136c0de869705fe0bcc681819b031e016c6c184c7093a16041a382310f4e21549cc866b1136438a116c293098e0a4c35d808d28420104047802302160a4c19284db037a019434b82ff176e0bcc0278d03267e093c24e8245073a0fec20d8ac517260ef4283822c8527008c046942100c2023c17d810b00ca0a4c1c891e90e364a9a149c08f00460234a1082f302160cac974871b0be612742a34023811a12bc01140258e9234fa011c023098e009211dc55d01c5009601186bb00460c94046942100ca023c01180250476063c3598d830b020104681805b0d2e005c0398355068e3f2488887a70636215433586db0dbe1cdc14d923d0ace0a4c44843558986008a1a3cbe908a64acc448423b864a066e047808d002e010468185f6804b008c047808d2842019435d824f002e17d4192885880470094011819b037f126498a419b811a023ca10806100ca13241f58a2080470094046808f0216508426d806102123fb499f8023262a47a40df84f28047023c012808d019617ec00b85dd0216508426d806100ca010426483eb26e20d1c25f832d06b6066c247823b00461e4c6c18be91f920d5442e818e86ab1ea43d387ed0fc20d54370911d228a13d48964023811e4ce401143eb8e361a4c3894023811e0234065942100ca005c0208d030ad2066c11d88c500462c745908eab164e2aa457b8b1f07d61ad22fdc025011a023ca10806102123fb499f80cb0bf64c548f484f38a1e13ca2fdc08d0082023ca10806500c20094065810b09b60c5c389871b0e3a4dc41a38449048a066c4624025811a12bc01245f786f20a6c9164025811a50840478017021617742fb85f300c20104681832b0196019414d829d247a00941bc85470f26016c38d874318f22c222fbc08d095e0cac2f9808f011a508403280cb02160a7401282450a8e4c9c9d74025811a023c085933f0936143c01283008be7023404780cb09920234a108065011e042c0208d03267e0caca088af3004b0b7c012459d88b2) (ReplayFast.packedGroup 6 0x2bfc9fd8176833b456c22e8459146d062e228848682ef1cfc0dd41499dfe10247e74105863a14ea07fd17f053d03ee37280f3084a4fec0dd8c3681e70b1c58240e1a19e3d9407a8ee6817b02f450840df8cf21cea05ec73d13d606ec50140a381aa2bea031cab5017a2842023c063053a028c02380e1026603cc06f833c81e70a0418c80f281c303840ee8063053a2c340a485f51cfa103c78540e181c2479c1318063053a289444f85f501ee0fac75440e181c228945fd85f481c3018c05183750532497414e8263064e0d74512818d0e12219c5228adb01fe03e465b40a19cda03d478140638142018c19e40a18502018e082829b0142018c070858b0146011ca4f8c2f05ea45f407d80cb0a3a057c12240fb961a0de442580fb0291018e070858b0142028c023810500c6032c617851d23ce0912031c1050142028c02381770436172418c806304c105de2e48c7b26cd041607080a30b95038605080a301c2172412d8b0d06f2052418d8b971cfa0a4c80440df8436043406f887a81f739f47ff40e18142028c02380e1043608e415283190b924bf42a540f3843608e415280f281c3028418c80a3008e03ec05080a3008e0a7c8f3831904720a942e482610032006c07083010c2a1b542a2889281c3127407040fb8b9216e4130801b00ce01ac63d8217038614c438240f381b221ca070c2f30a320eda050c0fb0b160284051854f0d660cac17f830d04a6126c385925d053e4ebc33985bb099a07d40f680e1020a07440ee80f30be904ce10d8e8681f7011c26380fb0142028c2a7832b061a04cc92e829f275e094406181dd048904ce050832b061a028c2a7828f04a103ee02380a1098e0cac24e8dda8143093413180a30a9e02842c582f505fe126c385925d053e4ebc24786730b7611ac0fa81ed22fa0b040e880f390962632050c24b0146153c02380a1042e147465580f3100a0a7a079c29b056604ca050c2490496028c2a7804701421304079925d053e05dc9d782f302a61254425877681e70a34147815309050286193824d0492092c1318239054a028c02385430a8a4714260849d0a1e1f1418085b90fc60b5438a86950d02181c2bb80a1053e316432282ef019e0cb4015819d01e612cc41b87f30df503ce5ca8a2508ba17d421e80fb158a2e3c5b281a301e6062a050c29b009a02820eac5430f0506760ce8f7d1f223efc6268230833b2e941d48f770ace3dfa051c37703aa028c19e4199a2fe466209ac3610871028e023800303aa1d0c2ff86050ce2028c2438379026a151c381808b03da1b2c21d830f048904d62438239054a4a0c3a185450dde19d426d868d03ea339c21b8654814708e415280030ce2075402387430146151c3a4808b03da16bc1298255057a10ec14d8310814708e415280030ce24a0c3a185110a8a1bbc220857510da028c1bf825e8147110400185ff0c0a1a3418688410332229c1598135033a028c14f41dd961a0b2451241d586ee011c0ea828103ba000c3a186710a361c0c9c186cb23ce08fe67c824483bb18140018281049a11dc02387430ce24fc20eac1d5008e04448f3851b1121075602387430716000c140829f0496093414782b305ca15d2023c047053604440ea91e7114907560ea823f03b90c468bf805a83bb0c6c0ee884922b908fe19381d5847e0754023828f051a17c414c822b0c0e527c19e87bb04a30c04128815285cb054c3bf423f808e0a0415882b30492092c0ea8753051e0a342f8829b053208ac303949f0aee098c1c581530992013418084830956135c3ed92e50232087c0cf85170f921edc8bd915c83ab0754023833d05620acc302822b0ce207748ae917b0876212464391bb239e12ec2d7823e83bb07742fa423f900e0a420eed3db16190756023828f051a0e2c14c822b0502092c12682b30aea1dcc0a980270dee1dfa0c6c8a10879052e14083211a6d04ce09981d48293400485e82751d5104ce0a4814f09ad03be1728d38814308e4152822b0562092c1478132809f08fc22c8b5e808f22b402380cb053a013c42c80a0809f011c97e9437115a03bc14e86050cfa4814068814b0602216402740e385022e0c755404f8bea038c1bc804f05020c9c18c87670992098497285ad097d052e077829d00060534251804f10b2038e21e85f51cce4f6c81887fb203503162dc85c90b16119c0ee4047915a11e414e8003008e172418880e310b20334062819f0bea479c9ed8b0d064e092c264818d005212ac319811908fa1ff417a87c907661c4c80d40e398f602848ae925d04c20c6412e40a188c61bea023c8ad08f20a740018671008e376c050923f0a42120a050c8ad08f20a740018671008e376c1808c7b18b202848ae925d0ece0984a2b8565086a038c67c40a1915a0a7400184790ce2376c11c85f527b62c341938a25102a1f5441e86571725011e11c82a5008e070c0a580cf043e31ec18d84c301460284336446390962e4c32388ab0a46179c3ff43118b9211e411c82a5053a011c17981c318f64a5424a884b08c613d4188826088f30a0419ecb831619052e0e192950142028c19e8c5918f608e415282f3008e181441584f5063205b40a591e704c252242d686790489052e94a80a118f6052ca128478900b031406680288f9310f4402802f181a0514819902d0ef218f461943bd82f2)) (q (ReplayFast.packedGroup 6 0x1f7c37e80471b32001c67f80f11b1d0af62ff86051c36224412fc7010006011a0bcc09b004e01940bc8cbf29660ba20bcc19d1b1605e20bdc26310c1026e01385ff0c0a320c131827902f651240fb825f027a001c70d80b5013504f63a18065027a0a74378949b0d2104f62ff86050006011c09e425f8e86007403891e7008e0c3c15f417b804e320c13c81f702f60ddc128c27900ca17fc302800304a202d425187df008e127411e4251800617fc3028e1b053e011c02d84c903a202c421887b682f7009c641827902f607de6418a1d263205f20bdc07102f3009c046c01d00ca132404484bb096a010c33c84a90dea19ba038c3850716479a023c6ef0dee205c2eb8332804f011c35d80270222011c2c28251053a000c3f4943705ae1754a5480bb0b46168433c8071094604f43df4047804e0444065829d0536011c5a68d590f0e2674076808d0d2e10840a586b3090e05e43898b8304621e843d3884d10aa05ec2e48b090fba0cb4323821b23e633e429186c70eda445a0bdc6db07390236023802702220a6c6ac80ed053a2d3406587e9286e05ec2e487dd0432086c26484bb096a02340fb84a902661d9c1798bd683ef148c323859d03ed05ee023802702220a6c6ac80ed0bfe05ec3f4943725fa086c3a187dd1a964e0c2d5862682f74ce4088829b01da1fa4a1b84c9097612d40bd832b090e19f4406831505e612a20bdc29b02f5096e1c78752847f03b469b41f7868e52040fb94930b7a14fa013c23f0d7608fc2c282d7187a009a128c27b0bb108fe0238027053235640768c03047e0da40af423f808e009c14c8d5902f703b409941758e6a0c22072caf30795009e01386bb01ca097c01340e5804e011c8fc80e50d761d0c8f491f904f6161400e85d5295215942d185a115060c44906817b058e19e432785470d9607b428987e325060c648ff842b20e6056c02d8c5924520c0409d817509821e043c28b53103621d49f28423173d05ee003817b07aa0f8c62440e5804e1aec0728027008e29442c285d50b462a0c15e8215a41a419418c825482f7001c6e18c5281cb009c13d86bb26320e2c2ff85850baa52a42d082bb0cf2039414d805a81d348348ff842b16a61a8443a88210f0a4f948988a26804f011c01391e901d2300c6ac813302bd05e640085a907c20f8c77941338ece0a02086d4b5146503ee2ff860507121a340bc80de81db497407d40e9804e011c6ac84c1017b46ec07480ed0799009e0238c03017a05ec023810d017a0a6c0138d59003a158426191ba817b04cc0238d591806009c3b3828102be381410a871902a2485405e81d98536076469c4133808e3564013801d021a0a6c0998e050e3a1584191831717cd04ce023810d0536009c0868c0314a24f6c9fc823f05020ac4099423f9462281407a8b291dd104ce14094b70566145c643879e817b1d9c140817b0dca0a7c5c180b5017a109461b93971065009e0238c03004e0434099817b864e0c940af4133808e29446ac8c03004e04349ed80bc821b49746ac80fb88a2477c2ac938e804f011c14d8a5127f2009c60193db064a0c9c0bd4027808e294460193db1ab2009c05ec7670502057c3728c37062e1cf421280fb27f602f2013c28f05420a6c02387870f5e294460193db1ab24fe411787a50f86009c19183170596459c07a8bed00df3b742048eca804f0a34147838b008e356452885f10536007408691df034e01bc34e802722f612eca4f8753190e08040a98414821b300c9ed828117da28c458b85bd04d9009e302828d051e0e2c2f881a70ce20ac434e85af1a8e205c22786f7004d040608e8100808f011c35d825f008e47e402386bb021a09443a18047295216142ea85a102664e0a0eacac50a022e42099c7e90cf1043602386bb021a0a6c023827b04c60944a2487430b0a1754a5485a10576479c185864f0cf21b2c11f410d808e09443a1858503aa086c8e481332936043406e831d0de2096a18ec585000634e427386cd0d2507561bb8047053e007413d82512892161435d85d5295215942d0831123ce0ba44488da301620752188c74307161b4433c830f83da151a186c0fd01f2394a128c04704a202ec35d82d6861702d4003809b974a026a164c50117f90af61929342852709ac1328e7e8153359c054425f85ae02ea128c04704a247e20d9c1b103663bfa128c32304a247e40234251808e09ec128825f05260a7400182bd0d12168c2d0943700e21efc25142c78b0a1bb437a864e857b1ac435b85cf0e910a4e088825084bf011c12885850dde1bdc3f4825b8d76193a12acba9241a47fc2fb842a84a70c641748ba9241a47fc21590650bed09460238251070e1b3412985dd0b3e0e02129c327008e09443668365070e16140ce864f257e094a128c04723f206740238251053609ec19394a90576094e8f385f484a30674023827b04c60c9c1bb8689053e168c0e8882f087a17d456180f51cce1f920e8cbe51acd038e20e93d480ff3b9c7b290cf20e240bc029807e808f011c84a80e2838727d45048a13141e4a3c50540e3808e0da407141a386160ae2050c0a11f4d05de5a38b3f0a122ad2071c04702ee478438e8733267217242108111053649c4191831704b62e0c0718a6b164a2c842fb8afe82ef011c192819d008e0c8c18b85f527b629ac5918b251642) (q (ReplayFast.packedGroup 6 0x11c0be8469049e0ba4046943529364dc4448408da3c60af40c440478e4a48b4312817b05720ba40fa805f011200ac150812300b62254374850f03fa011c22a843f08ae290a023c26d0b7a0b3200dc0430e5e009c00d8c6b0006020c085812901e20c0200dc027053e000c02185eb063204f40b28029008e0c0400d8469011a02140418e5f0ba2523a046c13d02fa093c19182b6803716e4397871d0e520a3415a879706b607ac009801b0112332c3df40478086009c13c82f302f21c94248849d09da026a021c04306460c64013813d04f2059401480730b72153c0238375060206640b991e3011a02d414d94b3047a006c030805f045a0bbc0e28531042e060c122408d86ea0c8c18c808d039a0a7c10b843b22fe457412940478052153c0218319004e04f413c8165008e02145c58083097203bc14e829906ba0bc409b848b02d2332c06e867a82d3397ca1a87fd26921f8c1fc4137827a0c8c0428e5f286a020c2a7827904c61bac09c821b08da0fe42648093185e12ac2bb8169031e360c5f481d304621d2c7e482c50f4218fc08e881108e6183c895805d20dd03be18080ef09920abc18094351cbe0a7c09b85d1095212fc39186e881df086c0788ccb01ba03bc26940f1816a09ba023c04306460c64013813d04f2098c0b2802900e6094414c82bb01e2093c0c78183085604348ff920d0e2608c426090730e6a1e9402391850f860f5c2de83db20c237ec84440f184f20aec63591e30646479c07882e9057b17bc1fe850f112109460138c6b005216e409e816500e60c0414f82d50be2094415b824f085647fc906815b27ba41cc99442b798d6478c8f3889301e20ba428783fc855f02d4085826f8212128c11e812e84a31e2c146808900260bba021c2fb00060bcc01382790086020c24e814d094605e402d4043804e010c0b291e30112017c21d8ca102a231ac24e805a82f74c640bd4123912a074c11887a10f5a0944137834302461d92137c25108021da42078c0f1eb109464238c0f1eb60adc88641fd97822ef45d08acf251e2eca0fbc38710521faa0ccc2bb057e0a6c0e641978c8210ea0bcc5f3053d059601481650bd6527c0b281790052009c011854f064e28749dd8023010a10cc2d38357197e1cbc392827900ca07dc0cb8199053a030c085853906010666a4d8e5f28c1065e01182e90253030c0944179804e0194a598165143a189465f802305d20c9c0be41658052065c0bc80270b1601940b24179804e00a40cb81790982009c03285c9079e153c011832702f212d425d83230ea606642548173010e148c27188c70401066601380230a9e09e417982fb02a6030c24a829f03a2021a023cb53241a011c8ff4197804e008c193802700ca00a42e483d10976008c13c83cf26320d5c04480432966478c03986ad098212a418c83230ea6060c0c48a511b16080434382e8831306742fa4183975248348ff91e70856294499d401f95ce007c55f417b83320df20bcc5c9066505962e48c2f0c9902361ba8188808f41cc5cd40298052065c013813d008d01c667c829e808f00a40c18029004e008c04182790992011c347856f0579011e01380290046020c0238e1b016a0a74061823d0006054a023c027099212ec01187ef04a100a60138023064e00a404680270046011c0b28071049e12b40be4071804e011c046802902ca1c740118279049e05f403887250e3a4fc20b2c02304f2478c03281f702f100a60468027004609e40238a51064e00a206fc663046100a6394826323c6007430286db0992037c127818f02fa133426c863b08f605946c18713208a00a401582330ebe1e9a06fc065197e07dca59826e811b009c0118327011a009c011827923c60ddc0bd928318d60abc33e874301be1c8c9f8417b8e86478c00e85ff0c0a0194a5981fd055e0b1c12f86ed02f50b1e1878c8a811b009c01183270119097e367870283fb17fc302825e811b008c13c91e3003a17fc264808d0d1e15d4345847b02ca12fc822802903fa010c33c851f095102368f18065011a52cc1bb82ae82f71dcc1de4047808e009c09ec327004501c614c8701061e0ae2023c071008e065c14d802718d605ec1b991e7250603c60ce813c808f01c40cb802700e2011c8f182c728920c248f380f08613011c03882c7004e478c1be83090a8a016a184c04700e241e4163c02723c6008c13c8263033a132409e84ab02fa0a841be882f0fca39f442391b3221905ee0208023296609e400d81a281f715f460a407182f6060c013817b23c601c49418c6b01e101c600e8027004609e40bd94490e86011c03891e708720aec15f878b053207b404480fb0a8e004c02186fd0d4d05ee02380270992008c13c868f02f64ce40418977057b15d4345816508f6128ca1a84be82f7009c26485ff003a06742ba851f027a1a2c23d80710cf2411499284a8827b008c0bd90b6808f009c0118327008d026e02d8c87053d011e013809b008e008c15e8027058e065c09e42c7857a009c131821b00ca07fc0038cff09620ddc3d080031c3635e408b80b50536030c251823d05ee357c09682ff1aea363c6cc832f1a11097e38082af04bd0af6013806523c605e6a5980f185d2224428887b6808f009c0118179032e05e4013809b00ca17fc30286db057a02d414e80c302160424001846d025a) (ReplayFast.packedGroup 6 0x3fa094d2b50655043e0878a4d09fe2952091c5071681040e07a8efe81c7148c098810281c30384042c0e30109043e28284f9149d043604b80992121041e0ed9020809f2fa402740bb8a0e02ea080c6210fa103e62f684e081e30c6401140e98b0e1c42059c1f303f602ca071c0fd01f23962067c20f041503163a1851106c502ae60380ab0f6d030e38d867e8177142c16440838106031456840a58b1a0eac304409f83fe1cbc42b408b87be44b203ec0a522f21e2406740778932006a013c01f027a0c6c013801d0036163403b86b90d5645c4009807d096e531430385c90b7207dc2f8868105de0a946af8c391b0a331467f8d750732027c080407d8636006c1bb8301245212640b14077803e0c6c1938027003a006c2c6815f071601dc3a08377026a45c400983010cc2126404540778c0e17242dc84a525e6113a021d167195e096201bd0d30dc2433a00fc01f0bba006c00f8717004e00742c6826304f612bc8b882d70baa393400880bb0aca168c2d086db0932123401b837704be1d0c06e804321a640142a490cc808708543a1825e806f52a42c6886f0622288200fc0270036163400f8023065600dc25b94c50c0e17242f085ed0be212bc8b88e4d053e003c1a7837505e2030c1e7807d09321234021850d10ce2914071885d1e82170c285807681c7070c22b8b0c80fb45c400783cf003a057c518810703ba0a848bc81f50926126407185c300fa0eba071c1c301c601e407483ae818745c40078e4d060649740af825d17062bcc58683d10932030c398822f0f42045c44c80e921ae46a485140e98b82142c36f40c39cc63ea41ef8fa0810714042858bb4806f007c19583890046009c00e801b0b1a17fc1bb868d006e12bc8b881bd1bb6066c3048011170615d469c862326320c4433c8b0d146a08142e090d0806f006c2c6801f065600742ff868d06ee0e24011802702be04d425781dd1bb6066c14f86091706133436881d10f3a0c4433c81f524d21b1c8808f651fae1ad48a2401f803e00dc00d401f803e09e418c801b0b1a45c4008800f095e009c00e8d370106515c13085630c3e1724061825f0e661d0c06e82551d5e4304868820507be2b12062c4ff1591030e11c82a50dde1bdc33c84410efe205c34a401f8036007c1248036803f006c00f8037a07a0a0201ac037006a00ec78a40379f0200dc77f401f803612bc0618279003616341508263004e393400f829f24ba30f44fc92ad0bc2126407480c5109a1e84117873081d341fc796840b210503161448871012e3ce200fc01d004e006c2c6824b0106093411c838b053217c414782b306020314303846b28460b9450b87330dee081406e801f0559030e125824d04f2006c13180c3095e03a2077c74308ee4fc2074c2a1004e007400d858d01063934062829906ee0d741788593187a497425b844f0bc217b40fa81ed092603b424c85470e6603a407180ef01e21ef4426877d0ee21e84117810d021e048c78a88831e21048e04b81af017e05144338079023a3ada087ca8b0a160502086cf8108223bd2078c28910e2025c7b08f5907b63d72077ce4f01e203bc0d788670816423a078c8811ff103be7cb8f931f360e8473040e381de038c42687a1045e40bc441902281df424c7fd908d1d3e0e8484c40e99732289453e907303aa03844338adb01f2221a071c28910e2025c7af40c587160a7c2f8828f0566181c235874305c9030e125824d04f208e400d858d0716098c013801d095e020c06e80c506ee0bc42c98c3d096e1d4c22785ed0d0207d434a84930956148c24680c301c62ffc5728313108a4edc5b640e3a28e450487191451dce1f2c81740c38a46043c06140c581ba087c11c838b06020a7c14185f1051a0ac4159860728461f6c36d87330dee031206eca510339031618082d5142e3934062801f01ba451c8a08549205d007e00f89fd15d22b043da8adc81bb06cc0f0401f81ba038c00f89fa81c74f6455d40dd957a06ec56c40c5942e137406180c5150e16f40718a84818b29745488a79151e06cc19c40c381c227b2041c01b18160dd414f85f1218a1bbc37b8082810b3ac407b8f3e81070ddc11c82a50eaa11042ba82b30efd011e7579005218216dc86840439d5e401486090cf2142431c79d90cd006201542684041879222ba013c4a10037009c00d802984fe008a00dc02700460c8c01380410106021400d82ff05fa00a40658213048100a600d82fd00060bd4013813d0082020c2c5865d04c605940148047016a0a6c061810b0212128c096949f185e03148be80dd0f265204305845500850376160884b106e1fcc45b4041803a006c32e802704f205940148073027a0c6417e809b01ba093c2e58041053652cc0d1805f03061304215920d23fe0434062868302b61cd40748f2f0b7a2fca06ec0dd004e026c00d82ff0b1609e40148047016a010414d94b3047a068c030805f185e479c0e2824481bb009c635804780360bf401485ca80870d1c31694808037006c1ba80468037006c00180430e5e1c9438e8319004e04f40b2802902e6478c04d80dd02fa093c0a8830103120d6c10b81d917950376001817301361cbc392871d12ce05443c7409b80264eaa046c7130766407c2bc901c808f006c17d8299053a0d3c02187290646009c09e827904c6059401494c50aee))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c00b801d0c060dec8db8082812b192c180409383462634425845706cd01fe2b881f9236d00d600b90cf0d7616149549071043236b47738e230c6a18dc31485fd0126067c2ed8c4b0d7a16448968035223a0f6450380e10536424c15d8162806b0e5c83882231dce014c8678e2107261284257849f091a3f5c01a8f6501c201fc817914722824e2c14b831f02e205bc2c0863d023e1e8415382a90852210c04a85e90f35024e31a8017219e1aec2c292a920e208646d68e230c6e0074314837b0c9640bc8a3858104621e943e18093095e03841694093802e433c35d8585255241c410c86350c6e388c00e837b0c96451c817858104621e84408853321c616d48a085cd0bfa36b47738053223a1ffc04983d91846030c89684cb01d5024e408911d007e0e5471185850c6a18dc00b801d0d020cec23585710b6a45040f98c2301260fc420b9138843309ac6d68ee6840315948db879108fd07ce11393b281e703cc50141e18942006c39787210c724f1c2e68017003a0bfc393872b016a12bc29e82f70922196a0eec74d2489076627c84ff168102f605e92b2839b4514773902f0d4644720e4c3e70835070e31e8666834703ac0d0c7f70fc5067e31b8585002e007419d85350b36176a068c2712915017631e811f0ef621545bf81430cce1cd41a64045a01e034482a90e700ba43b41348599008a3aec01883e7214a05f65308c1c80bb429487380d120aa403c02e90db0b0613ec0148eba80bb017438b817d21c216248739249080a3d1a0bec5891b624924088801d0c25017680790e701a2415486f805d214a09940be90db0e2e3aec07e83dd235505f61ea8ba481a3403c85280d121da05f486d90e707c2156a0ccc487053603b20bec199214a40f475d80f502f906660cc80451d750666068900f21da429453190df0f9e1e943e18273032b0b2c150876681a3034486d85890d0903460688f47081e439a068c29d0602034475d827d004503462c284a121b6439c80790a504e2160c07e83e329161034200805521d6438486f81c9002e0a6c0688766832715f413a87cf07be1a7a0c6c6bb243d058e1518af6808b058c0478dad201e09e48768045214a415442887ab050e32c486d817d895e3d1a0b1c01701810116022905502bb09e40114045a14a09cc2be859921ce30749ca83e121be011486d414d902e0752095c6c306a23112052c22d095e0292093c5892435041e0d1811507c60f540838707150504560ec91c281bf0574932404b8046012c10c82fb029a000c26981148097005c025801a818340f400d40ad8b02037a055c75905ae1614344856d0255022621a843b03f602aa036c4bd00d9011e1938319003608b42268ba7008e0a6c14e8089050208fc09384c9015a4ebc67c86190b7d02b619384c906320a0411f8d59174e11341918263003a02b451a86fb02c603044b1863326e212fc24784828183212c32380c11139058e17984910581049e3a682cf04021d54a448c7b00ce07149814089808e0a7414d801b174e113418c91e3296631ac13c806100be01944b181c505d6064c3398482808f006c5d385fd064e0c64131801d01120a040b184c90956011c30c80ad024e0fb4026819502fa065c23e81b882fb0c9c2648281026616bc25e84d7119a14f2023c239146a477c0238d59031a28ec50f8a3727b227ba0b1c281174e1134300832706321d3416782010eaa11040be861900320ffc17441278c020bfc17d82f3053e1cb4643824d2566092c29e880707a102b6661917b0265022600d8ba7089a17f41918327003a478c13c8089015a132411782e919421edc30c8101269237c429e81b9043e19cc25e842f0342339c0f940ad974e11343a682010c323284174408984f2478c00d8ba70c0208b41938263003a2ec431c874d099208bc04482f105fa0a641ba80ad19421edc08088070a7902b6264801d015a28d40808cc3024e07d40ee40ad80b62254423848b0a46213c26587a1102202341a58149232e0902046cfc1222a4484a3c90888113006c5d38327176218e43a684c9045e09e4226822d003a022417a848f093619cc0bc8c0b09da14f417580bb078628d442f408980360a7c5d38327176218e43a684c9045e09e48f1844d0bfa18041168263060202340f0848b208a0224015819902c602b414f4199a2fe2fb40e181010e1d058e0cc8163230d02b619f80ad033e07340938a35112a213c3d4877d047605248ce82419ec6102489b423b9f82504c88d422f8d4a4c92116c6030035086e11d8300842f019499242159dda016472c4213a94208ba108c50b1635083639e85f681cb121c072420b8222082600b81fd895e006a0fbc6d3003505b62c6801a80db01b40b641f3864e1f5a0f0c327099212a4a1184b50b61077625a84a90de61e320edc53309e608020ecc2931d2107562eb83d083a74514773912d14c640ba0e1cc8709ca13aa0d9c1b3041a28b20ddc207041106ce0c48a848347223c4448e7904ca3a2a05bd0d1016e43020cec74702e5066e79080f51d15063e44b8ca7081a326a0c4c211101d060e85d8ba5200d05ee35484ee82e70f4c31c41699ee2396413a8f1882cb07a43c6416383ea1ba209bd2e3200904d630183710dfe009a098c9fb0a0a27fa096c44104c1048e44d8123156d02ee05d8ae515d613fc57140ffa382) (ReplayFast.packedGroup 6 0x3dca0a6c57f023a18fc6404149940e111458e409f89323eea017c09f1f0200bc73f4141a74e0024446413f873607ca034c57300d104e60c481b2821b18040b640418f660102060c0f3189501a62b28068817308ac1484081810203240608209019102061ba808106ee2e62040cac50a162b140648017172a1cdc53e8207069e2d3c306838312f20d745bb880b0d8605fc0408887110a21f4432813f016a02e441e87d90a4a3b645c9949b171a14b4647815910a5030600b80c1053d032606491e7144a2d3c08680d317622e5c301800d173204e456292670e6a2e4c22d8de5036e20e403987d3050208e418c88148273479c064800d021a2ec451292671726116c0868b9723ce180c5cc8735019200345d8831906ea2d9453e85f724ce2e4a086c327019103ce006863881df1864075c0171469030614d80c10221039e0b6860681c7127c00d40cf801a4ad2061c5a3001a063204fc031007639aa046cfb107c23ef2043c62110ae07b421a83c3078e168c043917b011a027c2d785a319062e0c0af832502be4d04372815f0e661d441c78c370186057c18b80f30bee1092061c46108c9027e0ce81730e9a1322046c621086a021c04f85a30b5e1564140939b008d02160888a3880d7021400d806b018602340149247010a3f6c0888a50818702340148e6f1f0e033c2c49171001e021406180551f9a168c1e884c30ba9033e04680291cde1624042826304ce17647c740c3811a00a473792471e0e030c8d58f86818703dc7ed406b811a16248b88011248e3c1c0428cf30932131c7f085d5285616842e487ef018a1edc035408d811a40f473740b184c6008a046cfab011a12bc783408d9fc603d405a8073010a3f6c08883e70c5628e2042cfab011a098c0428e6f04d609dc7c78fe3015f16940c6408d815e3c1c2578fc7011a3f6a057c085015e02c4059c00d050102c60428e6f1f5603d400b8a0701623f8c31b86350d763f6c62583dd1f9902be057860101623f8c35d921a81630214737801703923f6a057c0851cde3eac314800d1fc63e1c0c987cf1f9a1e943e180f50329021681e8fc7002e0e940578fcd00ca0214a598f06815f3e1c7e380291fc618a47d58093807e15f4139823525a639a2046c08d081e3c1a046c08d1f0e3eac2c1803f012639bc07e80d104e2222c02a82331f1e3f343d287c30329024e01f8fab011a00a47f1827302fa165c2cc8fcd1f1e09e40cc408d87c60f8473780291fc502162078fda80ff10bc0e2865280d7102c7e940678932018600b800d186a011a02fd4b318d6017c03081c480b708e41528c7b00ce01ac0e240398c721864371400d8c6e18d400680b500b6126400b849d053a007401c837a801b016c24e86350c6e0214006877f01d501a63458806804b48bc8f481650721003600b801d0c6e0dec31a8637010a016c24d85850532024c2e684990ad616d4299800d19ce07040128263112a213c3d287c30f521df42e98017011900960fa8857002e007403492070d1636e400c82030db1003602d87010c6a021431b85330b6a174c24d85850532024c00b801d0b9a126401280af00fe4c5c09c8dad009a00340e385450f1901fe00e865100fe02ca057c5cd002e22542e9826300d2213c3d487a50efa1f0c046c3231b5a4aa48e880af01622e940cd830d011902c603c845700df01bc72a40af94fa115c0f380af1f82448443c911a815f05040a440258b0a0092049c08500b612642e985cd0b0a18d431b8017003a0ba42f78ce708d6024c012c701004a068c04ac50f09910096299864b0b6a1a2c53d880721fe1a1c0dc80110042039c98b800d004a151407140938c6e021431a8017003a17342c2805b09320ba42f7877f08d5021602d8499047a001c13180171b5a01d615283870716103c3b78d1d1b16314c6b3805300e901fe6d6804c80eb075c6b4405b80ea0084008805b0b9a161431a8017003a45c403f8a351b36039c0cb885701620a7c042818f000d021605793170042004400b801d001a0e341ba821e80ff005c00e86370c6a17342e9805b00ea00441bd86030b0a45c401a807f000e063c209808383c208f203fc64b0a66202400b801d09921a2c4038151017501d62c286350c6e005c00e837b00ea01fc007917102a2020a03fc8c1010612bc60540758c6e005c00e837b0c6a01d42579295012501d631b8017003a0dec2fe86350c06016c2e985cd0b0a098c03a809300fe02ec1fe8095006a01a451a83ed010901fe03f80c3099101d62fe85850c6a18dc00b801d091a45c400780750e461cac0a68095040219ac27840958bfa18d4301801701760ff401a8435146901d62c2917100564e6c246849f0bfa18d43018637002e0074101807f01760ff401a821501c228d4661809f22f601a440b8d39052a1af41a78095117e27ec5268a5313e229545118a370376060403a8735110e020436b810d080a047c3079028812b114c06788a31479024e404823d112e001a042c017003a054a041c1cf101101c6643807080b718d431b8547262a07a4260809301d646dc041803503da173400b829d0346215c04a80850e2e016a04ad4bb1449024e0418035098218dc2a381ef03d217342c28635002e0074075864b236e14cc29780ef012a128498a93030c6a005c04940eb8c6e005c00e837a810718dc2a381e9262a)) (q (ReplayFast.packedGroup 6 0x12340a5848d09423c0478b80a91eda127c7b78579207a395c13a816d0f9e1e9c42a80b682db303408e814a82d7128481e80a9091a10448a1902d1dca3f542be8275035e1f3c60687a900161dc401690cc805f00bc7c08d3d20210276028809d0c1d057e111930882970bc47a2413f8ad2111a054c5890b4645d402a800f09864e9202ac0550bb5007e2c4801f001a486c14292472952180c31b921f093212848b8848d0196168414f830100220d0405492cb02be461c0fa817a803f05b42ee8323003d02a695980a882631f3416d41258066345a087c45f27a9040e03b931481fb36ec51040db8a0a2cda05fc8c9025102de285865e815b17e407e8102807700ec38687a90efa1e844088549232e140c8ce40a7821e37b409885070a162952049c0170c5228b45128453219e084c81740498882097201cc017003a1212002c00523a900ce0028762805700143cc402583221352000c6b3002e0074300829d0c0612bc3a386bb048e00040f192450c2e00e49d780250056472c8ef814b00fe2c32015c6bb0d2e0c9c6d2807f029202da012c0250489000600b801d0c020a74257822d0e8e051c0f192450c2e4ebc0158025010200046ac9317079e516c09f8c7a8057005c00e86010e8e024431d81e3275e051c922829d095e1a5c3bb802b01de00cc024914701b640ba024c407227a036c8134033a23a448480d911f0dc209cc056402b828e005c26293152606520c0408c6b1ab1001601980050056161c2d186af0baa00343734033817e029c015839f024a00cc0498048824b0bfc01540a7817e0e8c01580a7009100160028330814f00141988125005601941b5942105fe09e401983b106da356c6a98286812735cc43f400580560014024c48f0689001609280050092163c0154005800a0e9a02ac00d0ba9001600287e70eae0152002c02b0a5a14a429580a71ab6024c238846f000a00242a6855307520f041ec87f90f5605ac61282f9187d05ae019802b00460be413184b11a09029e40987c700ab029c02a8029073d015602a83a2824b00ac24d80bf074a05f205fc02b093e0e9a016c02d017d024e3248125279500ae19a80930b1a45c4015836b0b0246843d0881119ea12341a24093812605ac0bec35f0726104c1d3416b803617f41d88093066a0d7c1d3840906b205f427184df068a33d440c87ab03020e7c006816a830332c41b5417d802e00742948527190e0fdc1fe925d0c3200440108197048e03043a6874f149a019c0c34093812607f2053c3d70771024e049874d095e0e9c14d81b5002e0cd42fe836b007e20fc3d087f107e60d649d780a719f218649378df901e605f2049c3b1095e0e9c14d81b5002e18a419a8527053a0dac01f883f0f421fc41f98359275e186492e8181001a4ad41cf808101260f9419883a300ca020a0c0c017030206265168187962a0b0c5aa4181a75e186467c80a70bfa005c95a940302fb05ac94a841480ab14b4295805507b20eea0bacbb101e505b6014820a80bf19a42bc858120723c6c7c286c9206d0006000805e82d700040cf4089800202220b1c00103a9011e000804682bf00040ed413f80020712097c001025d044e00087ee820b00040ef40eb80021a4206bc0010bad03460008680819f000432240cb800214d205ac0010a6502be000833a81570dd40f2404b86de032c011804b0f29013e075804e813f09ec057408d848e486a042c57d092d020ea59829e80ff098c0118b8280e71864959844880bb18ac042400780ba399481e8fb1000e3eec2068fb6800f3dec003805d00523992003cf9d1f7a001c3158fb6800f3ef402e8e65207a3ec47ce80931f66001c0008f9d00ba399481e8fbd04e63ec401f8fb7011a10040be8fb50b2217bc9d7931700fd017602e809f00ba12bc77c84111f6d01767ce805d04e23dea02ecfb100ba01cc03ac017003501ce14d8f7b0b0601cc7ce8fb707c6100420680fd11163ed47dd80d1140e3e242f793af094e015492e8fb3010234dc0d3842d020a0ca4067816b015501767d880079df2103c7db4001800207fc0f78007095e044a003c3850e5e001c39080f30002127c0134007870a0e2c003805d02be05b461a405d80461fa2003c0071b32127c00040078002001c2468d8e800f0a9467f805d1b2a09a40038cc5007608d43d4877d0f422044000863d0a9218448ce85030932364202eccff000e33142c0803b054a16cc03a870d0f421e9c3d6881110aa020c6ba93ad1b1e18f408f8549038611cc9d3873500ba12040f8408399fe001c66280750e1a1e9c42a87a90efa1e8440881170f5a0a949e48c3900a616cc2c0803b1822047431f91a90106363c2a4813f0c224e8c8ce81c3274e1cd40c3805d040e058c06b8c0e81071234000407580021c5c20f40078942000600d80010b6630d2000c007070e0e2c000808300ea32b42048e111ace0a7a041c16d003501d605a808280030bec000823d000e103c152823900360034011811500e905b600693c680030bec15280071b2a34b414387a710aa1ea43be87a10f5a21341328c6519de05b460c82fd1c8e046c14c8d71012e0a8c20c82890012015c00085510aaa178c2f28c0d040e090c33b81750cd105b60418cac81eb014c11240bf81ea02fa0b2c165036206bc7a641658e3e441a0b1ca0110ee49f20acc1b1035a) (q (ReplayFast.packedGroup 6 0x27c08a400b8f521fb432e9005001601142c080031d5e00c43d388550f521df43d08811219a18f425084991f4a0efc867400b80063abc868886b10fe42dc250800a800702c401490d1000612340588021093e002e0058499219d00860118029094243441318003a16e16cc0108fa510c20f9412780330006434a019d0b700423e942bd82f505fa401485090ad023a30340d8849b219d008685b88610b66300c1278075042d000e757815d0b66412c03f8599000642dc01e857f200a08d43d1875b0b8a18a400d400380a616cc03f904b216e00f475780650afe197434b9005004608d401f8ba50f421ea43d38003215a16f408b877d10aa05348508037035a3ceca59810b0066008403680ce806f42b409d9413181a433408c83570cb212d497284c90f621224245926f084e079401b8aee807f42dc01f82350f521df402b882d05e2428202bc057053a224202bd0b70d3600fc11a87a710aa1e8408b83951b1213dc17890a1023a18fc32f91a905ba3184182817f040e0494443899100ae0892029c0f11d5d01162c2804480a32a0c2fa404580521aec02880451505014601490b70d7640145d2826324360452022c5a300a900ee2c28054806711b4084812e805f47b4065401581960152008c011002a013c0df8017005a2e342228a24805b115ca5d40158022126424680050c324c3421d81f5002a0fd48db802b03ea13c439181fb002e0074002855f144100560088005198618640d040118022005406e4011802a013c00284b90e5212bc01684af091a12640028015009e523c25c87250c3a04f406c84f107fa0044960402da86a288200ac499000a06fc01693830e3a12e400a8b9508862e32016c1bf180a115c22a8a2e8057113427684f103ea46fc3c8401588aa10fc5cf400ba19a434c802803b1f490026773808b2289001e0ec80db167500162578499015212842c6903d22e2003c0028007002a0a64004800b01da00bc3a6874f005a00aa017c263090e3a02016c017026604fa015c0e11c9a179c04940098b1a45c40078005002a002405491af0152359431c40078b1a45c40078005000e005637c86f102c603ac25d81130c3227e2003c58d22e2003c0548007001205cc2c69171001e001c00480150152128424f84c100561594048402b879e14f430c80b500d2302c05d40098b92181c1e884bb01a1001e2c69171001e001414c80ed000e40f42468009001717241e884c10986096a004c719002e1d343a780a7026e00242088f0a8013115c0404007893e1284003806b000a00242c69171207a3934054800b05321b1408f839b005601640d7802f046a1e843d48771005a421407a9050805b00b42088097212d00be83d90d72136014c0eb402b8d8a39747ba8f431e663cac02982a30109002e0d391df09560a6492e823f0ec20c0c0988044800f0014004858d0152001c01d826300fe0a640c540078942001c054903d000a002c77e84031dfd002e7828e4b0b1a45c400885ef07f610b477f83e7053202b477b805d24ba4ad40404007800a00242c6917100221284003800b0bde0ff4265802b08223e92015ccb108221e844088c2305e23eb2005c009000a001c24f858d22e2016431e84a108163e8c65887a10f521eb4408877105323e5404b8a19005a3e2c28081a7095611ba003c0a9094210447ec4005801216348b88011094240f472680a9091a127c002800b000e00ac2c087b90dc234f443485490f560ed472582751e0900ae0358159023e05143bd87a7271600ac0ab823709961edc89f402b9cba09d47ba4007893e1284054903d00121234002800b000e047c0158f4f22163b1c0d7857d04ea3032015c0a90076098c5ac88bd22cd002e015800b115100ae78e84112065002e726800b1f0a3bd42bc8411005d002e69e85791e3610448184005873616348b880111c9a08540028f1920263e0c81d90391992047c31e85790ef220448cb8473099612ac3db81a720523fbc04c83ef02bd001672683ad000a001c4589109220e047c38685490c7a16043d087a7274e204442a919708e6070c36093790d3647dc40e4005800a01ac8a88f73023e03ea002ce4d075a1604002811f005630543bd8f710f4e1f3a002c63d1c9a3c0c7ef83b504ea19dc3d387a50a921a6c34c87e10f861b6c0028353065a0a7c2f8937d052a18a47d380a105420b42002c5490dba1b6c78183b50f4a1f0c3d08811109a33a42c081ab034a0d4419b8faf0066002c09080511f320a2c8fe85e3054200143b082ab1e4d01469be8629040a028416940339e06160431e847508e6132c25587b7034e3f447938053085100ae31e839b023e46746648baf028605940d48ca502d205bc3e787a110224bec8cb847309964de43db88231ebe027401540098b1a45c481e80a90942123424f8009229a40d48a582151fba15e4019805f220900ce24680091ed612847ee849f229a40d481e858d22e20854054914b0f9e1ea43be811b0f4e21543b582750af238cc8a080f707ce050499b888b02e205bc02890770066069c8ef8835098202dc03d8b9316d628da05bd0350cbe0bc4874405f9ed63054005822101ee4502004d03d01521284246849f02d63dbc7808f171eda395c2bc87cf04ea1ea43d387a30efa21543ad8f6307ce02dc7a586e10362017c60685530012171c22e948a816f) (ReplayFast.packedGroup 5 0xde300848722ce062c0d3862f051e02e455082e30ce60142019c07f00661fd43a380be8067008c435807f090e005c18d80370e3a1d340199411034100de01e807f062e008c2438601089a18e40248037001e45c401a808100820a74174403d86360c5c03f8487004618042fe8603089a005c00e834f007a1d349378091009203fc0079171006a020402282ed05360ba2022c019069e005c69c884b00b64c0a01ec86b00665044038403b8e9a00f201acd590046006c00b804680170034005803b0d76011402787c10c060dd427e941102aa02ec01a4045801600ec00680252631002e00b801d001a1aec52080530b0a18dc005851303da0112029c6bb001a008c0278637004a00c40058115000e00d40aa9371299a0caa01dc2f10075011630c80c1006202bc0448cc3099213a40dc403b801a0da401d80450d7606141954045801a121c029403b86d2013c35d800d002e000c0c480810272180c19585950a8220e440f802500462bcc08a805d008500c62d0803a804b161431a808c800f00c40528031008a155c018804509ee00940034045808a141458a804509fe00c4589815101550116022803109ee015c263804314e2284c2608b27166a037c3c288752606016202bc03109ee001c0c884d51635011616c80318062048c27b804500ad01662118b44808b00c40919095042200c60188059162a016402286c680bb1d74534405980b2140402f867d00b9017e84a8b1280bb0ddc062405980622ac427b8057a62a2a9a018c5070c06015c0188aa680af2acc22c8aa913ea2acc52c8079011e015c26185c10bba3ba202bc73f13ea2964107810f1076216c3188aa5155a2d7405e8aaa80a7003403940518aba01a2025d27100f9010e01f8b3f212a2c6201fc0511686116401f8ab500862d1c025812b1615014601f8ab500962c2c0bf8043168e0d4439c801703962842025c051009629bc57d8043168e1ce401f853702ee284403180d308b6218c183405180622c62025d2bd1631010e58c804b1422010c3018b43007e2ad495e80a280974ce458c4043961614dc3018b4316324ce41aa8a11007e2ad406a850715f6190c41a8825062e011459c92031dc60fa4597804326310116365851502c100fe0528b471632012c508831714de2c1c0ad8229164900f60278002806f186c30b861904ae44ca019c0dd198628d2018c3230043005c01181fd0221000e01086bb0006002e2d1803a8007000c005848d00a100860058003091a17ea005c0030016434c24f85fb0016434c24f80448017000c0059005004212847d2870d04c621ac08a86bb024d008600580030bf6000c80290b70962)))) (q (q (ReplayFast.packedGroup 4 0x5402a802f01f2177c04a40138656004c9e181bd02ce054a00cc32b0c064c0c95c930d03d207ac0f680ff069203a48c3801f048a03243ba81071611004e459832a801703840e9400980160024071400b80120084005810d0036009c09a917107561d14009831700ee086a005c0090042006c07384af004e17c435f4009800e002c8fc40078c022e9c2268017003a00b4022871d0c32185c01c800701d60064004832b0002041433294a7053d002600b940306d231ec14f4007805a011430d8033004600dc0778003000e0024535808115fe2c841928369041a00fa01bc02d212a131c195402d804600dc01686390e9a00f4019886b2566013a01ec037005a18e43a683170046005c09f8007161a002601a8499001100b618b80370046005c30c861b006600f401a8499000e00b4004403d829202040014037802e007401b8041007a14f2020c03700fe0c6c021801901da0c5c1d6844d002e035c3a6813f000629a40c492df106a200c264810115e9006600c80050081006630085fd008a186430d80391aca520c00c829505ce5092022c1470251010614d8299004600dc03f8601174e005c00e8317008214f401c80910e9a04fc001804505e60b8416f804d03a22814267806f14d201e4040404582f2209c04380e48083159401ed3171209) (ReplayFast.packedGroup 3 0x2e0048007001640f4030400b801e001c004800d089a0c64140800b0e9a0774096400f80120434003800f22e20182005c0070012002c00280608017002c0048007001a12bc01a8323064e180c1318067002202ec9a4802a802307340c1804f25660202005c0090c06001c006806100ce1234008802b0176002a001c04f02ea000a004c0e303ee009c19180078042002400380130206009a009c0e3000f0024003821d06d24b5a003c007002600243a680c3004a1aec018860305320a7417e8bf9065606f4418801503d64ae2009c0090e9a008400e80070b0a030c01286bb0052180c2fe832b0032126c00980158b0a)) (q (ReplayFast.packedGroup 2 0x4e0038009001a005c00780c70265000e00880010012002c003871d0896000a008c327000d0006007829b24ba002c066800900020a7400b8007001a49bc30c801d174e004405984c907da18cc40287670f7d004600e809b0992020c1e28196801f0024003800b001e053c0338c0a801f002400392c100c1) (q (ReplayFast.packedGroup 1 0x425783ab0932001422580fc8007002430d800b000e003c1ba815100ce0a6c066804a80030004004800b2806001c0068013000600d407980810075) (ReplayFast.packedGroup 0 0x24086800b000e00345d380110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31240 : (runProg 6 (evenMask 217) (s31240,get4 s31240 0) p31240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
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
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R (R Z7205 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4769,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1925 38),Z5870,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6591,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z164,Z3875,(R (R Z7404 u88 88) u104 104),Z164⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5006 u32 32) u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2116 106),(R Z6046 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3024 63),(R Z6760 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z374,Z4168,(R Z7714 u104 104),Z374⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5241,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u38 Z2357 38),(R (R Z6179 u82 82) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u118 Z3223 118),Z6895,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4530 u32 32),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5661 u32 32),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6366 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R (R Z7046 u82 82) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R (R Z7258 u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4838 u32 32),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z5956,Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6637 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3982,(R (R Z7494 u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1129,(R Z5054 u76 76),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6078,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6790,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4238,(R Z7753 u104 104),(R u1 Z421 1)⟩,⟨(R u92 Z1429 92),(R Z5273 u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u106 Z2393 106),(R (R Z6208 u82 82) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3252 127),Z6922,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R Z4558 u100 100),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6411,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z7086 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7303,(R u65 Z62 65)⟩,⟨Z938,Z4879,Z938,Z938⟩,⟨(R u38 Z2032 38),Z5987,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2926 49),Z6691,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z275,Z4036,(R (R Z7532 u88 88) u104 104),Z275⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6110,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6832 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4358,(R Z7819 u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨Z1491,Z5309,Z1491,Z1491⟩,⟨(R Z2479 u44 44),Z6254,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3291 127),(R Z6956 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨Z1791,(R Z5752 u32 32),Z1791,Z1791⟩,⟨Z2666,Z6531,Z2666,Z2666⟩,⟨Z3546,(R Z7130 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R Z7355 u104 104),(R u65 Z116 65)⟩,⟨Z969,(R Z4917 u76 76),Z969,Z969⟩,⟨Z2048,Z6014,Z2048,Z2048⟩,⟨Z2976,Z6733,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),Z7611,(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z5179,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2327,(R Z6143 u104 104),Z2327,Z2327⟩,⟨Z3196,Z6860,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1533 90),Z5506,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2529 113),(R Z6295 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z7013,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4720,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1830,Z5824,Z1830,Z1830⟩,⟨Z2700,Z6558,Z2700,Z2700⟩,⟨Z3602,Z7169,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R Z7212 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4776,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),Z5883,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2806,(R Z6603 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3880,(R Z7446 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R (R Z5010 u32 32) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6768,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z380,Z4180,Z7729,Z380⟩,⟨(R Z1364 u28 28),(R Z5247 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2364,(R Z6190 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z6901 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4538 u32 32),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5669 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7057,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7268 u82 82),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4853 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R Z5962 u82 82),Z2001,Z2001⟩,⟨Z2859,(R Z6643 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z4000,(R Z7513 u88 88),(R u65 Z232 65)⟩,⟨Z1136,(R Z5063 u100 100),Z1136,Z1136⟩,⟨(R u106 Z2187 106),Z6087,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3105 108),(R Z6796 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,Z7772,(R u65 Z437 65)⟩,⟨(R u92 Z1438 92),Z5287,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6218 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6929,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z683,(R Z4574 u100 100),Z683,Z683⟩,⟨(R Z1736 u42 42),(R Z5740 u32 32),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2633 113),Z6420,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z7092 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7312 u88 88),(R u65 Z68 65)⟩,⟨Z948,Z4889,Z948,Z948⟩,⟨Z2036,Z5994,Z2036,Z2036⟩,⟨(R u49 Z2932 49),Z6707,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z285 86),Z4048,(R Z7542 u88 88),(R u86 Z285 86)⟩,⟨Z1201,(R Z5143 u32 32),Z1201,Z1201⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6118,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3152 127),Z6839,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4368,(R Z7831 u104 104),(R u90 Z491 90)⟩,⟨Z1496,(R Z5432 u32 32),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6262,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),(R Z6985 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨Z1811,(R Z5765 u100 100),Z1811,Z1811⟩,⟨Z2671,Z6538,Z2671,Z2671⟩,⟨Z3557,(R Z7138 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R Z7370 u104 104),(R u65 Z127 65)⟩,⟨Z974,(R (R Z4926 u32 32) u76 76),Z974,Z974⟩,⟨Z2083,Z6025,Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),Z6740,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4112 u76 76),Z7619,(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),Z5188,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2338,Z6153,Z2338,Z2338⟩,⟨(R Z3201 u54 54),(R Z6866 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4472 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5602 u32 32),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2533 113),(R Z6322 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7021 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z4733 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨(R Z2724 u54 54),Z6567,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3633,(R Z7178 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R Z7241 u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4782,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1939 38),(R Z5899 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2821 63),Z6618,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3885,Z7464,(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R (R Z5018 u76 76) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6067,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6772 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4196,Z7738,(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 Z1375 92),(R Z5262 u32 32),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2377,(R Z6198 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z6908 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4543 u32 32),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),(R (R Z5712 u32 32) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,(R Z6386 u88 88),Z2594,Z2594⟩,⟨Z3456,Z7072,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,(R (R Z7275 u82 82) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4857 u32 32),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2019,Z5967,Z2019,Z2019⟩,⟨(R Z2883 u54 54),(R Z6652 u104 104),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4010 u100 100),(R Z7519 u88 88),(R u65 Z239 65)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨(R Z2212 u44 44),Z6092,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u92 Z3112 92),(R Z6802 u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R Z7781 u104 104),(R u65 Z447 65)⟩,⟨Z1453,Z5299,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6943,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,(R Z4588 u100 100),Z690,Z690⟩,⟨Z1772,(R Z5744 u32 32),Z1772,Z1772⟩,⟨Z2645,Z6446,Z2645,Z2645⟩,⟨Z3501,Z7118,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R Z7319 u88 88),(R u1 Z89 1)⟩,⟨Z960,Z4898,Z960,Z960⟩,⟨Z2040,Z6000,Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6720,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R Z4064 u76 76),(R (R Z7549 u88 88) u104 104),Z300⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5147 u32 32),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2304,Z6130,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6847,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4432 u100 100),Z7850,(R u106 (R u90 Z504 90) 106)⟩,⟨Z1510,(R Z5456 u32 32),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6272,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),Z6993,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z720,Z4700,Z720,Z720⟩,⟨(R Z1815 u100 100),(R Z5775 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,(R Z6543 u104 104),Z2684,Z2684⟩,⟨Z3572,Z7148,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7379 u104 104),Z139⟩,⟨Z982,(R Z4936 u76 76),Z982,Z982⟩,⟨(R Z2105 u42 42),Z6030,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u90 Z2998 90),(R Z6748 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z356,Z4130,Z7689,Z356⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5209,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2344,Z6159,Z2344,Z2344⟩,⟨(R u118 Z3212 118),Z6880,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z576,Z4500,Z576,Z576⟩,⟨(R u86 Z1541 86),(R Z5606 u32 32),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),Z6338,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z7031,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R Z4747 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1880 38),Z5853,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6574 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3642,(R Z7185 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R Z7249 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z4803 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5943,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3930 u32 32),Z7483,(R u1 Z201 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5047 u76 76),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6073 u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3073,(R Z6779 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z406,(R Z4212 u32 32),Z7745,Z406⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5266 u32 32),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2384,(R Z6203 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z6913 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4549 u32 32),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5716 u32 32) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6398 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,Z7078,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7287 u82 82),(R u1 Z42 1)⟩,⟨Z917,(R Z4865 u100 100),Z917,Z917⟩,⟨(R Z2027 u104 104),(R Z5974 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6662,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u38 Z256 38),Z4028,(R Z7525 u88 88),(R u38 Z256 38)⟩,⟨(R Z1176 u88 88),(R Z5091 u32 32),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2219 108),(R Z6103 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6815,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z455,(R Z4332 u100 100),(R Z7799 u104 104),Z455⟩,⟨Z1468,Z5305,Z1468,Z1468⟩,⟨(R Z2475 u44 44),(R Z6238 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6951 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨Z1786,(R Z5748 u32 32),Z1786,Z1786⟩,⟨Z2657,Z6500,Z2657,Z2657⟩,⟨Z3521,Z7122,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R Z7346 u104 104),(R u1 Z101 1)⟩,⟨Z964,(R Z4904 u76 76),Z964,Z964⟩,⟨(R u38 Z2044 38),Z6006,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2958 113),Z6727,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4080 u32 32) u76 76),(R Z7590 u104 104),(R u15 Z317 15)⟩,⟨Z1248,(R Z5153 u100 100),Z1248,Z1248⟩,⟨Z2316,Z6136,Z2316,Z2316⟩,⟨Z3175,Z6853,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),Z4454,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1527 90),(R Z5462 u32 32),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2525 113),Z6290,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7001,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),Z4712,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,(R Z5785 u100 100),Z1822,Z1822⟩,⟨(R Z2696 u100 100),Z6548,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3589,(R Z7155 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z7392,Z159⟩,⟨(R u92 Z1004 92),(R (R Z4992 u76 76) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u106 Z2110 106),(R Z6035 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6754 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z369,(R Z4146 u32 32),(R Z7698 u104 104),Z369⟩,⟨(R u90 Z1324 90),Z5218,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2350 38),(R Z6170 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u118 Z3218 118),Z6890,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4515 u32 32) u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u90 Z1545 90),(R Z5655 u32 32),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2543 49),(R Z6358 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7039 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),Z4762,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z5863,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,(R (R Z7195 u82 82) u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7207 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4771,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1926 38),Z5871,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6599,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z173,Z3876,(R Z7407 u88 88),Z173⟩,⟨Z1023,(R (R Z5007 u32 32) u76 76),Z1023,Z1023⟩,⟨(R u106 Z2119 106),(R Z6047 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3025 63),(R Z6761 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,Z4172,(R Z7715 u104 104),Z375⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨Z2358,(R Z6182 u82 82),Z2358,Z2358⟩,⟨Z3226,Z6897,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z631 15),(R Z4532 u32 32),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5662 u32 32),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6368 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z7049 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7261 u82 82),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4845,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6638 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3984,(R Z7498 u88 88),(R u65 Z225 65)⟩,⟨Z1130,(R Z5056 u76 76),Z1130,Z1130⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6079,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6792,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4240,Z7763,(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5274 u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2398 u102 102),(R Z6210 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z6924,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,(R Z4560 u100 100),Z677,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5731 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6414,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z7087 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R Z7307 u88 88),(R u65 Z63 65)⟩,⟨Z939,Z4880,Z939,Z939⟩,⟨(R u38 Z2033 38),Z5990,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2927 49),Z6692,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z276 86),Z4038,(R Z7535 u88 88),(R u86 Z276 86)⟩,⟨Z1188,(R Z5127 u32 32),Z1188,Z1188⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6112,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3128 63),Z6835,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4362,(R Z7820 u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨Z1492,Z5310,Z1492,Z1492⟩,⟨(R u108 Z2492 108),Z6255,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3293 127),(R Z6958 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,Z4676,Z708,Z708⟩,⟨Z1808,(R Z5762 u100 100),Z1808,Z1808⟩,⟨Z2667,Z6534,Z2667,Z2667⟩,⟨Z3547,Z7131,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,Z7359,(R u65 Z117 65)⟩,⟨Z970,(R Z4919 u76 76),Z970,Z970⟩,⟨Z2049,Z6015,Z2049,Z2049⟩,⟨(R Z2987 u26 26),(R Z6734 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4104 u76 76),(R Z7614 u104 104),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),Z5183,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2329,(R Z6144 u104 104),Z2329,Z2329⟩,⟨(R Z3198 u54 54),Z6862,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4469 u32 32),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),(R Z5587 u32 32),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6310,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z7016 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z736 15),Z4724,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1831,Z5825,Z1831,Z1831⟩,⟨(R u49 Z2713 49),Z6559,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3613,Z7171,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R (R Z7214 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4779,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),(R Z5887 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),(R Z6604 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z190 u100 100),Z3881,Z7450,(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),(R (R Z5011 u32 32) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6063,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3056 127),Z6769,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,Z4184,Z7731,Z390⟩,⟨(R Z1366 u28 28),Z5256,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u38 Z2368 38),(R Z6194 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3236 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4540 u32 32),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5694,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6374 u88 88) u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3452,Z7060,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7269 u82 82),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4854 u32 32),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R Z5963 u82 82),Z2002,Z2002⟩,⟨Z2878,(R Z6644 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),Z4004,(R Z7514 u88 88),(R u65 Z233 65)⟩,⟨Z1141,Z5065,Z1141,Z1141⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6797 u88 88),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R Z7776 u104 104),(R u65 Z440 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5288,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6931,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z685,(R Z4576 u100 100),Z685,Z685⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5741 u32 32),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),(R Z6422 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7094 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R (R Z7313 u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z949,Z4890,Z949,Z949⟩,⟨Z2037,Z5995,Z2037,Z2037⟩,⟨(R u113 Z2940 113),Z6713,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4052 u76 76),(R Z7543 u88 88),(R u86 Z287 86)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5144 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6841 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4424,Z7837,(R u106 Z492 106)⟩,⟨Z1497,(R Z5443 u32 32),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6266 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),Z6986,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z717,Z4692,Z717,Z717⟩,⟨(R Z1812 u100 100),(R Z5766 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,Z6539,Z2678,Z2678⟩,⟨Z3559,Z7139,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7373,(R u65 Z128 65)⟩,⟨Z976,(R (R Z4927 u76 76) u100 100),Z976,Z976⟩,⟨Z2095,Z6026,Z2095,Z2095⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6741 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4116 u76 76),Z7629,(R u79 Z344 79)⟩,⟨Z1277,Z5189,Z1277,Z1277⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨(R Z3203 u54 54),(R Z6868 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z4484,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),(R Z5603 u32 32),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),(R Z6323 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7023,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z4734 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),Z5833,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6568,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3637,(R Z7180 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R Z7244 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4783,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),Z5915,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2826 63),Z6619,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3886,(R Z7470 u104 104),Z194⟩,⟨(R u86 Z1057 86),(R (R Z5020 u76 76) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2167 106),Z6068,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3063 127),Z6775,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4204,Z7740,(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 Z1376 92),(R Z5263 u32 32),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2378,(R Z6199 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R Z6909 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4544 u32 32),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R (R Z5713 u32 32) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2595 49),(R Z6387 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,Z7073,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R (R Z7277 u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R Z4858 u32 32),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2022,Z5968,Z2022,Z2022⟩,⟨Z2884,Z6657,Z2884,Z2884⟩⟩,⟨⟨Z244,(R Z4012 u100 100),(R Z7522 u88 88),Z244⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨(R Z2214 u44 44),Z6098,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z6803 u88 88),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4324,Z7791,(R u65 Z449 65)⟩,⟨Z1454,Z5300,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1773,(R Z5745 u32 32),Z1773,Z1773⟩,⟨Z2647,Z6447,Z2647,Z2647⟩,⟨Z3505,Z7119,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3806,Z7328,(R u1 Z91 1)⟩,⟨Z961,Z4899,Z961,Z961⟩,⟨(R u38 Z2041 38),(R Z6002 u104 104),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2953 113),Z6721,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4072 u76 76),(R (R Z7551 u88 88) u104 104),(R u15 Z308 15)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5149 u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2312,Z6131,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6848,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4440,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5458 u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2515 49),Z6278,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3316,(R Z6994 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z721,Z4704,Z721,Z721⟩,⟨Z1817,(R Z5778 u100 100),Z1817,Z1817⟩,⟨Z2691,(R Z6544 u104 104),Z2691,Z2691⟩,⟨Z3575,Z7151,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7380 u104 104),Z141⟩,⟨Z983,(R (R Z4955 u32 32) u76 76),Z983,Z983⟩,⟨(R Z2107 u42 42),Z6031,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6749 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z359,Z4132,(R Z7690 u104 104),Z359⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5210,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2345,Z6166,Z2345,Z2345⟩,⟨Z3213,Z6882,Z3213,Z3213⟩⟩,⟨⟨(R Z586 u28 28),Z4508,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1542,(R Z5607 u32 32),Z1542,Z1542⟩,⟨(R u113 Z2538 113),Z6347,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7033,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),(R Z4749 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5854,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R Z6575 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R (R Z7188 u82 82) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R (R Z7250 u82 82) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4811,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,Z5951,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6630 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3942,Z7487,(R u1 Z206 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5050 u76 76),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6074 u104 104),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3082,Z6783,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),Z4224,(R Z7748 u104 104),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5267 u32 32),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u106 Z2386 106),(R Z6204 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3249 127),(R Z6914 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4550 u32 32),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5727 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),(R Z6399 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3464,Z7079,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7289 u82 82),(R u1 Z43 1)⟩,⟨Z922,(R Z4866 u100 100),Z922,Z922⟩,⟨(R Z2028 u104 104),(R Z5975 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6663,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z260 38),Z4032,(R Z7527 u88 88),(R u38 Z260 38)⟩,⟨(R Z1177 u88 88),(R Z5116 u32 32),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6104 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6817,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z459,Z4352,(R Z7800 u104 104),Z459⟩,⟨Z1470,Z5306,Z1470,Z1470⟩,⟨(R Z2476 u44 44),Z6242,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,Z4638,Z695,Z695⟩,⟨Z1787,(R Z5749 u32 32),Z1787,Z1787⟩,⟨Z2661,Z6510,Z2661,Z2661⟩,⟨Z3522,Z7124,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,Z7349,(R u1 Z102 1)⟩,⟨Z965,(R (R Z4910 u32 32) u76 76),Z965,Z965⟩,⟨(R u38 Z2045 38),Z6007,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2961,Z6728,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4084 u76 76) u100 100),Z7596,(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5154 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z6138,Z2318,Z2318⟩,⟨Z3177,Z6855,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4456,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1528 86),(R Z5463 u32 32),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2526 113),Z6291,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7002 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),Z4714,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1824,(R Z5786 u100 100),Z1824,Z1824⟩,⟨(R Z2697 u100 100),Z6554,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3591,(R Z7157 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z7396,Z160⟩,⟨(R u92 Z1005 92),(R Z5000 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u106 Z2112 106),Z6038,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),(R Z6755 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z370,(R Z4148 u32 32),Z7702,Z370⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5220,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2351,(R Z6172 u82 82),Z2351,Z2351⟩,⟨Z3219,Z6891,Z3219,Z3219⟩⟩,⟨⟨Z618,(R (R Z4516 u32 32) u100 100),Z618,Z618⟩,⟨(R u86 Z1546 86),(R Z5658 u32 32),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2544 49),(R Z6362 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7042 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),Z4764,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z5864,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6586,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R Z7198 u82 82),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u1 Z5 1)⟩,⟨Z758,(R Z4773 u32 32),Z758,Z758⟩,⟨(R u38 Z1928 38),Z5875,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6600,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z179,Z3878,(R Z7410 u88 88),Z179⟩,⟨(R Z1044 u22 22),(R (R Z5008 u32 32) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,Z6050,Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z6763 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,Z4174,Z7719,Z377⟩,⟨Z1355,Z5244,Z1355,Z1355⟩,⟨(R u38 Z2362 38),(R Z6183 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3233 63),Z6898,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4534 u32 32),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5664 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6370 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3437,(R Z7050 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7262 u82 82),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4849 u32 32) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1998,Z5959,Z1998,Z1998⟩,⟨(R u127 Z2852 127),(R Z6639 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,(R Z7500 u88 88),(R u65 Z226 65)⟩,⟨Z1132,Z5058,Z1132,Z1132⟩,⟨(R u106 Z2179 106),Z6085,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6793 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4242,Z7767,(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5275 u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2401,(R Z6211 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z6925 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z679,(R Z4568 u100 100),Z679,Z679⟩,⟨Z1712,(R Z5738 u32 32),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6416,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R (R Z7088 u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7309 u88 88),(R u65 Z65 65)⟩,⟨Z940,Z4881,Z940,Z940⟩,⟨(R u38 Z2034 38),Z5991,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2929 49),Z6699,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4040,(R Z7536 u88 88),(R u86 Z281 86)⟩,⟨Z1189,(R (R Z5138 u32 32) u100 100),Z1189,Z1189⟩,⟨(R u108 Z2274 108),(R Z6114 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),Z6836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4364,(R Z7827 u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1494,Z5311,Z1494,Z1494⟩,⟨(R u108 Z2493 108),Z6256,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3294 127),Z6965,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z712,Z4678,Z712,Z712⟩,⟨Z1809,(R Z5763 u100 100),Z1809,Z1809⟩,⟨Z2669,Z6535,Z2669,Z2669⟩,⟨Z3553,Z7133,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R Z7363 u104 104),(R u65 Z118 65)⟩,⟨Z971,(R Z4920 u76 76),Z971,Z971⟩,⟨Z2050,Z6018,Z2050,Z2050⟩,⟨(R (R Z2988 u26 26) u42 42),Z6737,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4106 u76 76),(R Z7615 u104 104),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z5186,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨(R Z3199 u54 54),(R Z6863 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4470 u32 32),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R (R Z5598 u32 32) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6316,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,(R Z7018 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z737 15),Z4728,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨(R u49 Z2718 49),Z6560,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3620,(R (R Z7174 u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7220 u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4780,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1935 38),Z5890,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3882,Z7457,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),(R (R Z5013 u76 76) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6064,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3057 127),Z6770,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4188,(R Z7734 u104 104),(R Z400 u88 88)⟩,⟨(R u92 Z1369 92),(R (R Z5258 u32 32) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2371 u42 42),(R Z6195 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3237 63),(R Z6906 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4541 u32 32),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u92 Z1644 92),(R (R Z5709 u32 32) u100 100),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6375 u88 88) u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3454,Z7064,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7272 u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4855 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R Z5964 u82 82),Z2015,Z2015⟩,⟨(R Z2880 u54 54),(R Z6650 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4006 u32 32),(R (R Z7515 u88 88) u104 104),(R u65 Z237 65)⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨Z2203,Z6090,Z2203,Z2203⟩,⟨(R u92 Z3110 92),(R Z6798 u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7778 u104 104),(R u65 Z441 65)⟩,⟨Z1447,Z5289,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6932 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4580 u100 100),Z688,Z688⟩,⟨Z1765,(R Z5742 u32 32),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6426,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7100 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3794,(R Z7316 u88 88),(R Z87 u82 82)⟩,⟨Z950,Z4894,Z950,Z950⟩,⟨Z2038,Z5996,Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R Z6714 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4056 u76 76),(R (R Z7546 u88 88) u104 104),(R u86 Z290 86)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5145 u32 32),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2300,Z6125,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6844,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4426 u32 32),Z7839,(R u106 (R u90 Z495 90) 106)⟩,⟨Z1499,Z5446,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6267 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),Z6989,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z718,Z4694,Z718,Z718⟩,⟨(R Z1813 u100 100),(R Z5767 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z6540,Z2680,Z2680⟩,⟨Z3560,Z7144,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,Z7374,(R u65 Z129 65)⟩,⟨Z977,(R Z4934 u76 76),Z977,Z977⟩,⟨Z2096,Z6027,Z2096,Z2096⟩,⟨(R u90 Z2995 90),Z6744,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4120 u76 76),Z7631,(R u79 Z346 79)⟩,⟨Z1280,Z5190,Z1280,Z1280⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨(R u118 Z3208 118),Z6870,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4492,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1539 90),(R Z5604 u32 32),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),Z6334,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7024,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4740 u32 32) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1874 38),Z5834,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6570,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3639,(R (R Z7181 u82 82) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7245 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4801,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5918,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u127 Z2834 127),Z6620,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3902,(R Z7471 u104 104),(R u1 Z199 1)⟩,⟨Z1075,(R Z5031 u76 76),Z1075,Z1075⟩,⟨(R u106 Z2168 106),Z6070,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3068,Z6776,Z3068,Z3068⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4208,(R Z7741 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1393,(R Z5264 u32 32),Z1393,Z1393⟩,⟨(R u106 Z2380 106),(R Z6200 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3242 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4546 u32 32),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5714 u32 32) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6390 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7074,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7279 u82 82),(R u1 Z40 1)⟩,⟨(R Z888 u26 26),(R Z4860 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2024 u104 104),Z5970,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 Z2886 118),Z6658,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z247,Z4018,(R Z7523 u88 88),Z247⟩,⟨Z1171,Z5071,Z1171,Z1171⟩,⟨(R u108 Z2217 108),Z6099,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R Z6805 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4326 u32 32),Z7795,(R u65 Z450 65)⟩,⟨Z1455,Z5302,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6948 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,Z4632,Z692,Z692⟩,⟨Z1774,(R Z5746 u32 32),Z1774,Z1774⟩,⟨Z2655,Z6494,Z2655,Z2655⟩,⟨Z3517,Z7120,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7331,(R u1 Z92 1)⟩,⟨Z962,Z4900,Z962,Z962⟩,⟨(R u38 Z2042 38),(R Z6003 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2955 113),(R Z6724 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4076 u76 76),(R Z7561 u88 88),(R u15 Z309 15)⟩,⟨Z1235,(R Z5151 u100 100),Z1235,Z1235⟩,⟨Z2313,Z6132,Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R Z6849 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5460 u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2518 49),Z6279,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩,⟨⟨Z722,Z4708,Z722,Z722⟩,⟨Z1819,(R Z5779 u100 100),Z1819,Z1819⟩,⟨(R Z2694 u100 100),Z6546,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3578,(R Z7152 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z150,Z3863,(R Z7382 u104 104),Z150⟩,⟨Z986,(R (R Z4980 u32 32) u76 76),Z986,Z986⟩,⟨(R Z2108 u42 42),Z6032,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z3004 90),(R (R Z6750 u82 82) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z365,Z4140,Z7693,Z365⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5211 u32 32),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2347,Z6167,Z2347,Z2347⟩,⟨(R u118 Z3214 118),(R Z6884 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4512,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5643,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2540 113),(R Z6350 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7035,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),Z4751,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z5857,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z6576 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R Z7191 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7254 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),(R Z4827 u32 32),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1978,Z5954,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6631 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3976 u76 76),(R Z7491 u88 88),(R u1 Z207 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5052 u76 76),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6075 u104 104),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6786 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R Z7750 u104 104),(R u1 Z414 1)⟩,⟨(R u92 Z1425 92),(R Z5269 u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u106 Z2387 106),(R (R Z6206 u82 82) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3250 127),(R Z6916 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R Z4551 u32 32),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5728 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6406,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z7084 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7291 u82 82),(R u1 Z44 1)⟩,⟨Z934,(R Z4867 u100 100),Z934,Z934⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6671,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4034,(R Z7528 u88 88),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),(R Z5117 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2224 108),Z6106,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,Z6829,Z3124,Z3124⟩⟩,⟨⟨Z460,Z4354,(R Z7802 u104 104),Z460⟩,⟨Z1471,Z5307,Z1471,Z1471⟩,⟨(R Z2477 u44 44),Z6244,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3270 63),(R Z6953 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z702,Z4640,Z702,Z702⟩,⟨Z1788,(R Z5750 u32 32),Z1788,Z1788⟩,⟨Z2664,Z6518,Z2664,Z2664⟩,⟨Z3524,Z7125,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7350,(R u1 Z104 1)⟩,⟨Z966,(R (R Z4911 u76 76) u100 100),Z966,Z966⟩,⟨(R u38 Z2046 38),Z6008,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,Z6730,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4092 u76 76),(R Z7598 u104 104),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R Z5155 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,Z6140,Z2319,Z2319⟩,⟨Z3184,(R Z6856 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z519 15),Z4460,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5484,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2527 113),Z6292,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,(R Z7009 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1825,(R Z5787 u100 100),Z1825,Z1825⟩,⟨(R Z2698 u100 100),Z6555,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3595,Z7159,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3873,(R Z7398 u88 88),Z161⟩,⟨Z1006,(R (R (R Z5002 u32 32) u76 76) u100 100),Z1006,Z1006⟩,⟨(R u106 Z2113 106),Z6040,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6756 u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z372,(R Z4152 u100 100),(R Z7705 u104 104),Z372⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5236 u32 32),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2352,(R Z6174 u82 82),Z2352,Z2352⟩,⟨(R u118 Z3220 118),Z6893,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4522 u32 32),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,(R Z5659 u32 32),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z6363 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7043 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),Z4766,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),Z5865,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6587,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3671,(R (R Z7202 u82 82) u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R (R Z7211 u82 82) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4774 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1929 38),Z5879,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6602 u104 104),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z188 u76 76),Z3879,(R Z7437 u104 104),(R Z188 u76 76)⟩,⟨(R Z1045 u22 22),(R (R Z5009 u32 32) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,Z6058,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6765 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z378,Z4176,Z7727,Z378⟩,⟨Z1356,Z5245,Z1356,Z1356⟩,⟨(R u38 Z2363 38),(R Z6184 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3234 63),Z6900,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4536 u32 32),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5666 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6372 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R Z7052 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R (R Z7265 u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4851 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1999,Z5960,Z1999,Z1999⟩,⟨Z2855,(R Z6640 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3992,(R Z7512 u88 88),(R u65 Z227 65)⟩,⟨Z1135,(R Z5062 u32 32),Z1135,Z1135⟩,⟨(R u106 Z2180 106),Z6086,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u92 Z3101 92),(R Z6795 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4244,(R Z7769 u104 104),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5276 u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6928,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z682,(R Z4572 u100 100),Z682,Z682⟩,⟨(R u38 Z1724 38),(R Z5739 u32 32),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2632 113),Z6418,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7091 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R Z7310 u88 88),(R u65 Z66 65)⟩,⟨Z941,Z4882,Z941,Z941⟩,⟨Z2035,Z5992,Z2035,Z2035⟩,⟨(R u49 Z2930 49),Z6706,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z284,Z4044,(R (R Z7539 u88 88) u104 104),Z284⟩,⟨Z1192,(R Z5140 u32 32),Z1192,Z1192⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6116 u88 88),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3151 127),Z6838,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4366,(R Z7829 u104 104),(R (R Z485 u26 26) u42 42)⟩,⟨Z1495,Z5312,Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6260,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3295 127),Z6970,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z713,Z4680,Z713,Z713⟩,⟨Z1810,(R Z5764 u100 100),Z1810,Z1810⟩,⟨Z2670,Z6536,Z2670,Z2670⟩,⟨Z3555,Z7136,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,Z7367,(R u65 Z126 65)⟩,⟨Z973,(R Z4922 u76 76),Z973,Z973⟩,⟨Z2055,Z6019,Z2055,Z2055⟩,⟨(R (R Z2989 u26 26) u42 42),Z6739,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4108 u76 76),(R Z7617 u104 104),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z5187,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2331,Z6148,Z2331,Z2331⟩,⟨Z3200,(R Z6865 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R Z4471 u32 32),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R Z5600 u32 32),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6318,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7019 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z741 15),Z4732,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1837,Z5830,Z1837,Z1837⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R Z7177 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R Z7226 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4781,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1937 38),Z5891,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2820 63),Z6616,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3883,(R Z7461 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R (R Z5017 u76 76) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6066,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3061 127),Z6771,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4194,Z7735,(R Z401 u104 104)⟩,⟨(R u92 Z1370 92),(R Z5260 u32 32),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u106 Z2375 106),(R Z6196 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3238 63),(R Z6907 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4542 u32 32),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u92 Z1645 92),(R (R Z5711 u32 32) u100 100),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2575 113),(R Z6378 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,Z7067,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R (R Z7274 u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4856 u32 32),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2016,Z5966,Z2016,Z2016⟩,⟨(R Z2881 u54 54),(R Z6651 u104 104),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4008 u32 32),(R Z7518 u88 88),(R u65 Z238 65)⟩,⟨Z1154,Z5068,Z1154,Z1154⟩,⟨Z2204,Z6091,Z2204,Z2204⟩,⟨(R u108 Z3111 108),(R (R Z6799 u88 88) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4320,(R Z7779 u104 104),(R u65 Z446 65)⟩,⟨Z1452,Z5290,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z6937,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4584 u100 100),Z689,Z689⟩,⟨Z1770,(R Z5743 u32 32),Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z7103,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7317 u88 88),Z88⟩,⟨Z951,Z4897,Z951,Z951⟩,⟨Z2039,Z5998,Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z6716,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4062 u76 76),(R (R Z7548 u88 88) u104 104),(R Z295 u102 102)⟩,⟨(R Z1205 u22 22),(R Z5146 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2303,Z6126,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6845,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4428 u32 32),Z7841,(R u90 Z502 90)⟩,⟨Z1500,(R (R Z5454 u32 32) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2512 49),Z6270,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3299 127),Z6991,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z719,Z4696,Z719,Z719⟩,⟨(R Z1814 u100 100),(R Z5774 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2682,(R Z6542 u104 104),Z2682,Z2682⟩,⟨Z3561,(R Z7145 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7377 u104 104),(R u65 Z130 65)⟩,⟨Z980,(R Z4935 u76 76),Z980,Z980⟩,⟨(R Z2104 u42 42),Z6028,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),Z6747,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z353,Z4124,Z7688,Z353⟩,⟨Z1287,Z5191,Z1287,Z1287⟩,⟨Z2343,Z6158,Z2343,Z2343⟩,⟨(R u118 Z3211 118),Z6878,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z567,Z4496,Z567,Z567⟩,⟨(R u86 Z1540 86),(R Z5605 u32 32),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2536 113),Z6335,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4741 u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1879 38),Z5835,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6572,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3641,(R Z7184 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R Z7248 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z4802 u32 32),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5931,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u127 Z2837 127),Z6627,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3922,(R Z7473 u104 104),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),(R Z5032 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2170 106),Z6072,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3071,Z6778,Z3071,Z3071⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4210 u32 32),Z7744,(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5265 u32 32),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u106 Z2381 106),(R Z6202 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3247 63),(R Z6911 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4548 u32 32),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5715 u32 32) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6391 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7075 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7280 u82 82),(R u1 Z41 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4864 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2025 u104 104),Z5971,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2896 118),Z6659,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u38 Z251 38),Z4020,(R (R Z7524 u88 88) u104 104),(R u38 Z251 38)⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨(R u108 Z2218 108),(R Z6102 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u92 Z3115 92),(R Z6811 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4328 u32 32),(R Z7797 u104 104),(R u65 Z452 65)⟩,⟨Z1464,Z5303,Z1464,Z1464⟩,⟨Z2454,Z6234,Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R Z6949 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,Z4634,Z693,Z693⟩,⟨Z1785,(R Z5747 u32 32),Z1785,Z1785⟩,⟨Z2656,Z6495,Z2656,Z2656⟩,⟨Z3519,(R Z7121 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,Z7344,(R u1 Z100 1)⟩,⟨Z963,Z4901,Z963,Z963⟩,⟨(R u38 Z2043 38),(R Z6004 u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2956 113),Z6725,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4078 u32 32) u76 76),(R Z7565 u88 88),(R u15 Z314 15)⟩,⟨Z1247,(R Z5152 u100 100),Z1247,Z1247⟩,⟨Z2315,Z6134,Z2315,Z2315⟩,⟨(R u127 Z3166 127),Z6852,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4452,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5461 u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2524 49),Z6282,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z6998,Z3318,Z3318⟩⟩,⟨⟨Z723,Z4710,Z723,Z723⟩,⟨Z1821,(R Z5783 u100 100),Z1821,Z1821⟩,⟨Z2695,Z6547,Z2695,Z2695⟩,⟨Z3579,(R Z7154 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3864,Z7384,Z158⟩,⟨Z989,(R (R Z4991 u32 32) u76 76),Z989,Z989⟩,⟨Z2109,(R Z6034 u82 82),Z2109,Z2109⟩,⟨(R u90 Z3006 90),(R Z6753 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z366,Z4144,Z7694,Z366⟩,⟨(R u90 Z1321 90),(R Z5212 u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨(R u118 Z3217 118),(R Z6887 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4514 u32 32) u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5653 u32 32) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2541,(R Z6351 u88 88),Z2541,Z2541⟩,⟨Z3399,(R Z7038 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),(R Z4757 u32 32),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),Z5859,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6579,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,(R Z7193 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7256 u82 82),(R u65 Z27 65)⟩,⟨(R Z810 u76 76),(R Z4828 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1983,Z5955,Z1983,Z1983⟩,⟨(R u127 Z2847 127),(R Z6632 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3980,(R Z7493 u88 88),(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5053 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6076 u104 104),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6789,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4236,(R Z7751 u104 104),(R u1 Z415 1)⟩,⟨(R u92 Z1427 92),(R Z5272 u100 100),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2390,(R (R Z6207 u82 82) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z6918 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4552 u32 32),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5729 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6410,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z7085 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7293 u88 88),(R u1 Z45 1)⟩,⟨Z935,Z4877,Z935,Z935⟩,⟨(R u38 Z2031 38),Z5979,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2921 49),Z6690,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4035,(R Z7530 u88 88),(R Z268 u22 22)⟩,⟨(R Z1180 u88 88),Z5123,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u63 Z3126 63),Z6830,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z470,Z4356,Z7816,Z470⟩,⟨Z1490,Z5308,Z1490,Z1490⟩,⟨Z2478,Z6250,Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R Z6955 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨Z1789,(R Z5751 u32 32),Z1789,Z1789⟩,⟨Z2665,Z6519,Z2665,Z2665⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,Z7354,(R u65 Z115 65)⟩,⟨Z967,(R Z4916 u76 76),Z967,Z967⟩,⟨Z2047,Z6013,Z2047,Z2047⟩,⟨Z2966,(R Z6731 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R Z4098 u76 76),Z7604,(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5169,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2326,(R Z6142 u104 104),Z2326,Z2326⟩,⟨Z3190,Z6859,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z530 15),Z4464,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1532 90),Z5486,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2528 113),(R Z6294 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7012,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),Z4718,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1828,Z5823,Z1828,Z1828⟩,⟨(R Z2699 u100 100),Z6556,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z162,Z3874,(R Z7403 u88 88),Z162⟩,⟨(R u92 Z1016 92),(R (R Z5004 u32 32) u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u106 Z2115 106),Z6042,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,(R (R Z6757 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z373,Z4160,Z7708,Z373⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5237 u100 100),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u38 Z2356 38),(R (R Z6178 u82 82) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u118 Z3221 118),(R Z6894 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4524 u32 32),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5660 u32 32),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6364 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z7045 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),Z4767,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z5868,Z1923,Z1923⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6590,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3672,(R (R Z7204 u82 82) u88 88),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31240 ok31240)
