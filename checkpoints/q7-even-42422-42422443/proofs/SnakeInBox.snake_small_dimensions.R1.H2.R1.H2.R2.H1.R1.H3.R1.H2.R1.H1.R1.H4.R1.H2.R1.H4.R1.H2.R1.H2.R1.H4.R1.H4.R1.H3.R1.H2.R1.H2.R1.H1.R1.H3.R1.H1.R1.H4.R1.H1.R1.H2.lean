import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s31839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 127556637229126) (lf 155653)) (node (lf 96218610196615) (lf 1080969471201902608) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722117) (lf 891787499385962504) (lf 14832722117) (lf 14832722117)) (node (lf 139104127590573) (lf 9002677715489687502856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 3506559) (lf 945863679793578052) (lf 11476770955)) (node (lf 15906218155) (lf 783718699776720936) (lf 15906218155) (lf 15906218155)) (node (lf 981902380672499858) (lf 122606955348004) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549875) (lf 97865930522636) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981059645553156114) (lf 123158389948460) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 8855256906177794457646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 14764728412) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 945837291514511380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682645) (lf 1135020366734786638) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 1008919578711539770) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 1062958370959122502) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 101166210285606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3424599) (lf 120960372670546) (lf 1335443)) (node (lf 57727112241161) (lf 6715389547731715719196) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298791108) (lf 1004393985764278284) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040911023) (lf 7453250292487068925960) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 105564055535632) (lf 1062964968028831826) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 864783493069537320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 14965997604) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577798329) (lf 891789697939456012) (lf 16577798329) (lf 16577798329))) (node (node (lf 12282159251) (lf 123158389964846) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 1008923975952810030) (lf 12953526441) (lf 12953526441)) (node (lf 778331) (lf 1004413779524010034) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 891806189405683748) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 123159933640794) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 1080987068757049408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 945870277333106768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 101166478721066) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 828760193877082162) (lf 13221568645)) (node (lf 1044936279962468488) (lf 123155771719708) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858267791) (lf 1062926485121916940) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 7748434226463977652232) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 13892706439) (lf 13892706439)) (node (lf 837769598262853778) (lf 1008901985585709100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 891817740988891178) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 93468420816916) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165808402568) (lf 138551552344116) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001260109995) (lf 123158187737140) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 101161445818424) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 936846584397053988) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 92362466721808) (lf 2214830097) (lf 2214830097)) (node (lf 7047159879) (lf 9298239990318203011150) (lf 7047159879) (lf 7047159879)) (node (lf 16040960235) (lf 1099000918718709842) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 107764085456946) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 8117450199120411656248) (lf 13355901063)) (node (lf 129205167038635) (lf 1080987066341130268) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206735) (lf 909808494965243924) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 1098953083654438920) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 963877533915988008) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 123156845723692) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825607806998102042) (lf 14966882372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025499227619420) (lf 7748434233061047418900) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698373275) (lf 963877535526600768) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671697289372) (lf 138553498501172) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 8929278100447367282850) (lf 1062972120760156228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 108857557303332) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 105557411659792) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175256455500754599946) (lf 105013293342740) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 7231754255613330292744) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522875) (lf 120958627840056) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 13556711498) (lf 1106053)) (node (lf 127005875364007) (lf 119852807913488) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 936823495659749384) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 828737101985251336) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 10939293748) (lf 990899676335767620) (lf 11476885643)) (node (lf 1433647) (lf 864783491727261736) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 122607492284452) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 115458116829196) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 15571083368) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131228) (lf 990873288056700948) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 15033073699) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1008926175781404730) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 936859779543466058) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 115459861659686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490139) (lf 14764703832) (lf 872488965)) (node (lf 57728185999369) (lf 7895981168451274506268) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970471896088716) (lf 12818939916) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722695761) (lf 108860778528776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 13086916624) (lf 1044956066809086040) (lf 774704907278172292)) (node (lf 30240126951443) (lf 927833887852838952) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327672045637) (lf 129749620613156) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248886969) (lf 1062926485121859596) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429905047) (lf 102265520603188) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 1135030263077634094) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 97862910935090) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 13153894436) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 131956429316208) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 981897974504915022) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282160193960349040680) (lf 990906280049344592) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 11409227818) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 882803389405626418) (lf 2617319431)) (node (lf 58827026571307) (lf 1008908581581832220) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532717199) (lf 122605478903828) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731837136) (lf 9002812823478508863496) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44531361882121) (lf 89620667334684) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 123156845461548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 1004418177033715754) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 108861583835156) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 123157517459510) (lf 3959660571) (lf 3959660571)) (node (lf 12953542813) (lf 981897974504865844) (lf 12953542813) (lf 12953542813)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 1044932977064558628) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813469) (lf 1080956277062172688) (lf 15100813469) (lf 15100813469)) (node (lf 7047094341) (lf 123159932780628) (lf 7047094341) (lf 7047094341)) (node (lf 16040943819) (lf 129749620613208) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 115460666966066) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1140924423) (lf 3187075) (lf 9002947957855609290808) (lf 1140924423)) (node (lf 6862972516324592599178) (lf 6715389554328785485864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429430990) (lf 945837291984273428) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315699) (lf 6567707499954620760076) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 1134999476013858856) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 8855401020266358947884) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 13557555274) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 7674674278363839266836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10477894764999764770828) (lf 123158390112320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 864791189650931766) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 909835982755938374) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1098992666072973348) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 119852807651344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 666607518017028104) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 8707493781512778776584) (lf 16175177963) (lf 16175177963)) (node (lf 3440961) (lf 108864805060676) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 134153975529546) (lf 1597573)) (node (lf 8486322021408760414342) (lf 123159932780560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027366541) (lf 74773166751752) (lf 14027366541) (lf 14027366541)) (node (lf 7449731119) (lf 990866690986508296) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 89620666875920) (lf 9003002007648207601732) (lf 1155085)) (node (lf 11142328850567594819598) (lf 1080956277062271016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 122608700391460) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023607) (lf 129751768203276) (lf 2023607) (lf 2023607))) (node (node (lf 3691175955) (lf 927848737299611694) (lf 3691175955) (lf 3691175955)) (node (lf 1405154423445291048) (lf 8043708253324154880046) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832853149) (lf 16375513183) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 9003056024455457079316) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 131954482479188) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1008919579114192960) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 122609103208522) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 129753513033766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 127558113624156) (lf 1409392645)) (node (lf 101716168335497) (lf 9297933718055750565916) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806791) (lf 909804096918732812) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577380161132323242064) (lf 120955406614536) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 15033982992) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 1008923975550156840) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400518164) (lf 14966636582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135256306679992) (lf 882786895388770324) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10805747849) (lf 117658683621428) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957909018) (lf 100061195714612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564942032) (lf 1044932977064927282) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023647) (lf 14093533220) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 774704900767711248) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 8043744299713359953998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 1099000918584492112) (lf 15638241449) (lf 15638241449)) (node (lf 3162411) (lf 134151828045866) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 9002902918560800620594) (lf 79187223900077411688054791)) (node (lf 58827831894059) (lf 7896134290838605381660) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297806) (lf 860285395295158292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986913395) (lf 7748515291257270468616) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389081661512728588) (lf 123156242333724) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 29140480991253) (lf 1008906383632285740) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 1062972119015325738) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 9932832788) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 963872585778118714) (lf 10537361555) (lf 10537361555)) (node (lf 16980074653) (lf 119852807913524) (lf 16980074653) (lf 16980074653)) (node (lf 1990887) (lf 936856481008582724) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 1044936275599491108) (lf 17248952545) (lf 17248952545))) (node (node (lf 1335331) (lf 1080958476085461008) (lf 1335331) (lf 1335331)) (node (lf 7046995977) (lf 138553498501204) (lf 7046995977) (lf 7046995977)) (node (lf 15772246187) (lf 1062970465587028060) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 129754318340146) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342520453) (lf 3416479) (lf 1044936275599753272) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 774711500521963560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 990873288258060308) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329415253) (lf 882782497342259212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1135030262943416364) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 13959422032) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599021) (lf 7748515297854340235284) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875768844) (lf 1135014321366990912) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564859) (lf 123157516812342) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1004417079401119814) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 129749620555812) (lf 3260685) (lf 3260685))) (node (node (lf 30239724216359) (lf 864791188308672528) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 860280996443275272) (lf 14698504331) (lf 14698504331)) (node (lf 15906726061) (lf 6567707497755597504520) (lf 15906726061) (lf 15906726061)) (node (lf 3547567) (lf 120959433146436) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 127557308317776) (lf 1597575)) (node (lf 22542605918217) (lf 6346436651858344083484) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611397) (lf 1062924286098661384) (lf 15906611397) (lf 15906611397)) (node (lf 16175194287) (lf 6789149491433807593480) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 10939170832) (lf 945864779305205830) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 1008906383363850280) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 122609103093796) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 7748515293456293724172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 981880387217866798) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 963865983540953134) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 882803389875388466) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 91265370996772) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 123159665205334) (lf 778267) (lf 778267)) (node (lf 15369543813) (lf 1008923977160769600) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 1062960569982378058) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 8560172046994641551398) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 134155988795496) (lf 4630683653)) (node (lf 101166412513416) (lf 8855220867485170778140) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300615) (lf 76972190007308) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107217) (lf 6789203534629336137736) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 1135030262674980904) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254343) (lf 1062940778773078054) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615731) (lf 81369766330388) (lf 8389615731) (lf 8389615731))) (node (node (lf 828750302433935496) (lf 15033720884) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16845856947) (lf 123157785034804) (lf 16845856947) (lf 16845856947)) (node (lf 1153045214564843680) (lf 1004411580903374904) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445859000902036996286) (lf 15838576676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 123155771523088) (lf 1564815) (lf 1564815)) (node (lf 4765294601) (lf 8855419053356566134862) (lf 4765294601) (lf 4765294601)) (node (lf 7449976939) (lf 1004423677276291154) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 8707755008982864412714) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 9003056040948131495986) (lf 13355786375)) (node (lf 102816082665643) (lf 1080949679992766492) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 882786897200971796) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 936823495189987336) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 92369915904040) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 8855301941074556616748) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978123) (lf 12348809272) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 134150351650836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 927847087293972544) (lf 12550627475) (lf 12550627475)) (node (lf 16979959965) (lf 123159664312372) (lf 16979959965) (lf 16979959965)) (node (lf 1925315) (lf 122608700555332) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1044942872669356068) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 981880382318559248) (lf 417827) (lf 417827)) (node (lf 7047159817) (lf 1135030265761988694) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930661) (lf 5460866824533992112136) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 111063023042616) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033271307) (lf 3359103) (lf 7453376426261984362564) (lf 5033271307)) (node (lf 59926403964941) (lf 8855211866882985787432) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 1062930883168428052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781667380) (lf 93467883945996) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 29139004465157) (lf 94568939421740) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 123156979679278) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1564760) (lf 1810525) (lf 1810525)) (node (lf 17249050869) (lf 9002893894868871446548) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361549) (lf 981897979403911246) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047669792) (lf 1080987068085960758) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906709733) (lf 122608834773062) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 1099005860212703268) (lf 3408145) (lf 3408145))) (node (node (lf 30239724199943) (lf 105558753935376) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027415749) (lf 882810539452432392) (lf 14027415749) (lf 14027415749)) (node (lf 16980517101) (lf 7748299118475156291592) (lf 16980517101) (lf 16980517101)) (node (lf 3293509) (lf 114362497499206) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3195211) (lf 129755660517446) (lf 90119)) (node (lf 127005338443943) (lf 1135012667535654928) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463941) (lf 1004411577682149384) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 747672307484622856) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 3539327) (lf 8117513256112264724548) (lf 13624254603)) (node (lf 130303739125901) (lf 1008901985317273640) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771729391762) (lf 1564708) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 101164465455116) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981059645083369476) (lf 1080958479508570156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 837765193840148526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716436) (lf 14967079004) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980549869) (lf 8117513229723985657876) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805813389) (lf 117660831105108) (lf 10805813389) (lf 10805813389)) (node (lf 1597507) (lf 123157785247802) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1062972120894373958) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 107763280150566) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490135) (lf 127557442535506) (lf 1597587)) (node (lf 31338833158153) (lf 7084324429206577840156) (lf 31338833158153) (lf 31338833158153)) (node (lf 990906280788394124) (lf 860280996711710732) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040714415) (lf 97865662087176) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246853) (lf 107215269134352) (lf 1098993765584666706) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 7896071247040891846696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 120952655151140) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248985321) (lf 8560181039900245147660) (lf 17248985321) (lf 17248985321))) (node (node (lf 14429642899) (lf 1080959579020197934) (lf 14429642899) (lf 14429642899)) (node (lf 1581241) (lf 8855401021365870575662) (lf 1581241) (lf 1581241)) (node (lf 778327) (lf 936853737799548978) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 93464394285092) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 1080983768276009050) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1135030264285593664) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1004418179583852624) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 107763548586026) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 8117396152626348228658) (lf 10000375941)) (node (lf 127555698237576) (lf 1080949679992504348) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967695) (lf 1062972117002059788) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014928) (lf 801715506368626696) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322978) (lf 819749693805723692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 1004411579963850794) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266875) (lf 97866467393556) (lf 8255266875) (lf 8255266875))) (node (node (lf 101165808386184) (lf 864791194952532022) (lf 101165808386184) (lf 101165808386184)) (node (lf 138001260109979) (lf 1080969471201902644) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 122607895248952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 945853783786012708) (lf 2105597) (lf 2105597))) (node (node (lf 4362346525) (lf 864783491727163408) (lf 4362346525) (lf 4362346525)) (node (lf 5973270537) (lf 981902372551442516) (lf 5973270537) (lf 5973270537)) (node (lf 16846266603) (lf 120952655151192) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 108863597101106) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 8560172056890246201400) (lf 13356032135)) (node (lf 102816082649227) (lf 1135030261869674524) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948559) (lf 1004413777510744084) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 8560280116893024223240) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 981877088682983464) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1080958476085788716) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 13289119814) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 801722103438393364) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8043618171440365453450) (lf 981890282822516800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138550948757660) (lf 1135039055815114804) (lf 138550948757660) (lf 138550948757660)) (node (lf 1876069) (lf 1098986074036666436) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1044943972181000228) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 113254932578320) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328513094792527882) (lf 12818571352) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 7453115184498247565320) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 120959835799626) (lf 1138821)) (node (lf 6715398561535624495238) (lf 15033073680) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906463885) (lf 1004417075240370184) (lf 15906463885) (lf 15906463885)) (node (lf 7584211047) (lf 882780298319003656) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 113260637044803) (lf 1044942872669519940) (lf 13624369291)) (node (lf 61026049810471) (lf 92364614303784) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369477) (lf 105015708942372) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023667) (lf 9395961868) (lf 2023667) (lf 2023667))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 1008911881324724270) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 15839256684) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 1044916484390453268) (lf 1056891) (lf 1056891))) (node (node (lf 14832345237) (lf 15033720916) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 1135030263882940474) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 945866978798223434) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 11140792358) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 15570108504) (lf 1409359877)) (node (lf 10920940888539839889416) (lf 8043555121041219354652) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1062970472298741900) (lf 9396019212) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 111225898279995991999184976) (lf 114358336749576) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 117660831105040) (lf 1098999263142838360) (lf 1171471)) (node (lf 63225610018867) (lf 1008919577503580200) (lf 63225610018867) (lf 63225610018867)) (node (lf 51132995510293) (lf 129757338239012) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753999134952) (lf 8707908114877520871436) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10134659209) (lf 105564055535668) (lf 10134659209) (lf 10134659209)) (node (lf 67623924949035) (lf 9298239972726016966702) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 122607492595762) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 13288128548) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 138553498820732) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 123159127425102) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 990906273606893648) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 120957688315946) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 8560172053591711318066) (lf 4764803079)) (node (lf 32438613270539) (lf 1008911880116764700) (lf 32438613270539) (lf 32438613270539)) (node (lf 131405532684431) (lf 12819005460) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804368) (lf 8117396129536604045320) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035172900632860393480) (lf 107212853379100) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 1080958476085526572) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 990885382885965866) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 111060607123476) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 6107144219) (lf 6107144219)) (node (lf 16980123835) (lf 123159127375924) (lf 16980123835) (lf 16980123835)) (node (lf 1876163) (lf 891820484734795844) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 882806686598234148) (lf 2105585) (lf 2105585))) (node (node (lf 1581217) (lf 927836086473162768) (lf 1581217) (lf 1581217)) (node (lf 5436383241) (lf 1080983764853276756) (lf 5436383241) (lf 5436383241)) (node (lf 16040943787) (lf 129757338239064) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 11946098738) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751602697) (lf 3219847) (lf 945857082723811384) (lf 2751602697)) (node (lf 8633913991695816810658) (lf 6862963506918730334248) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 1004418175557320724) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 7305577262904345001996) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 783720904101576748) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 1008926174841880620) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 13556768842) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 7748461254658811691028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164982626875818004) (lf 1080969474624847936) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516151) (lf 7896071254737473241142) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1004413780866187334) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 115454627168292) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 15032811536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772278987) (lf 105012487553032) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 666607514057605128) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473729) (lf 114362363281476) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 115462680232016) (lf 1138823)) (node (lf 8486322024707295297670) (lf 131956428636176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611409) (lf 122604674023432) (lf 15906611409) (lf 15906611409)) (node (lf 16175194347) (lf 1044909887320260616) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559947) (lf 92369915805712) (lf 9003074065242245660740) (lf 15944059559947)) (node (lf 96218744414351) (lf 1134999473396023336) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 108858027065380) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 134149814779916) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 95668451049518) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719529) (lf 1008919577906233390) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053766813) (lf 16376389748) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 11140382756) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 138549404860500) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 990902975072010314) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 134151559610406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 129757136912476) (lf 2483134469)) (node (lf 128105521160359) (lf 7600842270470639566876) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 1004413776973873164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 127552476479496) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 131952334995472) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 1008926174573445160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 1004403883113906214) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753999036600) (lf 891794094777729044) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12416458901) (lf 117660831105076) (lf 12416458901) (lf 12416458901)) (node (lf 11585104751532957843482) (lf 123157516566580) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1013431976714698912) (lf 1062954527366152242) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023615) (lf 720932) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 783712100156669968) (lf 1237135) (lf 1237135)) (node (lf 5436399685) (lf 1008923978100293710) (lf 5436399685) (lf 5436399685)) (node (lf 16175145129) (lf 115455096979538) (lf 16175145129) (lf 16175145129)) (node (lf 3309867) (lf 7305793452179133595690) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9002947954557074407474) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 8043708243428550230044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 801722103908155412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 882780299661443080) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728584) (lf 1080953531236483100) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412517) (lf 8855256905078282829868) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 1099000916034355242) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 120956211920916) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 12953428125) (lf 15033073716) (lf 12953428125) (lf 12953428125)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 891820483057057828) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 864786790262095888) (lf 303139) (lf 303139)) (node (lf 7047159889) (lf 1135039055815114836) (lf 7047159889) (lf 7047159889)) (node (lf 9224444023324234301610) (lf 1099000919389798492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 134152364916786) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92368171745412) (lf 3473789) (lf 1098979471933505592) (lf 92368171745412)) (node (lf 1417261) (lf 7895981175048344272936) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 1044940126843371540) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 891789696731217932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 837764099630121004) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 819750793317351470) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 14966980688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 882786896731209748) (lf 16980599005) (lf 16980599005))) (node (node (lf 86322065875085) (lf 113260637093966) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1080963973643927606) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 945864779774967878) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 134148203937828) (lf 3293453) (lf 3293453))) (node (node (lf 56628003282983) (lf 123157516566544) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772246155) (lf 12818907144) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 7231790284410349322248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 127556503011396) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 129756331606096) (lf 1204363)) (node (lf 57727112241189) (lf 6420223628153316507676) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672909) (lf 1099000913752653832) (lf 14832672909) (lf 14832672909)) (node (lf 16040943823) (lf 747672310840082440) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 13086654480) (lf 990900775847395398) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 8855256902879259574312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 114355585286180) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 882782498684698636) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 123156979630115) (lf 1237127) (lf 1237127)) (node (lf 12416639145) (lf 123156979941422) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 1004410480989077554) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 1044926379994693668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 8855401031261475225664) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 8560235097389424853030) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 134156257230956) (lf 4630814725)) (node (lf 127555698237606) (lf 864776894657495068) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967755) (lf 122604942458892) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 7231925392399170682888) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 89620667072540) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 9298239969427482083368) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003847) (lf 1099000915765919782) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615723) (lf 1044916484390027284) (lf 8389615723) (lf 8389615723))) (node (node (lf 87970997764232) (lf 15033983028) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550758555) (lf 927847081589604404) (lf 12550758555) (lf 12550758555)) (node (lf 876645) (lf 936853738202202168) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 16375513124) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 1080949679992307728) (lf 1826959) (lf 1826959)) (node (lf 5973352519) (lf 9298140911126400680014) (lf 5973352519) (lf 5973352519)) (node (lf 7315742795) (lf 1044950569250971730) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 8560199070791429079082) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 7674728341350577111096) (lf 11208351879)) (node (lf 96218878664843) (lf 8043744272225569259548) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 1004410478975811604) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 945830694444744712) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 819747502097350696) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 927836086876094508) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398212635) (lf 14966784056) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 105564055699520) (lf 14698111123) (lf 14698111123)) (node (lf 105565599924380) (lf 1080981565829988404) (lf 105565599924380) (lf 105565599924380)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 1062957271447273508) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 123156979630096) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1080987070501879898) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 630578717038575624) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440955) (lf 114361557975096) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033517067) (lf 3383707) (lf 891820484265033796) (lf 5033517067)) (node (lf 59926403915789) (lf 9297933724652820332584) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361377491) (lf 1098983322371915796) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724904574675183108148) (lf 7231889365801174908940) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 963864889196724268) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 1080959575597154350) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 778328) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 891794095985967124) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832345243) (lf 123159128072270) (lf 14832345243) (lf 14832345243)) (node (lf 1441222253865320504) (lf 1135030263614505014) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443580645) (lf 990900776048754758) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 1099008059235991588) (lf 3457297) (lf 3457297))) (node (node (lf 56628540203047) (lf 963875879145439248) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771275) (lf 882780300131205128) (lf 14832771275) (lf 14832771275)) (node (lf 139104396091565) (lf 666607517547266056) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 115462009143366) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155659) (lf 3244363) (lf 134153707094086) (lf 155659)) (node (lf 100616656707719) (lf 123159127375888) (lf 100616656707719) (lf 100616656707719)) (node (lf 13624713357) (lf 909801897895477256) (lf 13624713357) (lf 13624713357)) (node (lf 16980484269) (lf 9127100424) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 10939293712) (lf 8707809066472044118084) (lf 11476787339)) (node (lf 15906218125) (lf 9297942731852075089960) (lf 15906218125) (lf 15906218125)) (node (lf 1089990970752647314) (lf 778276) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 107761535320076) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83418980840616371454885892) (lf 1135001675037114412) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 7600923345159537033262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567303803656110108) (lf 15570821224) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980549853) (lf 8707809040083765051412) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832378013) (lf 119857706909780) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 1080966172667183162) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 1099000917913403462) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 111061815083046) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 129756465823826) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 7600833263271384809500) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062963874826322060) (lf 765688908842614796) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8855513644349823500462) (lf 101164197019656) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11610988677) (lf 113260637044752) (lf 9003002015344788996178) (lf 11610988677)) (node (lf 1466419) (lf 1008911880922071080) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 122610311200804) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248985273) (lf 8707754992490189996044) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 12282159239) (lf 12282159239)) (node (lf 1515689) (lf 1008926174976098350) (lf 1515689) (lf 1515689)) (node (lf 778319) (lf 1004417078058942514) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 11945787428) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 1135026963804553306) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 9298239982621621616704) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161895) (lf 114355585351760) (lf 7584161895) (lf 7584161895)) (node (lf 3309861) (lf 108863060230186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 7305793456577180106802) (lf 13221601413)) (node (lf 1400875) (lf 1134992876326256668) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1099000914021089292) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 8117369107938839773192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 927837190347636870) (lf 878307490923020316) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1089971177395601554) (lf 864785690750517292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164759) (lf 909820589593149482) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255135803) (lf 101165002326036) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 100066497560630) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1135012667535654964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 1044936275599810616) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 97862440861732) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 92364614205456) (lf 4362346513) (lf 4362346513)) (node (lf 7047012361) (lf 123159664312404) (lf 7047012361) (lf 7047012361)) (node (lf 15906726091) (lf 122610311200856) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 111062620389426) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3252619) (lf 9002893914660080746552) (lf 1122313)) (node (lf 129205167055019) (lf 6420241649148895789096) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 936853735786283028) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880243) (lf 666609713080860684) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 123156577935400) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1135001672419541036) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 13288333382) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675347548) (lf 8560090972305744085012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 981891934036115520) (lf 1286173) (lf 1286173)) (node (lf 138551351410844) (lf 837769591886659638) (lf 138551351410844) (lf 138551351410844)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1062958370958917668) (lf 3326211) (lf 3326211))) (node (node (lf 29139809902597) (lf 5637570576) (lf 29139809902597) (lf 29139809902597)) (node (lf 12175328519691862294538) (lf 860264503768612872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 630578720528236552) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375425) (lf 129754720993336) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 127556905664586) (lf 1204357)) (node (lf 8486322024707362447522) (lf 131948912214032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832771269) (lf 945830694914506760) (lf 14832771269) (lf 14832771269)) (node (lf 7584211023) (lf 891787497707962376) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 15033720899) (lf 1062957271447437380) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 963862685005807656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610195) (lf 122607894986788) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023655) (lf 120955675049996) (lf 2023655) (lf 2023655))) (node (node (lf 85771907383428) (lf 864786796906020910) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 8855301942174068244526) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 15838576735) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 1062930883168370708) (lf 1056879) (lf 1056879))) (node (node (lf 14832345229) (lf 15033073731) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 927847081992372288) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1004418179181199434) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 120957419880486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 15838576728) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 1008900885000323100) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 882782499154460684) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 115457848393736) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 119857706909712) (lf 1099008059235991640) (lf 1140973579)) (node (lf 32439150206995) (lf 123156577288232) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045589) (lf 134155384815652) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153056760913526968) (lf 9932406804) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416376981) (lf 113260637044788) (lf 12416376981) (lf 12416376981)) (node (lf 11584834533905444192282) (lf 864791188308672564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827023) (lf 990889780932476978) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 13556596772) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 138553499082876) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1080977167783460942) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257833) (lf 1044949469739343952) (lf 15638257833) (lf 15638257833)) (node (lf 3424553) (lf 127554758180906) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 9002893911361545863218) (lf 2617434119)) (node (lf 58827831877675) (lf 8855301932278463594524) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 9932890132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011597586640) (lf 8560117987306438590472) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907356971112272592904) (lf 963877533110681628) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339638579221) (lf 7084369473998944649260) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 1044928579018416170) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 864793393975787578) (lf 3959644179) (lf 3959644179)) (node (lf 12550774941) (lf 1080977167783411764) (lf 12550774941) (lf 12550774941)) (node (lf 1876131) (lf 1004411581708681284) (lf 1876131) (lf 1876131)) (node (lf 2105569) (lf 936849882931986468) (lf 2105569) (lf 2105569))) (node (node (lf 1843361) (lf 94563637493776) (lf 1843361) (lf 1843361)) (node (lf 7047159877) (lf 1135026961187029076) (lf 7047159877) (lf 7047159877)) (node (lf 16846250187) (lf 134155384815704) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 120958225186866) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 8117513249515194957880) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 7084324435803647606824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 81370236518420) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 9002677717688710758412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 94568939159596) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 8855419034664868462636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 14966931530) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599029) (lf 828743701202665492) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875817996) (lf 1080971125838446656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516143) (lf 1008911881861595190) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 936857586962661446) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 1098993765584617508) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 131948911951888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893197963) (lf 74773166325768) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 6272559592575707807752) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 115461874925636) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 13959364688) (lf 1204359)) (node (lf 1384489) (lf 138553498501136) (lf 1384489) (lf 1384489)) (node (lf 14832771213) (lf 990866691188293640) (lf 14832771213) (lf 14832771213)) (node (lf 16175194343) (lf 1098953083654012936) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 94568939094032) (lf 7748569368537659473990) (lf 15944059559941)) (node (lf 131403384971431) (lf 7084369471799921393704) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 122608834625572) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 7305712370893166362636) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659591) (lf 95663149309998) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 8855364992568851546158) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 860288695843356722) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 828753594659684388) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 138551552344148) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 123158187900992) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 7231952430489609371686) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 134155183489116) (lf 4630618117)) (node (lf 128104447402121) (lf 783712102706954268) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 936825694683004940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188991568) (lf 129751499767816) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154239499) (lf 138549404860432) (lf 3154239499) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 8855419032465845207080) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254355) (lf 882796792805621798) (lf 65426915254355) (lf 65426915254355)) (node (lf 140753864818872) (lf 936830091722522644) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12416360585) (lf 119857706909748) (lf 12416360585) (lf 12416360585)) (node (lf 12550824107) (lf 1080963973643681844) (lf 12550824107) (lf 12550824107)) (node (lf 1153045214564941984) (lf 1062947375842844722) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 14764703780) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 85765396856848) (lf 1564823) (lf 1564823)) (node (lf 5973270597) (lf 9298122896727891165262) (lf 5973270597) (lf 5973270597)) (node (lf 1080992019110461608) (lf 122609640079442) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326251) (lf 7748515309948968140842) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 9002956961756329164850) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1008919576698273820) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 9002893888271801679880) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512712200) (lf 1134996726765027356) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64324987412501) (lf 7084387488397454164012) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 12819251250) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 127553281785876) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 123157785894970) (lf 12550643867) (lf 12550643867)) (node (lf 16980123821) (lf 131948912214068) (lf 16980123821) (lf 16980123821)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 945863679390810148) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 927837185984806928) (lf 319523) (lf 319523)) (node (lf 5973352457) (lf 1008926177660452950) (lf 5973352457) (lf 5973352457)) (node (lf 1941613) (lf 1062977062656868447) (lf 1941613) (lf 1941613)) (node (lf 3277113) (lf 107764488110136) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3506557) (lf 8560280143281303289912) (lf 1138699)) (node (lf 24741897609229) (lf 8043555127638289121320) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 1044916484390510612) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 76971719819276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29139004465171) (lf 864785697394393132) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 927837185984856110) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 14094426194) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 8117450179329202356244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361557) (lf 113262784577614) (lf 10537361557) (lf 10537361557)) (node (lf 1564847) (lf 1008923976489680950) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1004418178912763974) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 1044956066809085988) (lf 3326221) (lf 3326221))) (node (node (lf 30239321546759) (lf 123157785034768) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314800843) (lf 1004400582565707784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 7453151213295266594824) (lf 16175177957) (lf 16175177957)) (node (lf 3227973) (lf 129755526299716) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 134154378182736) (lf 1335435)) (node (lf 31338833174537) (lf 1008898685977034780) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 76972189581324) (lf 15906414733) (lf 15906414733)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 100066497314832) (lf 1044943972181147718) (lf 10537246859)) (node (lf 1071961176664260774) (lf 1008908582387138600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076869) (lf 122609640030244) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896681) (lf 8560172032700990390284) (lf 16577896681) (lf 16577896681))) (node (node (lf 1499287) (lf 123156980588590) (lf 1499287) (lf 1499287)) (node (lf 1515703) (lf 1080959575597416494) (lf 1515703) (lf 1515703)) (node (lf 1135030266232520860) (lf 1004411580500721714) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 11408850980) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 1135024766928781398) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 1008926176184057920) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1099000918181838922) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1044926379995103270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 7231952437086679138354) (lf 9463472261)) (node (lf 127554691580040) (lf 927827290380206108) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858300559) (lf 990868890211549196) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347177) (lf 7453286321284087955464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 107212853116956) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 7084333445201925619756) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 12819185706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 91269397528596) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808402580) (lf 131952334995508) (lf 101165808402580) (lf 101165808402580)) (node (lf 16845856939) (lf 105558753935412) (lf 16845856939) (lf 16845856939)) (node (lf 942181) (lf 1004418177973239864) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 882803388063301668) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 774711497837576208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094343) (lf 1080987069696573518) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1062942977796276266) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 7748515317645549535288) (lf 13355835527)) (node (lf 129204361732267) (lf 1008923974744850460) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 891794096455729172) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 9002956938666584981512) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 837761900606865448) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 1008919577772015660) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 13154902084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 7305712375291212873748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 107215269298240) (lf 12550627467) (lf 12550627467)) (node (lf 138551351525548) (lf 123159932780596) (lf 138551351525548) (lf 138551351525548)) (node (lf 1990851) (lf 1044942872669577284) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 1098986069003108388) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 1080959575597105168) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 1135030266030424154) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 76974940848136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473723) (lf 115461069619256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597722763) (lf 3408255) (lf 7748542345840383574084) (lf 9597722763)) (node (lf 1351139264859291660) (lf 783718697629237288) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 133605361344659) (lf 1099000914557960212) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676543674628493180980) (lf 7305676342096147333132) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182836931262867980292) (lf 981879287706239020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 7084369475098456277038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 1826904) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050861) (lf 9002902902068126203924) (lf 17249050861) (lf 17249050861))) (node (node (lf 88521223348365) (lf 123159128334414) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 8043645209526441345082) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 1044943972181205062) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 93469628776486) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120682653817520134) (lf 981890277923356688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513099) (lf 1004410478170505224) (lf 15906513099) (lf 15906513099)) (node (lf 16175177901) (lf 8117233999950018412552) (lf 16175177901) (lf 16175177901)) (node (lf 3211591) (lf 13288276038) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 114362765934666) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1135020364117164048) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611403) (lf 936853734980976648) (lf 15906611403) (lf 15906611403)) (node (lf 9298240007368016167084) (lf 801715503818375176) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 13086654499) (lf 9002956971651933814852) (lf 13624270987)) (node (lf 129753983303820) (lf 819747494782468136) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 1826852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 114358605185036) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156100) (lf 95668450787374) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 864786791604420654) (lf 1515577) (lf 1515577)) (node (lf 1567320846287667228) (lf 15570108511) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16980484317) (lf 9002956945263654748180) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537312397) (lf 119859854393428) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 1008923976758116410) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 936859785985917002) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 114360350015526) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3391835) (lf 134154512400466) (lf 1089541)) (node (lf 57727112224777) (lf 774704903452196892) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298791052) (lf 1004396184787566604) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 10939432976) (lf 9003074072938827055186) (lf 11611119757)) (node (lf 32439284441139) (lf 8855301938875533361192) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 127550328922148) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443580601) (lf 1044912086343942156) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642887) (lf 100066497314868) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1080987067549089838) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1004418177570586674) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 12348489764) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 131956429054064) (lf 1564833) (lf 1564833)) (node (lf 127007486173319) (lf 963883575726997582) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161833) (lf 122609505861712) (lf 7584161833) (lf 7584161833)) (node (lf 3326245) (lf 114360618450986) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 7748515314347014651954) (lf 13221666949)) (node (lf 32438747504683) (lf 1008906382558543900) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 81370236092436) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919587536) (lf 8707664918298619166728) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44531361898505) (lf 927831143905607708) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376418857106) (lf 94563637559340) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951430) (lf 1004413778987139114) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 107762072190996) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 107214598209590) (lf 1946378259) (lf 1946378259)) (node (lf 12953542829) (lf 113255335444532) (lf 12953542829) (lf 12953542829)) (node (lf 1925349) (lf 1062950674377728056) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 990889780730806308) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319069) (lf 123156576927760) (lf 1319069) (lf 1319069)) (node (lf 5973352517) (lf 1080981565829988436) (lf 5973352517) (lf 5973352517)) (node (lf 15906726059) (lf 127550328922200) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 114361155321906) (lf 3195187) (lf 3195187)))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 8560226100085774745656) (lf 22541129293831)) (node (lf 129205167022219) (lf 774711498374479912) (lf 129205167022219) (lf 129205167022219)) (node (lf 16175079633) (lf 936830092729516052) (lf 16175079633) (lf 16175079633)) (node (lf 16846315731) (lf 81373255860236) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1008923975818592300) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 14966898758) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900700) (lf 7231952420594004721684) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 51129237020685) (lf 123158188548160) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 7600923349557583544374) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 909835989198389318) (lf 7852597349) (lf 7852597349)) (node (lf 3490055) (lf 1098987168514752548) (lf 3490055) (lf 3490055))) (node (node (lf 88253503491431971867082756) (lf 117653515960336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 630578720997998600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 8559919828922833928200) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 134152767569976) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 129755928952906) (lf 1335429)) (node (lf 8486285992611741450374) (lf 123159664312336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906513093) (lf 1004418174752014344) (lf 15906513093) (lf 15906513093)) (node (lf 7584210991) (lf 74772696563720) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 131952334995523) (lf 1098986069003272260) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 123156577026088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 107758515421220) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023639) (lf 127552744914956) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 927837191689322542) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 927837186387722286) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 16376127604) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 1098959680724205588) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 15033983060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 8043708263219759530048) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 111057050468426) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 127554489745446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 16375513176) (lf 4630585349)) (node (lf 10920940896786378424328) (lf 8855211860285916020764) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535523139655) (lf 1004411577950584844) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 9127526408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973575) (lf 15033720848) (lf 1140973575) (lf 1140973575)) (node (lf 63225878454323) (lf 1080956277062533160) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135043605) (lf 12819152934) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999134904) (lf 801722100888141844) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12416376969) (lf 10939433012) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909034) (lf 927841584031383604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890896033) (lf 1044940128856637490) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023663) (lf 13959299108) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 1135039058432458864) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 1135020364117213262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 1098992671106433104) (lf 16175145189) (lf 16175145189)) (node (lf 3506473) (lf 129753781469226) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 7748524321546269409330) (lf 4765048839)) (node (lf 32438747488267) (lf 927827290783072284) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 14966489108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 9002839845076273135624) (lf 1990771) (lf 1990771))) (node (node (lf 10035389073414974177288) (lf 981874339434151964) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864371) (lf 819749695819005996) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1062942977796333610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 115458653700116) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 16980074669) (lf 117653516222516) (lf 16980074669) (lf 16980074669)) (node (lf 1925351) (lf 909834883244310596) (lf 1925351) (lf 1925351)) (node (lf 2105537) (lf 990893079265738788) (lf 2105537) (lf 2105537))) (node (node (lf 15101075617) (lf 123156845395984) (lf 15101075617) (lf 15101075617)) (node (lf 5973254153) (lf 131956428636244) (lf 5973254153) (lf 5973254153)) (node (lf 16846250155) (lf 1044956066809110620) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 127555295051826) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520455) (lf 3391869) (lf 9002956965054864048184) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 7600833269868454576168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 122605479329812) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 9395535884) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 107213926858796) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1080987067414872108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 13960208464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 7305793440084505690132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164980977407000588) (lf 1135012670153392192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 1008919578443104310) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 936857580520210502) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 127550328864804) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 138546787024912) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 122604673597448) (lf 15772377291) (lf 15772377291)) (node (lf 139104127639725) (lf 81372987424776) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 13154058308) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 120960238452816) (lf 1335431)) (node (lf 31338833174565) (lf 1135039055815114768) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513037) (lf 1044909887320743944) (lf 15906513037) (lf 15906513037)) (node (lf 16175194319) (lf 91268592222216) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 95668450738192) (lf 936857580050448454) (lf 24740957921293)) (node (lf 131403384971407) (lf 819747496795750440) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 111057050353700) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 963865988708352046) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 9298086850338686091310) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 882810542271004722) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 882796790993436708) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 123159664943190) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 1080969471202066496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1062960575552520266) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 8560118003799113007142) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 129757942218856) (lf 2483200005)) (node (lf 128105521160329) (lf 1008901984511967260) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644899552838074382) (lf 1004418175020449804) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107241) (lf 134149546344456) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239495) (lf 774708756574732316) (lf 3154239495) (lf 3154239495)) (node (lf 92487031319405306755432466) (lf 1080987067146436648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587159) (lf 91265841168422) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 945837291111481364) (lf 2056315) (lf 2056315))) (node (node (lf 12416458889) (lf 119859854393396) (lf 12416458889) (lf 12416458889)) (node (lf 12550824091) (lf 102260219002932) (lf 12550824091) (lf 12550824091)) (node (lf 9445746397716005126304) (lf 1099000916571226162) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958079) (lf 15570108452) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 864776894657298448) (lf 1826967) (lf 1826967)) (node (lf 7047012421) (lf 1008926177123582030) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 990907373118521426) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 8707746001783609655338) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 1098976173398622258) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 123155771981852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 891787498916200456) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1008911881190506540) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 12819300408) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 129752305074196) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1080966176089964602) (lf 14698127515) (lf 14698127515)) (node (lf 16980123805) (lf 138546787287092) (lf 16980123805) (lf 16980123805)) (node (lf 1990891) (lf 107758515585092) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 107758045659172) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 95663149137936) (lf 352291) (lf 352291)) (node (lf 7047094281) (lf 1080987070233444438) (lf 7047094281) (lf 7047094281)) (node (lf 68727060930667) (lf 1099008066416705644) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 108863999754296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 9003002001051137835064) (lf 2885787659)) (node (lf 59926403964965) (lf 1008900885805629480) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 1062954525352886292) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798452) (lf 91268860657676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46731190509587) (lf 927836092177694764) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 95663149187118) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 14966997074) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 8707745989688981749780) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1008926175512969270) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 108858027212870) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1098999263142838308) (lf 3375377) (lf 3375377))) (node (node (lf 56628540153895) (lf 927847081589604368) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 860288693024784392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823917) (lf 7674512142180183867400) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 134153572876356) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 14093582418) (lf 1597579)) (node (lf 57728185999399) (lf 8855193845887406506012) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611341) (lf 122604942032908) (lf 15906611341) (lf 15906611341)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988683) (lf 102265520603152) (lf 990907372917162066) (lf 11610988683)) (node (lf 1071961176664260750) (lf 7600923341861002149928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672078421) (lf 6376063012) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896633) (lf 8707745985290935238668) (lf 16577896633) (lf 16577896633))) (node (node (lf 1761431) (lf 123156979802158) (lf 1761431) (lf 1761431)) (node (lf 12953526441) (lf 1135002771931168814) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 909832140035276850) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 882798990016725028) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 123159933378650) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 8855419045659984740416) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 945870283775557712) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 97867943788586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 7674674294856513683506) (lf 10000343173)) (node (lf 1044936279962468488) (lf 85767544537116) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967751) (lf 1044912086343999500) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856721) (lf 7674647250169005228040) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 783720898799976492) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 882798991828877354) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 8560036929110215540756) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165137297544) (lf 138549404860468) (lf 101165137297544) (lf 101165137297544)) (node (lf 102816351084699) (lf 963875879145439284) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 105015709204536) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 891810587452260388) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 783718697226534928) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 1135030265225117774) (lf 5436399625) (lf 5436399625)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 101167015591986) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 882806687940509752) (lf 11208417415)) (node (lf 102815948431499) (lf 1008926173768138780) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965201) (lf 909832138022010900) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 1044909887320686600) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 864783498371137576) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 8855364991469339918380) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584825608357357895706) (lf 13154115652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619436) (lf 7674647256766074994708) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111115) (lf 963875884313002048) (lf 14698111115) (lf 14698111115)) (node (lf 138551351525532) (lf 131956428636212) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990819) (lf 1062957271447494724) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 909835981346619428) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 100059182432272) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 1135039062526099568) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 6567671468958578475016) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506491) (lf 12348751928) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 936856480538820676) (lf 10403029131)) (node (lf 11611234445) (lf 7600842277067709333544) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970954113218) (lf 122606686879780) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936101521842143284) (lf 765688908372852748) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10182981046450943836164) (lf 123156846370860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 819750795330633774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 14765514844) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 9002947938064399990804) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813397) (lf 1080977171206242382) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320480) (lf 1008911882130030650) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443613413) (lf 1062958376529264710) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 97867675353126) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 123158187737104) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415693) (lf 891817738707189768) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 8707529810309797806088) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 120959567364166) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p31839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc181430586e60c1223fc39308fd0d161b883448423076c108420d83b60832109c1db042509be0ee826ea183021486042c183be0b02162c1df0589121e1c9848689030e4c240420b83b6082a1d7c38f075d133e29584ce899b14ac26644cb8a56132a17ec37305f90c061b983008593077c16442c383be0b0a163c1df058d09c60ee827087630e3c1d843ad871e0eb21d4c38f07510eae1c783aa890b0e4c24244c78a56131a264c52b099114d6293853489ef14a427b44f38a5213ca278c52909e113d629484f48a67149c29945318a4e14c229bc5270a6d47361c791cca3930c748e451ab872646aa8cdc1dd233544162959104a27b077c89e511786e6445a2f0c1db0bc1475e2bd91d4853f082c1088599053d1e563ca819e8f0b20dc3c281028f5b219c3d648238fa220e441147cf90ce1f3a8e9d1d30cf5475630c8644a3a71fe443051d1a30221828e7c05b2396083a14cc739053206f28e6c0630b3e0ec28e5c0bf017600928e4c3730d22047418051c7a38e123425384a31de1471e8e3849b092e3bca8e3cf01095e4202241c393090547160e191c3829205aa3c8c7f10f2147060a786c508da13721cdc041073546fe30a86130ac146f61b9811d05f946ee77c908f091e421a8dcc71f0e4e1c22241c66b0905409e7fb8ed90932409a241c0ef090546de3a29141235215828dac3910ba215828d9c1a1035604e23dac7e30f6946c60728484a35f46a48d64ca5994a32742448ca0a35b015c10851ab8a5214ac23f51a98b3a166439c42b583b20ad28d3c1c7027146961c980e5090545063a29140a3470e4c241476b906e1daa8d0c11d0605467e1c785930759437e0ed859504191eee86f87baa33b02c4148519b8ba2023413742a186ea0a828ccc29d213b188430e856084ab075c03b8254a117427484583c520f51ec613c87b0a13b0f441dc909c87031d541c0513387ee10ec215476d8b7a075c03b913304aa43943b651978e4e1c7435951958e7a1b828c9c11f099546461b8865d0cc20d1286ec3890b7e43748c5518f806a46228c6c1a1035604ea8c5c1d700f609528c4c56f072d1ec62b785bd070a075c03b803504aa1ec41cb47f9906e1fe28c3c1a1035605028c2c0db006e0b7424d9107230744040815181906e1e128bfc7fb0f0f1f8c3c3517d83921cac38e84610a2e14da8bdc54f0aa21b62863c59f218d45e607d816aa2ef183c1b680b1051d2156437887110a945d630785db0c6145ce39f837ca26701dc89951718ae216f40eb8077225a094c872879c8f8b1f143c0516fa2b21d0c39c45398eaa14e28b6c6a10d521ce23e2c8690f8914e629381cf0a71050e0a185750ae2424a0a1cf5b0ada3d7209fc13f0346050a8b5c0ef090d0bb61b582eca2d30e3c02e80c30761459e01290cf057a0c028b2c7e522c721ec3dd51619d5a086475e478b90e21e2a8afc1cb22bb047c0a0515ba1be20328acc6c90d8e15828abcf2f1f0e086471551558b921892107c1db041d431e0ed90c6a2a70dbc3a78317070145461b78380a29f065c068514d8296137a8a5c60f0c65452630781f10521114629680c308a1451e02190ed00494516362814f0661450e1b886d52283184c39c513f8a520dc436b8738a27b19ac07782c4a277196c3468560a263150c89885e290d715ac0f547698f3e21ac3b446b58c321922358c6b50e3e1ac289cc8490f4144de11390b2a26b1b742f151338052032404c5131908e21a441d512f8dba12b433e512d83a600cc13d81eca25709ec894c629224f16ec2ef51258b7a09e42ef5123839604f2890c1c70279447e054817302fa06f288ec33b0379446e2f191198fea21264328848a22b060c05447b1a22a1ec23afc75f10be19f288bc69b02520c02888c07f222141c61e490709003200488ac8690fe5444e40088690f3907a601a81d704ea15dc0f4511180fa443e098812b037944362b98039095e0e5a885c63d0c6e1ce2884c49b01b60412883c57505ba07b2882c69b0252132a881c10522031e8c3c1c8510f0543fe40088690ed943f634e86a30e7143ee23190f98c2e192287bc619054143d636584f2a1e7020405445e58a4e14e22f0c59504660bdc02f82108a77179429d85e0a1e304cc326c12d0379191e32387210c9943be2dd85e2a1db038406f81bc88a3188c22850eb86ea0a7a874c52d0c46115285ec1df2179439e2968450a1c71c6c319887921bf21ec42950d790d22002063d0df21c6031c01690d6a1cb21a43d850e3805200b47374845823e06f240dc75f10351d663ac88448ffb1d643fe50e1900a219440c50df805e00b479450dd87c61d8c3d950db8bc643664008869108d202639e86328f5721ac3d5429b86ea0a6a3b1c7631011435e2088f2e8f5321a43d450d5871a0e6a869c0e502191dee42c877aa1a3048c0938024a19f04940908024a19b046c08c8024a1971b2c0ab84f2a19302c406950c780c608421bfc36706fd431607182c49f5f39e413d8faea18739bc79c82791e3943060ed829304d142fe13d8e92a17b038c33082c4a177071c08e8140a173076c00c8553042542de254849120dd42d61db83d1079a395a859c1d303d142c60ed85510576084a857c05b00be06f26edc04302193766245849d1e0500ae0158dd9005200b47324dd9805637ac0198dd8805700ac01880371bb5) (ReplayFast.packedGroup 6 0xe4427852a581860a82951c24722ee4a5c199529f8d120bb21f8c3f102be13d2939c60d0eee1df4406885b24e546661f4929e90231cf40e085db012e466225fc4bf10214a863aa8536a3d347a4069529f8e3a1c8494ec4f5253706b48735299a43a05b294bc7d90f794a5602190f2a527010c054529184b643aa947c14b09b91d8e0ff829d05361cbc9474433886a10cc2c3876307c94a3e0d98302a51b46043d9528b8b3e018c1d7528983e20c2c7c0528784b2479606191e4a50b1dd43fd52838ec21eca0a3c0f5028d4a0603281ef0b46090293fc57b21a949f601f91b7004949ee08e813ca4f30dfc0b6878f0fd914663a38518a4ef1d142fd86b4a4bf052492f527582a2054c0125273886a0f0431947938ef61e4a407c827101d49c62d3806b23c149be2f1926d8eea213a935c6930e7149a63088432a4cf199439c47978c220a3a3b1c7630f2d49962e78270a4c71cfc1bf52618162034292fc6bf066549762e3826aa4b7160c86a48458a56211292cc7512375495e39f92548ea71d4c325525586fe1b8c929c85f0fcd49460858109004912fe41084bea49f1b2c903c157240d492604b9248a4471d04911524d85360a8430e826ea4971e9c3fd52498162091c0689177248f458c3bb5245836604e2921c1cd0a69490612e85d2a47f433c181523d860e04e291dc0b9086948e63a9921ea46f1b5c27b521f8396487a0a3c14702d548d62fb8560a46717f43235231823a0c02917c0b3086a0f14319522d8eaa073c90f522b816248a61bf91f901a10afe3688159057e0d12913c60f2445489612c90eaa44747f4910c85d0c61487e18f9150a43b1e4443b521b829e1b141994e7f9cfe09ec7de5219834a06cc09d521780ae083a8a7d14f02d948562ca820ea42747e41bf45198392146429b52118a2a14da8ddc1c92375483e0ab84f4a41b1834219520b80d6034a26fc14b09fe1af426f52098166183406982270c65481e1f484f4a40b15c413d912d240744e42f151ef87da023a429c6bf1102183c123885322c61f5c8f7828ea4030fa48ffc1610dae13d231ac72f099918be31a870d0c5d47f60e191fb8e820dfa8fcc77d0fd947de0b38ed4a3eb17e487d51f390ae18ca8f8c60d073e10d242ec7ef10b947be0cb8332a3db46dc03951eb82961af423684dca3d320343bb51e78c3243aa8f2c62321d5478e3088290a04f471c81351e181a61dfc31951df8ef61e328eec81b0fed476e35e84dc90ab215437151cf836605028e0c2211e6d0e061b78380a377145c29b47b58f6a1e628dbc05300aa06f28d7c7610f2d46860e59150a33b067c41f519981a218c43bfc77f10b9462630b8452a30b02cc06951759e5215cc79d517390ae18c28b8c6190539459e077866b058d4536004801502194506370856d0dc544d60ed91b685330dd414c511f8086447a899c391226544be1b99166853f076c14f511586e64682883c375233143760ed91aea193076c8e74883a38e46ea440c73d22e921fe2b6912e90fb15b489a487b8a4247023b6c2790ed921e6364914090e301ec86e486f86da4672435c36722e521a60e9918490cf0e148c4486584f645c242cc521229920e601b9106906f074c4354829807a44523f8c03d00e5079e0e981e6851f0db4147425783ae095a129c1d704a50f9e1c483e688eb071486442ef86d60bba0fec1d503f90a461b6829087c70e241f1432f86d20cba146c36d051907ae0e981ea83db074c0f642b783b20ada159c1d905650df61b3837c86f70d9c1bd437986ce0de21cbc385072d0e2e1c5847487430e1c1d04471871611c223cc38b08f111ce1c5847289bf148426f44338a4a10ca3f7c7f10fdd1f863f887e08fa71fc43e947c38fe21f0a3bfc7f10efd067e41c819e80a320e4028478f90721e3a40ac83910291f8e41c88288efb20e43be40078fc6001a3d3c7e30f4d1dd63f187748f931f8c3e44761906e1d82419c83710651dce41b8772903b20dc40e485790b2215a409c85910251efe42c87be8f7321643dc481f90ce207a3e5c8670f952086433882090bf21c4437482790e2209a3ecc8710fb120f643d883c8ecb21ec3b2482590f62092406c87b10191f5e43d87d68f9b21ec3e6485190a2217a418c85110611f5642887d4905f2194417480590ca20123b7c8650edd1e6e434879a8eaf21a43ab481790d2205a38dc87f0e35210e441871a908321f438d483f91021c6a41ec8790e35150e41f8542907720f42a1479b9076150a3ccc8430a851e5e4208542833f1e6c0cf47938f32067a3b3c797033d1d963c9819e80a31d9c02840078eca001a3b0c761000d1d763ae80068eb71d6c00347578eae001a196c36906590cc61b4833086670da419944e18a42138226ec52109b912f629184bc897f148c25f44378a4a10da21ac52508690f861c483e087cb0e241f243df87120f7a23bc38b08ed37662528dd887370e341cd50f58a5243d21c0c1cf070146b60ed91aca32714ac8c951b583ba46d28d8c3932361462e2df918aa2d719ac8b5510d870a4432896c571225945161b49144a1ef0dd487b51d98afa4352865c51321950a761ba829c85470dd415144558a5a1152134c1dd04d109b60ee826c84d7077413544ef8a5213ba1fbc39107ed43160ef90c4889f14b4227444d8a5a1132229c52d08a50bfe1b982fe8607)) (q (ReplayFast.packedGroup 6 0x213c1cb87fb0f4e07b485982d7043634543538d2ea2330dc41b7818d0e0a0d7a59bc65908ed1c0638082b18afe1a120fdc84f03aa0dc41b9837516622cdc57b82b103f50c461728310a173301c0f645e38b7a178a6d7c57f266d1f263e487989b3f0b546cf4da9820a1e0c3fb83969b3f15cc01c8d9f0ff60e5a6cfc0d90f0e040a6c3c0e51bb535fe381828506b9345e68b8c829a931d5c3c04d17854a35242bb85751a2d352666e825118964d346a484af05ba44343fb88510cf6194c67a4d6d8b7a177a6b3c3972232177a6a4ccaf1a1d330660390b2995f0dc41b9933e8f37006c160425186e20dcc95641fb83f609443cd4c65909e07bc11c4c2389320e5a603d3530f492ffe13d90b297f316f443e4bf180f213541f24be5a272177a427cc83180e15ac5f2936f17f22fc40228411080a106c4278c2321661e844248bff077a361c6d490ef0dba496c6d74bffa6de35245f8484fa6de2fc42028411083a2fe45f28c83180e15ac65793631afe35b46b386290b76177c42787a721660854113931717fd2fc6657936318462fc46714c23980e320c6578215044e4dfa5f8cc0717f22f94641856b21661e743d287a121ae1dcc42483bd17e22fe49b78be51906301c2b58c2919de0fe42068ce919fe43bc2dd92d097e3342c61481b926de103c201841917f22f946418c070ad632bc9b1837306ea42e40ed81af17e24c5c02b8041042a42cc3ce87a521ae1dcc611808f004a32f403b933d198235b46c38c650b7e03941f28d9f07c5330603b8caf26c6338c9af8ce8984732bc140875897e34dbc2078bf917ca320c603856b06e20dd45f9822726ce42cc3d2877326e202645f8807526ed2fc66038caf26c633041e28bf097f34dbc1ca8c83195e4e0c5fc8c22a70732bc1398759190609d465e537fa62e2fca9b7ccdd180e32bc9b183b719c54d7e2df842f07c5308e65782730eb2320c611827726fd2fe620e840526de4dfa5f2ccaf190600ec013837306ea2f9402b82130a8a435466e4be5990600b4019803b180e32bc9b18be517f22ffa603d35f1a092fe6657936317f20f141de8411180d4e0666e8d49883a342a5fccbf9078a35229bfccaf04e61d6466e8d0b197a107413a8c28a6f7197c8d1535f86e632bc1ba90df046a2fcc9bd8caf26c64d7c66e537d846a05029bdccaf06e60dd42ca8213001247629bcc1b5034e05029bbc5c704e14d7e1dc8ce28f6b16fc3da918a8eb30dc41b9837504d64d7c13445a98eb216a29bac7f70caa214433d53738cbe46926b1c7030d09345e1b883731ac64cfc68b537180ee02629b7c72d06e21cdc1b9837504e64dbc2a785d30426004c134536f86e20dd4139827704d632f29b6c5d1011a09c29b5c5bf07c54da63ab879d03d5367e2178da909aa367a632cda902ce31929b3c0c919dd4d462b382d526a11da63b490b2a6cb149405c819ea6a319549a8536386e60dd49b0c59f00c6084a9afc54f0026084a9aec57103da44e487752d180f24b4404d535b80f24d3a9acc059075d4d5e03d85bf07c94d5603c809aa6a71fe41cb5351894e19ea9a7c7a50ee6026a33bc7a310a219da9a6c37106e603bc33582c8a697011c8ec53498ede02623e1c7c310854d1e32584170c894cce1b8837526654d161b8837524b94d0e08191d10cf548f60da81a724794d060da81a702714cfe33082c2a67b01dc04d476f8ede1e8299dc04724b54ce60c48ddaa66f197c3808684a66b1c1c1af5333810209a2997c037265d4cc62c983ae8717196406e838aa65f460c0f5532d83da4cae33d932990a21e8a993c6db264b05941af5323808e4352990c58307354c7e32a867aa63b2a2c1868b3ca63715f41cd53198cbe46c298bc37306ea4c5602b820aa6131194984531386d21afc41e47cd822e1a24153830905da21ac3e687e4a6231d04914c1c524514c3e0ee81db05394c363a585b30c89499e3349266a0d33ba483482dd1e994a4601291cb25214c2e307845f0c654c263a885e4a60f06948735305835613da934c0b924d14c0e08f813aa6031c7c3978644a5ff1da40f552fd82c21b5c27952fb8e9a1aba97cc74d25dd4bde0e692118e8e48428fcd1f906f94bd60a492f38d7e0cc2950c1cf25414bc634c8304a5df072429a52ed8d12045c17752eb86424b82974c7cf0fb54b9e3ec8840a5cb40041dc8ff2a5c7088c79b52e18e9e454296fcf39044a40da96ece251fc6089c79352db81da00923c6c8570f19451e04081dd228d4b6627f84fd17a14b5e747827b1e6d4b56741827b1e4d4b4e799902d04f63a2a85fcf3b217e40ea076c0ed01d206f2968c4ff07c94b3e1b8815503794b3631180c308a54b2e13a8c82a3df054c05e91eea53f045c94f521b848e486a964c33306fe1ee63ec87e68f6f171c136427d8c1e091c13e87b70f72458c3f5828f032647ea927c50f249d4b1e0e291770e82458c3f2837ca58b025c73752c3829613f48bc52c18d8a4a8a8a7c1c10efa1e3c8a747d1822e1a240cf87d105d91e4e3c980d0a57f00f405452b5a56a056c16052a58c464a9295ec29b03660c1295ad13d256a0b0a95dc5cf04dd4ae635e86e2a56f0b4c71b52b58cd213ca959c0a706b94ac61539144a55f0a9c19847d3822e1f4a956c0e305814aae08f84cc8fa7148c1b48689054e0bb43e98842a553472c15052a78726) (ReplayFast.packedGroup 6 0x463a41cc1d310714fb623093eca19714a4865541b86ba0d94a0cc1550689505e0078011237d50562bb84ab2171334e24d8cd2a82701dc2de8252a8234934134540f83160432a06d0ed0219502e1f680bd089d50262c785910e710c4610b82cb062113ce0ab84f2a80f072429954059422116c5db54038e5e1ca433691bea0f701841d54e579cae0f2c1df907a9caf395c1d98e52977b06ac0d1818e9427284c22d845f1779284e5028459142550062e483f6a7ff17042bc8560a7fb144424253fb8b2e0eb29fcc7370e5e14ac09384cd25c701740de4205840a0c0a8b2c22925c5416622d8b90a0a70de48b2886e9e233c4416882dd20a53c4677f82d31dbd3bf678882d305a23bf2788cedd05ba4142772cf1120b20b747724f1185a60b44788476984321da403653f7909e08645f953f5a35242bc10853f3836206bc9f8d267058d208e08b868906120a9c25e8823253d20664178818a45f183405987ed0fd61df440a8857245e034a9f7c61b0ac14fb628483e9233214dc0d081a509ea4f2e39490e6a777176c39e8630a74b02cc22e860d0869460e0e787550a69177e62f85bb085a4eec2ef50b9807642e26e2c08104dd36e639087290e11369e3a186aa9b3b1d3c8c14d91891e129c2528d6526be3552669c03705ba4e92658cd9d272e334a607c2dd05aa322252dccb1035206c42d18db926be4f2c9f68c3b1b6a4ea40798c0f27de063c2d193a91b8a059c29585290a5a369c1fc8a5b1b21369e1de8da6a7df1cd4391852d0b46100420c840d1b22372c3218da7085e18a45d653ed878232c29efc70306c94f2e65883c11b7232c41ce841127bd0e2e259838aa793061c040827f25254c761688ca0a20700dc88181ea9ba74c8c6274d33a63a2cc25f8c4d51a662fc2607cc0f1b7333841db8cb0988b4d7c64e4c0f981e15242c191ab188a32b424d8c9c988b32c460785492356160c6dc8581083610042068dd309363112607c39b181d31166ce8c451bae09ec9e54dd38ad630dc6c68da31b7e10bc9e4912a981f32c4295852927da0f14607848f182536e69f78dd3093636e29f7c4ad092a37029f6d3b909014fae25084951b69339e0db81a9027531fe295852d18fd32c6295852d19ce473465853e981c604329f3c00921a903f63d2918101f94f9606d848f02054ca699481ea9a7300dc0814cb38a5614b469c91cd19653086295852d18414f8e040826ca7c3061c6ed53df9b4e0ef46bc53dd85e20b0a619c5290a5a020c1fb4c27984e4e5c61953db830e0d929ecc2c506894f5e6cd84d51b7d4f5627f8bc8a7a71b7433a53d1864e1ec29e7c3b719c1334613d827519a14f362068d70a79715946d88cbb225210bc9e4c84721ae317a9e3d39d19294f160b286db0a3944de2b59136a78715ac85953c18316149c2949392a77f171c1374c7f98fe473464a47018cc21c029dec7fb02ca1dd404d53bb8c4e11a29d0c52b0a524e829dcc00d21a91d761c48b3701ba1d729d4d3a9276f1c8c39886aaa76b4d4c6aa4cbb8a5614b465d91cd1b094ece02393b18b0243529d4cd09189e4cec9d453af892233829d6c5c70c0d2cde26a8b36a757198407182c6a75333841e68cfc98e7198463953a784f24a1699e928510cd4e9632993852211296e26a8a53073e296a3aec81b0eb94e8e4008866a74312048d5939f801a152486a539d8a5614b4968539b8ebe1fda5fcc27917f14e662938bd0a72f14a42969395811a17441fb53938e0a14729c8c661058d4e3e00980a8a71b14ac294916aa7170cd41ad53898c0a1c22660c03b19814e1e0819385a3a219f29c1c0b90f2d4dfe2fc8644a6ef1d0430681c508ba4dbe8f9837ca6d31b1497392b0a6cf1d041bd51f3a3e61faa9b1d2530dc14d4e295852926a54d7e32f91aaa6a70394240516b872645aa99bc2dd03d5308661791cd18414b4602c83aaa4ab1cfc35e92549acf15bc6b3527988ce49628c1c1cb22330c8c8a850db83b608ea6f5c74b0d651f1618c8302856f036432a82d502061f1415b4d9784f620e26bfcd7f05a60b546f54d7f9be20b747034d338a8211da3b8c7830ee134be40590d70f4e211c85985df042a189c2da4d1f8d9613ba68ac551042131ee136854f041d31de03c809898e70cd41634c5f80f20f8e2dd83e298af16f413c825498a30bc41624c07a30644b25b2c0790b76436c1f14acf8f4a1fe4126c03b0aee0e5a0fcc13b046e04f20fbccdd1906345c0fc8c2883eb07540fa81f7235d07ee3b287e483f307e462584ab095e07ea125c1c324f107ee687911919fd07e60fc8cbd04fe4cca0fcccd503f2312c0fd824b03f2343a125c0d90aee00ec1c2884f03aa0dc41ba8655180e20e40f58273159e07d40fb81f11606092c12691ae83f70b4c1688c7a83f315dc01d837106de317c0fc8c51072e1fec3d38c5704e609dc1ae870318ed07e603d884f06ea345463982d101b207ec5678af70aee00ec1c281d503e207e49b44acf86e20dcc1ba8b6515fe091c5674c7386e20dbc6bf8d3298bf31cc2bb803b1a3e317c1688d2f1b2e09dc85c4d2f86e20dbc6bf4c7398e6102c68541fb8aee00ec1c2827303f531ce2bb803b04ee34546288c0718ad2cde06e8b3698af15dc01d884f03da42cc165821b18ae1a9c6394d1584ee15dc01d83851a2a0b440fdc1ed03f61e7268ac5770076))) (q (q (ReplayFast.packedGroup 6 0x38cca7d8e04a38353fc8e08f12a9ff089c10c8f8ea9fb38cc1128e04a9f7089c10d8e16a9f32144a7bc6530cf953d671a8e0504ee387a72bd4ef1cad53ce7178f8b04323ccaa78cffd1fde0ee471754efa9da0f541e38e26a9db38ac1e78feaa15b42b480a54eba03609dc7d354e98b1e539e2bc85b4a9cb5394715901907a23faaa72d4e507920f5c71354e59c660f2c7f952e5a5ca0f141e88fe8a97338bc7998227205539fe13b8e7ea15b38bc1e58feea14f43340a04e5d8916128c72e5093a14e4234849848d2109429e856848b0946429a856d0ad092e4282901c27b240549be33594b880ef16f413c807724de0262a71c56f028553867ea8fd707723892a6fcf2f04f63a1aa6ed4dd29be40041da8ff2a9bf0f041e68fe8a9bb3ff47f783b7205542d684590b529b738cc1e78ff2a9b3536479b50b587b242d471354d99f5a09dc81b54d79f4609dc7944fa59e5609dc7d254cda9ae53347f983b32001535e7f58ff9076e4062a6ac7d7243547ce3a091f323f9534e39b873529a303b424054cf8e820df2318c7410c6153361de83c91fd118b63a0862d299721748fd47118e220cca3b7c2750edd532635e814b09fe1372a59c1cd0e421cbca5954c780e2090aa62c1ab0366023c86654c38e6e1cd42e582711cb202140de54c18a2a119c21554bf8bfa52aaa5ec04f03f92c4e05980b116252df635e8b7c8c0318042b054bb848608ec0378212819b477c06654b981de1212a5bc50b0e110e8602783a0a96b07342f254b3a55610fc2f25059a0b227faa32c7290e5e5192118c30104620c1272cc0891cb152c62aa855b0c49425e2cb83b0a0ff19841624e598b9609c272bce571cb241fc1dc9096a95f165c1d4512f840a44baa39d48128e552b6143834d04e152ae0ee8286a9371cdc39487350e42526aa54c34506bd44ce8998428a94f01fc03e81bca92b0114054524d8e6e1cd414a82972499447639b8735292a519c88e54a58012002c062433781d60cdc16054a380ba0eb2a50c5cb04d9527e153929ea93b02240de54438e421cbc95585350b2e510aa4dd1a90425526622b92f69bcb0f446f2549783ba077c4b19449129952562e5826aa57b07740ed81df2579524e40a87eca87b165ca1e54718b1e16d299cc0e32671510ea219470a923076c11c548f8aa2155c312548d8a3617e46dc51358e6e1ca439a872f237e44d40ee81df2919049618082ff024a083aa46d48d06094876280921ca91b06ac1a2548b8b82181aa44c1db03be0bfaa43c5cb27c5521629191eb0d7a21064138840a7df187c9f74f058a122bb225fc45b097d3bde782848b1ded520e3408708824f132c2638127075952061c9838f098d51fe0ef83930cd61582480c8ff12021582a3ec81523e151ee390872f023e1aac32f84ca9e8b0b547a254798d8a053c26e541585a25052a3bc45b28eb02cc25f5473a1a21332a38d42907520eb4981801527f205dc086546f864a37aaa36c157031d51ae06281bca8d3143c27a545b899a516c2635467810a09b2a32c4f70356133aa31c0b9097f045c25f54458d7a052c90ec6e1243a05aa197c6bf065d12fe1cf8689097d483e289920ea6d30cd41354f498a423d227bcc4670c8d39b600d8015018939a60948304897b045c25e4e659cca39b41698e689e930dac9b44ee5862e1ab275dcee51d763d247bc4f119e223da475a82d51e8135fe6bf9444a8c301642274f4985aa0b747a4545f8a1214c225fc4bf086951762098534a8b7048c2424f0b9de63bec1db8f0aa88700241d64f6789ea13bc0ad91a29d773b9475d4efd9dfa3d9a845d08b2885493692681bca5ff4bfc036545980760e5a1d0c58d07411da60248768a8af04a41815455807607aa755ceab1d3e0edc752544193da116c5a649cb88be11644e5537181d6510295cc1c310d54a6641387e6a2270fe420684f48edf00cc9b8876f216537fe6ff82d11c8d38060a59299257135fe6bf8e0105a239220b8d11307c905be0b7819102e1514e16e84af217151461d680bf0535509ea238063284d513e02f821095372a6c1848a909ecf3d9c75982d51e7d50e603f9438a89b105429a544b8a1e1c22a24c1610689511e031820e9c1b017c70654459afe3852a21ce5f216a394a926c1ad249a0a6aa20c337058d4e3e004938ea87f0cd46e2543982f202a2706c2f70421382ea1c943f1c160ed4706543f87860f3c7a9543d887e018c1d6543b8fd21f3c97654399c1e3d5c1dc8f60a86b50d4537524d867602249265437867609baa1ac39f14e550ce00d80a8a86303b4243542f83fe1f12a16c059233d076603c81d8a857039c162542980b20eb2a13c62327f5509621f93faa847001404d5421802609b29e9c29504d548be0a880f08ed300b43b4475d88be48ba0ecc1d90eb9301e0198c068f6b0e243da5291a61e4a423e8c5230fa149ce22c9272a2671724899512f8aba44ba829c1c520a544ae2b8912aa62f15b49e94c238072308a96bd2d7206d489e3a09226a457071491550dda62e43729ffc58f27fd4fce07593f2a17315dc85c4bff80662ffa6cbc1d31b2d507e01a8396a83b15bc87751298aca44a29b2c36d26c947c622c91f0a3d713f48f5514986da4522a09c279282508160928204a26f00b489b47c5823a1f12931c1c324c5481e0e6915ca31f14449034385870a) (ReplayFast.packedGroup 6 0x126c06b940f18e90e661e983990c52158c64f8d8f2b5221fc86b86dd108e370c895841b187121fe2dd95a921b217721ded5a92b3656c21ccc3d307ae0ef42028c150a8a327c2a48563073210046bb95a307d221fc32a8db324de34a2ad1d429182121fe60880591b8630e46d9827b006646c4ad18c6d10a20b7443f4c15880a0f5c1de854d0a96158c2a285210a46194c1cc8819080230f46518c151af609ec01980592852568c1f6881b2b7a0092ae0c5250a462ecc30b874b0c8556fe3a5868f0d5556f606b8478ab77160468655b79b2e56daadccd97031631d2adbd0d318e956d65b2867322592f8e5f18d10ab4b149429095a48567195416982b2ab673404ad8c5212b6156be29085230ca611c25f1cbe32b5e0f241e38dc6ab5f2f8c6ae83d31aad206629085230ca6124cad7881908e156be29086dd0926140a96dc08300492f8e66f854d0a9615242b1851f07960f1c1d995af182235dc5f18c9f285a016401d95ad1b664b6c1cb910d095231b48d88dc3007e03942738025017a443a96dc0590a9a152c3f987fb21ae1e9cad48d8f088e4b6c636803f01ca0fb401252db97c615342a5851f1b2e20e461c8273007a020c41492daab5b148429184970ca656b443355b18dba140aad7c5791b9156b68ee8470ab5701f404190e6ab53149429085bb07bd569e020823700e5569603c83e0ab471e8c85995a1842a01caacfc1670a0956761f0959ba1ae20b2accc0e50049565e3479192856b196415a5595892242e2ac9c5bb07c95646340868327dd563e1b986910e7148d60f782a08bd717ac91a558d8e825572ac3c0632b0d562e0e68532ab1316bc2d58560a15f42bc1095583ab060b741698eda9d433a6c75083b71d4d561e2cf83acab0b1a5c26652bb867a4aeaac1ceb105aa3cf2ac0d267058555fe1da8e28a65b15d4996557d802602ec10890f68cc7199c3318738aaf71a4c39c8667099d55e62ca8210aaef197432d8738aaeb070404b816caae71b341a2520b838a116c90551e38e961ad26a1c0b923c534fe6a18d3f037955c630881f110dd1dfe346868b0ac1180622f874108ea1dfc98545ef8bde18028fcc1c523f141ce8359073092e417aab7c11d039a1a448e4831d027a4eac97d51e1838a02cc3a0860d08ba478288ac31d222955b663b90ff18bd47e68fc80d2aad70c9411d55698d2250ba154c2a905d9559e3a18708aacb1a3c0e78323023e4aac903813d007e549aab1c091030e07daab0c6811b4d557e34784cc8fa70c243e9555d8c1e02c4938555b808a4762aacc54f0aae121400a83acaaaf536c717902b07a23fbaa83d02f206a12747fb54dba9b60f641e68e269f1f541c7c78225043e3c4a2e2c5c507ed55561d494af2aa7166c39c5551a31a063aaa7c4272762108aaa6d28b0542188ca57554b821604241ba91cb037a054c9285549838a1f32aa3d30f004a472c02b82a0aa8b076c1515543801e005c0395441a882117c22c89e2aa83071442e54758c1a51d2a9fc1c506fd54f60e287410eba0dfa3e1c52506da18443e18290aa77047409c54ff8cbe11faa3ed47d10b553ee307883c9cf739eca7f94faa427484c06a55398a2e4be2a9bc74d0a6954d62a894a29e473c8c7f89035095e3b4aa99c4ab1fd954c62a2854f0c0d54be039805300b2114aa96c45d2621541e7f195071e4d54ae3069476aa530ebc02e90e6aa4f016403955259fe2408424c8ed2aa47070404b8e00aa43170c303551f8c1a1164319551d8e521c74322551b8e521c7432455198b5e16ac8ac52c9823a0c120c8c2470e82183c0c8828f0326065c96441918f7a458c3ec87e5066606448fd47c1a70649a440a87c094b7296c6845517839a54563a685e4a4431d04910837aaa2716cc083c74b0c9504062bb849901b64cba000c107000204029bbcb55167a27949bb8b46aa23164c2da550f8b8645b28fbd1f71d1d430e1c790c2aa1b0a547b8550b97b62f7c27f8a60a0cf3a3c13a8faca0b7416c1e6906699a715d466954e38baa538a91dc61124754f4e2e593d297ff15c45ff520f8d96483aa2bc69b28ad511e2cf94469a5f15c4697478581b61e12938c45f24e154267f18fd5076e3f5a7c7cf8f042e3cdaa13c599284d53a631b94e8aa0f086c7c050c38b2e15827d7d0c31cfe3ebc13a8e90aa0b086c7c84f1f8b1e15f42da4e7ba9f6128c2528ed89ce339c413d82791e3d39c673d82771ce14dae11687ad0fd13ef602c93fa9e0f04bc0de48839106471c252848b1e0d3e5e799902b04363e2a7b8c0572a0520be28187f5905e1fd27b6ce8f043639da791cf231db212a47634f23895a12ac7fb4ea99e5e406410d8f869ceb39d47544e5f8b320832318c631299d386e72f8e1b0436383a73fd0c304ee3eba603c0d9180d39d673f8f2304f239d2754cfbd1d5209d47b84f518b2e10fc312485da3f618c642e86309e3701ec9b54f15891e12848524f03894e127c2468f029c9b013c8d74e1d89163db270bc2231c2d386620d87089c2715d481d4e039e2a38647098e03043e382270cce19044a085c70e4e199c32393278acf15045208741118f1a9e2b3e5c78a82211ea13e5e11382191f2d540e2cc820e9c33086c70c5175a2ea15d42bb8ff68cfb195433e550184ee3b027d4cfa904ee40b2a7fd02f095e3b42a7dcff71fde129c76351c1a382)) (q (ReplayFast.packedGroup 6 0x73409e91b12325133e29085230e9a2f5223dc0e90e4a1c8438e83990a3e43f43528d4507a635021efc0e90e9a0f7c1cc865f01d21c7c290852323262f521efc3990cbe03a4390871d08ae0fa41ef43f5a4a60dfa1efc44d2612439a074c39908ae03a42898a0907be197432f83f5099e56dc98490e70c2e56ba1fac51301d214841f48bc887bf300422b8a0916ea0fd428980e90a3e262c1ef43f587260e441c7946487bf4fbc1ef847b0d9e15841fa90e70372373c39c4b758a2603a4adb4a098a26148c0748bc48a27144c07485210a464fb45e14513a7da115c2f281a301d20e64290851f1412185c5f18d7c888b197432f84f281d311141cc866f0e2a148428f8199032a1c3c291912b17aa26644cb80e914ba2d6407d921d17b21b2cac886810d061c145ba8f6726e60fd45f0851296eb1b2cac886810d061c1487a8f67035e0fd4289d13b0e7103a6222912b0a46147c1cc852117aa26644cb81c70a2603a45ba86850cba148c89584450a42463c5ea4b758732148c22b85830afe15ec69a95c117ae34c46de84991abd03a60e385210a462f540ab83990a3e115c32f848323461a148e480e90a8e15fc2bd95c117ae2dd436b8345259e0d3406194668a27055c36595910d06483c865851307ea4dcc89d818f0e721014ab14d358732148c22b85830afe15ecae08bd71a62357c63c9373031636f42488dd09a6318a46834b758a462e1c5ac8b7505860a9c69886291a694a6e21083e7084d34be2c99358888b115c22281a5036606e469785e50732148428f8a1108be2f6c30b95771afb1a3c1cc84cb090a003492d861708ae35f4ae285b32a5d373e39384c1261134be22281b90a3e0e6469795770366115c1f493ed089a0e3c1d1868f0e72132c36984e517ce10842bf8561115e35f4ae2845f2b92269a697c44503661cbc22584cc97cf160c86a800f0ac111161cc84451a5e1cbc5f38d778cbe464a5f3c72f2902186c1cc945b17ce160c86a800f21852f9e1cc8d7717ce4fba697c4450732147c22b90e708a62f8c1d18d2f1aee2f9c1c895bc9aef148422b94b5133d34be1c8858321aa003cade444588ae1114ae14be3aaee197c32d81b509951116600839908ae111432f872f2902186c30f8be30ac130061cc858317cf15ec6be44458e5e373c265844527952f8e30b93ed0d27269c22f88ae87bf15442aa83a308f50e661cc874d08ae0e64a2f869282b7056c012439987320f7c43fcbe7073621fc1dd83d5180121fe6bb83bf18210f7e1ef887f0732164c6e38d7d07aa571a1efc3df17c5305e347812697c70eb400494290732435498295a30796355a23dd3ef089a114c1fa81b32b0a15821efd29b0d262f8c23d83930732115c1ef8be721aa0fa400793ef08992f9e5f38d57076635da5f3c3bb078e352a1efc69307d22f8c1d1929b0d2611ec1c9887f0732149429084572b960e6c86a800f004e01149f786cf0ac2439c2db81ad09ea10645f383d51b8e363c61c8c9f07be37225f3c5250a42301460b8be717da30641efc3df04f634baae5ccfb078e337aae4c74b0b661ce4aa186ceab771c8430b9471046e1aba5f1c69307d256ec5f18d7d0b264d64ae24be38d260fa4add887f07322f8c6e385932b9556ee29184572b752f8e1cc83bb07aa2f8c43f83992b92572e9f383aeab93164cae3c39b182d4a6e34983e9253557169828d5707963042982c3d5078e2fea94dc523260a1a4c688929b178a19cc5ac53cb835606cc9e584f6a60b1a4c22b8dcf2b8a1cbc3948445260a132aae2c4570d2657140d995c2ab8b115c6e7869309961c9c98495c387d2439a984c1ad088e13da6e7c4c9098e06cc39784528d2744ac290852317aa1a4cacb4db3839a4c226bec87f1b8e0f1c6ae46938d26115ca5a874d0d270e4c1cc85250a42148c22b8bd5176e267c34983a5074635f46d981a5037202f42238a1108be2f6c6e795c32b8a15842f48425008600f498155c58a3e1d2c33155c38a42267c1c9802501ca39ec5e44dcfa1aa14842918bd5008e01049814db38a4a14845db84571afa439c2918bd50d2613041d1899f072621fc1cc8d110a3e0fac2b086671792373c6d9874b0b661ce4ac78ab306ea213c5bb81f11649373e6e78dc70802128c6ae4d7d8a4214946be8bb68d2714842928bb70a462f541c984570d26114c39792aa8d2714844cf8525176e148c5ea839908ae06ccac284cd0e5e1a4c22695bd87d61582267c44d089e1cbc0d984cea537115c94d85230a1e2f62addc44d0c2e283c22f8bd6a53713bc2788729253548de0b09236ab73143c27755b78a422f22ad7cbcf08be282aa32d46508992826504845f17951b3e36786d30ac1566e30b90e6a257115ca8b4dcf9b9e12a42568d5d264631d26d9c5211a5135f630b8d2997b6117c5084ccd8b221a4c2b04c1587660f2c6c0942d18312f8e1cd8c00979b12a46e1487f87a633ea1f3c04521a901ee292852100f616fc1f3481985124d821cccd1117c656ec2c0857d0a92151c2b185450a42115c1cc8ca71b8e0f541dd8c171afa0104a14881908020fa46e786dd093e2f345e487470a61206622b8d952b52202c40390d70f4e206c4188847103236ec43f8dcf084e1b74ad890ef095a09cc13b8c75199a46c48ff8dc490ff106c61f95b92b6d206629085230ca62064ad784791b9e) (q (ReplayFast.packedGroup 6 0x47409e81cd131d00663e3855d004619bc38294bd0c860b141638335063a25041c98391246e24dc35e8327290224cc44384f907060e3c0df84b3096e11bc29780191ce63acc7af8f21006a01e43d885bf27ca1b943c0813f222a21d4872875700ca07bc02880b704ad0066a40893309660064008838f110639ac08095a1027d220eaf781c7113622f404b90b88a5f0e341c783911d2e3d4c7d990791dde00cc13a8103251a462a0dfc94107260e4491b89370d7a0c9c27c838d0a5e41f47da8e991eaa09d4477918b068e4394af787910f3a06fc89692568a5f0e3c1c983b5078e24ec84a852f2bdd190e1c68fc111060ed41c6838f208a3cfc76e86430aee308c8bf93e491070e4c7e447c780460e3400883930f8e503c44147c78aba152c73f47ab9f523cca3d4c1b10e710b8e2bb9454856b0b9415a87c70f5625a20fed4f91095013e9538019002201cc1928fdf071a0e3ca6e960b254e1574011838f1e663ff42bb803b2c1e085411a90b31f161e74027858d0f5207f417182e5058a3f2ab07d2a70032004403944798a46148423c40cd82de07040664cc18aee3302b06c30f2171582e1c68feeac1336743c855fb9b3a0d7aafac31d058952f60118011281d2f96016857117ca42ca953c38d071e53c273fc7050d0925c62bb90b292db1c9c38e86ae92d31634a5e4911838a244406980ab2bf5244623a91851221259621084250a3602a24b0c09112bb175473f479192d21e44b0189709147118c45147918f2225a2462c4b509b9228e1c783912be91e4646289692c0e25b4a40896112ba4a9c4b2879111454a9e28492a7034254da3c8c4ff0d7a052c0e0879123d548362dd8bc2a32b02a47d74f7783964baa17cc2f904213d1e3a491a090db3ddc7a382cf1e9d21667cf8e8104ea3c923c8c38d072620ac412879110da05ac8ca80f3238d203e906880f10b1581e2339516ac0b03ec339921cac070734b00c5152a6d57fe0e69536a9031a3ca4048c5aa722312adcc39107261b2cadc55fd8c460e3c1c880c308a957ee1c783910c2e1152afcd09f2112125c85555f787261344acb8998abeb185c22650e9818643a2af9c7b9228943d69c8916701d643d2af8c5450aa216ac6be55ef863a49eaaf6d0c7254957ae288818ea59f071c967546d838e51b29fed3fd031d1beeacb916723911bbe37d86ef0e7157a63318484abcf4db421455e58b361a6c9ac55e3862a46f2af0d10f031d577e2cd868f26b157762e7833d04e1576e2098286ab07185c7de4eedab063bb2aecc5c10b861ce2a35d4a728d5575e2bf8f0f8cbe1a1275ccf0f1d720b4c77155d58e3a19b2ae9c7430d65574628e8422ab9f03bc882412382465512ae6c65f0909572e39787210d65572634086830ac1417e3a7905eab8f071caa5813cab8b41742469064ab831a4418255998b8e5662adec2810f6d56be3a2864aab471c7c397864a8f0b123c3c25599a77e09ac04282a0aac744f47e350978c2e425aaa2c68f099554b62fc86488507171c1418dc4a89f0474a274e698d3639a2a6acfd305a23b62776ceed1eb9527636a8344a5d30a9c95892e9253d519621c9586a8c716bc3bf545f8422437c02d90eaa80f160c34244e389c6121288ac6912229484e0e2809724254f2e0a4816c9c0313fc70053438a8e155c34253358952507a994c18b26694c262719318a4d714ac93542c9a4ce0b22982c7510bfa119c32452db88ba2172196c14906594a3e32980db2685035601f9598819f033c0c980d4a493128424f8ed8a3d31cfc0a584ff04954666059952ca31f071405991e92749448e30b84630c950fbe1f78f66a1430b5479d508d9892303c65650858a8a1544342426984d20214a4e506b842e08647124e179c2e3e0282fc317209b1a443594fb78382492215ac0dd05693d6e3978f7106053c362d986469df316b42d885608b8b108c2e2842a9def53543f24eedab0641341688ef89d3f417c83584991dd939c60ee95449c9b09ec60a4dcf8a2e501a6dec691060135f68df86449a8b39c47db8f5b04ea3a7a6a0c439285934d62b88be517fd34c614093449a5300fca068177221d305660a8f0d211a12648504c159dee1294247908498031844a314be1861a07c47c04bc383aa39325bac52b0a5a057a504c575265253da43fc0db093611de32984768c8700ec01c8eae8c430c7c891451389fa4a3a263c68f098d133e1ba86210e7111ee8df864a81d3115ca8b80e882bf164c1d4415b82be056a1ccc03d25b503a6ae580e908f6300486a8009233e4fec022852517560e6452a8457140a284c3a58643083217e42fe8bbf15ba140404b8c3c88f7300443f439981d214942908bb70a220e62222c11f0797071c09d439981d214942908bb718020e641f3815721aa011c1ef439987960e6407485250a422edc6008457085611146b143df838e063a1e5c39901d214946008715033206540ce84570122029c56e8a0507be1754210847b04ee133c5c0919b066632fc3ef877d0796032a267c5250a422edc22283510d0911ee0b285211946323c0c38c47095600e428287f510cd0f7e1cc80e90a4a14845db844518020f7c205920f0d090f7e0748d5f182a0f246ea40e99802115c074847b07be0e648cc86f70d0911ee1ef80e90a26133c23d451381d214843a58d28899f0c1c267871f023e) (ReplayFast.packedGroup 6 0x39c225fc897261e076c0ee829b034a1c8429a8897261e076c95281dd053602ac0d2872f257a1c8430485e5082a157c010855503ba104c2848faf29561214093889511e223e447b88fb09a212fa44bc9751172242c48388eb1b3a243448e8897012e245c491919908be243c2308e86922f259448e890b0a9a003c2fc90d52981244e74382751e5d242e483800f003a02a40488d9d121a225c485891d24f2146449184612332243a485c89712162494489891d1216241c4758d9d121a49e49f68923121e176c3d8490b9b3a24340e1890a9227249448c8d9d121a024448388eb1226176c491894123d222e2489cd9d121a1cfc0488e01121725d445c490985a205a2483c917124a241c4bb897d11720d3c4858149121217f46ce890d038652ac04883790fda1e3c4898168922f25f436d891693071754a554917924a22e46ce891692fb24244a0d279123924264b2890906b222e2484c9071212244e07d89129213367448689070386248c3a0897706fa1f943eb8965069e242c0a4890906621adc4be891c9213367448689070386248c3a0897706fa1fb43c791c5054e24240ef81db09f225944a08605023a46e4182497d9b3a243448381c312461d044bb837d0fda1e3c8e284f912ca25043a3938892cb367449289751172245e48389171232154c1af49179b3a24340e189650fce217c3f687e30f1e1fa43e7897703b6052c27f86bd12d205ac26e82d508d64454acb8909253e245a4bbcd9d121a076c1849115121125d6a9c891c9283250449d496989fe095a4b2cd9d121a077c0ed886b060e0c248de89089283250438295371239251e04894aa9283073448e455382c2154a49dc54d0abe1a12373c15506b91b96373870b0dc924de2ca82352359088611082271e31190631c86412aed244630c8f5a92033ccc2478f30919b15dc2b48f3690733b449248ed281fb0b7441c803701f91f4639787210d551686809901d1d9a21a479744bd8d1a1682050c0110646233448085510abe14b40dc874b0c2e55dc33192670d1619b42a49159018202f492886d1036606b40788025014213e435b95970d9e36cc18e8307015612f42008911238e1f42050c1a5035a063c050835c9243010403947d192420d9c4998bdd17162d8450a8b7b029e071415387d117b124ce39f936306f524865cc8b4116da2dfc9748b9c92232f445c18bc514162dc45a995491729240600889010c2e1d2c19280c108c6192c2d585af075e12f41f59589001e550c86a8e569203233430b874b064a06e40d981a50a5a1a3cacb955f0e72111c2208901001e1534aa193032362435427281870845240600881b32abe1104acb8617119a0c9406080bd034a06b492893032a5e003401e93fc919b118c46648ef80221b4436a9588919b185c3a5952d1199238646e806b113d233630b874b06460d942fe8648919716345e148c585a64cb2458c4a3091a420a451c49f093a1224843475789fa14045ee455d8c2e041a2acc1c3038227fa2a9c1df03ba1b5c1a2454b8386070445044bd8c2e03042318393875e11321c8c011036602f4060814101aa04f21c7c74126dd0e363ae94ce80a31d2c8ea404f84fe4aea011c2350b69006634484bc802300640088273009d004600880192c1d00461c680232c1200441c88757135a22c4b04953f0fd6215c4d4805108be4eea1c6c3910aba152c2ac85531201008e1c888b10b66582400883910eae0e341c781c52a7e1fb43be8023114625f422d92e501a50e461c885b3071a0e3ca6e4391802200642a585590c0e545caff804f082a4b4a008d6031162580c1c889a9071a0e3c2d988a30bf2004422b90b500ca16ccb0187432c124754488877722c655ac0f789211a8625f21c8c8c52c060e4a00fc45508d1004600f838d00220e444b243938046117cb0481c50e8256e44d0839300ca034c3bd87eb2a7d0e4e1c995971332263c236838d071e0e4c7168ffb07723fb2462d603116122f652d86ac9157025c1238e78915341ac70b489b88ea491c43748878d220c0a25ec46d0979220e1db8ec6907f3e8479382771fc9209e7d08f2704ea3a0a011c0b30162008a00cd481003257fc4c784d1003257fc4cc47c7891e420a3d8c60d25b504062448ef080330064080479584220a823abc73f135900663ab80188f235714251848b20dd1d5e20a95168c8706ac09e401980320402297c39f2475092e143834704e106fe3a08632820357dc4c740518c1a183c011c97d2bfa248200cc1bf0032145415284d109f2265428b85092392545c0808051128e119c230814b0d7a0dac08b88a9132225d40e0873d0166183401141bfa90226640df8517119906fe4cc951708ce545c0e6899b0a2a11844ce88ab12ee1cf40e080b30c1a1d74938926311c24bac3c8410189a2232a028c4d1130d008e290819f0f2a20fc41388c48033520400c87c70aba008c2a594bd130614bc3428101058a0c740284101820206fc16e824a8a5f1f1c28a898e88df1e2c3f383788707070c0a5816a84af1af439f86e084970e3c1c99055096641420dfc38f07263d0c2598f3e82030e3c1c98ee109663b7200cc7c700320404a408932820315740118101058a24ec18e869125f50406080838f07260ed479f904f1d2a41442bb865323a6507a080c38d071e0e4c82384b3208902de04b824a80a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f944a09312809b22341aa89ab12724944026458b8b161e4e12788ae8b170cbc12782e712f623fc46882470382025c9c1924724c10cbe127858b06ae26ac2c5834906a6093c173897b11fe255449c824727061ef43ec832f054e22e44a4458b855a093c45782e70b1626ac4bd835106b2255447f82470f824e0c1ed87bd241e1f6490d899e8eb70b9c4ac896f06a20d644a688f5048e1f049c183db0f7a483c3ec921b12c5162e2c5865185ce077c0ed896712f6252439f8e692a7e14be4cb87ed102a14ba2c5c2e712ce25ec39f953f0fda1f943be916308ea55c403288e503b616cc11e42ad934e093e00e82e70512005c06295392c0e52c44bf9603135e22cc46981c10a4a0b9c058852706da157c010801d0ab624f42c5836f039e1d543288957029203e44d181630db206f4087819f0fbe4ac4ac7894a81f314248c1404d8292070429282e701620db40e880d10f261ddc3bc91630fae20343c593831a864bd493493cb02d2093c02682ad09fe03e43ad880526ad19460e082e70aa60d1c4d18903029613fc04b957523be49822c5c93d135e22cc46981c105ce1844292888f06da0d7c4b585530e7e248c4d1922b0fda1f943f386bd09fe024c04a878f0fc620548b1885f107a1b8437181472282137c91d8d430b16194490649099cde24247405251812252fa926c2e70c22149445d81c1127e0db41b2835f125609cc19385530e7e498c49a87ed0fca1f9c35e84ff24aa1f8c40a9163107a217c370856d09be48ec9c185890ca2075a91fd21f04793a8e1da8ea2a43f076cab59542a41754e4457520988b625fa8f0c85312a9472e17388a112c6261c4a64d638afe358a8e3c57b0d09471615886ab213a46fe2bc8606a35b0184971519d89fe548a8cac0972451463e823818ea31702342e8826ca2ff0304012490d8d7e24328b8c14b23b64a6495c516f80b224828acc45d138d452e2d788ef0d9e058a40ec81d1099451e39787210d5944ee2ca81db0af61a8c87e95770b9e1582011c5950045165e2cb955280230044ae35135802257222f7c0110bdd44be00895f0a23b004495451078022518a06ac01101a93be60088ef897cf00445f3439980220e62367c0110d9d33360088ccc9afb00446be415b8022056a23dc01108f543460089546a19f004493a50cd802254623bfc0110efd4326008954aa14f004491f50a18022564284ec0112b1117ae00885eaa12b0044853508780225312841c01127dd41f60089134a0f30044a01506f80224ffa835c011252141560089250a0a300448a3504f80224272823c01124f93fee00890c89f6b00448df4fb38022441a7d4c01122dd3d7e008913a9eb700448ac4f4d8022433a7a1c01121993d0600890d0804b004401245618022158279fd2b924a61b9278cc6dd0a7521f62a0887c9e2b4284792494583b647047c782e712761c1409a8f971e2a3cd47898ead03e2128418e89449e2b076c7c791c11f2e04d449d87051e7e3c540ef821b1f9e3c648184f3f83be076c7bf8f131f1a3af478cc2d1094224ba78acead04363b52778c037118b195446247bb8f76452a777c7290c951ea60d787a89dbb077c0ed95c09163127c45841bf8c1e06fa759c45d231d2f8e2958be285530714ac6411182220aa274cc0b3241526b692689ac96f707345bd47b58abe1ed24b8c03b12e13a569fb8c829ce31b2ca344e6b8ae64cd2716c1c5299d385e3459560809f02040274c6781d2319a678c0e919e135460748d50981303a46044dad81d236b26d5c0e91b55326e0748c9a986b03a461a4d8981d236226d0c0e91b4135be0748d6e9b4b03a46d24e0180220a2417391ca984711749044bc389fe51125bdd4b3288526b62e5911c8f6b1a5489741d783ae1ed24d4c4a71e2926860e192c2933b16cca37499b91523c4c793821d1c092666a758f2e9227244c7d3498f85a23f32470c1db222914661ac8351131e26441ab82e711c223d444a81c5061e0de43f6877d0a3201ac23a451986b2115c28c88fe91c30d64173821506ae0d444c78991048e253444f81c5061e02c41bc87ed0efa266404888e1019526660ee85f91f5d26562b785dc93230b9c494824711d9263e10a801703b607740078f1d1efa08640398e1e930f053c960462d838a18b24c2c021001e04324c1c0fb114d25f60ef81db021e57024bbc379060e46f24bac8d109fe267a4b2c6b70d7a1afca4b49418fca458c3f6836d01620714437892585d6067a491c73f2a7e498c448487790ee1fbc9314917806a4cf2464c4fb119124360a49604917f22fc45cc1df03b6578a44bc091130512fe08f955e865709cc00e81dd001e4652173c897117212fc173892308d10ba63038fae85cf12fc44b88b912f6245c4728923134e183429281df03b60774987829b115e243439787210e5202ac0d692bd068a25244aa82e7243e259a173c36b03be076c0ee8741038a3f1c7d38f8706520cac17382e92339248e0ed81dd22e1245e44b81db03ba45c448b491daae60d6a48cc73f2a7d245e44b84bf1172076c4bd89a7115e24348ab8f2f1f0e019410d8d9d23c2259a487c0b323f1243625f88af097e225c45c845d12f5242e7a08f4d059a3ad2483c1df03ba506247dc99f11a213f44c5438d838a1d041c648eb930a232447c895b1326025c8f447b1838a1ec245cc0c30c46) (ReplayFast.packedGroup 6 0xb64792458985ce250c300894a852303e46ce82eb03be4724173829108ae545c47281f112910a4617380b10b1207c44a1894b038a0a44307824f258e18c4988827911e1162617380b111be239c0e282910c1e093c9638631262209e446b42eb83be076c1754291861e0c2446d425583be142a123c1df03af3f9c79382d31f7d03e612380f90b66487c12a40f99b3a077c00b81db001e0a444a280730d4e03e48de81d7128503e64a286a701f10a4602682471126237c337829111d21d2c39f953f0fce217c87d85d50dbe1af435f88e30aa62372148c7030df243ea123c55f0a9a091c342425583b60952123c703048e0cac38280210a9a003c2c3810d21aa162447d82910df21bb43818705009a14b42af809103ee0fa42108f670d1e1ce421f84be8b13077c769898f1e69161e38295fe84ab08f43538238848f1be4382824725de269c457835702ca09522a5d1cb11e914be7848dd91de90bfe27f9170848f115c123855f0a9a4bdc34242e98e9a439c0d285e4848f115c02682470d26185ca89424783be076c47289450d4e1a7417f894903af0b9c0ed928881f3076c454830f1e4d013602681d701f2091c174450b9c0a0cbe95b8e2285d73dfc78982d31f25091e22b845b0a72256207cc1d701f201349048247009a075c93c82e988b625ea123c1d705d60ba4123804d08ae008400785fd08b604344b980fb03be3ab4761864705960b4c76286a729a90ba60eb82e900990bae1bb824703ae013422b81df003a0774007836506b602a4ab981a105d6484446842eb83ba077c1bb836506b655cc0d0801d0ab6154c1fb84570042003c90885f9084e1c1408688ff1316025c07d8e64848f075c123804c85d3116c46342af89fe47a444b9254848f116c49641d79b3a075c07c88b3009a115c92c88ae83af22442a581d7116a228439f835f0aa622b444c86bd0296581445341d7915e526402640f9809a117c22c88a480ef178c86c9356809b0b9c026860f03ae02c412380f900ee259c4d59541262217542ed8091052352ac47f407781f2091c17381d70162013403b860f2a72230c46a9541262217542ed8091295622da07cc24700ee013407c82e7135623441a9834923c223fa07cc24705ce013403b82890c4e52c4a9c82e70c1e235439e8291068e22ec07c88c10eaa149c1b7855f0ab6233c36c87390d0e3d2445f42918c4e153400e855b03ba003c05482e9116d091e17381d7009a01dc123835706aa0d2c46888b71182261c19788ce848f0b9c0eb80b1009a01dc30781dd048e231c4ac83592a824c444b088f684ab0b9c058860f03ba259c468954126220d642ea80911f5e23fa123c1d7009a01dc123953d1185091e36d804d2a7a1d6a0ebc0772416224203bc2e7009a183c0eb8255114a22bc44f80b9048e01dc45a873d05220b9c0e788991172227415392f50fba4bac3df914911250a460a482e7017214940ef81db0a9622841bf87ed0fca4d948b19313021e0a4434382eb060a227203bc895029222140b282e70c1e077c0e886db06aa152c4508899130a47cc3a0922706fe260c2b287ed0fca1e3c40a916302d249a491d93830b7e161c03b913100660abc757424782920b9c4298247116a4e0c3de91630fb21f9419991fd0d8a2284456832f8a16460a12ac32f03ae09540b28362865f01340eb8255065e14bc2c488ff0a2a460a2c4c749002e15541d6836f03820b9c05882890c4e52c42af80971f6e49844aa894f0eee149c40691f112a21a3c39c86cb28b514be17388f51f6e2532197c2e701621d048ca953d11ed095612a8355009a075c0b281df002e076c2aa824f129a25644958985065e3b0c15389431cd20ec44af839f1d910cbe07d895a849f0b9c058860f049d09566ce8254855b3b6476182d31d5909560eb9324849f550444b931083af01340eb824f04aa0d1c1a7896f2a7a260212ac04d03ae093c12a88f7120a0d2ca9e88f484ab01340eb824f03820b9c0588553012e498498887790f1609544d2893f2586264a12ac01d02ca003c05481df03ba0d2cab98145121224aa127c16505ce00740ee800f116a0d3c1a580a9112a22844ae922683af075c44c81d70db60594173804d0c1e02c440888ed068e493449641d7809a1cf42a9832705ce183c0eb824f0162070440882ad02961af4b0288f8849f1cf417388ad112a1af427f85db10aa22020ebc04d0e7a154c19382e70c1e0db413983470a96093c45288ad1142149405c814b0d7a13fc92a837f101e17643f687e50fc620548b1883d23b648ec9c1858903ad093e2a9824f09fe258ca9e8978849f1cf42a98327049e258c4b2814b2c0a256a0ebc65703ad093e17380b10e7a183c0e89541262254fc2eb8093012a1fb43f2878f0efa20548b1814708ea45dc148804904aa1ecc3b08387274a222a026c24f065e01343c9852f12aa23442a98347069e07044cf8967135624e435e865112ea495c2ea87c08a5f1e4c026832f049e0b9c47f895511a2025c2a981c124c2267c3bc814b0f1623ec0b642ad91e6154c47e404d849e22bc2c5832f055a093c0ef81db12f623440e0804d12ce18444d585fb12721f044a4897703b6077c17381c10f822524734852e8f830b9c058830906f21fb43be894701a1184612782ad0b1625ec19788d1009a259c0a482e70c22149449186510e7e)) (q (ReplayFast.packedGroup 6 0x2e427d84f90e6a1cac3918527035206c4296818f0122028c05389cf15ba2bc4194835715ae466457785f90e124d7c63584ab1aaa104493f95ae88cb4d4c2328359065233da232d353049e02e427d82eb19ed0cae6da849f0d4e370205cc24f09f206dc293852b035206c439885290a5a2edc5ea8aeb014e0d341a98359031e2e245ae8b9d17ba4d4c35f873f0ce60cac1838309061e2ddc5598301060650bc9d581ef164a370465d80b909761f0a195c5290a4e2d745ee867326a603cc19584891a7a10c66e0836d8d4e4ea2195c1bb036e06a40d88d3f0a52149c5ae8b89063a4ab45bb82a71a55093e29385291792149c127832a86970a948e4432b95c20d645e8424f82ca13e4293852b035206c428f852d0d7a2b845d58bc5014e0d341a9818f17062d4c5ca80f326a60da40a7873f06564ba45b8911503de47341a5836d049e0bc41b18431275231fc16986a7197510c6259842f097210c442084e086db0da40db851f0e6234f41808cb3054a10c425d92e722890d2e1a5852b0a5a47340f7935301e6149c5a9836d1aea30846b884d5275235ac119939707f20ff45568c7f198635346c181e525090db62958527178a14b41cf8baa86c7349c2598d1c849f03cc17893a919421a9c127434b8a56149c5e2852d175606dc398830303de0e7c659432b8a5a149c5d581b70e620c1c184830f16e22ab41808303285e0a940f78b1b228a4a5c6a143298a4e14ac2948ae715d611b457042eb8a4e14ac2948bd917ba11b45e842b385660bac9cb8cd1195609e464042eba7ae09ec15742e99a42061c1688c628567310c60f8c3704ee135461342af9932135464e424f849e3732145c52b0a524d4c9c694ff211909f607993a884ab004c039424f85a634aa124d31d1a55091e6e082dd193907ce0f98c7d18920b4c62a41f3981e34dc1688cac83c71a34345872f0bd64c320e8c31d0d2244543598595242e083c09f90bb2299067e0598796829b19cc28086e0821f17b42ff877e81fb022409b8f0681f311745e740b784fe060c879404d8ae612a436e939b10cd007600781dd03b6156c00e854d05ce03e40cf80b7009a23b4470892703e23df4789827704ea3e4473b8607015249e449c404d9b3a09cc07c80b7127e067c17382550162013429681db1256071439f953f0fd21f943e7916303a20d7c4948165021e055c07e8be103e20c348a4884f25da24f405081c7108a24c207ec7d701f202dc49f82e704aa077c0ed89271cd224c429181e301fa0a2c9898687259103f607c80b7127e1afc0cf81dd1e3a0ccc10b8219029a3e8470f893b026a3ec407e8ec083c7076c0ef89271cd224c429182e701620db40ee8f7d1efe0ca44be8764821f24fc494892b05ce1cfca9f87e522c60714058836d0abe156c49a86d90a42053c3b2810f03c63b7449341e385ce02c40f89149022e213c437893d12621d2c304868f0e7107462a9834d126a0abc45d40b781f207440f180b71131078e1ac88ba816f067c0e880f9009a22ec1ab8519125624f43a080b683a303e4026889903a2093c13e893c83a3067c17380f9113222240b281df003a07440ed81dd001e02a4476832b258a025c455870303c639e473b8e811d2609240f881f30caa1f24159419f81f222640cf824701f2013400e81dd001e0ba4476893f05d624ac1a58357132222ec05480971cf10bae05b8741127a24e430b85b308ca56ba05bc37711da0b9c05881df03ba54fc3f287d705d622ec1ad91952ae6115c0a281a1016e24e427c87470a6d0bae47682e706a224a490d924f12690ba607c819f127e0ba449e824f86aa24ac127845725ee24e2174c04d04fb1d142fd90fa84ab03e444c419f81f2226407c804d04aa067c30b93051271067e13e825501f2013413982e7016210b449e892b0c1e1cf40e291fb0fda1f943f787e322c645dc43782eb069a24a435f82e905ce0db40ef81db0a42053c41e819f0c221a1c0878305124d0bae36d835f11760c9c2a9887109be24d213ec24701f248b449c4255848e03e402682e704aa48e413e8349127a23b4494898705d324d49f6893884fb48e407c86db127a23b41b188bb0e7a176c2a9919d1269095613e82550c4e0bac026842d003a003c93c93ed01520ba447a88b711fa071439f837f23d213fc35e87ed0fce495c3f1885f09be450432842e9a7da49e430b854b1186258c0a584ff2aea1e2441284df07b60ba22a5c6db06c2077c0ee81c50e7e0dfc3f3885f0a96233c31680b70cae051435b83448caf2574371462d8db61404475454b838a1cfc2a59255233a23222a5c1dd12b909f617586db01f2013417381df0a9a156c0ee86070cae3ebc1958091030e06340b2893927da46ec8be873b120e1a4c30785db0a963ce47e88ed7206609f431680d912a615ac27d91028d270b9c4b589a312ae071477b837e8caf03e447642eb809a118412ac0f91271091e46c80f9848e195c07c804d03be550c6d991c905d60954349806b11c91a4e173889303e2227232bc24703b616cc91f465198be43648934611924a210a2c5c6cb28950a4634786ae848f0a4407c82e703be472444e82eb0b1607c412383251125162e17581df0b1517967e3901d05a63cba2c4ce6f1d020b4c749429181f2077c0ed8d9d23920bac14883252ad6524412385a300ca16242c5c2e51fa6) (q (ReplayFast.packedGroup 6 0xb64644436d859e0b2c65643698b260ec2130c28704c20d7a0c8c57705ae0642195c5770596064218ac31518260ee46ac432986460d7a190cc1b05a62fd218ac3c3076a2ff2189c5950b690bae1e183bb18150ba69e7852b0a5a35646a683d925a22ff2159d3ab031d0abe2e387030502181a145c0332659093e2ba82d30321074e294852b03e645ac1238c6a8377564c0028476836315d4169867c832703649974191a8b2492c17141158ad200e41cb40b9a73a35e2047c0b90e461cc43598115011e02e452d8d090436321a08ac3250229044e56782e2817302e408a85b30a4e14b41598a1319e502e604786a702261c8c29381a9017245445ca830f19b504560898527155903e607c8baa8227023c08a8583022612546e9414f9a4234942178d1c822b4ebc089c08f26be044c6aa849d1b69044e047935f0b06044c9918c6a8227023c9af93ea811f1c8c39584f9011e0454384408f811e053c0899398829f149c2948757029e13ec531414f8a52149c3ab8a5e822b023c2938529022a053c0c881930eae17e45ed41938a4e14a452f419189f613f453185f914c1053e08a814f0a4e14a4296819109fa11645db4191822a053c04784590a4e14b452a414f8362053c9a98193095a06420c9cc7d1b6212ac0c941b1892612446d88193881e35920a7cdc11b4612a42078d54822b023c2938a570a4e14ac2968bab178a0e7c2ea81132732149c2fc8bcf0a5a2eac08a8a0b01f24e948ad862e822b044c9cc85270bf22f3c05c85a3022a14b42938bab02264e642fc8bcf0c1a181457085d524462e5429387230e621ab41908aad03c2321a08ac52d0a4e11645d54113811e149c52b85270a524f52068c097141502e62938b52811f034467681130376034412784f9036206a4047818f017205949cb840b186610142ab91ab029e04540c980db199209dc6df411589f206c40d4808f031e044c20581bb195632b436e8114832700e42bb94590ff61e1c08282dd196209dc6eb414f9aca35546b08c910dba334a089c0d1049e13e40d881a9011e063c9af8113092a12ac6c684051aa9044e27c81b10352023c0c780d10a4e044c20587030562326433082e916a5044e089811581a2093c27c81b10352023c0c7809102ca149c294852d14162eac5e48bd10a0e0d441ab883117062e5442586c5029e466408a8c99195630cc20285b7132a3242089c4f9036206a4047818f01a202e413985270db64d0c6198c991b3609dc5a98cc7287e0ba2068c0d10326093c293852916a62f2426a81130516091a0c9c24f092a31140dd411381a20f6c9af82ae81a3093c27c81b10352023c0c780910172149c294852d0226034427d8bb716ba284405982d703c22acc0c98b9d0e7e50149144193849e12540c940d1849e044c250849509f206c40d4808f031e024405c852701a2074c5b08ba305ae07840c98ab883a706dc293852b0e6214a41a8835716fe2e745cc8b4105ae0b440f09145154a1f6c410801905d62db2068c4a1092a06dc293852b0e6214a40e980d1142a27ac507835105ae07844fa89c7104627cc175c319060245ac69e40d18a4e14ac0e282eb016648a4068870d0eee1dec40687eb086a0de416b839f16b10bae29385290a5a0baa0e9c5270a5214b40e981c508b60bae5db8bbf16960d4416b82d1170257cc1bc41d389421254293852b0e6214b450a89eb141e28141a882d703c210bc4fa89c7104627cc19287c503de32ca0c9c31f032606ea089c5270a522f24089824f0a4e136426d811483274d7c69e411594162d4c5e882d705a20d441ab8b83172a0cc40e287b906f1044e127803703a60e2427c81b10352023c0c780a3013a02e40b285270a56147c294852d14162d4c5d58bc9178a0b5c0f084d507ba136c55682eb172a064c08a81131a9203fa175c52b0a4e2f142948bc906922e0c9748b7106261ed48d58d3c8567149c296827d8b6611a2127c08f189d07ee2b991d328b106ee0478191095a12542558dc1274235920c8cc7d092612a463593a118b5023e67e808f0a4e2d4c293808f03222e541a48b830a56149c5e2852917921c8c0d49151060e4ba418a8b708323149c294808f17924d4c0c88bd10a562f142968bab0a3e33dc26b84b71416064e1b380b3123207140fd41918a56149c0478bc50a522f242968bab26a6061c05c84f90e561c8c28f835106ae2d4c5c18b9506d21b140dd87090bf22f3c0c8860d0e822c6c3e98b71049e33dc26a84b3096a20f438d87e510260dfc0c98436849f149c398942f155a078465041bb8e060aca047c08f26a6061c05c84f9037612242498c3b1b9a1c0c6e5827b194906ee9a98187017230dc6da849f1b821c0c6df827b1939023e9a980f30a4e023c1758b6127520cac69e81bb26a6471c64e86610596349a0ddd34b1b8212a46aa408fa6a602e4293852909f62d74339808f06922e240dd824f062e0c849568b7715660a9c0f08c8883774d4c13e81bb1b8212449a58d6483774d4c27c93ab194a0b2c69384891a55023e294852709f62d744cf8187017209cc0dd81b70e4606c4398835d173a0ca41838309061e2ddc55983010606081419a82bb03de415404783f31df222f2194c5290a4e13ec5ae867326a603cc1278329091210c2194c0f306da3732127c1bb036e06a40d88d3d091234fa05cc465049e) (ReplayFast.packedGroup 6 0xbe246fc8d50c0d237600a90d091b71c9c38e86ac80bf020402f929289b3224475a405f810212e40be805f09b123660e38844918717cc3a286410dd2230a46bc375052a165446ac77f08dd234e2a9856091a304dc09785ea81fb021407e48cf826e232609781bc918f523c83748c3896a1582460cdeb0d6215fc3bf48bfa19e06f245ec0e3004922264448f149177014ca3048b98b063c3a45bd3910586048444348b58e8622ce7ad8708915f18348f948ad85ae0b6c79d48ab9e864482453c5570585223644689ce914b3cb479a8f31071239ba450d4df2035227e16b8f2e913b1c7c3978648913304640784897a30234e244ac11d110d224e3308ef891230b5c16d8f6883cf4d3c0f3488f86760a1a446c45b15b9222e39684f491130b74a6a48859f4a400a440cf351f5609dc81948798aea00dc99b4871a5aa3f92429cbff108744e478c4841806631da2c6c7330e4a1aba0eac27b0b7634d20ddcfd71f023f940ea858d1fce06ec7f041718b7605c2045c08b010e146241dd0290dba40ba411c39f1ff1204e26d82c4802f005400b80130b56452a408cb4b08b22d7a13cc27910223a9413a8fb8902309dc13d8e7c901f17341fb480da6d60df23b8c07902ce00c404d877100011e0636784f483fb15b436e81fd1e31150e1b888ef064110be7998ed105a23f2a0ddcfd903763f721c4c0db02ce00c42178781020906ee2b685bb07121354329883b0a86201440d81ba8fdf3ae416e82d120ad1f763ee82d705963b7a3eecee905a240fa3ecc2d105ae410213cce731eca09e479047d38c2e51c23e4c9c708b62aaa3e2d4cd1f7a53923e1c1a524891f061b9811d03791efe3a585b323a91ef60aa83648f7302f423447b5864a1d340e68691023a44549be86b28f6746d42e384248f2f15e4a884793866a459a3c5c4c109ca139c3bdc321011e50923bcc1cd0ecb047c09e476180be016c0de475b81de19ac62847498a3e05cc0de47398c2e118c873845128cd1cd604481bc8e631a44772472b816618349384723864a04fa047c08f23591c6e047913a8b2f023c2cb40fd811e03f2386c08f231d190604786408ddf023cac046e3811e51aa362c08f2bc11a4e04795d88cfb023caf44663811e4b3a32bc08f0ddd0046047801084d3023c13442c9811e0b22267c08f099d19460478d288c9b023ca68462d811e55ea308c08f27e117ee04790c88bd7023ca53455f811e198a2a9c08f2aed152e04795548a5b023c857452b811e47b2294c08f2a1d149e047958e8a3f023ca064519811e443a27ec08f27e91386047940889b7023c93344d9811e4142076c08f01d9135e04790468977023c8db4299811e0a6225cc08f223d12de0478878896b023c8d444b3811e437223bc08f22d911be0478fa8886f023c87e4435811e442a218c08f22850f6e04791108763023c878436d811e19321b1c08f21d90c860478738837b023c0de4315a2ca53f2123c1c308de26820f9c1c7177a04f20e9c08f0cc650c20d4c77f0d5d053e04791ad075902e604781db0dd21bd42f691a90ac1023e0f9808f029e14ac29683b3078e4b446bc408f99fa07cc1da808f1a120f340f9408f83e6053c0478d030a5a50b46b881d3035230bc2098d8301720e120e9c1f3072a091c24581d28173053c296942d01721fec3d3912d19290bae02b8235242907ce670814f03e64c6c68441f383e61c8c39885a30d550ba62a885490b6907ce17493a903e635649af8d550a5a053ca168d4d096602e4293852b16b10ba605c81f31ab23644295935f1aaa14b40a782e9285a35342598b4e85d307cc6ac82e91a1107ce990814e83a74d7c6ba41a9811e1054681414f99fa023c68181f3029e06a45fe8d09081a0f4c60541a983a62dd40d482eb1805053e1ca83b5029d091e6c882471aca31f424593531b81091e6c884a3091a4ed462d41f3811e340c1ec83c307aa34240a78b752799074e5ba8315029e35e20dbcb3f073e2cea0d4c08f081a340a0a7c2e91a122dd460183cf1a9902e60478d03036e06a4123813b031603cc1b6814f03a602e4071810d001207cc295852d079e10c20f9cd4d07b64ea205cc36d048e02e40f983211911074e0478d03031603cc0f98047021a038c68e8b752751053e0478d03036e06a4123813b03160db40e980b903e614ac296839d062a1004023840d021a038c69b8d2706c6053c2468ba686430c841e78d1a86db091c0f9808f1a0634ac1d88c6f0316038c0868009008e4ea41ed83151af1091e1b68135189e074c05c852d048e0ec421a942d086e12cc6c282dd192910de05c81d3048e123c2958527178910d605c93b6876302e46e682dd19410ba61e682e8817302e40478d032782339a05cc3b11a1202e499082e881730ec46848395279e0f3405c42af8afe0aba1d8c6a706d9074e235935f26a6074a1b6c36d19b5092600d826e83e70ec4168836d191a0ec416882a503e6342412483c1278e0f645f741f381e60a9435381f28763313c64382d3011e340c9e08d1286db10d423b808f1a06062c1b680e3060e06dc0d4843686db0db41d88d36886b0c1c0db81a9086a04f223bc477195a0b6c624447785ae0b6463e4465807e043221bc10d007e050221ac08f2782340a218c3ab180510be86b881717e10fce016822314110f7613b85e287b714ac29683688763)))) (q (q (ReplayFast.packedGroup 6 0xe5c79d93751e4935ae1e98d6a9b1b0164a124d858e4e1c743554d83aa0a3ce26bcd18b1f5d35d624890a29ae316041cd4d6b877640026b2cebd1f0612647c44d61aa0e35847f784a9205130be3a18c2e9ac3128c24f8ff0920324047564d59a49220e425390349aab3e34818821b1e6935362a486069a6f34dc7f94d49a15242241db909a9a872adc8ac8aaa9a7f420c2294d3d9d0a00c47634d39806a39ba69bcf8304363ca269ac73f121d1d6676a8f3705a23f3a02fc75900bd150e3a58542817317fc05c43f385b20fca1c8c1a5072117ee0e385fa92eb06d44ba48c78c6e231a1eec57107b934ae987911c9a271d046894d29806a4e9a693c01d1f6532ae6558cd6983719a460d4d25803a158225ac1ef0969348624d928e9a3b1cbcadd4d1b84f634d2689c5a72a3d17060e395508a5317042944d09a9de42b2681cead1d8209d47334209a22e0824a3f4cfd9e523fd413d8e8499ef3ab476b827b1ccd339e6738ee7091e4172679cec71e520b447e049a7803a269a676cf83042e3ca2673c48b094a3baa3d9c5570f653386006852a99b73fdc79482dd1d8d334e7fb8fc11e523bc476344d989b241a25fbcbf71fb513a6274842496ef1d44a5a425580160952078c66101e10c0618094891e990bf65bb81db05f9005e3a5863b002e0c82668c28704e2332619a8286919718dc31e85951195331e8d284f6998752248534cbb8abe132a659c25f0689163646a91350b1932c61a78270995b03ac0de4cab909e085c6414ca5803605749ec4ca19c6e0f3c7fb4c9d879a3f3a4d3cfb5134d23ae3a2912f0c8a184c89a87d08113022413848e9897e047ca16814091c31a3cae948c38b6623a486d88e1118608ea470d0db0e8a23ac47048e98e8a192c64e864691c34c0489788e1096e44d2461c1ef109e1d142f985e7118623a264ec703228d32663678c959f6a0c8234bc697064132468668476991b1d2c897488981e62222078c65f01e1322e30c8e5e99133bf41da8eec985f1dfc4bf86e90641306e19c82c2876730bc60d8ffd07663fba643c761041d3206756821b1d7931fe19c861097ef3f541d98fd695a32b440f88ac097d710c484e42219c3608847ce82191edd247648e8364843b213c5fb821d042e2faa63ec6611f692fde4278bf70432322a241d2fd09061b5a637c1ef041a12d642784b498d741eca2392f10751222e0d7888a871312541c44c638906409a62dce4b20ea089c7a74c4f989e40c262ac3d91c513146162941a862b0c5496e4c4f9c620f147ff462d8c5a56142b04c49878e41c2622cf951e96086c831421f843e089478b4c438c323dc261dce931e7609d47d84c379eda39ba619c77f0a8530be7fc8feb076a4052613cf2f1f0e085c7ed4c219e523fdc1698fc0983f0dc40de4c1b878e0eec7f44c13805a4bfa607d3210d5913a61fb84e9085526864d0909498173d0c01283630279232e1b98561124e136c0924387870e232a5fec74b0d561ccc3a586ab2b7e2ff2601cc291a1609ec6414bfd8e4e152a5fad4d71fe92fc6abe826a879340ac1e48fee97df09cc9a28bee91073b544418ec888f71d142f9847a97df32f49658c2897c300e47564bd987a63fca448c5711c25136626c889105b23bfa5c4d5ff0826545a093c1270366439a5bbc92706012dd60d985e105412d662f0813a969f16bc3a585ab0d4211bc2a1835c959f0224a1b4a5b8a124e524fad1b32a76264a4d7c51128d926ae2608320934f174c2b049a5932608e24d1c08904dd2686021813e932f2bec59a8b4d18022d6a4cac5730aee538c7bd4935868a1b4449a49938b2a14b24c8c2950471263e39787210d5d1b5636886d51df1262eae79116930f164cac2498586e20c844a3c431128d260e39981b509992606368834492ef1c9c4bb48f591ea09a24bfc77f0d5525f63a2937e92f71c0c2bf89798d26181a4b2c5cf12c925de2e9892692eb039c40946d78dae51224b9c68d042519062bf86410d0925be4aa85268ab717fc2f689268a9b156c2a6860692d746cc1a24967a22e4a2a4b2c33d04d5258e2af91a292c30fb4873495f8e3a3bba398c74f0e61257604783ae92b7006c06249598ec2082a4abc4b50a591bfe37986fe92ab1c9c19c830092a70dd414e90eb00b625224a8c05b0421237600988dc929f00f4295494d8e86149a4a5c61905120b9c1ba874b0efe0c824a4c4b50421170e2e189478da2158246ec00911b91a5e93586970ac1251675d8eed079a1fbe75c87ef1e8a3dca4a1cebb1dda0f2478849418aae09ba49fc93f1d2e0f0474e493f879a3a8a49ec93d1ea60f047ac493d879a0ed47b1493b89f62e7249cc2bf068a24d636a856092630dd42cb9168925b145423440ed81da468a37fc6ff064124ae2cb83ac92530d6c1b286fd102655ca493c6990d2a1582492c28905ce0dd4131833b1e8606f2491c15b09e924263a1828905ce1a7c26791348b9b173419049078d3e1a941904905882657fa362c1c70d89240e7b78f57076e3d8247fd599053923f62e3856091f71c1c1b248f985120b9c1ba85c7052a237a47bc33b06b523d619d81bc91e70a2417383750dfa17b42ff855f0ac123c637886fd064123b604280c491d71c9439b8644820b4e1408248e98efe1ab2473cea71bca3a6a472c40d0c8d238e03f80a891c3451c98642f98b3a) (ReplayFast.packedGroup 6 0x42ec6ce85d09343367409f840b232e572c10e805f06ca25342e8ca770ba22a645528309151d1ec654b8aa106122a2a2e8c871097220fa2c8d3011bd51636a1a8ffc881716342e887b11b3a4de409f801d1932102c2c881c70216050484383ed212916469ef85908817087420584171ef6439a3d8c5d10b1a4de402f89a11b3a007464c8d430baa1ec423489128f6329e44de8a6f0f6229b264cc5790b8e4eb43bf87430d5e3b9427091349343174420e84171a11174602f85d1134232820dfd4cb037d26866ce858d193204fc10e801d13424a4c0418f7b2b56115420a85930b6a15ec4b6956727b532662e8805f1942007464c89a1838e02744d04c9980be16346a18d9d0b463262663c469133117462c6813f26f208748c381dd0ba2331c0e3810b212a02347058f7b1f021152705c13f043a12e42c6805f1a8611a44508a76998f08746ce858d0ba2017c70585450a8e15ec2be8f7b12da331c753845308aa0fecab383649d4f0ebcaa69420998f350c2348cc69c1704fc10e84b90b1a174402f8e0b1d4e462c18992a49d4f04fc02f858d0ba2087425c8e0b1ef616d42c984549c17350c234815f114250d47fc4cc7a9da405264ccab7143a2a944578aaa934f077478749299562134455645d18b1a4de410e9187023e457c347898711b216d42bd86af0e860d922c6c13f26f2087402f91870b5e16ac33c8beb0ba218fc4d38a77003a18dc2c68d9d0c7e16ac48987c908a60ebc7c08015038e24a24d3c41d1a11174609f937900be461c2e889a697d700743a591c90d221abc9d5866117d5269e6ce85ab0b5e32644d38ca19f5e29da64cc01d131e184c7da913523220d724d3cd9d030e00742d585af2526020c465854308de0d8233cc01d0e9604fc08f915d0d1e551414881a70cbe326498c45d1827e087425c801d0b5e17440e3810b212a4354046818b0851174609f805f043a12e44d38ca1230e118c650863b02be29dc601801d0b5e3e542ab86790b9e17446638d9d25a621c47b693231b2342fc8ba8cfd236234e425183970fe61fec40b87a71d4e0b641714ca18b5e478c8c58f48934f00743a5811f22ba551414881a70cf2197c84e48cb8e4e1a2c4d344b983ba010c04093331e8612e210ec1a5239d017e18a821d1336076c2ca944f0282069402f857929d216d43a5858d23ce3d4c6c888ca8b1b171c7ca405f93361654a278141038e36742c68f7b0b6a15ec4b6805f1c163d4a02fc13f133616542c685b50af625b42be8f7b1b3a513c0a081c7034a017c7b38ca11c1725341b24ca1933616542da857d0af63c5c8638ac91c16328416c94e09ecf266c4388f711ece431c7b48e0a8b1b04fc4cd8595289e05040e381a503b636743a585af0b1a479c10691c90d221abc9d586610a8641f41b2458d9ede3e744cd8595289e05040e385af0e9608740ed8d9d0e3625b4293858d21bd3dbe09f899b0b2a513c0a081c7034a3dbc2d781db1b3a3db48e490df0c3216327cec63b0c2e22347b04f958e9616bc2d591071e1e1aba7c0c59312b93dee4c7857b28e13dc64cd88711eda3d9c88b8f692516382a7b7d38f00be479c90a4f6d9d4a0d6a7b4c22304f638d27b3cddd044639ba2c6c35b06ca09942c64f65864213843124f179e2e3f7a7b1c68b23693d867978e2b04463f6a493c92706053d5e3118f569eb71a3c1d74f5781860a8a7a9c59528bd3d2699184249e8b3fdc76382b71f813c862be83128cff38d4702827b1bb919e62e585cf086d16464c785908a7b19fc29e86789e331fac42b8efc9e2f38bc1118f329e2b19849b84f0f8d461a742378553238d3c1e27f8a109dff197437591c69dfb176c3174ef78afa544277ac2cf1e4916466cd85790c0e16d42c888f09de7039c1634dd9858a44f409147c7a1061132297cef31eae0b4482441019bb214bc25081008a5f37643e3852e89e74bf42794d4d8aae3532778cbdf142a11745df4eef9eba3d5c2468f54830b06140bd81bc8a6f106c29b4cd3a0320f047fc493999a6222415690b917c1056e0ad84f682b3056449c4eeb8c523b5a774c18302f206f24bbc72f12ed32b6163948f0c21039e0738cac927b1ccc39286b2920724f44814ee78e9a4132356c7330e4a1ab2644cc890fdd3b962bf86930dd2181a70dce1b050d3b7e76384911d9d3b762a882b09d733b241668fc29ce73b247399004983f41fc33080eb81d6039c60f82c29d6b0b7479948ad915a3c9c76282dd1fcd0b567628fe705aa3efa753cf2b1e620e2c7924ea5866a3eba279c4f306bd3a8e3a186ac9d370b6485c4bd985ae0b3479243c997b20f2274bd1350a393a162528ec49cfb3c9c76282d11f7d1736a4785528b9317242e64d7984e635e273cc80f2802149a69ecd3d007200d473348ad915a3ab416c8ed89cef0b447e34e7385ba3caa44fc89f1d99372e6e58f369ccb086c7c94e4b8dda361270fc5271291386e12c835e918b23147bf4bd99c362f647f54e1b878e384e1e690189bcb3cb47e282d32021375e24090269ba733241634dcd8b9e172c4834dcb9daa0b7481c4635a2ea39ec31a4d9186e61a443494889a2ea18d66c882ad91120ab2316c6350c59370638992569b7f0ed47e14db5834a11526d8d5ed2599368e8d190269b3f12bc6cf4d39807634e23d9c54f0a8e1eca6cdc54f0a8e16d26c8ccd32172)) (q (ReplayFast.packedGroup 6 0x300a646c555191941f62e5907c917b077c45e48fd83ba23f245bc661116d235e0ed88d6802f06bc00b4c338e9630ca4fad34113e9224e0ef88928e93010c3a442098412515a63fc72918fd11ee23d86469e2f3c5c52b40f981f2282a846c721260d422657789cf08ba2b7274ece9d0a023bc20f3c03303cd420685b90649c3b128c70e4f139e263e4a83ec29728cd04962a88695024941d682790ea9c931c7c72440e781ce0b02839c1b90e6e439a838d0e7089e187c1d7506b9bde41a616e8e04a0af19ac0779048a0a30a5490a4d5980ae248241ccd59107240bc2569028a09b07340734f3da18e43a479e4f6788a2511c7b343898712404a824ce152106439a764cdef1daa0f147644f139d7a0b747894f098ca619547e44be39e1242ac24d909e80972f8c02550478526082a15fc2bf06bd3dce1008f729f2b08048354d27ab0e11447b541d985a63f3a025ce2b1e5e3fe480b8fc7200e3a1c809802d009607625f1d01d202e124c80945c397c61a9c2e18be3046e04d42bc951104e653a42da86a9063a0ecc73d82851a7a2e241fe888908d2115460d8f9499c30cdc67082c097c72f8ca6e429b9a4e0a6c0d68980a08305fc0ba84baa07f2d7c22f89ea9fff3cd46608ff09faf0dc41604be38b862f8c6c683c89c27096c7ba4be38b8601643028135064a0c7470986a517c5384e1398e7b2a4e00340138889227a0b14acb855126b125860128e1512c10f261e48e1297c742141588be3075d3ee669e88889f6f0f343ac4eb59d6a3b42709d0151c263faa6ebc00d007e375a7d9c3250f2d01b6016806c8c633d749b045c39a120c8caab86a10d521a9c1408fb7050a007413983070c0a3ecc2098d610c62170c7a8d4f113573ee41e7957e8b870ff434991750af21e5c2c98f5113563be426d85c31bca30842c4835f00f2507c69c93bc8c63358422b85d50c613ece7d98cf89f73389c1e18fe89f6f15e473491e5053611a435481a528b939a6119831298d739a46354fb399ba0f3c5f94f5da3ca3d727d4cd27057e3dd27d2c2010bf53d767ae95870a8a51427d0ce5505a638ea7cecf3b1f26086471b4f958372138272dce61092e396a7bace0105353dce14a906a9ee3282c50a84fb1421256e7ae94468a3f453428f895b021913962af84e49edf549424a953294fb2a244e092c714f93db65408aa1155e4b1c4e24f6ba51644149b04f69847a0c649b04f67889e113406095029ebb4794ac38d272a6a0a6a7adc4891fd93d4eacb89289e973cbc80c82271c5538c670090ea8f533cd481882271c610bce17982f506861ea40de4f3da88e082c72f805b08a922c645883209c2b02f48bf49ab8d263d4419041819ed6125c7b94177830205dc0de48b1896a1892272d1b109ca26ac458463193ca2cf457b8b55038a18c21a1c1bd06863bca6bacaa92a7a2712458c55f2349228e45888a31aea12a470a4d75914635d48474697823e132c38f8696916357e4458909109164292318c60f0c6124ee49d8ba29e2f298c27d8a5e803f0ff400f46978e4e1cbc34b4ea7a18a0b1408c813a9d3b29844dc845d14a93926393872f0e661a5a075c0eb0589385624990809c1741548d3423f844608a47ba420d847e17f4705824104191f1632586170f8908fe705823e81a3034452b4e0b9c2a17f47054e158b660832705c5b300bd08fe11f805e9c0f028c8d343878cb20e1a6f3c013277d37862808a1c9b2300549984d77811e06f40a780bd0049359e04781bd010a00924b1c37112c648da39ac0850e6933360069432870310ac1c0842491eb519c47a40a3814602747a14cbb8bd64a4a64cc0e30c212fae34786b291cf239c5f58de7079a37825f5c3cf07b23a72572c68d1eb52a5e87387c701820eba1a0c341152d232e34688ca95b71d2c00e85430c2129c601a8d668d9b1b341ad420d8b22581c10647918f2241ca4c3c9870ac2333465d46798abe11fa106c05f027e08749bc86790b2a16bc5f58adb041a18ec8f389a714e119e609f934b1336326400e8c8d0b5e19e43a58ae49933007464685af0cf224a2643cf3d059e3d7263ecc7d05b20b3c7034c7d9c920b2c70a4b77a07a3d2c169906495cb43ec0af94f095b716bc00e8c8d0e96478c44e864921be049463e86ae94e31d2c00e896d0d5e149c883820d04ba3d4a4e6c01319a1210e2b8884321652596a94815e87030fa428e41fd892607f202fc05f190e555c4b2838091f738947ea858d879e3f7a1c0c9cd00be0e04a9c8461240e461c10e9379039a05043e096031f02046cabc88fb133616342688a72939b545c02f496580be119c5bb805e920b148435e873d0c1a0dac87148fb94e22b8c4e68a2715ca2b6c0e0873d0e550e064b2805f120a017c4b283811b9e23ecac54c87aa2e1034aff45398a7210348c1496580be2594358813f2bfe0e040c58c8692cb017ca8b95ff081a08748c3805f039a1f040a0811b2af24de49038f81027e57fca8b8381133610544388faf25a6062c7b696071ef60ba41508c99234a35e44b284f71b21326677f8436990f1c141b2467f87b219fa54bc5cf0db1131625a8c8688171314076405f80be102c358857f2b964de454b801d0bda30ba54bc05f08161ac42bf89a12686181a4d0c01d0bd22302316c11f0d2e18b43978d7721851746023851e80bf087402f813f1342) (q (ReplayFast.packedGroup 6 0xd44362931b228225b447785cca2830dc400e8ca5283615442ab85490cc219944c78adb11be10a285dc26306a2071c1b881550212042c8a1818b2bfe007485d834d030e017c36285b30daa45048f28ca508d24d2c6a6842a8d8b1ac48cb91911949098e0e3837102aa0424085914303160204042826304be1f043629140a287007426b9094a283265402f513b843a02148614f638e963d8c4c25131983e0d12897c34d030e062caa780872316120c1fb85c52243151c9914e4f8b66090a10fc21f188938e672782d31c7103ae26d80ea9c530dac1b38acc99c700cc13d934917fd28ae242847f2362432498142f58e3e0bd440943e5a32e572c70f409ba25a1e943b9879d21ae00cc2dd807907ca481404d84d327891a5e0d281b31455049e2d981268ccf069431ec1b30279049e33385e919c618fc31e86370af2007484e855f0d2e049c1d94435803a441c21a4ce3a63617f4333863700be0c8c33c4a2587760f5471446678c7e16cc6778cf9144a199c1e3916f19b9289667783bb19c5049e697863f0bfa049c67c866797e60f5467741278af2017c35086a70c7e18f431b801d08ee1a4c5128667024e100c68441278b26259409389869e43160c1f3423384663c8288fc1290c6144762ba802d05b2088c0f551178afe5484a458906a22308d4887c0570fe1440619393248f3f1a4475145a9a202000229fcbff1a361e7c29f85a8a20700f4a1c8255105214aa87ec187026604b465d50cf8d92490284cc109245d1ec63408ef886170c2c3d8508b8d0235f282fd0cd2a393d5e7ab90e89ecb37147b24eb18e123ac436486c71df13d96567818e9eab11849ca4eb3a63246c436387088feb1fd41cb4eb191b61c22708c03326b6433a5a7c033005a3772518d2bb20fa0c8233bc57505b219dc0f54a2fa67a49b42f14a25a13a3612511ca25064617fc5118364945b1334264871f0e4e13d433e4a2b807e04f2513d1a31145288e5128323144a105c2098a27144606b40d28135031d288e5138a250bfe04bc5114a29aa7211a2513c5810af2555a512c57f0af21ac2511c66306b90bce09585fa81d70bcc0754a218486017a4d8c9b1094a38424d8cf55091e3ac24ced13d25fa4ad233cc01d169d11b695d9566873f28b41cf9607145d0e7e4ce8a23073e28b4306910b14490e7e516951708c228945138a2d0eaa0dbc0e68a31064657fc2848a2b136223a40af8a290cf20e7c23684d1213126c61918a27145a26c482f8beb144228a42689476933b28b44ce89b121fa11845128eb3073a0e7c7b24a19846a4a924cec0651362440c4ce806b143228bc5138a2d1362545c3da83251442481c51484d108c251d4512499d80ca26c40358a19145a26741929206933b289c51681cd14521344aff95171b6626742d9832519f2461c206868d029e422a082c65501b20412518ca312207115c87ed517145928c63048a2d21fa28bc0e689b1221e2894059960314621cf488195cb0b4623a4319947d1451440e4d883070646440a887ca2d22171184a8b5103871a288a87ed60714593d9625f8a2884933ebc75282490581250616082c3003625022e4c5c91ec914a629491be8caf195c211438b8716477412650f385024eb215fc2bf06c943c6143825f06bd3f9e7ea8f271fc23f9c2548cc083cf059c0f34de19bc22ab2876c63b086d3de67bc89c691ab15e446a50e3826a555a86ec32105ea1bba86dc06f230d433e01990b2a193003400a8072a187014c06250af9f9e388c1138f24a15b39bc6ee82271d1d19fe33f92d698d7511c63550ab8e3e5752854c5cf04d9386620e8e1898ab16042e1454daa6216042a693ad12692aae55583c118a90afe13f82be9ddf1a3c6d34e719ce254c43c0434189b60d04190407789aa01da70ec56d0aca40e21b6c17506d917368e386a30b99060670e81811ddd429e69783b29d3f4c843584ce799ce3a7a852c58512fd3e6e2b8920317fd3e2e42781ef04790e1e7f78f8b20123f2c7fe901f1da240b42b785bb01b20e1a7ccc6b12ba61a12469c5830d4a37344694e1d9c3a3bba75fc597075d39468138fb89a6724a454c4b69891a3942185cd33061e0c2c5b449a59d7e3e6c24c8f98932b26941214143932a050a62dc1db00c600921bdd43b06f51b363668708847f08fc62d4fb7861e0c2c5664eb99cfa10bc67983b51d7139d67db8cf2867f0cfc0734d45a9ca4cc472b490b9ea24cc4aab47dd8fba242a13cc2791cea0ed46a2509f842e3e6284dd2df1fc941161e090449eaf4a2c1518f57295d3b96393871d1dc930062b386749563224479c85651e6d2aae71983c32001229e66488a719a12a665418ab1153230045554897912e218284bcbef04d12b465688a76a0cb3fac8329014a0cf419c79b464b8e96192a834c1ff25493f5e6f790691c6d204e7eb881292a340bc7e582d31e650a768f389510539192e84b864a899f1a642675065894a3b321c4ce87200e3b341c490169cc34194169903c9c1f398472182d31c1d2ece2918525176537866f08ab8a123103c843508f8c32540a843c5fd0b853ade89a877f099d398e25a82129c23122c75b423f847e398c1128e10880f101c8434e9d9d3a03e263fd14d2462526a619c5af186527d617589f482b31c7463f402180420562823c09d23dd300e02d904697d71d345f54bef97de) (ReplayFast.packedGroup 6 0x14a47d7863483a700742a186170c320954062408780ea01540e3804b2bde00740d9811f069a021c09f86a10d52074c09385af11de150c30b84310c763ed46e780a3177a1444a69866d049222342d041d380960d340438723027e0c8c02a86a90d42046408f811b036601d42d181c72bde0dc417482c506a20ab4294826508ee2dd489f81d3044a0cf40f542659e3e242a112ca8b16aa279459e8af700d618020f5d0271072103420d95391f5e40fc2d0408780aa012c08f81b300ea168c0e395ef02aa0194097893712da263c1a48087068a0a8c4ba874b115a4c6c6318224833f01c42da4087809601d40978349131e071caf78055126e0d3408c811f036600741b48335010e002c013804100e2067c3a581270b5616bc7b189631bae22241858870833f366c150826c810f012c03a812f066a0d341b48351131e015408f8d2f064e00747a1826718664c6c8df8e7b1a7a22247a292d3217e33dc6cf8dbe80eb015402581c70d4e04f41a6813f023e34bcaf7893700ca04640d983490af6168c0aa8371003a307c1a89343210a4dec342931b126a3c3c1b4819f042a01c42d98d3d1e8624943038075011a0e1c1328ce71202359460a80870ae207ac3d187d506223f042528ec284cb3ae4112cb5513ca2cf43008af6833f0ba412a861904d903ae10b8225134901561a68054810f26c416b82cb1db6122c7704055838e012caf780870d62465c09e81b301d604fc02a95cb02aa0dc41a89343210a067c49294bb0a55067e00580710f2a09b2075c1552261021e0e3804b2bde05541b88325010e12ec097866301d6067c6c2834518060a7c15682650e9a0bcc81f901d1d52405476684a715150bce192829f1242120c2344265869a0c940cf815501d636141a28087025e198c14f81c7010a0d441b884bb003a1aac34782f306f624842c2877f04ca430c241c44129b90dee1928087025e198c0e3835101d60d340cf8d8502aa0d1414f86ab0d1a1a3c34582f3010a1f441b884bb003a0dec3bf91b504ca2a5c861437b92421612179c155068a0214ade854d1262537214fc74b0d561a3434593010bea23f20cfc34d01d6021c097866306a205541b8869f0d4a098c4c09407033d098e0428a30833f0dc40e3804b010e0d44192815504c603ac25d898121924ff4acb9085033d098e0438325038e05541b8894e81d7071c02595ef010e05541b8832501d6071c25d89210aa244f4acb81c70976067e1d794dc81d70c940e3804b2bde021c86482c4810f021c0258325038e57bc8e094b9218e2aaa043c04b069a0f2c90c8325038e57bc1b8801d033e1f440438ea701d615442ab85490e961d3446f8a77003a028c1244087833e3614025844506460c9418381c72bde05541b88263010e07bc27e82ad0e762a1c544837b1519067e025834d079604641918325060e071caf7815506e219bc83f8351053e0bcc53689bd14f6071439f886b0fca1f9c8b1885f09060d1448382450c32185c532819f14dd120e53d86b70dc213e4aff8a7685e70c9402581c72bde0f2c08c907f06a20bca14fc3250096071caf783cb023241fc1a8829f05e7021c8428e0c853f0c8c025834d064a071caf783cb02321a9408d8445243205541b882f309fa0cf414f42f386a20c1c1b88e2914d229b453989bd14f629e434481c50a461cfc1bc87e505e61824394883d0d7a29d49bd851109e50bce48382a10d6e53ec5324263864a012c1a68a671afe3aec1ec87ee810f021c0259219064a43dc1319607155a012c22283cb02321d2c139918b090605541b881c705e6063c41c8dcd27c5120e91b896326f61f42179c273009611141e59219064a0dc40e3801d0c9a028c19e84831b9a241c39c82f30c7210643e4906489071d2c3e8902708321912043c32506a20c8c0258087155e2a444e48abb154e0ab433989190d4a2adc3f392ef0a1a217c27c82571569021e139832500960f2c222921906e2098c04382a10e5e1c843e8897b09062ef496985171251120e02583cb06d30074051426384e60d4402583cb02aa00741a28981293a1c9c38e91c501463eba043c32304e60c94183804b06e2091453e82ad085e37349f186a50d3e0dc4139897b0cfd012e0aa8371038e0074084810b04c604d4192831d025a198c7008959009602146b3955f010e0d343db91c1030e062caff836905e724a4969408784c604b4331804b021604247008371069a021483e90a908ed012e0e38263064a0c741b881550216042409686631c02256400e8e15064604d41a8834d030e062caff808720aa0174aaf848309020bcc8628c51293a1c9c38e880f238a3ebc1b486a700950da68e08a7685e70d340c3815506e200742a885570a9246444c082f323821b143e88a770e96237c12442f38da20dc485d8476810f098c18e818b2bfe042c084812d0cc638041928323069a061c1a881c706e205544ac801d1c2a04d4009808723fe1734acb82f30d4e1aa41b4804b1302136c85dd48f0c7644ba025c01d218a31444778a1308d2012a362c5570a9246444bf45cda36249bc4c042f3a382555c9d98ca084c7042c084815506e2071c00e818b2286004c85d851905e6022c03e8263222a472434882bb05d63e6435885830afe10a2131c37102aa42ec28c818b038e0424085914300fa0d341a4801d1c2a022c00982f304c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7401b884f043620dc3d1878510a233d49a8934d19a901360da804d1a1d06d699d8188809b320c0268bef06e23414614825119aa0624169865519f20f4c1458cef093e103467f41a786de34141b88307031206d40d3931b02710dc69a5818886df06241b7933b0b460c1c356436f8b460c1c0c487250e66303c91e418999ba06241e68cf885cb421c14341f7925a10920f5c06f00e200920c4c1eb03ee024462582e519ba0dc41b7934d195e33d40c48d0f01b615cc88687f710a20dcc043932729ed0dce16e8c8285cb337466a8c8317de0b442ee90b883d733740da81a706ea0134614803519062fbc0f5857721661e943b983731a16155465e876f122e070466e82e5078e33e2172cd0506ea069c0da83731a16155465e804d18523374641857703d600d45f790b30f4a1dcc48b8165024e094466a837106de0d6c1af85e305ca170c3818fe686e73374641857703d60134614803517de42cc3d0884901e60dc41ba836f06e632f49b68ce91c224c9ca0e43738aee00d485987a50ff20e143d088490ee61e74872876f06e6245a2f1c37106de4ca21b9c1c1224a504c62b89170bc6140439e91c30f1a4c2a172c84f05ca0b2c1b9837506de2bcc59681bf166904960ed8fb50c32049464548df89c21aca227ce15089d237674880c920352156330940690a7508c07f484d9ef2272229bc537135212b424a90a28bbb33742528cf88b77049c08342f785ee25622b1d3bb0bb61cf442a44d388ae545c81f41d59ece284a0d8ced103620f3476341b19d5a06c410a8227043637bc6ac8ebc8363075476985831db2160476b8ead03623b2c1fc84051d9a399c67b862910a506c60ea8ed30b023b5c2c18ed90dba3ab42a485630b7605c473384111d9a18a42ee884d109620cc42881b11d9e124c26a850283633b6426980ef1d8620e40d844d39da6121426988390a0507562c08ed71d5a1004206841b1d963b340ea8e669183198473f422385ae088c997488b81b219549c347858f4a00dc16e87848e93049c4604263809a1d220b8c57102e106e60dc82629113013487e48718ade449a396c0c31ead0d0e39683428817068c20543db809a0f6a368c7470da10bd639782f48233046484c415d82ba32ca0acc72d02b117de2fb8c5490d700740f7884f0e8a325241ec2110aa2076c2a2907504151fbe2bd8f0e8fab3da412147b79cba396a334c1df20ad0d0e33483428f2b013465d473b8b262592205c1b308151ce62bd89a68e6f44d4ab346d18d9652da362c74d0d663b9c4b946ab864a1ac233fc7fb056e1e9c7928fd11b2e3a0232bc1f1054e3dfa31cc04721a5180680e8f2f1fd63f6c2e6c2d9022515562e382811a6223d2264c4cb0992166c1d643899e5e3b3473b8388874f18a45f243a38c3e11341d385930b3e0e8cab58920874718042aa861f21ce02f4226859b0b2641cc2a78545074617342e186b1074618042a2854f0c3e41cc226859b21ce02f42aa85cd0c0a3b722e6d2bf0cae181a1d1c61f089a0e8c1d385930c95161684f8f588aab180430f90e70366069422683a30b360e9c2c9859f20e6161432585550aa2153c2a285cd11e2181c2e1834d0846249c11d8f8f1ac6338428b818b12862a3a2e6c03d0c9a1732300c61f089a0e9c2c9859f0cfe180431c467f8c3e11341d3864d089a0c948b784248c9b00f419280728c7315141cd84248c6b32c41434601807a173611d80728b4308ec86445858a8a0e6a2a6c0f91de213ec7b88bb708ba2f6a29bc9a917c514d613d8cc08a5310e4a14417180f22ffc0b885bb04f6384427f8f9a89fb0a247b5449788ee017a0eac62903a9124646e80728907049ca73438785963f4a1bdc7d1020d0d2611d84b529750c4616e811285e727ac22d8b4a854706b40d2818e853f00940478f4127f228b213ec27d210241da13ec27d20da125c830427da16e124c82e426784ce3d6c7f742678922127480f424f8c3a433a112c74b0d5d06be1ff85d28313343c24b8cf4809b08940268cdd035e093c687849719ea06246c3424f990606bc687804d1a2e33540268cdd05a607ac0894225809a345c66e81af03d6320c6878cd519fe12a412741eb9d2a04d4655404d83d601340d784051a1e0e54396873703721c9470c841108364e0467790e719fe1b7477841eb8e4a069c2088536809b1cdc3929347024e06bc6878c830e6e1c943248d0b0822337468b803b19aa1954169804d082a33fa0d7c1af03d634145f983d919f107ae0f5813519ad07ae0d78307127906be35393790d4e010c0d79527130633e465589290e4a069ca269516835f07ac1b990bd266606bc1b78187123907ae0f586a703d604d47c541eb909e07bc11d8c6500de007499d8cdd042a09cc64189710f461f541b990bd0e6e06e439281a70e66089429a826703d656ac229826581aa09920f5c1eb109d099e0d387250a6a0ffc13e873703721ccc4458455263209968c98d2e844b4cec66e821504e6320c4b887a30faa0dcc85e8409082a213c39b81b90e4a52d487381eb8b66284c69183111a75074e79a8e8d04f640ca043c0391b5101d600091d1263d015602a84ab094a40a202aced1093a3b4a025c1c706e2055402595ef00aa01d4043813b0cc604f40fc84bb0d421aa40e981c702aa0dc425d95a7219214ac1748027007a0b141a6835104c6) (ReplayFast.packedGroup 6 0x3f602680fc8ddf013438646e3809a1bba363c04d0dc51a4e02686928cfb013433e4269809a09a2164c04d0591194602686508c23013430845eb809a17aa2afc04d0abd154e02685528a9701342a5452d809a14b2295c04d0a551ab602688448a33013428c44e1809a138226dc04d09b5135e02684d68977013425d44b7809a12da23bc04d08ed11be026846e886f013421b43b1809a0ec21b1c04d06c50c860268320837b01340de42eb8d5a1d2c87c864723c616cca8b82eb0d8e545c32385b3154a01ac71542eba85a0bac25f91150e222dac4118b668e232c2c55281f11f0d1b1ea8b89fe8d5b1d2c87c951720b118b602c87f08b33013414a871a868709fc1a143719e2e4b643ab8bc8868702049a18dc500964a5495f813e857b0b5c76d42bb809a1cd413841d383a6369a135c9c708be2ada0e9c04d0e86094400e86830d02574c183832506460aec394904f18de01d415e82451b9a09aca5094870096002c00d810d12f61c14aff8a7725a6074c67b84a11ed90af602695d3064a09443a182bb0e521a0c340801d209e31bc03a82bd009632944bd87052bfe0d0cab98a771f5e222495f918c868741fc6668ca0857b0134ae9832504a21d0c15d87290d061a0400e904f18de01d48508609057a1a4c5c4862d1a8634ca15ec251267e0c8c19283070db61c141ad95ff02ca350c6638a6d137a29e45328a6b14ce29a49108741258e48ac15383711e490aee02695d31c96241a05cc04d01710ace18e86b084a3367436c804d1b3a0acc392811d222a472418e8691003a1d0c38188f10e2218dc12894e9057a0aecab48205046a0d6c65690471c150ace6ce811d222a472418e86910566012c15d895506ca2534b0187430d5e166400e87050d064284435904f22aa11a494d42b3809a047488a91c9063a00741ae835b0e86146c0e38343035a016c15987290d8e1bb446d86c90d5a184477c90c92a750ace02687430d22007429384b505321c2439b861b0dc60aca1a1c04d0e863bcc1a194828e4b047488a91c9066a43049e9872527160d740e3834312991c968e4874f03964fcc3e04711863a1e7c39886d986ca012c1ae46ad809a25bc64c455587d243a22a6d1c9063a1a443a6956f0d5e3b9c15d91c6892f5394a888e56883f013424b43f78e4e251a1ddc04d0262135a145c00b00360a2a19fc00b067d0bbe3f487e50f9e1f5c38882ee871301340e388be867f006c70942b7809a04fc0388c0a852f1824055923485173e546954011823a004210dc04d09c212d41204159809a172c37684371b9a2882044c7090d963aca03ac04d00ea02240ac8f3729b2178c10a91c11f1e3e5c09b8135043634dc2529453217240e43ac866126e20a2c4a78286851701342f180891e6e01d40ac94d9043634dc10a91c11f1e3e5c25290b9026a1d64a299039206e3eb4864910327224f4461b421b809a022403a815929b2178c10a91c11f1e3e5c09b81350082549c2958d6b1d52103420883f91aaa30dc80684a10ee2372c78a875882b3022410a91c11f2e05647f980412a4e103c80083bb1d51056610a91c102b2355410d804d050a440a10dc8cd23823e3c7cb85e3094a022479b8037072e1fec3ba80751f5a04d461b906723ee245a0acc04d238208547c7839521923e5c2f184a501123cdc03a8135003a107c383906728a642e481c87590afe0a2c0ac86611f6a241a044c0890bc60adc61b803100ea086c8e0833f1aaa059c14b8faf1b06159451786dd26420fda14bcf97081e0a5a19fc40d052e3e5a15bcf970112104414bc3d31d5102260448f9684373df410d8f1c81130f3469b4075809a470403a821504fe440a03ac04d0bc630dc01891c11f1e3e5c04483f7094e03f419f807505024efc1938389056e327469b40759f1e3e5c2f1808907ee129c14b8ab100ea3cdc81b8c071f9d01d601884a71b060c8c2a68f25111601d415b86db2201153610d827b11890fde79d8e6520710e266b891c0867f01348e08f8f01fa1e4c19a833f05024efa19fc5e3186e00c414b808915620cfc1c4903920464b5c434438984363e4c6908f88867f3cec6908f30852f022410a91c11f1e3e5c09a8dcb1e26086c1e683c11e5245bc7954089809a47047c780fd025e04dc352869f1b9a02242aa89ad14620a82044c04d23823e3c07e86a50d3e1ab46e68323222a04dc09a8281052e233c19f833b01124a9402882a10e5224241af817b02ae054497c8d5507ee57342a6846907110a5e026828123823e3c07e86a50d3e1ab46e6801d052e18d486195dd04e252b4483861f0892110ca5a84271d2e48dc45c8424852f01340d680fd0d4a1a7c3568dcd064604dc09a8259052e154c48386ed0db257ac1af46ad809a00f413f94391462233a2f1d1c11f1e04d46408ed4836306c476a45dd87d211522e1c3fb08a9155602688f4827301bc09c437584b23ea21b9cfaf20363a1c7978fa706e300cc2b88a2e86df011c021842a851701342e1911684a341bc8a341b591d22faa0d3c04d2099064e2b8856b206d06264c58c5a809b213c641804d04360944682404d834e335c0268d0f0d4e320c0c48d0519f20f4c67783f9081e10442068ce91a1630a40b88cfe809b33e4641804d18960b742ba84a7036a341412888790f0a33d49a6819319a909460c4931b1d2906d6641804d1896)) (q (ReplayFast.packedGroup 6 0x351c2e6c2170b9920b66888cf12b621fd41e6882d0076435cad483b5194e2fb464b8d41192512a668886d106fa30f425488330076307241ac3ff1b251fd62b987f4906734442b9837d03d2310461e87f58fea56c2281c0830102140a417c1e91a2237246368d8f007212bc3c9d3a32b511b46678837d082a30aa1beccf11a2220bc2b6837d0da200d4ad6839710021fdc41895b10f26362c1fd8db68f270df43688d11105e15b440088330f260fec6308d8f006a15b41cb87fb0f4e20041e783b5180a35a401f9527192e085413d89708f2700d42b683970fee20c4ad887fb0f4e1fcc8728ca3225a0b4c69691670f260c9c62b8cca90673444417837d0da200d42b683970ff61e9c6cb87f7106256c441983fb194520ce2b6880119d51b461be882f1a2222a436883f9081a20cc079883490673444417837d11521b4420683f91b2656c441988611062212c36e8c612696365464b827b10fa300241acc971b263184ad888351b2d1b464548d4f06fa20bc0f48d110a4a24546ad86dd2b6220c44258bf9197e25947aa86d107d22eba4b2d5b707d2258e2928baa922b2594454c37d1a2220bc66f840d0a4a317c40388312b650df64178d110a4a22a41be88e71ab60fe465189151b250df64178d1106fa10344b1896587f6353a4b1c525191e245662f880b0f4e15b413d95b486fb1c642928195033a1c3c01a84a3122a0fec6c78c5f2ada0df440592710f4e25c464f491584f6327a1d0c5250a460e82454cd11105e127c25486dd0ada14946ab83f9193e363c13d8b6490e301e429285212b3a2522417c1e91a1916e66a083cf1831140e65f807b1a9d07a60f4891510e216e4688882f144622a466f857311ce200461c8c3d079a30fc31f8503049a3072473c4a3179922a668885b9122a07a4209882f986a35446d28573094620020f4c91511ce21c42dc8d11186236246a781e90826364a0f4c4a9115220bc64b8e6b0ff61e9c36d8d891446363c1e68d950c7e164c2da93ad042a07a466249498a42567a281c7f30fee435c418807b0a06309436d93ac922b239c2dc8d11081e160461a8d89122a10646d549158a42569440388312646319c256959e91cf0ff4678482f8a4239ac254882e90035694400941e915315cc01a83970fe6435cad28d8f076a35a2438c8711a2120d63d3883490e309cc6788c850826103c8488d0119be33642548e9a8e2f1d3414845038a42140a2dcc41719e10df662f90d910e10bb68c992ab039a1d34aff87252a2d0aae35f8b7c84b738b4a4993a483c70074700825b03c505de00e80090026046c0bb88aa83eb0074085812b0711079600e807100de0e220f1cf430379074678c89188223275c0e8830706462c1c0e2837913ae07441928a8115ee0c7457f8323160e0c1c48a87ed0efa3a645878111163a36cc58d41118fd6215c3f487cf0f5a01ac22f85a70e8218bc8fc8633045e08b42b8819b015a1c5c2dc81e505da044415581f483a3367458381d1163e1cfc4eb81c503c62a0403588e70b4625241be87e90fda2bdc3d6877d045e08b474c81ef161e44544ac895d1152432416281d692bb0ba4345822492b31a748e3857b0d4619743e983209293078c583895d1501239e0f181d115ee2c1c540830f11ce37ac58e85a71fc5239e35890852686465c38f86910d1631bc5f38e032bbe54220e8c1e315021d0c0e895d3232e1a444ac41d191ce1d0c4eb8b07038a078c54082e715ee07441878aff06f21fa43f687cf0efa3a6458789490d5e4284376843692931a3c58c949f1291239e0f18b0715022afc1288aff061a3c9c0f08af683c7078cb018b1a83c7078c58f8b1b2a2e239c2338b1c91cf57fc27c951708ae1d3455f89d70bb654e451a8415012e453c473885b0b463bf2473c6b3081a104c47395df1d55078e1738963163a16cc0f18dea92c72c6ca8b8d9d160e275ca9e8461161d25761878af692b331bc03a48378be6179c41b4957811603524a7c51b1b7125261a78b02928f3ccc8168e8b205205c480449358472017a29bc9350a6e3c0c76c4943909244a249ec149066124d629b8be31db2124c78049318e6a4aea495caaf1aea2a82493cb3b16862cb4a958b3e8b0b2aa45578aa12332271210fcc45043e1612468c73d2c09013602688d085ef013417b48df809a237a467c04d119d0a7e026829e924b01348a1408b809a022a490c04d20811cd60268734922f01344a74435809a10d21f2c04d07c919e602686789213013488145c9809a172246ac04d11a9241e02690dc9203013475f48f5809a43b21b6c04d06d9174602685d0868301341a048f1809a2652469c04d11a5039e02680e69163013445844e5809a13920bbc04d02ed147e026851e91df013456d48e9809a326246dc04d130d23660268d768817013420544c5809a13123f7c04d0fdd23360268ef2919301347c04739809a1ce20c2c04d030923160268978917f0134772488b809a3732076c04d01d921ae0268ee890d3013470f484f809a3242422c04d11e119060268640906f01346174823809a302a3cfc04d11911bfe02686fe8f1b01344ae478b809a264a3bdc04d12551dc602689568edf01344a44761809a241a399c04d12b11cc602688d88e4b01343c5471b809a1d82388c04d0ef5053e026814e811f0134047470d809a1c6a2cbc04d0b2d) (ReplayFast.packedGroup 6 0x33c461583fb033a059c2528dc2833b08c429083bd19e20fec19981e90a4a2edc1f58439142206540ce87190e1e118c5ed92711566267c0178c5d18e20edc1b887b118e90ac62908bc9046300bc118850f19e20fec27c81e918560ef401a866f01d21c6438a8195033a1c3c158896317a2118c50580d1179e49c466086e110e6215c64b8793100215a431542b1846233c420983fb066630ac1be83bd094a08c4678841307f6327c23c8c2a84630ac431381e9066633c41de8c2b0a4a1484291846314aa281404b8add0bfa13341188353070a29c43f98541102e11c463481671b6d0d4e118852503d20ac4678846314aa30ac502809715ba17f4266862706660ef4017866f0e2a06640ca870f06a62efc90e8501093236da1a9d2fd0a4a00bc36d853b169643d442380fb18a6205c03d8c6884630ef41ca82b10a4a33c423181e914aa30ac502809715ba17f42148bb3066600bc275896306a62efc3a2834f1696459c47a8b8101f6314c8ea8c75054e15cc1e88b6f18ba2fa434d8129046231aa1a9c52503d2295438a8199032a1c3c41942b183d20ef41ca802f056209cc1a9920107d210a400e857f117e39c41f884ef035a4efc32f908308aa14a42cb84c1118a1d3c1b045978e2a06642918b87141e2f5c39692a3164114a62bf86f50bda165c2b04353856207a4615852514aa025c50242b199e20ef41ca802f0a460d4c23483e9085215fc1588ae70e06181c347874f0d250ac66788469077a0e541f484290c0a00bc15895d70cba13ba1a9c3bd072a03a438c852506a62b745778ad7139e0fa421485d52a81133619984cd18550d4e678835307d211a2266cc7902ce37421a9c1e9077a0e54017866f0e2a1c3c21485d50c0a0d4c2668bdf174221dc36f44cd81d21c64911802f0cde03a438c87150e1e2e8c36f917310e50d4e074871913722984aa08a4a83d333c461583bd006a00bc0b2852908c60074266857f07fa104c1a981571ce209cc0f48cea86a700bc2668cf10e06175429484630cde03a438c87150a421c3c5ed8a1117ba550436f8b9d10e60d4c42b93bb15d513362948cf108c605941de8521099a0fec288851b17b62f745e48789094a30ac1de80351b92176c6c74789866630ac1de803518c231e42edc5db03d113366788529003a118c19983bd072a00bc38c8521032a06743878bbd085210f421c83e910160fac5ed8a1124e22acc2668e490af6079485a45298a5214842928bb7066633c41fd946c8a5314842928bb702ae0ef41ca802f241e144442084f0898f12946c74333905a0ef41ca802f0666197c8d280e50f12131c00e8529238e043441ac03f2aad14a607281570ac5131e3c4802f066614a426383bd072a14945df88351083575c21448358a5214945d5882d0e2a06640ca870f0a222954419d605169520be2928bab005e19bc38a8199032a1c3c0ab921d14a91e260178333105a131c1de83950a1e196421445638e62042c70a4333898e20b41de8395005e0ccc68f84ef085219741584333905a131c91b852919e230ac1de803501d21c6438a852509f2143c288833314ae2954531846314c21e242b181e88f130ef42638d8b0916363a199c82d0a1e13e429480f319e230ac017866f0e2a06640ca870f02d61e243c787d710ea1b845c58333142a091404b95db15e120b629485210a462f5401793192b2d1fd6870807a8a5300bc29285210a461fd429493192b2e2ec2294c02f0a52197c17691a48a53131c3fa80f30a1254e468f84ef0a521c9c8c947f588c233c2176c68f05d914a6017866f0e2a14940cc81950e1e148c5d38a51243a2ed2263c4c70fea57fa276d5392299131e67884c708d220b42908525176e2eac405802f0e2a06640ca870f169614a45df90852c0a305ca518a5509da1cc2294d4650e8a1b2c2cb877b294614a48a6820d02ae0ec2416c4bf1015131e01784c707d24c62263ccf10872131c405c5210a462ecc1f48bd48feb0fec6784775a756012c9f446d18d46471c77f84e12269196632f8d628ae70edc1de437d98c231e41be8c468a1b328c4388c9688f3363c1be8dc8877b337c1de83f919e10ef666f8c2b19d633c4017840d2676103c686837d188e328c43884a1193d0df62928c5f21ae211c40587a70eea1c640ca819d0e1e15c413d8bff108249c489341c98a1a055c0e4818e83d3569487f935481bb4cec017407b8cb2037423c402f8ae600bc1be81e900f631046788d11081a0fe461e83bd186115ce017837d00f633c4688840d187a127c61c407b805e1044678402f9a221b44017807b105a356a254d5a91a9d01ee01786d111ce3442017c6d1106a12a40178833105e212c688857319e207a41ff83970ff61e9c88e807b1ba21e4c6c9407b9a2215cc1cb87f321ae07a43fa8d991a8e01ec667827f111120be3688835095200bc4198cf1079e0ffc417484b83d2344465187f5195120d63688cf106fa07a46888c2d1abe212c6ad44a98da233c41be81e91a2212a46168d5f1ab620d4425c3bd07fe353a41ac4a90da2356c688882d893e355a254c6d11a22239c25486d119e207a44168dd1194600ec3c98834905b12a40f48d11105a00e43fa8c19007a37241da8d812a4e32a410a8310905b12a44168c9f03d2344401d87f51b9120b60f48d11105a31e460c8ca9079a375488881351972))) (q (q (ReplayFast.packedGroup 6 0x93684483728373042c1c4419d864a02220cac913203a3cbc74390070aea3842082c19504a23edc536830914d1021604293be811306744c7808906b2041400e819d0e5e1c84394817f02ea06e40d9907d042204240858e151eea231c6d34211853213120dcc10502fe0db20cec089108a0074087408986b204140c3819d06a205fc0448faf06da0424085812d1c02425a044c3592a722b84082818b06b246e400e87432ace022482f88a32696074a0cec743033a04140c58db923720d441ac83572a7223a40dc819524623edc53b41b986b204141a8818b033a36e4474953903ae2b220cec105031646e41a8818706b23ebc8cd8ea3269610a2082c743020a146c1ac819d0e1208441ac81b9003a24247034211977a3ebc0e38930820b041437e86f109c2539c08286f10bce10d20dcc359020a06741a881c704221d0c3508251049a06e409d9219231a111446482631f5e1eacaad89aa84c75044040851b177906e648482551f5e06e4a08424d926e2d62108c6f129d211da082c743056604120bcc2ad05e222b2082c35902f21cbc108810500f6074a082c35904221c1c0bc8729033a0d4436d8165049a098c259876f27a600ac00a8c3b20ce340c1608567095a0ab4082885884c754e403a81c7031e0cdc14f424d977a3cd474682751f56071c4d64211929e05e61a88359003a54e4371824d0422098c37986c902f201d414fc2ad151d05e60ce835106b205e47d781c71ec905e61ac8351033a0ab4a9c818302f2371439991e51022331a131d53906b20d44108851b0e11084637186f1108a0ab41088075151d0846637859d0422379c4a9424d8c8a21142f385f30efd07a682f8526833b06740f483592a722b820f4c35103d2459c15641e98a3614da0cec359033354e45644195958a299c1868251158505f62fc8a1282e73dbc76f952481d341dc7a782d32085037626483aa810701ec3a58683003a422a03fc2f70e361b1a03dc417083a049c3a587c4805f15ec2a98560800b33ec06e8d07005e1a9c03d800501e604fa03dc07f00f603746d6407b80fe03a4002807b094a00e41ff808301bb0f3403d40839b2a1e4c20b8dd480ff01fc074803d000a01ec2529527042a08dc642819119b101fe0ca8ce480f7067466f400581d200140cc800501d201fc0be807b0036376c074407b81d205f4021802f02620734099801d01060094072933b00f5020e017933b049a018c0178d5100f6083432f91a5074a11a203fc005049a03a400e807f010605cc04790548107001400e80e9008601fc7a1824d005e1e54139808301ba3544647807b07fe07a420b865f234a4c6407282631a9e435c6af829f004a211c2b890ef074a20ba03dc0e9008635446a981e9100e206c03d93e91a31020e074841b082a354203fc0e9005e01f4041807f0f821ab485e93730562106c2818d530fea3462158c5250a42148c2788bb117aa1184299424d832a03a46a584111add0016074802f000a197c62691a5049a0734131811f0bd5098e0748043003a03942768024849b03a40728263049a05f46ed426381d200740728043032a01f470a802512c6017424e8d6f082a35ea126c0e9049a06ac131424d805e197c35691a4800b001412682b1079a31d2158c19506a63172126c005079e2fa2002c333079a06541e782b1000a36b46b78353181100161b08005007603a41ff8417180a1e4c60c406180c20054021817302fa2362002c01d01d2010c1ed819501d21494290852307fe09343f990d7102e11cc00280d707c2009402c8d6886c306546b98c0d1b760d4eacb8d2e8667326c1e68ca706660f3c5f64333832a324c0748043026a0164a1683db003a04c42208822856303a4245849d1b4210546db41958562065419983b71b8d0cce1da82b1832a06746ae83c11aad06560ce80e9056206546ab81e910061ff41d08cb5078644445fd419581d20ac41ff8333032a1ffc40283b51b9256a46c741958b460ee41d083b503290ac60ce82b0866706740748417056335441da8da484631ba421b41e981d2105c1ff84a91abd07268878074833b00bc2c183e701d1066662c841118cd06560748c11196e44446e340e9832a33c41fd8195066633c41de80e918da0f341da83cf18ea31746a08be881d306748c18199066633c41de8c2b01d21c64292846108ce07a40e48a4f171a0ac45d641e999e20674233846103d2460c0ca83bd185603a438c85250a423d545c78bb904620ac60b391f3079a370a118c199077a30ac1c287f7106214842828d29199507a60ca8cf103d20ff41de8dc9079a37520f4c19519e20ef41fe8dc9076a16e46c04199877a06640f484ab1b8507a60cc833318d9066619982310779065619983bd032a06640f48231894a127463841e9985606540f495a521ae1fcc19983bd049a143462341e9832a0ccc1de8c2b0a42364c63081e902ce141441887f7049a325a0cccd8f032a30acad2880710620ccc1de8c2b1b8631b42558948832b06742848195033a33c4292852108c22ea20cac195033107a619983bd098e31820ccc19d19e2149429084610a2e294a0cac19d19e200bc38a85250a4206640ca870f0e0a11845dd96051691067601781e904624e4c0ce8521046207a452f8c2b077a0ac4508809715d60e5421486050eae34020cec2310a420ef415881e914be) (ReplayFast.packedGroup 6 0x5660ac92d2829f06ac0d181b3032a053a134d03b04ee3ec2127c7a30a821d7a126cfaf1119086e00e835d07ee506a107c037041d08464dc8f071429083e43c87a523021e7440b82dd141221fc27f910883bf136c6e941a799920b220cec273111222820ccc1cd0f810656231959a82b309cc0ce92950f55054e7e08fed1f060ad47f441218d061a04827894c8203006c15c827080ef0404090870302b201dc0ef86610d061be437681010a4e420c38281530851040634187050dda1c0c33082c5001a435499f834f0df2005489e942b2a8a240419a899d217a02149218077032a040413c8ae0832b006c89984370ec254244818ea11a923c2c16b8167147e39341cf41538e0a1be433082c721ea054a0acc66102b20654163415982b20656006925a82b319841628121869e094203bc661010a01dc1a78ccd04a20b12062c31b047101de04886610e0a1be4376808527560b1c666835500ee1044062812108ce11840ac81738af613842da4159858e43248b38159062a4f748e0415982e61612090c0c5010a1984163807707fe1044666827f0cc20b1c00a82c30df21bb486481590242241ca1286a72169056637c86ed0cc2077c7ae824f099e43a42b091d708d1048633082c70586048400a8887096a083a062c6610586031418c88c2818b01dc33082c70586005400d8159032a0bec0ff82050332118406281a68333077c8508468832b0c6411d4159810a1984163807707fe333413f82c3024200549b886f90dda077c2bd84e112ee1584102824f21061b1c0e6846880ef021433082c7199a09fc13982c322ce1c140ef86db02b2160c202960312ee08148418fb52ab6284c79790072026405c80d8fa7032601da0acc661058e006c38290f50586077c21086f90dda149c8508e7882a7006c73c4151803a3ed2044c28905ce413a042c359010a02241a88251267d02260a88359003a0d440a980891b8a153c2a385cb08dd02260ca8151042209340448359010a0d5ca9c818d1e4206640ac82691cf90666082805517e905665648269107d054e042835102a202241ac81531b8a24240ac41538e5e1c9c0a8824d010a00740a981990b0610142e98f5e833305440c680850cb6065410881c702e6102c09e419586a205441ac8085032a086c0cc82698d3e1a9c04181d28437021432f8359003a466c6e2920f0a9e151c2e5847f0d1e11ba0ccc211049a02241ac835703320c2c73e883f158d066610881c724f506561ac835706a20544108824d0112432c0a9819504a20c2a0cacfdd1cfa06345638b511fc220fc26a919b1fb1054e1268359010a007434f826882a308441ac808906ae09340e38085032a086c0de815302a2198c9c88205135a3ebc08281991cfa0074134c6a711d6074a0ccc359049a071c0428211032a054c10289ad1f5e06620a9c1c7010a196c10881950436198c466808906ae0d6412681bd02a654e41348009053e3ebc141429f8e5e1c9c38f8869282109a604287050e5e08440ca81c7043606f40a981510cc609341ac829f1f5e3d9413490d102b10a7e04281c70cb608440ca821b0cc62334044835706b254e4141c10515921a7c73e421b835a1c140c7421186b2022410d810b0212071c04281870eea0a0c1a8824d01120d6404283572a721be4376820502ea084430489ad1eea0c147d7810514ee0a7c5628abd15aa195c566429f939e2b448298ac08507042c042818706a20d64044821b0212071c12695390e3e1c9c397843702ea06f470084c504d201d4650421b825a086a13ac6a700e909363818084843704ac02f4089810a1c0c0444005800a1d9a102c6f90dda0c820cec18725a506563828bbc81130c94044412982522f847944129807600dc76340898112061c0e3863d04ea022628d8089064a0792044c32502ea021437681090a36071c00e80890e5e10dc0948242811305d404286ed0df2042c28d87750212071c00e923106420224094d3210dde022c2144089848623c42bd861d1d6d02161ac851b040a17e4094819d010a22b4102835124ba022410a953902ca086c201841d207e103c0ca421b82520214791819d115a08141a8925d011254e481f821502ca079420b8282840b0074044819d053d04a609482b106a2061c042821b2a721b6c0b28469084e466c6bc824c82530ac40bf8175011206746dc91b9010a081417b88f10472090c2ca8301017a411c39a83ed08aa04a41d743018112067404282b12372081400e905485ef007482a80bd0a310ace45e830085630d441598085033a022400e82b124ba0074397904720aa08160bf81751242081447842b386a2021492e821b033a022410a801d2a72059417b82b3047208ec98d8d6101f20a0a17bc21b14510ace2f686fd02ea05fc37888b10ab61dc2141c601080610740ca421b81121d142d9948d26fd02161ac83510a360674044801d053e0224042828311fe080c10d4283833a263a0f2c1c7031e2ef40d681e52365086e159819d0112007447f90eb040206b40d980bb0bf6382c03886fd1c621b8c4798898810b071c28d819d011200742e38283010a2b3c0c785190de21bf4121821b13222352159c1c70a360674044801d023a1d8ca1786950d321cd48dc83510bde4efa158c10f10890a7e3a18eb08533273c22f8aee84eb0074051886a84c73b347f583111e5d)) (q (ReplayFast.packedGroup 6 0xc0c11a836c83f70f240cec09b0d4e4072089c7a305c608541b68c268137026c684809b0792044c10a809b1fd63cbc0168ecd0766164c316945309062282089c09b005a3b3480a84a704c5031613982508137405404d80c52636044c8b78cd2822700b47668f2f05ba15d480a84a7042a0c6c43c87a30f0a2144809931f2ac5031604d866f26361ac204dc02d027e40540168ecd1e5e38ac1ec90190afa15d416e84a70136455c1e18879265e3fe43c280d701b2164c8098fc7227a459ca3f82f50d5203142188d9a813740540168ecd1e5e15d416e8037094e3484809875b1f8e036444b931e805b00b404d86b1202a406409a80a387b238aa04dd33b079200b680a809b202600b424583a6805b026c8098f2f005a405c1db8fdb0226028c80e86530aea067433d8e2b10c600fc98d87a71fd60b8c1d982152a4d028e797809b202640540518fc703f63fac1c58ff9079e0d4c71541fb8af64c8a051cf2f005a405c1db8fdb0226028c071870104623faa089c2d9059640747e3857b118100b60fd86a7005a34247ed81fb005a026c797811305963f1c85e9105214d044e0168feb0136404c7979595022622849e489988227049c0fd857b005a3fac79783a1022507ee797802d1fd6026c809901d0ca607f47ed82d903f507f609a8d09005b026c8098f2f202a00b4093933b203a4c6c3298e2b033a3f6c7d983c31ff106762ba82d926564472016c02d26764072016c09b20263cbc80d86dd0cde4c6c71583f31fb600b41c886270b6622740ce884303fa455c2f282f101c6322c47743918136404c797931b1c560fcc7ed901507863fe41928ef681373cbc80a809b202e0e4480d83b71fb60ee41de901d093e1b7429e88610ff20e9c01d8866877b026c80b90150af60ef424e83e0877b3cbc1db8391077a406a1f0d3231fd50ef62bd865f1fb60ee407293e1125e471c743869d0e861b6c04282050dda481446f810d2142505c82785b70c490ee616c82cb203a3f1c32f8077238d0e4680a8579072204d499194ec87234d2c2bc865907210e8610a8313184d026e04d83a10af210641dc8391803a34241d98059285a34741c8895721cd0ee620c83aa87430e841dbd34b075704d468443a187420e9e9a58fea8743026c80e8f2f1fb60b640729015094608c608990b9042a3d8461382731142266401f85951ff612e204dc0e50cbe4c6435393090af63f6c8038daf0462406c797841b0146142474388a11f8e0b2c04d42319a120ecc01f942d003a4122002c0b31042001205cc6810bfe17b400e90830ac202e411884bc87130474a1541d580ea07547a54387a76653921c2c55914950df67ef905b18920f4c8314373860e0a84436436d80ae0d641894361aa2e284a1acc0bf24290d5e88f928a869b17842ca944f046a0d342ca944f046a178409f43518aaa11a21a6d34b11f50d0671c8e0886670ccc5b1960316bd0cce7bb8b4313da1b6c39f8b5f2a7257fca8b8a4308ae11845a680b3171210548ca8e1b15950ae62c782b886172ef48d34305881a3f32173d3610b3218c206ec44101b90b2619083390c210a8616c8386853f4a2c11c429d8fa61132112c7732302059c429413b864e04a47528cfd19ee42fc33f8396817f041c09391e3002e16bc2d585b30e96186400e822516ea213c35086a708ee150c36782a1053a173c1a0909d053e157c1398d9d06be071c09d85fb017e0db209dc1c716ea04ec98d8e5085430c74112c1070b5e049c3a58619003a0a8434881e90a4e089432e86848543041c2d785ab0b66186400e829d0e7225b44a5825d05ce24dc24886970541041e3a5861923aa17a400e82c9020e1d2c2fa864112fd0c066ac807485fb51fc17e42fb8b7e089c13b83a685ef1bfc21442e78e9616bc2d5841f053a0fdc2e7829e859320dc47542c78d3e08143408683209d0ae62c984e10bba45ea15ac6eb0dee0c82110c6d5232d053e0d08642814b1d1c92140a3808e19849f4851b280d01860769026805f06fc56b4017802e00bc20880612169005e0178017121201ec3a5951d23aa0c941288348805f005c2d9841100c224247a8401780f61d2c00e80a7191a028c31d8017005e1a743a58431096e57ea00bc0a30c7616cc04f80a5014e0ffc23184150e96053c3f88491218608843578017119d088603d85af04fe232a0a7c5b300f6053c11086910d420ac686f820c84431d2c00e85af191a22cc2a195fa829f16cc03d874b003a16bc64688b3029e150c357827f053a0c5c1af414f8b5e0074883825d1195028e051832500f61642051c01d00f632343a586450c261054a8e87372602014404f80a5014e119c20880610146397c03a8de128e624a46a440a3803a01ec646874b0c8a184c20a951d0e6e027c05280a708ce01847a6831d12220c546f08c4e8107015476384a11fdd01861ff814f08c6561c1588083056a028c00e8061082a118c23382b9056a561c15880830146088411e8de120510ad62319587041a50b415a40a380b21932030c1c70146027409d908500c2415215cc4632b0e0ffc208814f05620ad4192862d29b50ad66f595df04190ac6353942d0419053e23195870e9600745fe85ab0b5e18eca16815f029e305c10688db08ee1b4caac429f97e209ba141c70d12b509e6029845483470a1c1a6818b2bcd06561af8cc906c9) (q (ReplayFast.packedGroup 6 0x122c7f841a3927e3a820bfc4e3084905de7298b691ca9058623481ca828712dc31a400f82c2011c8438143008e010c0078287034e068c12e817f214a1d3c0bb417f8346010c0d3816102fe0c8c70d41cb942600b20bfc1a3017e0584021804702ea062c0bf92f906de10a40e58469087a2dd40de41a3834e05840218287008e002c00495dd03460e8c1b6847704e2092c447812d02660ec419d8449088610920e5c04700860dbc214863b087611a20d1c043008e068a0d3c1610286010c143834f0016011c01f81a704ba003c3a190a503961d0c042800d0016077c23b86cb101e058c06183b083bf188c2c594008397003c02381430e86010c143800b007e05840d3825d214a02fc0e58db90c4607da0e5c6a105ed069e143863506da555a0a1c161026604b408580470086003c005800901e6421c19286a71b3a0a1c44581a72bba0aec31a8761111e0cec0de84430896050a0d3c2c71c3505866ce804302c20a1c0e5825d007e069c11c810b0486386c2d888d68397072c01f81a7048608e42ca80092392084a0e5c03f034e08e40218161001a002c66482c11ba607fc0e541a7807e00241ac8315133655e40d3803f06b20c54004899b2af2010c0b0828720a24854006810b1c3647240ef8dd30e8a0ba21acc35907450ef64b391bc86b3010c0b08287007e00241ac905107790f8681f802c877b08347bd43598086058401f8047001a00241de835905d2374c8e381d712161c5c547435986b208321dec04302c200fc0238009050e1d0c4858f510522164c39c416182c2011c01f83a3024e0e9e3cb8f5082c3042c00783a30af200fc11c85951712181410a8273008e461c0b083a708260ff46b0878107730dc47ff43a7807e011c6844161874600fc2bc8e4f1b3a003c11c85950be22e243bf86050fde224c9188c7f1322188c23481608747011c41a436d8b96173c23b433b850e0cec1af41d783ae0a8477a8f3a8677386c10dc33b11da06f20e5c55719a1069e0e5915282ef042c70d4161811205dc0c5851d06be05848c8898e82ef011c021800b0b8a267436b810b06bd054e00e90c904aa0eea0a1c31d0416050c05091888287545c2f1826b00590466019951680c30c3c5a9403380660304351931b1cf61aa4351874d023100ce06f82e91b36432498d801d006657fc3688061060e04d418e832302860b14230931b0b4650b42308c8926ed018600e80df05d2366c01995ff0da2073412a90c912da263c35782910a4e1a1caef8061035a03a626b866680c3432406f82e9058a073400e8d9b2bfe1b4498d84570b46194403084610a2a14246448b4716aa2cc45a8890516ad00ce06f8469006605cc37689588067037c17490c900660304074831d058a0ab45a940e9818200cc06f84691b36432400e8667035225b44c786af0a8a15e429388132bbe11541fd83e903e61cdc1b880e916a500ce06f82e921924c6c0a1813500660a441fd8a268287368c8138f23097e0a4424281370e4904664568b5281bf16cc06f8323063a049c12a90c92636007405f81190c2e184c31d90c309d2233a08cc6a10b5e16ac3a58477109e26144099265050e086a06fc5b30232094449b80df029e199c12a90c9263600746ce80bf02a6049c2d785ab0e96204c0bb94110e72050c73d813b1f7105de10d80851239054e2d785ab0e52184c4c794a1226a0674a0d4119a636046430b8fbd0c760eca08cc127050e16bc2d9836d222a09cc06f90c9263616ac3a58739034e25741488da31f71037e2d980c1a19200fc0398921021900ce09a803f00e600cc7bd80a2806700fc0398053026a11a42118177229900a600e844e804f009c5a780271c0a00a47374027823200cc1d180df01c636f407080c10262146422184410186009c0a983b70a5a16820a9c01d075e4322013c0330262037c0718dbd01ca038401386b10f16476486482151a7230840a98fd48747007401980271c2a14640ba810c84cb0fac22a410f8e86043c19041f5a10a52ea091c96d075e465a08cc135006503060198027018204d409181190af607d402c845300de1f4a0fac51903ea03840864119826a0074ae583b721ce114c9ac808b00b2577c08c41238d62007409a898f21ce114c04580592bbe099208cc0d52325030600e8033004e06b40d280bd018238542959515117a035409a812302320e8c1d383b90d6216b42d883eb035242ac2b043b98182009c0d281ad0a565454019801d017a035409a8e15117a046409183a3074e11248e480c3075e52ec1dbc5450aa21a347cc43af8b5a1fba1d3c01d0066009c22687292b96263c30d815b26961ec4ae843a38182111c1d183ae806700cc75680311cdd0dce3668364806700dc0198e6681d30dcc07443a1838a095a0c4d457031251ca1c8c013001220a4a1c84ba84af1cfc1fa8256871742247b3807514ed0d4e35f92ae8607052495742f585a237ba171d4471cbe114a13cc5710a7d098e207802c84630c948b741fd864a43220fdd31b1d3d040e36e84ad16ad028e02c8278813b027482a409b84a2333483f402d805a406480a80a3013640749908102833b198403b8684822701dc42a402d805a040c98d819d027d040e797809b203a0f242bd8d09005a3b347f5803920ca40540fd8fdb113e044c3c1810327ca03648098fc7227a0eccaf28d2f0986) (ReplayFast.packedGroup 6 0xdd48858e6c86271034a8442ff853a296400e959708d6082c5e982ff179e0bb45e542e38bd60abe39a8286853b54e45e742818116469a133c70b0e2618ca108c20506bd060e01682ad05e505563a884190a6102f60458638813b0abca54408f8afe0e6a03fc3251712023c6ce85fd00fe027409a8137005a17e405e8364811f01fc131801f005901fe1088457053a099c2fa85e90422115c4af894b1b3a01fc14082670bf20d9203fc2e304221f241408267011e055403a845700fe108c6ac809c80ff060c03f415582aa07fa047c17b04ce0a0418985f9119e023a189c1a5294a14ac04e42e388ae08442ae82678422115c509826b04ce115c108829d88060f22108c4570af2049c509828508060842140c5f708ae421c2fe8403142609ac7b3828500e9084622b83c9024e1e5c00f83b284171d0c19284bf2b2e021414888e10cbe1a0c1d790831f7a4fec8a6813e83f3047c16741f388ba46120edc08b0b8103a60e69302813b17e4047c08f1b3a0d92047c08f0bfa071c04e8d9d0bf202f40748281299903a66ce81c70bf203a2047c5fd038e02746ce85f9017a049c19285fd038e02740ed808f2606192a0edc02d0bea17a4a9c81ad02aa268c4ad80750f92566c20194e4817b105c20980bc81d3107420c80bd8dce063a04ec0bd081e027205ec127070d016e105805b05c5007e0f9801f210e288c05e879700ea167ca2388f912b502f600f81f307fa105c7a88033063a2e2403a8f3d08d1007e0f98417053a17c430181f9003e01d401994e917120d1200fc1f3053a17c430181f903b60c4c3bf95cb0d661d34234801f035a069405e821d219203a20fcc79703f201d20f9c41303e657fc0b041f3842211840f995570f2e53a41a2c21d003d07ce00e846104220a74302827307fa105c2098033219209548cb95cb0146009401f814f00aa07cc27a83b8853b0ff420b84131b3a017c0198b89232e572c00e90c904aa058408780a3004a00fc0f983648423105c6ce9087053a00cc5c4816129ba577c2208211119e1ef41ae429d874e555a142c797053908269ac91870f1907e6a2390c725160824882419fa106007c69f40838e9e06a202ac05501063fc2010c6a70af616cc381869d0d461a4c4628893003a3be432e8345033e468400e85b321e616b41af815d004207aa0cfc01d050a16cc87985ad0116071c0cf81f3080e07e21a2c5b30e061a8c34e8693003a3be432e86a70af6224c1f690f3068a46841af4345a30e0d121f6c08b0e450a7e697829e87d7022c23243e7880a104422643e588a60ffc22a42e19bde388c1688e0482df05bc50f9539156d05be55b8d9d154e05bcb01854d153505beaff84f91b3a2a9c0e68aaf152205bcb008aba82df03ec39f92b90ce61fa43f687e71e7e1f2c3c7885f05c205bc0a686bb1a350f2e233802c840f0024009820719850ede4e5800486df04cc28f436d85e600b216cc01d0d42150a026c04d257d0b56446802c859f022c1e542cd926e0f92123c9090065045e17495f48033038c045810c800b00141cf953915dd0016577811715c6091c57484d113a20704571824715d257fca8b82510a1211845698aed15be0dac00c814b0009045e1238ae9022e0944569424795c62bbc08f82470eaa460cab29597097e188415dcb7b09c9091ea9c8ad92bfe09445698acb073e0c241238f048557071c0458764850318dc2dd41e385aa0b3416c82ce8333461c10e819882ef498c94c84de82eb05dc0ba418b809602141ae4177809602149594175811654e45a0817510561f840258b7f02ee26bc5ce4177a28a4ac415291c916d905d6a9c81752a722e540f184f900962dfc0bb887b031651e2120c46b2b2d078ea9c8b950db6022c0e3818f28da05140aa8b9d12760aac26e8b7f10f6062e2359597173105de2888b9c82eb02145d1412d8f920bcc0f0888c80f701ec00b864682171edc0bb4109a18e01d2045c1b9011617f40dc812d0315022e09681b90316071c045810b02ea14ac084953927620dbc0de87310236242a0c5c187050d04b60dc81090216071c096817503c504b61b6818b030e06e414082410096071c1db812d22420aea1dbc10b07474764358436d8316061c0dc82812676090602595e68373012c0428d9d06b90276093955681170c941b6808b2ad6090c09583a28117012c1b681c70d560edcae593ab23920f9c1f58241261a54e400e806f02564c8404e90550372022c3dc842487d7071c1b683b700961aac9d591c907ce02149a18109021654e400e82410e9201bc095836f03710f9e29690db04250e8e00e8fa486db0e8c00e810902163854a9c85b314260db401643a386da05d42d9810902160ec40e389250d5a2324a9c940b02c10dbe00e8e1502c10db60ba81c7003a042408595390b6611a470a81bd0ac6046c28c91d9121504ee257813a84d309a479d420f8926083a09cc11b02710d6e34688de849309cc12442db854239820eec1dd11a50b3e16782db1d5d0b3676c8fd3059a0b521acc7c91531084630281d281db084422f950a801b1de4a7f937b08fa139c076800d0a561f0a19dcdc110b90bde22f87eb10ae1f948b187ed0efa1d04307886f26164a0423a42679ece01d212ec3d51c65092e040949483ff0d74042835a83ef118c5a541df92861e820e5ce851fbd069e13390212052))))) (q (q (q (ReplayFast.packedGroup 6 0x358c207865d0fba090c18a826b254214cc6e781a101390a9e15382c5a67601fc0eb42a7846201fc0f180210e064214a734231824e098c11880bd08ae568c4af801d0b0248cc99d866d20f211ec3a9808b06c908c603f84572b461d2c60782e107ae1d620f2c2c51bb23642076c05b02660bfa02dc2a70646016c045818300fe4cec16a8d852ace0d940f280bd09e604d41928231239257fc076802d08d210441fc888f1e7a0ec403a894708822aaa076c26b01da1ea216ad34b00b509d678f87d080b70a9c19281832bfe016c23483f904ea3bdc78f82d508a909d61538325030657fc02d8469046247241fc8f3d00ea2a3c19291c907f23cf403a81832bfe0074156869f085e081445c8f5280b70a9c19282312392060caff8303005a0f840b0826b055a016c13a4303854e0c9411891c9030657fc6d8816085ff4cec02383a28463094c11842f798361c22118c1832bfe08c4af782f7227a14dc03042f7abde307a118c2d5064a199a0c1c40d054e08c418e818300960ad6160939f0585060ea8b82490462060c1538325063a01fc15a8e170586100420d8cc91d4a0e2c01642b5854e08c4191807f08360652129c047003108c600e82a704a60ad4118874b00fe060c32242b58d3e1a942c182b50aa64d0c84285608463103411842d5835a4864020852a8463094c118808b005a4c8c05e914d041a10042a29597072508c6153951707c2094c788820d0802113487382312431094e0c187d10b064354206840104920024023804124321c140c1940728f641c412942b181160dba124c183054e01fc4724183854e0c9418e807f0d521a9c2be840d296a106c99182b10fa63c7c30986190306092416a825f914e0a1c12f879a85bf071c39888c885630a9c23b82b1081a01fca8d42b1854e4c6c2be932324321034192801d05d23bdc69f8252854f0934358933b0b060e6c09f424d8afa4c8c1264283881a00b2129c20d005909360fd813e82ff18b486482e9006605fa106c45706c107cea65862e83db49cc0f941e99c360d920f2c08b065105b650c942c82d30394acb416381160792087c743021d052601681d7207d05161658ee2828711a4090c4152bfd03e6a808eac81eb07140e189ba81a337cc1688e3a819715ec2c985b50c760a0c106400b8b66002c0568595024e03d40689277242a004c86f801d0b5e433445a894d0d22050c20d80ca81eb007489a8613018d03462d9800b015a00742d790cd01a2107c30c950327ce032a068d11101bd032e2d98c43284e395a005c127015a1d14324801d219a16ac2d78085024e002c05687450b66185c3098619226a06a439b841b1a120954864804d026e430c1a7858b02c61e7a063c01d219a10da05fd13903d9002e056801d0e8a16cc05f807f21f219243098615226a580c2c5800b084a50040098255233e395a005c7450c92184c44e86b521f24764005814304da093401640bf8bf202b400e87450c92184c30a91352c0602b43a2864921f216cc2c580bf26361d1487c899b0f9200b205fc20d084a0954a0040ad8c7e18ec00e87450b66005c0f480bf109e00cc158406180c2021405640619b3a2e54505806117062f4448c87e50fae1fb43be80ad038a2d4c0e3808b018e032c5b8835325620514af58bc8819705748e4811d063a0a9414092f300ca065c22f80d2818f02b45a98061170636745058b950122031c5b880a704a1031e04589190fca1f5c3f6877d038a0d4c3e68197178a032c0328444815b01845c18d9d172a057452b91fd0fca1f5c5a980ad018e2f42056c15d003a282c6ce8b9500c22e0c52b91fd0fd21f2c3e787ed0efa1f943eb87eb10ae2d4c05680d115c203d45b8834b14ae282c0ae8d9d00c22e0c05680d115c218143a1801d172a47f43f487cb0f9e1fb43be87e50fae1fac42b8b5301ea2dc40498815029226244c68331228a1adc38986c10d862f24293858b2142048407c8bab1626488c1338565086503d60a48741038a0c241a982a72562527c5e88bc9178a1d0c302850f0b16082c129866f155a2eac61182de815b2d4c5ca91fd0fca1f5c3f6878f0fd21f3c0a48a0b038a00748cc816d175613e40638bd1015a2dc418482a72562094c5e4807f133a3efa056d1fd0fca1f5c5a987ed0f1e05240e2816901ea1df44c4898d04a2472413982a508be0cc419686c30159094e3a183090606527c35b8bc50e121a3c102d0a10409031e0a492f506a60a9417b40ad8e824c4491580cf015a02bc12980c725050bde8e48b7080c305746ce8b951416018417f811100960c9452b82f723f90bfe030815d1416117c6ce8b950e82071414e8ae123f61fb43c7804b14ae0344909919500ca065c0b480f30e450a76943816080c305746ce8b950e82282c0e28aad0552169c395806b02222eac95281ef00c22032087c98f0d5e25b408791b882bb36745aa815d02de283414e8a5903822e5c18783790fda1df474c8bad22162f3a0aecbcf053a2964506815d000a025c0e08b552bfe545c27c8457229e1fb417f8b9706f20574184825116e505760ae8b9705ff48b45e7415d979e05743da8b7306122d520aecbcf2c062d5419282ff178e0a7452c801d17a64ae45e787e9039a57fca8b87b50e9a1f3c5b992ed253e527c0f782a5170a08841ad815d04120c4c2d8840d29c201bc03881eb1046) (ReplayFast.packedGroup 6 0x580c2c5847f01561e4403040ab80161d0c055903f04620c2406340ab88fe002c0308085013a007436d90270216424c07990c5018214640c0821506e202ac15085b71f36033452040c7a0b2117c8fa8ba08113043c0679185012e448c52a401d8112007434e82050b0e0582044c587003a022434f82ce8113022409f801d018e1a7c0e9869f058e081400782b0818f1c1400e80ed05be1a0447091a5034d022638286810d061d0c04e80c70e5e1ca41ae808902a20bf4ae5826b0b921084aff846885fb1c1416f813500aa1a0c1cd42eb826e016a063c68307360b7c38282eb018e04d402a42eb8e0a0b7c1d7931b01820152063c7050d021a0c7cc88e1232e031ca7f868307361c140d382de835706840d581ad027a19448c342dfac061bb43a182eb1b3a149c16f82fd172a0c245b842fd810a0bf48a686ed0e860bac3b083210d1e10dc480933b2a110bf6376874305d61d8419084370d0604fc347868d05fa00240208ae52a110bf609f90d526b25422175c6810d060544b01806085bf580c5a940c78d1e0fbc1b6401d8d021a0c0a880c700390b3e10281608273199c09c42c18d4e24d200ec127003906ce98d82fc80bb06cc02e42b7824e0baa135d31b181d098e0458386849f049c87d4249824e1912123c1270f7d0896093951c833357fc0e695ef0f6a0c740cc8ee702324ce48e441d5842a07520ffc92713c1063ea2089968313007c1c040318062089209cc139056d048e35388b681bb1ca4091405d80ba03720c2cc7d068105f634d818882f715c4896824f2409028605086a700a254e40e3808b064a016c0bd8e7b02fa0ab449c83e104e6091a0bec08b231a063a050c051038e0c74192805b014105ee025831d038e022c07382c103fa48620a9c23d04d504263b68fb08143028408494dc8143021436c8085060e029c025953915722a3c54e86bf155a19cc0ba893309f213ec0be8ab280a3054c0c6817b2a72007c0e38325030a037c467852b00a20284a52418582a609240bd808b030a063e90c82df1ea1061604592190e96054c891824902f60614398907b2169054e04581c70372029c0c78153009654e400f874b00a20a1c72c8644833f0da416741538096022c6ce81c703fe029c0c780df23190526045813e821f15641ee838481c7038c50b845b1781038e22f8459140d02765c4801f813a007c1f840b9804e098a04ec12700fe0584383810f0d021ba41dd80b8811f00640eb401f84e601fc302819f003e054c98d8215004201c4037898f12da023c20983fd082e35840b183a30771023e010812702c201fc0168399029240fc07188ac803f067c03f86b1011e0f2403f86b1033e049c30185f106da007c11d94dd04de02742cf95970cbe23f20cfc12700fe04fc076955700fe04fc09380ed1a1201fc0a98021027e049c07684131ac201820a9c579024e01fc3cb82e902c2067c0d6866702a608721f8cd9d0db10fae1f58ed48797116c1e542c385820b0c00a8d1487db049c6468739050d0a6e12c829a81c3022c45e802501c252a21f5ceeb00590f760e289b8822b04a47948fa319e602fa00ec01d0229081600e8204860700741814083803a020a0f5c01d03d5067e00e819e84170074105410f803a043a0c4c01d03110ebe00e83ae824700740914221803a08820d4c01d03510b1e00e82c6877700742944011803a004215bc01d056d0ec600e83ba874f007436a43a3803a248a0adc01d02b50e6600e89608727007469f438b803a208a1c3c01d1155035600e80d486e3007477c436f803a0e621b6c01d0efd0d8600e909486bb0074841435b803a135a1abc01d08dd09de00e8f42804b007401240bf84ee02fc1ee41158e9635f201cc03901fe1e0c3fb811510ce40da132c01d0efe577c1324353824e4c32137cd2f04dd0d2e7ce8fd705ba45821a2c12726010cc67c88f930dba3e32196d03720721b748184035806a15bc03c959326aa31dc893941d0d7a07040a588d083e707140f94027824e009a194c0e507d50c4e79583c11e6d09be945823a827709cc7d78cfd19ee42fc09d826e861709cc484430380e20734037882285fb1d2c60742d58d4e04fa162c1270c910a9e95281608547049c32342859e1a049e03f8127134108fe045830a82fb022ca36415585ae059c25685a910f10276945859f06ae18c417e84ca804f115c04e960302fa106420185ed0c0a0a6411f934b003a16041428ef90c9e008403f821508a2107436d8155004e19ac9b488ad1876209c68185370cee229211fc09d2c06100c2c0807f0736115c12181d504d508c64f9845f16f1027620184570b0201fc9d990d507360274004912b142608c42f8823f0c3e51fcacb87c320e108fe03f845714261f0c8734231a2560a64201858104e61064118841d2916115c50990e727660a8a118c273003a115c118823f142610646a685812a42522c20187c721ce4a7439d81b324de551211fc27308321604a90948b0806115c11f8371253a3a7211fd3b1083201fc020823f048609aa118d3b302ab01fc118809d2c0617e42078148813b103c1538155054e02741b684030b02566c1cd807f0f850a9e20c840f00fe08c42c090f302924a84a9c853107360d7c38e896a846308c4990812700fe17f45104231881e00b4269809d80fe0b140f182310e06106415385810736)) (q (ReplayFast.packedGroup 6 0x8dc86481168007000466d8dcb079a3ad2000c003207200047fb83cd205d000e0008ff7115a000c11b8e37079e40ba001c8ad055a00048178ff700060ed48024003802a0ba418e81e48003017498d88ad1e7601fc000804d005a000caad8e9280073cec1568e370192000c10a834b02f20b0c19383350211000e5ff8ce30f4a000c3b5806c809b005479d931b0466104420683f91f3a0134749405da07240bc1e9802d115a40e481782ad024a38dc1e08e7322de0c6409b812f227a0cdc02e81bc824b40e41ec902e82033324080411588220f4c01640ad8252045405685bd1e3a3b047d594151f3d02b602a80ac82030bc4161409b802a026a06fc01508d1036600a8160818b104401640ad8ade446c433409b87ca0582026d011009305c481a4023802a0124816802301da3fd2011c04d1c6a0124011848b06524092011c01501b23f94062903b1e72013471a81010af6026c10b80231f21026e79c804919820cac1398fd1015a061c04d40d9809a38d409a8048818b013471a8049018a04d47f240c5818a3e4425185cd1e710316024804d1c6a00fc02b83cd00e608d481b40ad9d4a4eaa03cc3171281017e1398888809b40b4024805f1fea0f649a590368093013471a80491fea017e1e7902c8093013479c80011c6a40dc1ec902c8003005476b805f0d4e40ec16e88910afa013471a800120661034734841b1f22237402482191825000600a8ed700be1a9c81d84ad05ba22442be804d1c6a39a47c8821910f2083c99787a5204a03648c08fd10002059c7488411008a101401686692881017e00a804d1c6a3b5c7f2902d079e0f641ea83c31fea40dc016900307f210442068ef70b26403c7489033042a01e479c823902aa0784a1e903b0e723eba026d02d015a3ce402f8ff51dae12940268fe521360b5c10b8f91126e031485c404d802a02b410a825500be3fd479c85771dae040435383230142366c81d945304e6013409d40ad9e72017c7fa8ed7205a12940568fe501be04061e6903681bf1a9c188903a815b12940c8405fa6363a7c028c01505d5005e441890305a214bc822904a802b36743a580150492185400a81cb00a20a8c22b80172852310c25f911500ea18640e5960700a234ca00bc0150c2a072c0ef80150e52072c3a580170ef6002492d87d0802f0054151840d00a2189c0938017109a0224b038c4f03da378200bc01500a201d40808314802b01440e585af002e037c02f96070c7600b43e482b705e60c3c05686a7024a53cc00a93fb144900560289607005a1f247ce94f305e6184c30c801507aa41aa00ac015002600240169607002e049c7a48d79111a52b4086412580a2040618e8c8a815b0144b03863b005a1f243098619002e049c793899b025a04944e6810080bf005c06f8051015a19e402f40ad836602b40a482d901420d7a0a4c1f1036602b400b80df0b5e1d2c09381a9029209820f8c01707d9072e3a5824e815f072c0d3407b815e034a00bc1f1002e0144316807b26360eca0fbc27f27c507c600b807b2ab634220d9c74b05890406847805180a2005c1424051848e0c9472781010b66089403781b300a208ec3a582511cc5014691c85b300a25374ac1897d06c906ce08085b3068a06cc91c8285024e01441b28745264210341b9410186a607dc09382870c26185c2d9834503e248c419a810127221ac20fbc127050e185c39085b3044a0d240f8c12f00de04dc10d94c283db01440f68369047d05d60ba8a4a83db014414041e7842642c491841e185ae079a0efd4dd2852555a0ddce25007a549c0dd81a7072a54220ddce2502423894019801f1c4a43240d3839522221fc43168053002e11a417483ff082a0f9425f87210e52468c0b9827d03750486090803283a7027c87841a7834e3f520dbc0731176284a0d3c1fb1c49060610a931b0601054636e82dd02a105ee2b281df21650546256817a8217127c2834107abfe1d34aaf82bb2a89033600e86b0818f08242c9859b0d6502ce2d6868d0d6502ae0558b4513c2031c5a181070c1a117421680b31012216c40a93a5073a12fc0db40b3818e2d0c0558b450e7a27840668a3b0382041c059810b07b207b2085c0c71686168c5a0810713c2033451d81c101562d1439e872b151210b40cc832517d607fa083cb3b22162d02066d5391681031e5a089e11b660f2c59d40c181420522055c9e10113580c042800b14961d0c055807f003a162c3a1800b018e02140558325063a01fc183801d173a2a945b6806b0112168c2d387d112fa2e82044cb41021e00743a1808906e62b5c27c809703c2453c3d7822e81130d3c5bf92b10fb61f7c3d6877d045a46140f781f117224a94585400b810a043c0558307064a0de43f6877d0fd21f3c18e807f003a1d0c060800b06f6369c7778457237213e40668107148229745238a1d293e01ac0448a49069e0e7a083c3790fda1df43c7810b1252041c89183588217115c0358e9901a6065c8bc81f6819b0de43f6877d155a3a642318baa8183018400e80cd018203b41d540cd803a11a406080ed026a00746b08f512aae1bcc21f8476818339ec0c18838815702ac032801d0e861abc358800b013a25b4384898f052202140c1813f043a45346a28ae50b8624b2055c01d013a1d0c4b687090356060c27c86af0d161a44358800b0522) (q (ReplayFast.packedGroup 6 0x2a3c4f5813b03ee0c34599911503de016457c80790e2618345a587d7002229048e482a500fa09640618609023a0c1c00f823100d602240d08b6124c61fa43f687ad0efa08ac067912d10ca1e744aa90d718be05dc5ae95c307d2480488982091c4213dc0bf8fba80fb290449e8b38802327ac09d81f700163674055830d166644540f7805915f21a441838207002101e64f5813b015607143f291fa80b31d04307889b10de08a43dd400b8016016419180aa80b304ec03c8a8f0b4e27ac02c8741038a0aa4406822515f101e60368059027607dc4f5807901561d04716890f23f22d2c0cb819b01622be410992a5046e41a459c81ef048a0bbc5994079863e002a02cc00b13d601ac1928a8e8017016409f80ed001501665a98065034e0e5402c800b1d89016603280f3015d002e04589eb1b3a02ac044800b13d604ec0558e2d0fce217c1c68b4b16c22904a8491970d620df4337843912d22d74aab803f00b20ca40ad400b93d604ec0fb85a306ee002c5b081d11592022c52081c1071e183c57c821306bd01b60098ac880bb073c3aa911880ab0dac3449484809f004c03680048073022c1ef401b808a3c848ec8026802709cc009809d00ba00f41c880390036009404087ab009e4c6c08a94d8809f09cc009809d0046017401e83910072006c012808117ea15bc03e81290f5603e425283970fe6435c41f836f061608540c88f1d1e5a0f341da8f1b29b22214216919e8037006c1318ccc8073004c139805d007a01f409781370bd602a40c6805100aa01f4009805d04e600f409781370bd602a404280510072013c0c6809d004601e47948ec71fe2021c05b81031fed021e13989ad0ec101e6139805d026e04bc01c89ad0026013c01e83910bd6009406b80a9031a059404e802300fa0e542b78129072e1fec3fb8787106203fc3b08ed11da63b6436e810a8073004c02e803d04e60e4409781370bd6009406b80a9031a059404e802300fa1eac44080f9094200e413480a50ada2fd40018086807309cc009809d0f56017401e812f026e17ac054818d110201f401180f909420e4401280d702ca1a9c01c805117e9017600980790822017203cc0b9013a1eac03c94f4817302e403e8273002604fc0cf8081013a0174191841508da0d9205cc013033e09cc125807d017204fa052d31b004d01f604582730026010c9e4929311c601f428c809d02b253d40768079879e2fd2009c27307e2031c13980a5002633f405280851b3a1d0c0c183728027029401180c7217e15b47d792d3010a1b6c13984a31a720e5c3fb88510cea1954009938b1e8e02947d7808504e63a9403c938a814b007c38380a4805300a474440c79b3a09cc00e86d880273c9413d8e80801b1d34a8b95ff001a0c9400990c9221610542848119018e3634968867d2b2d031e0e6805b29b9004e04b874d2216004c1d4854b02be42146c24097823e041c0744013839a016c7a8400d839a00349038141023608fa006c1392a724324232874d039a04e48648013018e016caff81992a7204f40a7811b122e0b3408c86b12a12240c0d18883001a0b5c4f78a451526025c10f80eb217104e60e680090272481c11fc05b121508ce268952a82730734aff95172a7201c411981392216027420a851f1eee07a2119c1cd25d657fca8b9539013a0d9420a90f080270bb408f823280130024009806f06c108de8f280d884630c7488a811d0d2209440a095ef00ae00fc17182b2844b07bc10c405d805a08c402e825d044908c601682311a1208dc1928204846f28947fe83bf1c5d08ce38b95cd2a8908c668480ed027d08be0e3808b02790896016805d2055005600a83b6836f00540db4223802a24aa10ec01504e903b600a80ec80b7005402d417f802a05fa10dc0152881083600a820c8433005415340f5802a03d20a1c0150285057600a815c80c300540304213802a0a720b7c01502dd001600a8004841f00541994209802a0d420b9c01502e5081600a8ef683ff005424b41fb802a0a620fbc01509a507c600a823283db005417441e5802a366a0c7c015031d078600a947083bf005450941d5802a16d20e5c015148506f600a8b348367005458641b1802a2bea0d4c0151699067600a8b9282f3005458a4167802a2c8a0b0c0151401055600a89ec82a700545264149802a2d6a09dc01516bd04b600a8ba0824f00545cf4125802a277208bc01516c5042600a8b2681cb005451c40e3802a2c0206dc0151735032600a8ba4817f005459540b98d4e555a02fd33b0d4e438a014c0db00523a3424a85830172008c1cd8e6f1bba06742b882231d023a0c16886a7215a4cba014c01501e602e40118e8b091e057414186291d1e4c6c16a4027802a1ac403f8411080a106c016802700be038c05f80c900520a6205fc01502c2580c05f40e380460cb41e9883a8053027c01384050822011407180e5264600a40128549074a4692071c6b10822101420d80c9004e00b407187d107cd038e00a81351a4e07540a940c98a6642342984027808a009c86a40bf802a038a05bc2dd0001009e00a86b1083620e4208802d080a011403f80231c3a151c0d8815d004e3cdc1968dcb006e02fc7d680b703ee14cc2288160804f009c036c629004501761eb83d31c5d000e001804d0002336c7eb83cf1d69013600a82ad115a) (ReplayFast.packedGroup 6 0x17400f922d022200e400f874d000e06cc4e9801100ba07340cc83252216002457e80b3160a0eb4a9584bf161100e600f8007002201742688b09039a0c9488581b4803f001c6ce8b0a801b007c1a78058800f01540098ac1000e029c030800d00220174192803902c60444592800b09f219cc1d04055aa72001e02a8061000e01a4a9e910b146501a6088800700aa01840e2800b23f61fac42b87e710be1fb43be878f0fd2207c006874101f619cc0a6850102d6065c895826701a60f641e884b0800f015403081c5001647ec3f588570fce217c3f6877d0f1e00343a0891f123628dc22f811101f619cc0a685010dca1aec35c8267229e051c0b585d90b4a024c04a81970f32034c034800680c3002c4ed800d0e9a01543a09539248604444d9850901f619cc0e18bc313b100361bb800d2c0602244ed400d801a2ca202ac055017e04941bb808880ab01540718199021101660e981ea80ab1b6c02a810900b20ddc1af405980220174192822100160c247ef95ff00220174192811103560164268816680ab54e40844011842a367400b805d010a00444ed85a72a72545c88589b308ae22bc4ea4011810a004c02e806b0b4e004402a801f1582029c03080751c66485c12a854f295901860088055010a004c56080a708be00b402e80330116071c05089f513350156a9c8011810a117c02e80170e8207143958061003e28dc01181111236247c0088089165100462d3845f00d607143a092630bb2175c28087ed0fce47cc8a7878f0efa217c389860b0126025400880d30dc2065c338805502d5018601680172c0611840e68b17146604440308b110a1254da042c01700ba04940849603017e54e407292630fda1df474c910b02f10176541805d2a72286a02ec085002e01745414085937e07040b78a832c062a1439e9263010a00b4230875d14fd02164df845f02dd020e047800a810300748e3810d1b3a0afa030d2630fda1f8c3c785010d7a095c1c1849b0a250056042808300c2004c040931b0582081410e874d002a10349214015805a562ca8a8015080236d2041c061002607ec016806101024c6c160934b010a081410e92190105021698d934b0e4501869a5931b05aa0182041c3f908aa037a030c091010e020c35086a900fe025c18d808500c202041af80a704be54e410c40978afa08749dc82c88123002c9a582ac810f020c354934b00160ab403f831d03060bda042d55b1991018619180810afa4c6c042823900c10216040857d263608e429c83550d464b840ea80d9034a0d1c15c4083a696019a040c1f1049901860f280828073055c05385110071005e00b8061010202142ac89ff025a02245d1873d0e562e44aae8b0b0c46030c0098ad7001624349128b7e810b005c0ba405b85a2390a02ac0f7235d005e0429603002e02040358a030e7a54e44db89f900ca57fc0cc89f1221614244fb89fd0c1a015404b89fa802f57fc2848017072a1d340e695172216050c02d90c90232021cacb92d129b9021e515848128f619f202dd10b039a142404080850b4e005c1ca8e331ea207b40af8a2b2b2d005e0e680172a2a54dc2068e26802f02040e6874d2a2a016c0cc8121002e04d48cb84b3043d005e8648199039a016ca8a874d002e204c83f87d0802f002cb018eed210a1184a148016810b021409385092bfd02160ae8161010201acb0180c92a72054c0e095172216115c0ce91850eee20948f594c90482036a040c08115462a940cc8a952216270c0b78a9f0466088a040c11f097e565c55281cd0332016c005913d05da041c04b90c9221650b4ae6894480fb0b4471f407b96ee0b6c643407981be077c26c406d83c6002a033c8ad0017002c033805d0155019e0059539001657fc28484f900f601e4036874100ce07dc0e2953d2a7e0cec51e8b490fda17648f4814b07421e3c3f1809502d63484a6440798016580c006406d8016580c08b806d02de019ca9c9517033207dc0e5820f24c606c43f6877d08ea0194230809702ba063c268814880db019c0e2800b00da0c3403c8741221601e4005819900ce1cac5974079801606640de406d80ce01b403d821b0b4e01ac03c407ba216002a036c00b2216019c10d806b00da01e6033800b2c06045c69a81a880db019c03581c505521d04716875d071e2bd4406829723f1019e005805d01560554b0189ef2a7226d403692b90fd6215c03383251382442c68989e280cf002c03389e7012e565c194877880cf002c03395fe80db002c0cc89df2bfe01740558307061a06ac4e080dd00b2279c033c509001606644ef868913ca54e44da805d01560d9c0aa960313de1cf44f4910b290a18344f14059aa2e07343a684bf0d1e1c42008c06700f5002e036801113d6367405581c502761d040fb837f0fca1f5ca9e8b4b001602245b086ab0b4606fc57c92a5250e479411a8b39048a030492f8a40801727ac09d8d9d01560044a9e8b4b001602ac4f581c502761d041bf87eb10ae07dc2d181bf0c662be430492a50e1a4792005c01d015627ac0e2813b0e820dfc3f6877d00160c1c0fb801f2b960164032807108ea033c57c80910516098c70d405980160c1c09f80ed2aad004654780591b3a02ac4f581c502761d041bf87eb10ae07dc008863280b3169c09d40119b3a27ac09d81f7015607cc0058d9d0156)))) (q (q (ReplayFast.packedGroup 6 0x8c000800b008a0b8402783d1005a33cc1fc8d9d0002002400582ad0072004c008802b0ae242cc1708045078a1e84424879d21ae26f40028307002e006412d82d10052317c7e2401b803e017c000800b003600442858227007a0054023401f8036007600580750d4e00040088045215e089c17a401b8036002c00e805f00910076005801b0062011200dc01b01da002c008801f00ea060c0ed8d9d003a386a00fc0110056002c1438245002a00240b78307000e008c0c980450c52060c01683f903b6007c6ce8016803f004c85987a50ee61e7486b800902de183c00892c7003e1f948b1828f051a4e0c02980b50ed20102004c0110012090c00a82390016085401b802100ba00d40c38043010100d600a80130002004403282cb00c225c43ce87a50f42435c3b9884900ce390c6ef8e47078e14d401a8e3f093a38f41fd8e4480cf0f3c0008fca80cb00540008011069a53846de82e680c300047e082cb1fa90176008800904860054005807300d20f3c0358001057a40f201bc00b0002004415081850b1a01ea004c0370012017c02dc00b00930004008850b008f30841e7895080130024005804580020ab43538758806f00240058015006e017c01ec001007900de00a8009001600043ac4009863e0022018c0110b46555a004c01100160004004803100be00dc7d083cd1c1d00de02f800b00020f4461040318012002c0188067079a016a018c001004b0f4467940098b46002402f80270012017c008800b004a0b4c71b800b004a0b4c004805f00fe0854018804f005a0004011858907f210340248de480630024005802505a60f1405e804700be00442d1823d00623dac8024025801202f402f807f001600940008011065d00c603f828705263dcc0998362804b004c89b87a310a200047e980231e123f2c7e483d7091a00b498b8304801301fc004804f018a002410a800b0022004c01593c30f3a1e943d090d71092009416880198b4601fc009800507d615ac0118e6707f200642ef8eca804b01fc0278001005a10340184009801601d401c80110b4608f40008077008a106c202827f014e027c2088037040200940048898806f00e42b585a300fe004c0058011006e0b441f5805d00c2016c0328ded1bfa37d46b68489103a2cda02ec0390022168c11e83c5010900de009800b042a0004008807d00c237c471e805d006e05ea03ec00100463e7c7e282fb005901de00580750022168c11e807f050e01dc101829503b901de005807705a2004400580750072168c03e823c810b0f647b58efa80fb168c0088f6b1d9101de00880011c4600442d180010faa0f147e1403180263f2c7408ec31f9a1284018407580020ab2039c06b0002004471282d71be101ae16582d11d8901a600087d9028a3f7a033c00100220342032c001002237e41688e4080c300040088dfe80bb0004008807d1bed016e000801100b637ea00cd6032a720d92000c01902260064129800b0032005400880011fae372c1ec8eb480b3332415a405786be071c0734053816202d404c40419bd20f8c6f140198082022c0208019218a199489e80112326453448540198082006400782508083010401f86a70022555a020c003001500fe008813e807b076481c4011807a004401f83950016019499d81350542069a01fc041003100e600e88b8802300f4990803d002a009c01e8d71002a002c00880231b9602dc733827907d60fe4206803902e23b4a01ec03f007a04d400582ad085e1a9c73a403f807a04d4005831d03fa41fc001403d801600f40eb8053011600fc04e8d9d003a47241af86d900ae15ec49b829b010200740458287111e0cf428c84372276110c885818880af014c0958131013a3674005803d03ae007436c803b011600fc8cb80572792453407040579b3a002c01e81d7003a1b64029808b06be4724098803f013a07a444781f50a55014e029803d807a015601f8018807b019c03b866100aa00f48e3834307e253746ce9527013a08ec13786310556074c0be405580ce19841c48077013a3674117819480a7002c73e82cb05ae3b0a01dc3db055d00e6765900b02a24042008c2150076004402b80391b3a005c8648073007e002c18788ad18e639f2008c09d0076015c01c821500220a1c1289315107a06b40d280bb21920d6c333403b807208546ce80170026060400880750066309c04e803b050e545c0fd403b80ea085401987b3184e10ac212808d00764a9452d81de80770854136827119a2223c005830f1cfa43241d8403980720044029803b1b3a002c10a950d00ae0be409a80590142015202cc07f020101561568211067a1d82029c057042a00ec07e8d9d18f606e414988f7119d00ee09a807f060e08546ce801700260604008806505ca0014011857103164d9c3f487ad007207bc11685a300760d9436d870500ee02b201dc05705f2062c6d383648073002c09a80750d4e013200fc37926ce03d2008c011042a0194316910f00ea060400f81bb17ed007e09a86a7009a002a008c2150392085400a910f19da00f4a9384bf0fe2014c0f690c90026005401d80112a2e00b410681b707d20e4c2048d9d090e15ec00b88a32c19004604e910f0fe2004c10b841507fe048406f80a30e421ca46ce8173002e0cc4187802326ba3e12004c1a1035a17448c640078022) (ReplayFast.packedGroup 4 0xc2004d4c7013a00346ce86ab019a572c333803d0012098c1a1803e801b00342d885ad002a367404e801d0472010c14f881900c6561c57283bd03f2565c10586fb0082065419c83351a1251fc1ae81ae803b02746ce80250cce007418196032a72074a012c00d00e201bc04e8015026204ac045803b071603540159597053e0ecc22183af01050076006800b00e202742d88d9d029e00741a7804b074e074c0f58277009a10dc078835d01b10076006800b0b6208d444a85ad1b3a0094091801c804b199c03c898f00da09941ab8056801b08ec121806f006a090c00680250a8a0e6c11d881929b90036121800d26421aaa006d1c9023a090c11d8d9d019a537427e822f06be03bc0064043802a3d4200ecbd90039010614481e680030004189400782da001a01fce1b000d00f6145800680730dd40034037867e001a01ac2890d8900c67ae8006805b3dcc003402b8512147a014d2a5000d009614494ba8047000479b402180023ca200fc0011e6500760008eac80370004702401980023c9a00bc0011e7500460008f2a801343ac0034001813a006400b801b00160024000801103ae15ec0ff80cb1ea1006e00895570033005c17f803f002f005c02f805b01da005e00b801b00020044005804505c2013c01684110049005e00e80110036)) (q (ReplayFast.packedGroup 3 0x412001cae10003000c0038001001e4cec0068021003e549c00440018006001c000801503da0794353857b1a4a07842c98f51076604840198667013500060038023003e00041e683d9004245bc00d40038006002c09a800d803e006c07683cf0041002e001800b0d6200540eb8021003e01541e7801a8007002c04e8003002a009c35882ad063a0162004c3b50021001e1928019001a002400e800f0116001c11c804300620a7c0b4802c800f16c400a8d9d000e08d41d980290072037cb01835e803b002400a800d0e46199c0038235076600dc014830301bd002604e800d1b3a002404580ed0d56033401f94dd0686) (q (ReplayFast.packedGroup 2 0xa004c0090036008c1ec801e8013000400980070032007c0118051079a0082000c001000b580ca9c801080030c94000800d027d000606c800b046a00a42d180130012003c0098005021e0002005c0cd00150006000802e802300041b2400f8002062a005c0010db100160008004801300040fd40078002) (ReplayFast.packedGroup 0 0x1b3a00140008013000e006400486a7002e0054010801f0946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31839 : (runProg 6 (evenMask 217) (s31839,get4 s31839 0) p31839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h72 h76 h82 h88 h90 h94 h100 h102 h106 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R Z7536 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z949,(R Z4856 u72 72),Z949,Z949⟩,⟨(R u102 Z1955 102),Z5995,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2797,Z6747,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7754 u108 108),(R u65 Z226 65)⟩,⟨(R u94 Z1111 94),(R Z5215 u106 106),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2131 u106 106),(R Z6176 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z2992 124),(R (R Z6946 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4300 u48 48),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1390,Z5440,Z1390,Z1390⟩,⟨Z2367,(R (R Z6387 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3220,(R Z7158 u108 108),Z3220,Z3220⟩⟩,⟨⟨Z710,Z4646,Z710,Z710⟩,⟨(R Z1657 u88 88),(R Z5683 u48 48),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z6595,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R Z7308 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7553 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z980,Z5075,Z980,Z980⟩,⟨(R u102 Z1971 102),Z6040,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2850 127),Z6785,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z290,(R Z4006 u72 72),(R Z7835 u108 108),Z290⟩,⟨(R Z1180 u88 88),(R Z5261 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2149,(R (R Z6216 u82 82) u108 108),Z2149,Z2149⟩,⟨(R u124 Z3106 124),(R Z7004 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4356 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1438 124),(R Z5495 u48 48),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6420,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7193 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4696 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R Z5747 u48 48),Z1791,Z1791⟩,⟨Z2645,Z6631,Z2645,Z2645⟩,⟨Z3491,(R (R Z7399 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R Z7573 u108 108),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R (R Z5111 u48 48) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2010,Z6095,Z2010,Z2010⟩,⟨Z2899,Z6812,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z5323 u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z6314,Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4420 u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1491,(R (R Z5538 u48 48) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6475 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z7220 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4770 u72 72) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1826 36),Z5836,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2727 113),Z6672,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R (R Z7491 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7648,(R u65 Z129 65)⟩,⟨Z1058,(R Z5187 u48 48),Z1058,Z1058⟩,⟨(R u102 Z2058 102),Z6139,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2947 113),(R Z6877 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1314 u30 30),(R (R Z5399 u48 48) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2321,(R (R Z6364 u24 24) u88 88),Z2321,Z2321⟩,⟨(R Z3200 u30 30),Z7101,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),Z4532,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1550 94),(R (R Z5583 u48 48) u90 90),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2540 113),Z6564,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7260 u82 82) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z875,(R (R Z4815 u72 72) u90 90),Z875,Z875⟩,⟨(R Z1893 u38 38),Z5883,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),Z6721,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3596,(R (R Z7508 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u65 Z19 65)⟩,⟨Z961,(R (R Z4884 u72 72) u106 106),Z961,Z961⟩,⟨(R u102 Z1959 102),Z6003,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,(R Z6752 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),(R Z3919 u90 90),(R Z7759 u108 108),(R u65 Z237 65)⟩,⟨Z1129,(R Z5224 u90 90),Z1129,Z1129⟩,⟨Z2137,(R Z6184 u82 82),Z2137,Z2137⟩,⟨(R u63 Z3037 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4318,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,Z5458,Z1395,Z1395⟩,⟨(R u102 Z2376 102),(R (R Z6392 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3224,(R Z7163 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z715,(R (R Z4657 u48 48) u106 106),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5698 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6603,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,(R (R Z7314 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z990,Z5082,Z990,Z990⟩,⟨(R u102 Z1975 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2871,(R (R Z6797 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4024 u72 72) u106 106),(R Z7843 u108 108),(R Z294 u72 72)⟩,⟨Z1238,(R Z5285 u106 106),Z1238,Z1238⟩,⟨Z2153,(R Z6227 u82 82),Z2153,Z2153⟩,⟨(R u124 Z3115 124),(R Z7029 u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4374 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R Z5505 u48 48),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6431 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4712 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5818 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2669 u60 60),Z6638,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3498,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R Z7592 u108 108),(R u1 Z91 1)⟩,⟨Z1027,(R Z5134 u48 48),Z1027,Z1027⟩,⟨Z2019,(R Z6104 u82 82),Z2019,Z2019⟩,⟨(R Z2909 u88 88),Z6817,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z366,(R Z4162 u106 106),Z366,Z366⟩,⟨Z1287,(R (R Z5336 u48 48) u90 90),Z1287,Z1287⟩,⟨(R Z2237 u108 108),Z6328,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4454 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1529 94),(R Z5561 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z7224 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4781 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1830 36),(R (R Z5843 u48 48) u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2738 113),(R Z6683 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R (R Z7495 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3866,Z7672,(R u36 Z148 36)⟩,⟨Z1070,Z5195,Z1070,Z1070⟩,⟨(R (R Z2081 u72 72) u100 100),Z6147,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u113 Z2956 113),Z6888,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4250,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5405,Z1356,Z1356⟩,⟨Z2330,(R (R Z6370 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3208,Z7111,Z3208,Z3208⟩⟩,⟨⟨(R Z692 u30 30),(R Z4540 u48 48),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6571,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7277 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z887,(R (R Z4821 u72 72) u90 90),Z887,Z887⟩,⟨(R u102 Z1899 102),Z5959,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2782 102),Z6729,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3616,(R (R Z7522 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R (R Z7545 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z967,(R (R Z4894 u48 48) u72 72),Z967,Z967⟩,⟨(R u102 Z1963 102),(R Z6011 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2826 63),(R Z6760 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,(R Z3978 u72 72),Z7765,Z247⟩,⟨(R Z1154 u24 24),(R Z5232 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,(R Z6196 u82 82),Z2141,Z2141⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6957 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4340,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5483,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u102 Z2383 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3237 63),Z7171,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4664 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5728 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6612 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R Z7318 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R (R Z7561 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1004,Z5087,Z1004,Z1004⟩,⟨Z1983,Z6071,Z1983,Z1983⟩,⟨(R Z2883 u24 24),(R (R Z6802 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4036 u48 48) u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,(R Z5299 u48 48),Z1248,Z1248⟩,⟨Z2162,(R (R Z6240 u24 24) u88 88),Z2162,Z2162⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7043 u82 82),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4398 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1470 u30 30),(R (R Z5514 u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2501 u108 108),Z6439,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3258 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4752 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u124 Z2688 124),Z6652,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3517,(R (R Z7410 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z113,Z3823,Z7604,Z113⟩,⟨Z1038,Z5166,Z1038,Z1038⟩,⟨Z2027,Z6118,Z2027,Z2027⟩,⟨(R u49 Z2914 49),Z6842,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4174 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1296,(R Z5348 u48 48),Z1296,Z1296⟩,⟨(R u36 Z2244 36),Z6344,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3163 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4490,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1536 94),(R (R Z5567 u90 90) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2531 113),Z6543,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7235 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z811,(R Z4796 u72 72),Z811,Z811⟩,⟨(R u36 Z1834 36),(R (R Z5849 u48 48) u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2745 113),Z6695,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R (R Z7499 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3875,(R Z7679 u108 108),(R u76 Z181 76)⟩,⟨Z1075,(R Z5201 u106 106),Z1075,Z1075⟩,⟨Z2104,Z6155,Z2104,Z2104⟩,⟨Z2971,(R Z6907 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z455,Z4262,Z455,Z455⟩,⟨Z1369,(R Z5414 u48 48),Z1369,Z1369⟩,⟨Z2343,(R (R Z6375 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u94 Z3212 94),Z7131,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4552,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5634 u48 48) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6576,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3376,(R (R Z7285 u82 82) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z922,(R Z4827 u72 72),Z922,Z922⟩,⟨(R u102 Z1906 102),Z5970,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2789 102),Z6735,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3620,(R (R Z7527 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R (R Z7549 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z973,Z5057,Z973,Z973⟩,⟨(R u102 Z1967 102),Z6023,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2841 127),Z6767,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3994 u72 72) u90 90),(R Z7782 u108 108),(R Z270 u38 38)⟩,⟨Z1174,(R Z5243 u48 48),Z1174,Z1174⟩,⟨Z2145,(R Z6204 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z6995,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4350,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5488 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2390,Z6411,Z2390,Z2390⟩,⟨(R u63 Z3244 63),(R (R Z7183 u82 82) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4680 u48 48),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1757 102),(R Z5739 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2633 113),Z6623,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7359,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R (R Z7565 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5099,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2004,(R Z6083 u108 108),Z2004,Z2004⟩,⟨Z2888,Z6806,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z320 15),Z4130,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R Z5309 u48 48),Z1273,Z1273⟩,⟨Z2197,Z6287,Z2197,Z2197⟩,⟨(R u63 Z3125 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4406 u48 48) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 Z1480 94),(R (R Z5528 u48 48) u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2505 u108 108),Z6460,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3263 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4764 u48 48) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1822 36),Z5829,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2701 49),Z6660,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3531,Z7459,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7631,(R u65 Z118 65)⟩,⟨Z1051,(R Z5175 u106 106),Z1051,Z1051⟩,⟨(R u36 Z2036 36),Z6131,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),(R Z6864 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4198 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1303,Z5370,Z1303,Z1303⟩,⟨Z2303,(R (R Z6355 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3175,(R (R Z7094 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4522,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1546 94),(R (R Z5573 u48 48) u90 90),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2535 113),(R Z6552 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7254 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4808 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1838 36),(R Z5859 u48 48),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2764,Z6713,Z2764,Z2764⟩,⟨Z3591,(R (R Z7504 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3880,Z7733,(R u1 Z201 1)⟩,⟨Z1086,Z5205,Z1086,Z1086⟩,⟨Z2109,Z6163,Z2109,Z2109⟩,⟨(R Z2988 u60 60),(R (R Z6932 u24 24) u88 88),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z476,(R Z4286 u106 106),Z476,Z476⟩,⟨Z1376,(R (R Z5427 u48 48) u90 90),Z1376,Z1376⟩,⟨Z2348,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2348,Z2348⟩,⟨(R u94 Z3216 94),Z7136,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4630,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5647 u48 48),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2568 113),(R Z6584 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,(R Z7291 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z934,(R (R Z4852 u72 72) u106 106),Z934,Z934⟩,⟨(R u102 Z1951 102),Z5990,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2793 102),Z6742,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3639,(R (R Z7532 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R (R Z7537 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z950,(R Z4858 u72 72),Z950,Z950⟩,⟨(R u102 Z1956 102),Z5996,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2798 102),(R Z6748 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,Z7755,(R u65 Z227 65)⟩,⟨Z1112,(R Z5218 u48 48),Z1112,Z1112⟩,⟨(R Z2133 u106 106),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3002 124),(R (R Z6947 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4302,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1392,(R Z5447 u106 106),Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6388 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u94 Z3221 94),Z7159,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4652 u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1659,(R (R Z5689 u48 48) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6596,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z7310 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7554 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z984,Z5077,Z984,Z984⟩,⟨(R u102 Z1972 102),Z6042,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2852 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4008 u72 72),(R Z7836 u108 108),(R u102 Z291 102)⟩,⟨Z1181,Z5262,Z1181,Z1181⟩,⟨Z2150,(R Z6219 u82 82),Z2150,Z2150⟩,⟨(R u124 Z3108 124),Z7006,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4358,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5496,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6422,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7197 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4698,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z5749 u48 48),Z1808,Z1808⟩,⟨Z2647,Z6632,Z2647,Z2647⟩,⟨Z3493,(R (R Z7401 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7574,(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5112 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2013,Z6096,Z2013,Z2013⟩,⟨Z2906,(R Z6813 u108 108),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5327 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨(R u63 Z3139 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4426,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1492,(R Z5539 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6476 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7221 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4773 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1827 36),(R Z5838 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2731 113),(R Z6675 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R (R Z7492 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,Z7649,(R u65 Z130 65)⟩,⟨Z1063,(R Z5189 u48 48),Z1063,Z1063⟩,⟨(R u102 Z2059 102),Z6140,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2952 113),Z6878,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4234,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5400 u106 106),Z1341,Z1341⟩,⟨Z2326,(R (R Z6366 u24 24) u88 88),Z2326,Z2326⟩,⟨(R Z3201 u30 30),(R Z7102 u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z669,Z4534,Z669,Z669⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5585 u90 90),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2541,Z6566,Z2541,Z2541⟩,⟨Z3326,(R Z7262 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z877,(R (R Z4818 u72 72) u90 90),Z877,Z877⟩,⟨(R Z1894 u38 38),(R Z5935 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),Z6723,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3613,(R (R Z7509 u24 24) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R (R Z7542 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z964,(R (R (R Z4885 u48 48) u72 72) u106 106),Z964,Z964⟩,⟨(R u102 Z1960 102),Z6004,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2811 63),(R Z6754 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3943,(R Z7760 u108 108),(R u65 Z238 65)⟩,⟨Z1142,(R (R Z5228 u90 90) u106 106),Z1142,Z1142⟩,⟨Z2138,(R Z6186 u82 82),Z2138,Z2138⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4322,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1396,(R Z5460 u48 48),Z1396,Z1396⟩,⟨Z2377,(R (R Z6394 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R Z7164 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4658 u48 48) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5704 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6607,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u1 Z37 1)⟩,⟨(R Z993 u24 24),Z5083,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u102 Z1976 102),(R (R Z6047 u24 24) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2880,(R (R Z6799 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z300,(R Z4028 u72 72),(R Z7845 u108 108),Z300⟩,⟨Z1239,(R Z5288 u48 48),Z1239,Z1239⟩,⟨Z2154,(R Z6228 u82 82),Z2154,Z2154⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7034,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4378 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1465,Z5507,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6432 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4718 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R (R Z5819 u48 48) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2678 124),Z6639,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3500,(R (R Z7407 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,Z7594,(R u1 Z92 1)⟩,⟨Z1031,(R Z5144 u48 48),Z1031,Z1031⟩,⟨Z2022,(R (R Z6114 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2910 u88 88),Z6825,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4164 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1290,(R Z5337 u90 90),Z1290,Z1290⟩,⟨(R Z2238 u108 108),Z6335,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1530 94),(R (R Z5562 u48 48) u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2528 113),Z6535,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7228 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4791 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1831 36),(R Z5844 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2739 113),(R Z6684 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3566,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3868,(R Z7673 u108 108),(R u36 Z160 36)⟩,⟨Z1071,Z5196,Z1071,Z1071⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6892,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4254,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,(R Z5408 u48 48),Z1361,Z1361⟩,⟨Z2338,(R (R Z6371 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3209,Z7112,Z3209,Z3209⟩⟩,⟨⟨(R Z694 u30 30),Z4542,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5602,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z7278 u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z888,(R (R (R Z4822 u48 48) u72 72) u90 90),Z888,Z888⟩,⟨(R u102 Z1900 102),(R Z5962 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2783,(R Z6731 u82 82),Z2783,Z2783⟩,⟨Z3617,(R (R Z7524 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7546 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z969,(R (R Z4898 u48 48) u72 72),Z969,Z969⟩,⟨(R u102 Z1964 102),(R Z6012 u108 108),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2834 127),(R Z6761 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z249,(R Z3982 u72 72),Z7768,Z249⟩,⟨Z1167,(R Z5234 u90 90),Z1167,Z1167⟩,⟨Z2142,(R Z6199 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4342 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1425,(R Z5484 u48 48),Z1425,Z1425⟩,⟨Z2384,(R (R Z6400 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4670 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5729,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6615,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R (R Z7319 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R (R Z7562 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1005,Z5094,Z1005,Z1005⟩,⟨Z2001,Z6072,Z2001,Z2001⟩,⟨(R Z2884 u24 24),(R (R Z6803 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4038 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1257,(R Z5303 u48 48),Z1257,Z1257⟩,⟨Z2191,Z6248,Z2191,Z2191⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7044 u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4400 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1471 u30 30),(R (R Z5517 u48 48) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2502 u108 108),Z6442,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3259 127),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4753 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),(R Z5824 u48 48),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u124 Z2691 124),(R Z6655 u108 108),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3524,Z7444,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7617,(R u65 Z115 65)⟩,⟨Z1046,Z5167,Z1046,Z1046⟩,⟨Z2028,Z6119,Z2028,Z2028⟩,⟨(R u49 Z2920 49),(R Z6843 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z378 u24 24),Z4178,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1297,Z5349,Z1297,Z1297⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1540 94),(R (R (R Z5568 u48 48) u90 90) u106 106),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z7248 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4802 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1835 36),(R Z5851 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩,⟨Z3579,(R (R Z7500 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3877,(R Z7681 u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨Z2105,Z6158,Z2105,Z2105⟩,⟨Z2984,(R Z6908 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨Z1370,(R Z5418 u90 90),Z1370,Z1370⟩,⟨Z2344,(R (R Z6376 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u94 Z3213 94),(R Z7132 u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z702,(R Z4622 u106 106),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6579,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R Z7286 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z924,(R (R Z4834 u48 48) u72 72),Z924,Z924⟩,⟨(R u102 Z1907 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2790,Z6738,Z2790,Z2790⟩,⟨Z3632,(R (R Z7528 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R (R Z7550 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z974,Z5058,Z974,Z974⟩,⟨(R u102 Z1968 102),Z6028,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2846 127),(R Z6774 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z3996 u72 72) u90 90),(R Z7787 u108 108),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),Z5244,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,(R Z6207 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z6996 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4353 u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u124 Z1429 124),(R (R Z5490 u48 48) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u102 Z2394 102),Z6412,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z7185 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5740,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7385,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R (R Z7566 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5104 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2006,(R Z6084 u108 108),Z2006,Z2006⟩,⟨Z2891,Z6808,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z340 79),(R Z4134 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z5311,Z1274,Z1274⟩,⟨Z2203,Z6292,Z2203,Z2203⟩,⟨(R u63 Z3126 63),(R Z7050 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4408 u48 48) u90 90),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u94 Z1481 94),(R Z5534 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2510 49),Z6466,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R Z4765 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1823 36),Z5831,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2706 49),Z6663,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7465,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7645,(R u65 Z126 65)⟩,⟨Z1052,Z5178,Z1052,Z1052⟩,⟨(R u36 Z2037 36),Z6132,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),(R Z6869 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4202,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,(R Z5390 u106 106),Z1304,Z1304⟩,⟨Z2304,(R (R Z6356 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R Z4526 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5574 u90 90),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R Z7255 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4809 u48 48) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5863 u48 48),Z1871,Z1871⟩,⟨Z2768,(R Z6714 u82 82),Z2768,Z2768⟩,⟨Z3593,(R (R Z7505 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R Z7736 u108 108),(R u1 Z213 1)⟩,⟨Z1095,Z5207,Z1095,Z1095⟩,⟨Z2121,Z6166,Z2121,Z2121⟩,⟨(R Z2989 u60 60),Z6936,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z478,Z4290,Z478,Z478⟩,⟨Z1382,(R Z5428 u90 90),Z1382,Z1382⟩,⟨Z2354,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2354,Z2354⟩,⟨Z3217,(R Z7140 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u94 Z707 94),(R Z4634 u48 48),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5649 u48 48),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),Z6587,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7292 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z935,(R Z4853 u72 72),Z935,Z935⟩,⟨(R u102 Z1952 102),Z5991,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2794,(R Z6743 u108 108),Z2794,Z2794⟩,⟨Z3641,(R (R Z7533 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R (R Z7538 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z951,(R (R Z4879 u48 48) u72 72),Z951,Z951⟩,⟨(R u102 Z1957 102),Z5999,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3895 u72 72),Z7757,(R u65 Z232 65)⟩,⟨(R u94 Z1122 94),Z5221,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2134 u106 106),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6949 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z484,Z4310,Z484,Z484⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6390 u24 24) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u94 Z3222 94),Z7161,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4654 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5690 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z6600,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,(R (R Z7312 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z7555 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z985,Z5080,Z985,Z985⟩,⟨(R u102 Z1973 102),Z6043,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2855,(R (R Z6794 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z292 102),(R Z4018 u72 72),Z7839,(R u102 Z292 102)⟩,⟨Z1235,(R Z5264 u48 48),Z1235,Z1235⟩,⟨Z2151,(R Z6220 u82 82),Z2151,Z2151⟩,⟨(R u124 Z3110 124),Z7007,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4366,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z5499 u48 48),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6424,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4706,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z5751,Z1809,Z1809⟩,⟨(R u36 Z2653 36),(R Z6635 u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3495,(R (R Z7402 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7588,(R u65 Z68 65)⟩,⟨Z1023,(R Z5114 u90 90),Z1023,Z1023⟩,⟨Z2015,Z6100,Z2015,Z2015⟩,⟨(R Z2907 u88 88),Z6814,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z349 u72 72),Z4148,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1285 u90 90),(R Z5329 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2231,Z6319,Z2231,Z2231⟩,⟨(R u63 Z3140 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4442 u106 106),Z618,Z618⟩,⟨Z1499,(R Z5541 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6483,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4777 u72 72) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1828 36),(R (R Z5839 u48 48) u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2732 113),(R Z6676 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R (R Z7493 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7651,Z141⟩,⟨Z1064,Z5193,Z1064,Z1064⟩,⟨Z2064,Z6142,Z2064,Z2064⟩,⟨(R u113 Z2953 113),(R Z6884 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4238 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5402 u106 106),Z1343,Z1343⟩,⟨Z2327,(R (R Z6367 u24 24) u88 88),Z2327,Z2327⟩,⟨(R Z3202 u30 30),Z7104,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z5591 u106 106),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u49 Z2542 49),Z6568,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7263 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z878,(R (R (R Z4819 u72 72) u90 90) u106 106),Z878,Z878⟩,⟨(R Z1896 u38 38),Z5954,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6726 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3614,(R (R Z7510 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7543 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z965,(R (R Z4886 u72 72) u106 106),Z965,Z965⟩,⟨(R u102 Z1961 102),Z6007,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2814 63),(R Z6755 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3959 u48 48),(R Z7761 u108 108),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z5229 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2139,(R Z6188 u82 82),Z2139,Z2139⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6955 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4326,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1399,Z5461,Z1399,Z1399⟩,⟨Z2378,(R (R Z6395 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z7165 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4659 u48 48) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6608,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R (R Z7316 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u1 Z38 1)⟩,⟨(R Z995 u24 24),(R Z5084 u48 48),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,Z6063,Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R (R Z6800 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4030 u72 72),(R Z7848 u108 108),(R u15 Z302 15)⟩,⟨Z1241,(R (R Z5294 u48 48) u106 106),Z1241,Z1241⟩,⟨Z2155,(R Z6232 u82 82),Z2155,Z2155⟩,⟨(R u124 Z3119 124),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4390 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1468 u30 30),(R Z5510 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6435,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4720 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5820 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2682 124),Z6643,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3510,(R (R Z7408 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,Z7596,(R u1 Z102 1)⟩,⟨Z1032,Z5145,Z1032,Z1032⟩,⟨Z2024,(R (R Z6115 u24 24) u88 88),Z2024,Z2024⟩,⟨(R Z2911 u88 88),Z6826,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z375,Z4168,Z375,Z375⟩,⟨Z1291,Z5341,Z1291,Z1291⟩,⟨(R Z2240 u108 108),Z6339,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4470,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1534 94),(R Z5563 u90 90),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2529 113),Z6536,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7231 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4792 u72 72) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1832 36),(R Z5846 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2743 113),(R Z6688 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R Z7497 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,Z7674,(R Z162 u12 12)⟩,⟨Z1072,Z5197,Z1072,Z1072⟩,⟨Z2084,(R Z6151 u108 108),Z2084,Z2084⟩,⟨Z2961,Z6900,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R Z4258 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5409,Z1364,Z1364⟩,⟨Z2339,(R (R Z6372 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u94 Z3210 94),(R Z7113 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4544,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5604 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6574,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z7282 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z889,(R (R Z4823 u72 72) u90 90),Z889,Z889⟩,⟨(R u102 Z1901 102),(R Z5963 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2787 102),Z6733,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3618,(R (R Z7525 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4900 u48 48) u72 72),Z970,Z970⟩,⟨(R u102 Z1965 102),Z6015,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2837 127),(R Z6763 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z258,(R Z3986 u72 72),Z7776,Z258⟩,⟨Z1168,Z5236,Z1168,Z1168⟩,⟨Z2143,(R Z6200 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z6962,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4343 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1426 76),Z5485,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2388 102),Z6402,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),(R Z7176 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4672 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z5734 u48 48) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,Z7333,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R (R Z7563 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1006,(R Z5095 u106 106),Z1006,Z1006⟩,⟨Z2002,Z6075,Z2002,Z2002⟩,⟨(R Z2885 u24 24),(R (R Z6804 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4046 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1259,Z5304,Z1259,Z1259⟩,⟨Z2192,Z6255,Z2192,Z2192⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z7046 u82 82),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4402 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u94 Z1478 94),(R Z5518 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2503 u108 108),Z6443,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4754 u72 72) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1820 36),Z5827,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2696 u100 100),(R Z6656 u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3525,Z7447,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,Z7622,(R u65 Z116 65)⟩,⟨Z1048,(R Z5168 u48 48),Z1048,Z1048⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6847,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z379 u24 24),Z4186,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1298,Z5352,Z1298,Z1298⟩,⟨Z2300,(R (R Z6350 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4498 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1541 94),(R (R Z5569 u90 90) u106 106),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R Z7251 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4805 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1836 36),(R Z5853 u48 48),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2753,Z6703,Z2753,Z2753⟩,⟨Z3585,(R (R Z7502 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z194,Z3878,Z7682,Z194⟩,⟨Z1082,Z5203,Z1082,Z1082⟩,⟨Z2107,Z6159,Z2107,Z2107⟩,⟨(R Z2986 u60 60),(R (R Z6912 u82 82) u108 108),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z465,Z4270,Z465,Z465⟩,⟨Z1371,(R Z5423 u90 90),Z1371,Z1371⟩,⟨Z2345,(R (R Z6378 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3214,Z7133,Z3214,Z3214⟩⟩,⟨⟨(R u94 Z703 94),(R Z4624 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5639 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6580,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7287 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z925,(R (R Z4845 u48 48) u72 72),Z925,Z925⟩,⟨Z1911,Z5980,Z1911,Z1911⟩,⟨(R u102 Z2791 102),Z6740,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3635,(R (R Z7529 u24 24) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,(R (R Z7551 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z978,(R Z5069 u48 48),Z978,Z978⟩,⟨(R u102 Z1969 102),(R Z6035 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2847 127),Z6776,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3998 u72 72),(R Z7788 u108 108),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),(R Z5254 u48 48),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2147,(R Z6212 u82 82),Z2147,Z2147⟩,⟨(R u124 Z3099 124),Z6998,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4354 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5491 u106 106),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R Z2397 u106 106),Z6416,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R Z5743 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6628,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R Z7389 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,Z7568,(R u65 Z62 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5107 u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2007,Z6087,Z2007,Z2007⟩,⟨Z2896,Z6810,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z341 79),(R Z4136 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z5316,Z1277,Z1277⟩,⟨Z2212,(R (R Z6294 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4410 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u94 Z1482 94),(R (R Z5535 u90 90) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2511 49),Z6472,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z7217 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4768 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1824 36),(R Z5832 u48 48),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7481 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,Z7646,(R u65 Z127 65)⟩,⟨Z1053,(R Z5179 u48 48),Z1053,Z1053⟩,⟨Z2040,Z6135,Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z6873,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4206,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R Z5393 u48 48),Z1308,Z1308⟩,⟨Z2318,(R (R Z6362 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3194,Z7098,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),(R Z4528 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R (R Z5577 u48 48) u90 90),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2537 113),Z6559,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R Z7256 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4810 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R Z5865 u48 48),Z1886,Z1886⟩,⟨(R Z2774 u38 38),(R (R Z6717 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3594,(R (R Z7506 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,Z7742,(R u65 Z221 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5208 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2128,Z6168,Z2128,Z2128⟩,⟨Z2990,Z6937,Z2990,Z2990⟩⟩,⟨⟨(R Z480 u12 12),Z4294,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨Z2355,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2355,Z2355⟩,⟨(R u94 Z3218 94),Z7144,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z708,(R Z4636 u48 48),Z708,Z708⟩,⟨(R Z1629 u30 30),Z5658,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2570 113),Z6591,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R (R Z7293 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z941,(R Z4854 u72 72),Z941,Z941⟩,⟨(R u102 Z1953 102),Z5992,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2795 102),Z6744,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3644,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R (R Z7539 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z960,(R Z4882 u72 72),Z960,Z960⟩,⟨(R u102 Z1958 102),Z6002,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2801,(R Z6751 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z233 65),(R Z3918 u90 90),Z7758,(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5222 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2135,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2135,Z2135⟩,⟨Z3018,(R (R Z6952 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z485 u12 12),(R Z4314 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1394,(R Z5457 u106 106),Z1394,Z1394⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6391 u24 24) u88 88),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u94 Z3223 94),Z7162,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4656 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5694 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6602,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R Z7313 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R (R Z7556 u24 24) u88 88),Z35⟩,⟨Z986,(R Z5081 u106 106),Z986,Z986⟩,⟨(R u102 Z1974 102),Z6044,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2859,(R (R Z6796 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4022 u72 72) u106 106),Z7842,(R u102 Z293 102)⟩,⟨Z1236,Z5265,Z1236,Z1236⟩,⟨Z2152,(R Z6223 u82 82),Z2152,Z2152⟩,⟨(R u124 Z3112 124),(R Z7028 u108 108),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4370 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z5503 u48 48),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6428,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4710 u48 48),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1810,(R Z5817 u106 106),Z1810,Z1810⟩,⟨(R u36 Z2666 36),(R Z6636 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3496,(R (R Z7404 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,Z7591,(R u65 Z70 65)⟩,⟨Z1025,(R Z5123 u48 48),Z1025,Z1025⟩,⟨Z2016,(R Z6103 u82 82),Z2016,Z2016⟩,⟨(R Z2908 u88 88),Z6816,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z360,Z4158,Z360,Z360⟩,⟨(R Z1286 u90 90),(R (R Z5333 u90 90) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2236 u108 108),Z6320,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4444 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1528 94),(R (R Z5559 u90 90) u106 106),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2526 113),Z6487,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7223 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4780 u48 48) u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1829 36),(R Z5840 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2733 113),(R Z6679 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,(R (R Z7494 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z147,Z3861,Z7670,Z147⟩,⟨Z1069,(R Z5194 u90 90),Z1069,Z1069⟩,⟨(R u102 Z2070 102),Z6143,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2955 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4242,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5404 u48 48),Z1355,Z1355⟩,⟨Z2328,(R (R Z6368 u24 24) u88 88),Z2328,Z2328⟩,⟨(R Z3203 u30 30),Z7108,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z689,(R Z4538 u48 48),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6570,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3347,(R Z7264 u82 82),Z3347,Z3347⟩⟩,⟨⟨Z885,(R (R Z4820 u72 72) u90 90),Z885,Z885⟩,⟨Z1897,Z5955,Z1897,Z1897⟩,⟨Z2781,Z6728,Z2781,Z2781⟩,⟨Z3615,(R (R Z7511 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z7544 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z966,(R (R Z4890 u48 48) u72 72),Z966,Z966⟩,⟨(R u102 Z1962 102),Z6008,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2815 63),(R (R Z6759 u82 82) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3963,(R Z7762 u108 108),Z244⟩,⟨(R Z1153 u24 24),(R (R Z5231 u48 48) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R Z6195 u82 82),Z2140,Z2140⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6956 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z512,Z4338,Z512,Z512⟩,⟨Z1405,(R Z5481 u106 106),Z1405,Z1405⟩,⟨(R u102 Z2382 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),(R Z7166 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,(R (R Z4660 u48 48) u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6611 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z7317 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R Z996 u24 24),Z5085,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1978,Z6068,Z1978,Z1978⟩,⟨(R Z2882 u24 24),(R (R (R Z6801 u24 24) u88 88) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4034 u48 48) u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1242,(R Z5295 u106 106),Z1242,Z1242⟩,⟨Z2156,(R (R Z6238 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7040 u82 82),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4394 u90 90) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1469 u30 30),(R Z5513 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2495,Z6438,Z2495,Z2495⟩,⟨(R u127 Z3257 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4726,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5822 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2684 124),Z6650,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3514,(R (R Z7409 u24 24) u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,Z7599,(R u1 Z104 1)⟩,⟨Z1037,(R Z5165 u106 106),Z1037,Z1037⟩,⟨Z2025,(R (R Z6116 u24 24) u88 88),Z2025,Z2025⟩,⟨Z2912,Z6828,Z2912,Z2912⟩⟩,⟨⟨(R Z376 u24 24),Z4170,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1292,(R Z5345 u106 106),Z1292,Z1292⟩,⟨Z2241,Z6343,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1535 94),(R (R Z5566 u90 90) u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2530 113),Z6539,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7234 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4795 u48 48) u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1833 36),(R (R Z5847 u48 48) u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2744 113),Z6691,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R (R Z7498 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3874,Z7677,(R u76 Z175 76)⟩,⟨Z1074,Z5200,Z1074,Z1074⟩,⟨Z2096,(R Z6152 u108 108),Z2096,Z2096⟩,⟨Z2965,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4260 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5412 u48 48),Z1366,Z1366⟩,⟨Z2342,(R (R Z6374 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩,⟨⟨(R Z696 u30 30),Z4550,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5628 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6575,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R (R Z7284 u82 82) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z917,(R (R Z4825 u72 72) u90 90),Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z5964 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2788,(R (R Z6734 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3619,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R (R Z7548 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z972,(R Z4902 u72 72),Z972,Z972⟩,⟨(R u102 Z1966 102),Z6019,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2840 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,(R Z3990 u72 72),(R Z7777 u108 108),Z261⟩,⟨Z1171,(R Z5240 u106 106),Z1171,Z1171⟩,⟨Z2144,(R Z6203 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3061 127),Z6992,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4346,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 Z1427 124),Z5487,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u102 Z2389 102),Z6410,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3241 63),(R Z7178 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4678 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R Z5735 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),Z6622,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z7340,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z7564 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1016,(R Z5098 u48 48),Z1016,Z1016⟩,⟨Z2003,Z6080,Z2003,Z2003⟩,⟨Z2886,(R (R Z6805 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z317 15),Z4126,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1260,(R Z5307 u48 48),Z1260,Z1260⟩,⟨Z2193,(R Z6275 u108 108),Z2193,Z2193⟩,⟨Z3124,(R Z7047 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z608 76),(R Z4404 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 Z1479 94),(R (R Z5525 u90 90) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2504,Z6448,Z2504,Z2504⟩,⟨(R u127 Z3261 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4757 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1821 36),(R Z5828 u48 48),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6659,Z2700,Z2700⟩,⟨Z3527,Z7451,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7626 u108 108),(R u65 Z117 65)⟩,⟨Z1049,(R (R Z5174 u48 48) u106 106),Z1049,Z1049⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u49 Z2926 49),(R Z6851 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z4190,Z406,Z406⟩,⟨Z1302,(R Z5369 u48 48),Z1302,Z1302⟩,⟨Z2302,(R (R Z6354 u24 24) u88 88),Z2302,Z2302⟩,⟨(R u127 Z3166 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4502,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1542 94),(R (R Z5571 u90 90) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2534 113),(R Z6551 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7252 u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4806 u72 72) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1837 36),(R Z5857 u48 48),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2755,Z6712,Z2755,Z2755⟩,⟨Z3589,(R (R Z7503 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3879,Z7684,(R u1 Z200 1)⟩,⟨Z1083,(R Z5204 u48 48),Z1083,Z1083⟩,⟨Z2108,Z6162,Z2108,Z2108⟩,⟨(R Z2987 u60 60),(R (R Z6918 u24 24) u88 88),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z466,Z4282,Z466,Z466⟩,⟨Z1375,(R (R Z5424 u90 90) u106 106),Z1375,Z1375⟩,⟨Z2347,(R (R Z6380 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3215,Z7135,Z3215,Z3215⟩⟩,⟨⟨Z704,Z4628,Z704,Z704⟩,⟨Z1606,(R Z5643 u48 48),Z1606,Z1606⟩,⟨(R u49 Z2551 49),(R Z6583 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7289 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z926,(R Z4851 u72 72),Z926,Z926⟩,⟨Z1923,Z5982,Z1923,Z1923⟩,⟨Z2792,Z6741,Z2792,Z2792⟩,⟨Z3637,(R (R Z7530 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z30 65)⟩,⟨Z979,Z5070,Z979,Z979⟩,⟨(R u102 Z1970 102),(R Z6036 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2849 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4002 u72 72),(R Z7833 u108 108),(R u102 Z283 102)⟩,⟨(R Z1179 u88 88),Z5260,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2148,(R (R Z6215 u82 82) u108 108),Z2148,Z2148⟩,⟨(R u124 Z3101 124),Z6999,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4355 u48 48),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1437 76),(R Z5493 u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z7192 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4694 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),Z5744,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z6630,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R (R Z7398 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,Z7571,(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R (R Z5108 u90 90) u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2009,Z6091,Z2009,Z2009⟩,⟨Z2897,Z6811,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,(R Z5320 u106 106),Z1280,Z1280⟩,⟨Z2214,Z6311,Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z7065,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4418 u90 90),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1490,(R Z5536 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6474 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7218 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,(R Z4769 u72 72),Z758,Z758⟩,⟨(R u36 Z1825 36),(R Z5834 u48 48),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R (R Z7489 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R Z7647 u108 108),(R u65 Z128 65)⟩,⟨Z1057,(R Z5183 u48 48),Z1057,Z1057⟩,⟨(R u36 Z2049 36),Z6138,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2946 113),(R Z6875 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1310 u30 30),Z5394,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2319,(R (R Z6363 u24 24) u88 88),Z2319,Z2319⟩,⟨(R Z3199 u30 30),Z7100,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),Z4530,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5581 u48 48) u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2538 113),Z6563,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z7257 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4813 u72 72) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5870 u48 48),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),Z6718,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3595,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R Z7749 u108 108),(R u65 Z225 65)⟩,⟨(R u94 Z1110 94),Z5214,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2130 u106 106),(R Z6172 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2991 u60 60),(R Z6941 u108 108),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4298 u48 48),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,(R Z5436 u106 106),Z1389,Z1389⟩,⟨Z2358,(R (R Z6386 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u94 Z3219 94),Z7157,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4638,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5659 u48 48),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2572 113),Z6594,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R (R Z7307 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z948,(R (R Z4855 u48 48) u72 72),Z948,Z948⟩,⟨(R u102 Z1954 102),Z5994,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2796 102),Z6746,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3645,(R (R Z7535 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31839 ok31839)
