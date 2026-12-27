import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s23792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 11142328850567594852366) (lf 131953073193006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 945863679390810132) (lf 51133264076869) (lf 51133264076869)) (lf 16577880275)) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 9597722763) (lf 9597722763)) (node (lf 8120639543) (lf 138553498501216) (lf 8120639543) (lf 8120639543)) (node (lf 53332555767837) (lf 101166210285606) (lf 53332555767837) (lf 53332555767837)) (lf 16980599027)) (node (node (lf 10182981046450943836164) (lf 927853686511222860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840344261) (lf 1117015860944044116) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 15570108476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050817)) (node (node (lf 1269903) (lf 900799095949033488) (lf 1269903) (lf 1269903)) (node (lf 51132458688581) (lf 134149546344456) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 9003002015344788996178) (lf 16040943819) (lf 16040943819)) (lf 3408193))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 16375513108) (lf 135804116066455) (lf 135804116066455)) (lf 138554908754148)) (node (node (lf 10537246859) (lf 13825065027) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109995) (lf 9298077849736501100602) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218701) (lf 111062083518506) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658288700)) (node (node (lf 101165808402568) (lf 119859854393428) (lf 101165808402568) (lf 101165808402568)) (node (lf 127007486189767) (lf 105015708942372) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008067021611204) (lf 111063828348996) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3482023)) (node (node (lf 12953329821) (lf 123155772080156) (lf 12953329821) (lf 12953329821)) (node (lf 130305886871693) (lf 107761535320076) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091627) (lf 3162443))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 13221568645) (lf 13221568645)) (node (lf 3422855189) (lf 119860189937736) (lf 3422855189) (lf 3422855189)) (node (lf 12691792317210438565960) (lf 11945787428) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2039929)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (node (lf 8389107741) (lf 9298167925027583557696) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 9002920932959310135346) (lf 1827023) (lf 1827023)) (lf 1056891)) (node (node (lf 14698111123) (lf 1080987068958376032) (lf 14698111123) (lf 14698111123)) (node (lf 57729259986953) (lf 720959) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 8707908145663846449220) (lf 15503777959) (lf 15503777959)) (lf 3440925)) (node (node (lf 1368103) (lf 8855301932278463594524) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 1062926485121859596) (lf 113813078204559) (lf 113813078204559)) (lf 16175194347) (lf 3424597))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 136353267253326) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 1044942872669356068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905641238713)) (node (node (lf 1224996691971768328) (lf 1080966176089964602) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 17248559289) (lf 9298276015816687157320) (lf 17248559289) (lf 17248559289)) (node (lf 942187) (lf 891820483057057852) (lf 942187) (lf 942187)) (lf 1958079)) (node (node (lf 121506840682637) (lf 105562780467216) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663051) (lf 9126969352) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 120960372670546) (lf 132506789388489) (lf 132506789388489)) (lf 3309867)) (node (node (lf 12550791339) (lf 1080949679992766492) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 11945787412) (lf 133605092909203) (lf 133605092909203)) (lf 1657395039200723048) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 109963377180726) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610133) (lf 1062957271447273492) (lf 64327403610133) (lf 64327403610133)) (lf 16309182643)) (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184567) (lf 8043681231726390607918) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556749) (lf 91265371176998) (lf 68725718556749) (lf 68725718556749)) (lf 16846315739)) (node (node (lf 5838921751) (lf 981896882039767116) (lf 5838921751) (lf 5838921751)) (node (lf 1026932878649893058) (lf 9150666047623862812768) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 990907372917112892) (lf 7047258181) (lf 7047258181)) (lf 17248952545)) (node (node (lf 1564823) (lf 918813494458548240) (lf 1564823) (lf 1564823)) (node (lf 51132458688525) (lf 76971719688204) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 1099005860212703320) (lf 15772246187) (lf 15772246187)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 133603213598867) (lf 113262583201856) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 1098993765584617492) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7986896951)) (node (node (lf 13758505101) (lf 14631067738) (lf 13758505101) (lf 13758505101)) (node (lf 1126004372998078618) (lf 9298167921729048674362) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520908) (lf 129753781469226) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 139105067245789)) (node (node (lf 101165808402568) (lf 136352529055828) (lf 101165808402568) (lf 101165808402568)) (node (lf 127008023109831) (lf 12819152934) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 13154058308) (lf 7047274567) (lf 7047274567)) (lf 3227913)) (node (node (lf 1843361) (lf 7379481341585722294300) (lf 1843361) (lf 1843361)) (node (lf 1062970472097464516) (lf 8707754992490189996044) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104396091597) (lf 3391821))) (node (node (node (lf 1543577607) (lf 927831143100301328) (lf 1543577607) (lf 1543577607)) (node (lf 3825508373) (lf 138551887888456) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 1098976173398310948) (lf 51133398278219) (lf 51133398278219)) (lf 66528306077753)) (node (node (lf 13892706443) (lf 918841538581725238) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 8265060189303468556360) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 990889780731117618) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 974959)) (node (node (lf 1286173) (lf 1117024659922944112) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 14764728412) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 120959567364166) (lf 62129454243913) (lf 62129454243913)) (lf 3473695)) (node (node (lf 10847144912192639614982) (lf 8043681221830785957916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998050958) (lf 115454224138260) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16040943823) (lf 3211609))) (node (node (node (lf 9740205138888510980100) (lf 918841536836894748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957927) (lf 15033172052) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 13556596772) (lf 53332555817045) (lf 53332555817045)) (lf 1153058410315284664)) (node (node (lf 1204243) (lf 105558753960000) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 981896874993287244) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 107758045659196) (lf 1990885) (lf 1990885)) (lf 8658067569)) (node (node (lf 990879889489084556) (lf 9664364560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385855918146) (lf 93467615510536) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 15570108504) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506479)) (node (node (lf 15772115115) (lf 8265105201110486532124) (lf 15772115115) (lf 15772115115)) (node (lf 1089988771729391762) (lf 1098976173398310932) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16175194345) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 131953610063926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 13556596756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131093)) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1531963) (lf 864791189650931766) (lf 1531963) (lf 1531963)) (node (lf 105180088500219139439820828) (lf 9002920926362240368678) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16846119099)) (node (node (lf 1761431) (lf 1117004870861127756) (lf 1761431) (lf 1761431)) (node (lf 1026932878448541828) (lf 9127583752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 129749620555836) (lf 7315693605) (lf 7315693605)) (lf 3162371)) (node (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (node (lf 59928551661581) (lf 801717703512834060) (lf 59928551661581) (lf 59928551661581)) (lf 62129722712141) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376418857106) (lf 123158187999296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 1099005860212703252) (lf 66526426882133) (lf 66526426882133)) (lf 16712130775)) (node (node (lf 7526974222789667537028) (lf 15033172035) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738222026781) (lf 8043699256020504772672) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232406172) (lf 882803388063383602) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141304224653533)) (node (node (lf 6107144219) (lf 1008923977362178134) (lf 6107144219) (lf 6107144219)) (node (lf 8486466154191170060422) (lf 1564732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 134153572876356) (lf 16040927463) (lf 16040927463)) (lf 3244301)) (node (node (lf 303139) (lf 8264979100320919928860) (lf 303139) (lf 303139)) (node (lf 8707854107422429315212) (lf 9395961868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941) (lf 3457359))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 4765048839) (lf 4765048839)) (node (lf 7852236837) (lf 119860458373196) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357895706) (lf 107756703416356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 113643749955258445950943288)) (node (node (lf 7600842263877932630150) (lf 918836589504331834) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564847) (lf 1008916274136907848) (lf 1564847) (lf 1564847)) (node (lf 123709958095008) (lf 108863999754296) (lf 123709958095008) (lf 123709958095008)) (lf 2105583)) (node (node (lf 51131384569869) (lf 85771570872336) (lf 51131384569869) (lf 51131384569869)) (node (lf 128106595147913) (lf 16376127604) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 13556711498) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941)) (node (node (lf 1035927981531652258) (lf 8265060165114212745244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618231379) (lf 882796790993436692) (lf 50033618231379) (lf 50033618231379)) (lf 16040714415) (lf 3391835))) (node (node (node (lf 9731907717) (lf 85767544659996) (lf 9731907717) (lf 9731907717)) (node (lf 135801968418983) (lf 123159664394326) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294605) (lf 14764703780) (lf 51133398294605) (lf 51133398294605)) (lf 2056315)) (node (node (lf 5570453523) (lf 1080969474624847936) (lf 5570453523) (lf 5570453523)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 13288128572) (lf 1990887) (lf 1990887)) (lf 8658034785)) (node (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 120410416455883) (lf 107761266884616) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449416) (lf 129757136912476) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473719)) (node (node (lf 1941675) (lf 9298275991627431346204) (lf 1941675) (lf 1941675)) (node (lf 48933972369477) (lf 1044936275599491092) (lf 48933972369477) (lf 48933972369477)) (lf 1153054011731837160) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1581201) (lf 109963645616186) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 720916) (lf 48934106587207) (lf 48934106587207)) (lf 1135043461982863588)) (node (node (lf 15944059559941) (lf 13423370312) (lf 15944059559941) (lf 15944059559941)) (node (lf 67623924883483) (lf 864793388674187322) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709890977949) (lf 134151559610406) (lf 123709890977949) (lf 123709890977949)) (lf 68727329366109)) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 14429642887) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 9396019212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 1099008059235991612) (lf 15638241477) (lf 15638241477)) (lf 3227907)) (node (node (lf 6509830161) (lf 113260167282716) (lf 6509830161) (lf 6509830161)) (node (lf 130305886871749) (lf 945832893065166860) (lf 130305886871749) (lf 130305886871749)) (lf 13429734148749317144652) (lf 3162439))) (node (node (node (lf 2483200005) (lf 89620667195420) (lf 2483200005) (lf 2483200005)) (node (lf 3825623061) (lf 112163608428616) (lf 3825623061) (lf 3825623061)) (node (lf 53332287332425) (lf 11408850980) (lf 53332287332425) (lf 53332287332425)) (lf 16577781975)) (node (node (lf 5301739535) (lf 16644333688) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 1008911876090396736) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 1098976173398392882) (lf 778319) (lf 778319)) (lf 1153060609606975708)) (node (node (lf 10537361547) (lf 1008926174237950042) (lf 10537361547) (lf 10537361547)) (node (lf 57729259987013) (lf 13154115652) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 9002956971651933814852) (lf 16040911047) (lf 16040911047)) (lf 3490065)) (node (node (lf 1368227) (lf 7527136358968959959068) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 134149814779916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7584211047) (lf 3227987))) (node (node (node (lf 13355786375) (lf 1135014318145765392) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950563344404) (lf 138552156323916) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 138003542139083) (lf 127550328635428) (lf 138003542139083) (lf 138003542139083)) (lf 136905775554745)) (node (node (lf 10035172900632860393480) (lf 963877535123947578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 96718788228421268288241696) (lf 8265123239698251857992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 120958627840056) (lf 843877) (lf 843877)) (lf 2056383)) (node (node (lf 85837127663781805736280076) (lf 8264843985735028801552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1044945627757707400) (lf 76974940848136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803303) (lf 8707809069770579001418) (lf 136905372803303) (lf 136905372803303)) (lf 3227943)) (node (node (lf 1400875) (lf 8265069172313467502620) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 97860561813524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 13577380161132323242088) (lf 3244381))) (node (node (node (lf 2885787659) (lf 1008895937198424092) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 131956025983066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 120952453791780) (lf 51133398229021) (lf 51133398229021)) (lf 8255332443)) (node (node (lf 14161240211) (lf 109964249694280) (lf 14161240211) (lf 14161240211)) (node (lf 97926090784102505085681668) (lf 9298167931624653324364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 111056580591676) (lf 1925315) (lf 1925315)) (lf 8657838145)) (node (node (lf 1319063) (lf 7379562399781945344016) (lf 1319063) (lf 1319063)) (node (lf 8634004080183119200394) (lf 9127526408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 134156257230956) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 5906071572) (lf 51132995624981) (lf 51132995624981)) (lf 16577896691) (lf 3228009))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 136351119769646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076821) (lf 107758045659156) (lf 51133264076821) (lf 51133264076821)) (lf 16577880243)) (node (node (lf 10403029131) (lf 11678277678) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023607) (lf 136355548954736) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 882796790993616934) (lf 68725987057741) (lf 68725987057741)) (lf 16980599019)) (node (node (lf 1237015) (lf 112161125466188) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 1135030259721961556) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 15838576700) (lf 1876069) (lf 1876069)) (lf 17249018097)) (node (node (lf 1564827) (lf 8265042144118633463824) (lf 1564827) (lf 1564827)) (node (lf 59928551710789) (lf 76968230027276) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 9003074072938827055186) (lf 16040943787) (lf 16040943787)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 115454627168276) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 138555110105316)) (node (node (lf 112710479093899) (lf 1335380) (lf 112710479093899) (lf 112710479093899)) (node (lf 138001260109979) (lf 981886979388637242) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890863261) (lf 11409227818) (lf 123709890863261) (lf 123709890863261)) (lf 114852675792889672121417788)) (node (node (lf 10738647176) (lf 123156241842260) (lf 10738647176) (lf 10738647176)) (node (lf 113812943986823) (lf 1564708) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 7748542345840383574084) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 15100813469) (lf 131951865233436) (lf 15100813469) (lf 15100813469)) (node (lf 130306960629957) (lf 7748515293456293724172) (lf 130306960629957) (lf 130306960629957)) (lf 16175177963) (lf 3244363))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 13221601413) (lf 13221601413)) (node (lf 7852154917) (lf 123158724870216) (lf 7852154917) (lf 7852154917)) (node (lf 12691900407449987498068) (lf 945853783786012708) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 66528440393833)) (node (node (lf 11745239183) (lf 918841538044854318) (lf 11745239183) (lf 11745239183)) (node (lf 532543) (lf 9298239982621621616704) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 11946098738) (lf 1843297) (lf 1843297)) (lf 1056879)) (node (node (lf 12550627467) (lf 1117015863829921888) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745221) (lf 1564760) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 9003074065242245660740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490077)) (node (node (lf 30239724199943) (lf 7527172387765978988572) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532684431) (lf 97859890610196) (lf 131405532684431) (lf 131405532684431)) (lf 16175194343) (lf 3408215))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855654) (lf 138552290541646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 1062957271447273508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141303956185273)) (node (node (lf 9731956873) (lf 1135009371618508858) (lf 9731956873) (lf 9731956873)) (node (lf 1153027620231119008) (lf 927853679062138956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 909834881834975292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445859000902036996286)) (node (node (lf 87971467575436) (lf 109960827043856) (lf 87971467575436) (lf 87971467575436)) (node (lf 50033081294923) (lf 1098953083653881864) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 129756465823826) (lf 136904835899593) (lf 136904835899593)) (lf 3359023)) (node (node (lf 11745452171) (lf 1116978477548601372) (lf 11745452171) (lf 11745452171)) (node (lf 133605361344659) (lf 945853783786012692) (lf 133605361344659) (lf 133605361344659)) (lf 1657395039200706664) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 112162400469046) (lf 11745419407) (lf 11745419407)) (node (lf 51132995510293) (lf 1098986069003108372) (lf 51132995510293) (lf 51132995510293)) (lf 2007157)) (node (node (lf 11476885643) (lf 12885426211) (lf 11476885643) (lf 11476885643)) (node (lf 16711622839) (lf 8265042160611307880494) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 108862791794726) (lf 51132995575837) (lf 51132995575837)) (lf 16846315707)) (node (node (lf 1237139) (lf 1008918477656555596) (lf 1237139) (lf 1237139)) (node (lf 918844288368394372) (lf 9298240000213807661152) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 1098993765584617532) (lf 7047258149) (lf 7047258149)) (lf 17248952513)) (node (node (lf 1564815) (lf 1008885487811330064) (lf 1564815) (lf 1564815)) (node (lf 59928551710733) (lf 882782497342259212) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 1099008059235991640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 837769598262853778) (lf 12885590080) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 120952453791764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986667575)) (node (node (lf 10537246853) (lf 14630469699) (lf 10537246853) (lf 10537246853)) (node (lf 1126004372998013082) (lf 7527172407557188288576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008927827197264028) (lf 828760191998033970) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 139105067180253)) (node (node (lf 12349341832) (lf 138551552344148) (lf 12349341832) (lf 12349341832)) (node (lf 8486466157489772093634) (lf 860288695843356722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 120959433146436) (lf 7047274535) (lf 7047274535)) (lf 3293449)) (node (node (lf 15100813457) (lf 819740899725983772) (lf 15100813457) (lf 15100813457)) (node (lf 990904631520952460) (lf 111060070252556) (lf 990904631520952460) (lf 990904631520952460)) (lf 16980517101) (lf 3359055))) (node (node (node (lf 2617319431) (lf 107212048072720) (lf 2617319431) (lf 2617319431)) (node (lf 7852204069) (lf 113263388508236) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608357357961290) (lf 101159096746020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 66528305946681)) (node (node (lf 11745222791) (lf 963877534855512118) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 8855355999663247949896) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695200) (lf 9003056040948131495986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 115457138689183988937637950)) (node (node (lf 33537050976269) (lf 1117024662070427760) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101460469257547055112) (lf 15570821224) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642341) (lf 127556637229126) (lf 66528037642341) (lf 66528037642341)) (lf 3490079)) (node (node (lf 127005875364007) (lf 8265042150715703230492) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998018190) (lf 5905874964) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16040943791) (lf 3277145))) (node (node (node (lf 1188989884648439812) (lf 927831143905607708) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802102669491) (lf 16107044948) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817037) (lf 1062960569982205988) (lf 53332555817037) (lf 53332555817037)) (lf 1121531563521933496)) (node (node (lf 1543675923) (lf 107215269298240) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 1008918473160163404) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 990899676335603772) (lf 1876163) (lf 1876163)) (lf 8658067553)) (node (node (lf 120956816408716) (lf 117657408552976) (lf 120956816408716) (lf 120956816408716)) (node (lf 99739700883462732043010058) (lf 101164197019656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461640) (lf 15838576728) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522863)) (node (node (lf 102816082649227) (lf 8265123215508996046876) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 101159096746004) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16175177961) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1581231) (lf 136351656640566) (lf 1581231) (lf 1581231)) (node (lf 102762974726248130400632852) (lf 945866977925742612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566549)) (node (node (lf 1155085) (lf 13422362659) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 981884780365381686) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726917660) (lf 11140792358) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 9298289549712696230074)) (node (node (lf 12282159251) (lf 1135019269370642508) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 1044940126038065160) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 134148203937852) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 4362346525) (lf 105563585773596) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468941) (lf 101164465455116) (lf 59929625468941) (lf 59929625468941)) (lf 68727060930661) (lf 3260741))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 131954281152576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 91263491948580) (lf 53332287348809) (lf 53332287348809)) (lf 16712130743)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 9298077853035035983936) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 11945869362) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 3959644179) (lf 1080981571400237142) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489704943750) (lf 778300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 945863679793578052) (lf 16577798375) (lf 16577798375)) (lf 3293453)) (node (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 1062970472097415308) (lf 120955675049996) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16980484301) (lf 3490127))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 9597689991) (lf 9597689991)) (node (lf 7852236821) (lf 123158993305676) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439179) (lf 108856349261860) (lf 121510733439179) (lf 121510733439179)) (lf 113643749955258445950812216)) (node (node (lf 1187857) (lf 918841538850160698) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 1117002666804412488) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 9002902921859335503928) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105535)) (node (node (lf 85835946946058649289785356) (lf 6862891436130552741904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595131529) (lf 16375513183) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 120959835799626) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309861)) (node (node (lf 1035923583015338118) (lf 9298077833243826683932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026200147) (lf 11140382740) (lf 63228026200147) (lf 63228026200147)) (lf 8855513644349823500462) (lf 3490139))) (node (node (node (lf 13490004101) (lf 107212853379100) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 15570108452) (lf 68725718605909) (lf 68725718605909)) (lf 8389615723)) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 9150548943038434689100) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1098987168514752572) (lf 1892547) (lf 1892547)) (lf 8658034753)) (node (node (lf 221199) (lf 136349106503696) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 108860778528776) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 134155183489116) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 15906201741) (lf 100067235512366) (lf 15906201741) (lf 15906201741)) (node (lf 64327403610195) (lf 107756703416340) (lf 64327403610195) (lf 64327403610195)) (lf 7852679251) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1974465) (lf 112162668904506) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215151174) (lf 14764703764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1135043461982863588)) (node (node (lf 42333143965709) (lf 13691543628) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124558541550665754) (lf 8265006138411358617658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 801734196187250730) (lf 139103053766861) (lf 139103053766861)) (lf 68727329366077)) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 1564692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 7453376426261984362564) (lf 16443613413) (lf 16443613413)) (lf 3285391)) (node (node (lf 6510092321) (lf 10469670940) (lf 6510092321) (lf 6510092321)) (node (lf 112713566560397) (lf 76971720015884) (lf 112713566560397) (lf 112713566560397)) (lf 13429788193594314408012) (lf 3227975))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (node (lf 4094058533) (lf 113263120072776) (lf 4094058533) (lf 4094058533)) (node (lf 66526963769429) (lf 828760191729549348) (lf 66526963769429) (lf 66526963769429)) (lf 16577781943)) (node (node (lf 3154239495) (lf 16643981379) (lf 3154239495) (lf 3154239495)) (node (lf 4362575901) (lf 1135012667535818816) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 7305793456577180106802) (lf 1843423) (lf 1843423)) (lf 1153060609606910172)) (node (node (lf 12550643867) (lf 1008926176385433690) (lf 12550643867) (lf 12550643867)) (node (lf 40136939708425) (lf 13288333382) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 990899676335767620) (lf 16040911015) (lf 16040911015)) (lf 3522833)) (node (node (lf 1400995) (lf 864776895999770652) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 8707809035685718540300) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7584211023) (lf 3277139))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950965997588) (lf 13825114190) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733373595) (lf 134148203708452) (lf 121510733373595) (lf 121510733373595)) (lf 136905775456441)) (node (node (lf 1224988445433233416) (lf 981886984287633466) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11806492703664705601568) (lf 9150593976835685220424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 127555697705016) (lf 876645) (lf 876645)) (lf 2023663)) (node (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1044945627757707400) (lf 74769206771720) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 990902974870650954) (lf 132506789404873) (lf 132506789404873)) (lf 3326247)) (node (node (lf 58827831894059) (lf 963856087936303132) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 882803388063301652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13577380161132323242088) (lf 3277149))) (node (node (node (lf 5033271307) (lf 1008913529384468508) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 127550328864804) (lf 68725718605853) (lf 68725718605853)) (lf 8255332411)) (node (node (lf 14161436819) (lf 963880284506996808) (lf 14161436819) (lf 14161436819)) (node (lf 97926681079912863791333380) (lf 981897974504915022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 14093533244) (lf 1925283) (lf 1925283)) (lf 17249050873)) (node (node (lf 1319055) (lf 864770298930003984) (lf 1319055) (lf 1319055)) (node (lf 8634058123378647646346) (lf 120955406614536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 990907372917162066) (lf 16040960235) (lf 16040960235)) (lf 3522875)) (node (node (lf 25841409253391) (lf 113261375242286) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 127550328635412) (lf 64327135158341) (lf 64327135158341)) (lf 16846332147) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 11745452199) (lf 138550143057966) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610181) (lf 990899676335603732) (lf 64327403610181) (lf 64327403610181)) (lf 16846315731)) (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (node (lf 8120705081) (lf 138554572243056) (lf 8120705081) (lf 8120705081)) (node (lf 53332555702301) (lf 11140562982) (lf 53332555702301) (lf 53332555702301)) (lf 16980599003)) (node (node (lf 3691175955) (lf 112163272949836) (lf 3691175955) (lf 3691175955)) (node (lf 125907571875973) (lf 1135043453861691476) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 16375513148) (lf 7315726437) (lf 7315726437)) (lf 17249018081)) (node (node (lf 1826971) (lf 9150485859658302554128) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 882782497342128140) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1062970465587003480) (lf 16846250187) (lf 16846250187)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 63225878437907) (lf 109964048269376) (lf 63225878437907) (lf 63225878437907)) (node (lf 999917328870719638) (lf 990907372917112852) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121147479)) (node (node (lf 9731940485) (lf 14362632278) (lf 9731940485) (lf 9731940485)) (node (lf 855786745484361882) (lf 1135009369000935482) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218653) (lf 120957688315946) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792886373586534460)) (node (node (lf 12349341846) (lf 123158389325908) (lf 12349341846) (lf 12349341846)) (node (lf 127008023060679) (lf 778276) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 909834882774548548) (lf 7449944167) (lf 7449944167)) (lf 3178761)) (node (node (lf 1319057) (lf 136349911810076) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 882782498684698636) (lf 121509793800333) (lf 121509793800333)) (lf 16980484331) (lf 3260747))) (node (node (node (lf 107761535877253) (lf 918823943845543952) (lf 107761535877253) (lf 107761535877253)) (node (lf 7852154901) (lf 131954818023496) (lf 7852154901) (lf 7852154901)) (node (lf 12691900403601495457864) (lf 97862440861732) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440295513)) (node (node (lf 13892722831) (lf 107214061338670) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 918844280784126024) (lf 516155) (lf 516155)) (node (lf 12987084341976450695256) (lf 129754318340146) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1007735)) (node (node (lf 14698111115) (lf 1117015865977405536) (lf 14698111115) (lf 14698111115)) (node (lf 48933166948361) (lf 778328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 8707773038774536716358) (lf 1908841) (lf 1908841)) (lf 3522845)) (node (node (lf 56628540203047) (lf 7600959364060951412764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998051014) (lf 107756703219732) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16175194319) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 14362001492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 13288128548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153058410315284712)) (node (node (lf 9731940489) (lf 918839888039215168) (lf 9731940489) (lf 9731940489)) (node (lf 565315) (lf 8265069198701746569292) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 13153894460) (lf 1892581) (lf 1892581)) (lf 2105473)) (node (node (lf 990879889489084556) (lf 112159850332176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979639883) (lf 882780298319003656) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 134154512400466) (lf 136905372803273) (lf 136905372803273)) (lf 3440943)) (node (node (lf 15772016811) (lf 1134992876326518812) (lf 15772016811) (lf 15772016811)) (node (lf 1089990970954113218) (lf 97862440861716) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 132507192107241) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 12214501430) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 13288128532) (lf 64327672045589) (lf 64327672045589)) (lf 68727597867093)) (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (node (lf 16711688377) (lf 9150485876150976970798) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 891803991590617126) (lf 68725718556701) (lf 68725718556701)) (lf 16846250203)) (node (node (lf 1237127) (lf 1008918479804039244) (lf 1237127) (lf 1237127)) (node (lf 8412634141899923931268) (lf 9298276029010826690656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 120952453791804) (lf 7852630117) (lf 7852630117)) (lf 17248821441)) (node (node (lf 8191210140627507527822) (lf 95667980976156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625468997) (lf 9395535884) (lf 59929625468997) (lf 59929625468997)) (lf 1941613) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376620322978) (lf 117660629778496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348821) (lf 129749620555796) (lf 53332287348821) (lf 53332287348821)) (lf 16712130803)) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227823600260169882) (lf 900825484228100160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 101167015591986) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224719085)) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 12819251250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798631) (lf 127556503011396) (lf 7986798631) (lf 7986798631)) (lf 3326217)) (node (node (lf 15101075617) (lf 837755298235498524) (lf 15101075617) (lf 15101075617)) (node (lf 1062962225558880396) (lf 7748542315054057996300) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177933) (lf 3408207))) (node (node (node (lf 4764803079) (lf 963877532305375248) (lf 4764803079) (lf 4764803079)) (node (lf 7852204053) (lf 13690896460) (lf 7852204053) (lf 7852204053)) (node (lf 104575551798932480008470554) (lf 12348489764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 66527500640313)) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 9150503904843137646664) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450662432) (lf 12348522552) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2105595)) (node (node (lf 51129237020685) (lf 1135039058432458864) (lf 51129237020685) (lf 51129237020685)) (node (lf 128106595147973) (lf 15570108511) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 129755660517446) (lf 66528037642313) (lf 66528037642313)) (lf 3178789)) (node (node (lf 127005338427527) (lf 9298059818845317169180) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 127550328438804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055) (lf 3293529))) (node (node (node (lf 9731907719) (lf 85767544397852) (lf 9731907719) (lf 9731907719)) (node (lf 101717107859607) (lf 16643981396) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 14093533220) (lf 68725987057755) (lf 68725987057755)) (lf 1153058410315186360)) (node (node (lf 5570207763) (lf 981890282822516800) (lf 5570207763) (lf 5570207763)) (node (lf 1614019) (lf 1080976068271833164) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1098986069003108412) (lf 1876131) (lf 1876131)) (lf 8658067521)) (node (node (lf 120957017759884) (lf 119856431841296) (lf 120957017759884) (lf 120957017759884)) (node (lf 99740291179273090748661770) (lf 9127297032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 16375513176) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424565)) (node (node (lf 8633913991695749628042) (lf 9150593952646429409308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 12348489748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17248952557) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 138550679928886) (lf 1433745) (lf 1433745)) (node (lf 102762974726248130400518164) (lf 111056580591636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104933028083)) (node (node (lf 15944059559947) (lf 13423108168) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439015923739) (lf 7379562422871689527354) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977997) (lf 120957419880486) (lf 123709890977997) (lf 123709890977997)) (lf 2072701)) (node (node (lf 14429642899) (lf 113262784577614) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 76972189777932) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 1098999263142838332) (lf 15906709733) (lf 15906709733)) (lf 3195139)) (node (node (lf 6509830173) (lf 109961632350236) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285601153036) (lf 891789696731414540) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68727060930637) (lf 3293509))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 4094107699) (lf 136352327729216) (lf 4094107699) (lf 4094107699)) (node (lf 66526963769431) (lf 11140382756) (lf 66526963769431) (lf 66526963769431)) (lf 16577880279)) (node (node (lf 1140973575) (lf 16107462768) (lf 1140973575) (lf 1140973575)) (node (lf 4094124061) (lf 927847081992372288) (lf 4094124061) (lf 4094124061)) (node (lf 778331) (lf 1044932977064640562) (lf 778331) (lf 778331)) (lf 9445872513900345131228)) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 1646665) (lf 1826876) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8117513256112264724548) (lf 15638257863) (lf 15638257863)) (lf 3375377)) (node (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 127552744914956) (lf 1695823) (lf 1695823)) (lf 9298240007368016167116) (lf 3539279))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 7852040213) (lf 131955086458956) (lf 7852040213) (lf 7852040213)) (node (lf 138003542139091) (lf 491556) (lf 138003542139091) (lf 138003542139091)) (lf 113643749955258445145505848)) (node (node (lf 9346855575561) (lf 927843788759089210) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806208975238779568160) (lf 1135017065582329928) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564941984) (lf 9002920936257845018680) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2056439)) (node (node (lf 85837127537679366701088780) (lf 7379400270195359711248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127556839325892) (lf 630578717038575624) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860044872) (lf 127556905664586) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326245)) (node (node (lf 1035927981061849222) (lf 927827290783072284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 11408850964) (lf 63228026183699) (lf 63228026183699)) (lf 1974385) (lf 3178845))) (node (node (node (lf 13490069641) (lf 963877533110681628) (lf 13490069641) (lf 13490069641)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 15838576676) (lf 51133398294557) (lf 51133398294557)) (lf 8389615707)) (node (node (lf 14161207443) (lf 918844286085726280) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 13556596796) (lf 1892515) (lf 1892515)) (lf 8657969249)) (node (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 111059801817096) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 129757942218856) (lf 7315742795) (lf 7315742795)) (lf 3359035)) (node (node (lf 1941645) (lf 105564793733166) (lf 1941645) (lf 1941645)) (node (lf 48933972369429) (lf 491540) (lf 48933972369429) (lf 48933972369429)) (lf 7986896947) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1974417) (lf 12482936890) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 15570108436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 138555110105330)) (node (node (lf 9887797112474035109892) (lf 13690830915) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94905178124558541550600218) (lf 8855301948771138011194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733389981) (lf 11408998442) (lf 121510733389981) (lf 121510733389981)) (lf 68726792364093)) (node (node (lf 12416376969) (lf 117660831105108) (lf 12416376969) (lf 12416376969)) (node (lf 98531217821732469624815622) (lf 778260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 108864805060676) (lf 15906676933) (lf 15906676933)) (lf 3293443)) (node (node (lf 1319069) (lf 117658213859356) (lf 1319069) (lf 1319069)) (node (lf 130306960629963) (lf 1098955282677465100) (lf 130306960629963) (lf 130306960629963)) (lf 13429788191944845590604) (lf 3342663))) (node (node (node (lf 4630814725) (lf 734172510832263184) (lf 4630814725) (lf 4630814725)) (node (lf 4094058517) (lf 13422461000) (lf 4094058517) (lf 4094058517)) (node (lf 66526426865737) (lf 97860561813540) (lf 66526426865737) (lf 66526426865737)) (lf 16577650871)) (node (node (lf 5301985295) (lf 16912449571) (lf 5301985295) (lf 5301985295)) (node (lf 8389140541) (lf 9298140903429819285568) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 7748515314347014651954) (lf 1827035) (lf 1827035)) (lf 1139548161054703836)) (node (node (lf 14698127515) (lf 1135026965952036954) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745223) (lf 13556768842) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1062957271447437380) (lf 16577781959) (lf 16577781959)) (lf 3326229)) (node (node (lf 1466531) (lf 8043645193033766928412) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 990868890010189836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584210991) (lf 3342675))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 123159127523406) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 13153894436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141303956283625)) (node (node (lf 1224996691971784716) (lf 1008908582051905594) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705568800) (lf 9298167929425630068808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 129754720993336) (lf 876647) (lf 876647)) (lf 2023615)) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127556839325832) (lf 74770817384456) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915977) (lf 1062960569982320714) (lf 136904835915977) (lf 136904835915977)) (lf 3162411)) (node (node (lf 10994736874783047434250) (lf 981870486714220572) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 891810587452260372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1657386792662171752) (lf 3318163))) (node (node (node (lf 2885902347) (lf 1080953531236483100) (lf 2885902347) (lf 2885902347)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 1062977062656868388) (lf 53332555767885) (lf 53332555767885)) (lf 8255266907)) (node (node (lf 945853788618670227) (lf 1008916280780783688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97926681115941660810297348) (lf 8265123242996786741326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 720956) (lf 1990851) (lf 1990851)) (lf 17249050865)) (node (node (lf 1564833) (lf 8265006115321614434320) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 127552476479496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1062964968028831826) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 61026049810471) (lf 11677630510) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 134148203708436) (lf 46734814781461) (lf 46734814781461)) (lf 16443662547) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 11745452175) (lf 105565330604086) (lf 11745452175) (lf 11745452175)) (node (lf 48933972254741) (lf 1044942872669356052) (lf 48933972254741) (lf 48933972254741)) (lf 16846315699)) (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (node (lf 12953526455) (lf 138555109113976) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 945847186716327974) (lf 68725987057693) (lf 68725987057693)) (lf 16980598971)) (node (node (lf 3691175943) (lf 963882483530252364) (lf 3691175943) (lf 3691175943)) (node (lf 125907840311429) (lf 8265123247394833252438) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 115454627168316) (lf 7852597349) (lf 7852597349)) (lf 17249018049)) (node (node (lf 1237135) (lf 9298059812248247402512) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 9395404812) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 1062977062656868440) (lf 16846250155) (lf 16846250155)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 112163071557696) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 1062964968028782612) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121147447)) (node (node (lf 10537279629) (lf 14362894422) (lf 10537279629) (lf 10537279629)) (node (lf 1126004372998078634) (lf 9298140900131284402234) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053652125) (lf 127554758180906) (lf 139103053652125) (lf 139103053652125)) (lf 139105067245805)) (node (node (lf 12349259912) (lf 131954482479188) (lf 12349259912) (lf 12349259912)) (node (lf 118210990497927) (lf 1826852) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 115461874925636) (lf 7986815079) (lf 7986815079)) (lf 3211529)) (node (node (lf 1581217) (lf 138548935098396) (lf 1581217) (lf 1581217)) (node (lf 130305886822541) (lf 7453376395475658784780) (lf 130305886822541) (lf 130305886822541)) (lf 15906726093) (lf 3342667))) (node (node (node (lf 1105927) (lf 918841536031588368) (lf 1105927) (lf 1105927)) (node (lf 4094107685) (lf 136352864600136) (lf 4094107685) (lf 4094107685)) (node (lf 1794139) (lf 1044932977064558628) (lf 1794139) (lf 1794139)) (lf 66528306077785)) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 516151) (lf 7896125307828606435400) (lf 516151) (lf 516151)) (node (lf 12986944728738600517664) (lf 134152364916786) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1007727)) (node (node (lf 14698373275) (lf 1135030264486920288) (lf 14698373275) (lf 14698373275)) (node (lf 57729259970569) (lf 14765514844) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 13288276038) (lf 66528037642343) (lf 66528037642343)) (lf 3359007)) (node (node (lf 10847144907794593103878) (lf 900805693018800156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 999912930287337614) (lf 294932) (lf 999912930287337614) (lf 999912930287337614)) (lf 16175194287) (lf 3178841))) (node (node (node (lf 1122313) (lf 918823944650850332) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 14630469716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1044943972181000228) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 720655664502898824) (lf 105558753935395) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 581699) (lf 963882476215369804) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 945863679390810172) (lf 1925349) (lf 1925349)) (lf 8658067577)) (node (node (lf 120957017759898) (lf 113259361976336) (lf 120957017759898) (lf 120957017759898)) (node (lf 50033081278475) (lf 9127100424) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063176) (lf 14764703832) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457327)) (node (node (lf 12550758539) (lf 8043744272225569259548) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 1044932977064558612) (lf 981902380672499858) (lf 981902380672499858)) (lf 16175194349) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 123157516910646) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 1044943972181000212) (lf 64327135043605) (lf 64327135043605)) (lf 8389599349)) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 136352328261814) (lf 9298059828740921819182) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718491165) (lf 9002902911963730853926) (lf 68725718491165) (lf 68725718491165)) (lf 16846250171)) (node (node (lf 1499287) (lf 1080976073842098252) (lf 1499287) (lf 1499287)) (node (lf 1026930679425286276) (lf 9298276037806919712880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 127550328864828) (lf 7315693637) (lf 7315693637)) (lf 9482761497348356702400)) (node (node (lf 1318945) (lf 100066027552796) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 747674507984289804) (lf 51132458639373) (lf 51132458639373)) (lf 68727060930667) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 1089971177395601554) (lf 119859653066816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106603593) (lf 134148203937812) (lf 48934106603593) (lf 48934106603593)) (lf 16712130791)) (node (node (lf 13758603405) (lf 15033720928) (lf 13758603405) (lf 13758603405)) (node (lf 4362575931) (lf 9298059838636526469184) (lf 4362575931) (lf 4362575931)) (node (lf 1135028616763637916) (lf 8560118010396182773810) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 141304224719069)) (node (node (lf 3959660571) (lf 1008923975214694486) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 105015708975160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 129755526299716) (lf 6912794663) (lf 6912794663)) (lf 3178765)) (node (node (lf 1335331) (lf 7896044218846057807900) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 909804096448970764) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16980484325) (lf 3440975))) (node (node (node (lf 4764917767) (lf 981874338628845584) (lf 4764917767) (lf 4764917767)) (node (lf 4093943829) (lf 117661435084876) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357961242) (lf 1044936275599491108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 113643749955258445950943320)) (node (node (lf 13892968591) (lf 864793393975787578) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 981894675970031688) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 107764488110136) (lf 140752589668572) (lf 140752589668572)) (lf 2105591)) (node (node (lf 51131384569877) (lf 1135043458626453624) (lf 51131384569877) (lf 51131384569877)) (node (lf 110514274869385) (lf 15838576735) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 9003056051943247773766) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173)) (node (node (lf 819750800901554310) (lf 918820091528314908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 134148203511828) (lf 1728595) (lf 1728595)) (lf 16040911023) (lf 3359067))) (node (node (node (lf 13490004103) (lf 89620667334684) (lf 13490004103) (lf 13490004103)) (node (lf 100617327796375) (lf 16912449620) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 720932) (lf 53332555816989) (lf 53332555816989)) (lf 1153058410180968632)) (node (node (lf 5570224147) (lf 1008911880586788928) (lf 5570224147) (lf 5570224147)) (node (lf 1630403) (lf 1135019264605585484) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 909835981346619452) (lf 1925351) (lf 1925351)) (lf 8658034801)) (node (node (lf 270363) (lf 123154966773776) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 7305793433487435923464) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465800) (lf 127558113624156) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424567)) (node (node (lf 1400973) (lf 9298167905236374257692) (lf 1400973) (lf 1400973)) (node (lf 51133264076883) (lf 101160975794196) (lf 51133264076883) (lf 51133264076883)) (lf 17248952553) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 105565599039546) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 14093533204) (lf 1761367) (lf 1761367)) (lf 139104933028069)) (node (node (lf 42332338626571) (lf 13422362691) (lf 42332338626571) (lf 42332338626571)) (node (lf 67623924949035) (lf 7527136375461634375738) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 129753513033766) (lf 139103322218715) (lf 139103322218715)) (lf 68727732084845)) (node (node (lf 12282159239) (lf 963883583041880142) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 12818939916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 1099005860212703292) (lf 16443580645) (lf 16443580645)) (lf 3219847)) (node (node (lf 4362346513) (lf 112160655638556) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849541) (lf 9395732492) (lf 121509793849541) (lf 121509793849541)) (lf 13429788193594314408036) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 3825623077) (lf 138551351017536) (lf 3825623077) (lf 3825623077)) (node (lf 66526426882121) (lf 93462515236900) (lf 66526426882121) (lf 66526426882121)) (lf 16577880247)) (node (node (lf 3154255887) (lf 16643981347) (lf 3154255887) (lf 3154255887)) (node (lf 8389107771) (lf 981890277923520576) (lf 8389107771) (lf 8389107771)) (node (lf 778327) (lf 1062947375842558002) (lf 778327) (lf 778327)) (lf 1153060609606975724)) (node (node (lf 10537361555) (lf 1135024766928781398) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964805) (lf 13154902084) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 8707809066472044118084) (lf 15638257831) (lf 15638257831)) (lf 3457297)) (node (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 12322920488879339946054) (lf 129751768203276) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1957999) (lf 3162451))) (node (node (node (lf 11208302727) (lf 1080953530431176720) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950966112276) (lf 136353133035596) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733439131) (lf 5906071588) (lf 121510733439131) (lf 121510733439131)) (lf 136905775554793)) (node (node (lf 10035172900632860393480) (lf 107214866645050) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11806492703664705601592) (lf 8265105225299742343240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668512) (lf 12348751928) (lf 140752589668512) (lf 140752589668512)) (lf 2056431)) (node (node (lf 85837127663781805736280084) (lf 702640712344371216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 110514207752328) (lf 7231754255613330292744) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196226605860028488) (lf 129755928952906) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162407)) (node (node (lf 8486322024707295297670) (lf 8043708243428550230044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1062942977795899412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 62129856946281) (lf 3195229))) (node (node (node (lf 900799099506311300) (lf 981874339434151964) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 123159932829786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 16375513124) (lf 68725718605901) (lf 68725718605901)) (lf 8389615675)) (node (node (lf 12013756563) (lf 109956800512035) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 9150593979034708475980) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 945866977925742652) (lf 1990891) (lf 1990891)) (lf 8657969217)) (node (node (lf 1319067) (lf 7379481334988652527632) (lf 1319067) (lf 1319067)) (node (lf 8634058124478226456770) (lf 115457848393736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 134155988795496) (lf 7315742763) (lf 7315742763)) (lf 3391803)) (node (node (lf 15839084684) (lf 109962840309806) (lf 15839084684) (lf 15839084684)) (node (lf 64327672045651) (lf 115454224334868) (lf 64327672045651) (lf 64327672045651)) (lf 7718199347) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 131954281660560) (lf 123157785346106) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215052822) (lf 15838576660) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136355885498596)) (node (node (lf 9731940491) (lf 13825761358) (lf 9731940491) (lf 9731940491)) (node (lf 102816351084699) (lf 9298059835337991585850) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 107763548586026) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658419772)) (node (node (lf 12416458889) (lf 119857706909780) (lf 12416458889) (lf 12416458889)) (node (lf 118211393167559) (lf 1826836) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 8707755023276515573828) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 10805813393) (lf 119857237147676) (lf 10805813393) (lf 10805813393)) (node (lf 121509793849485) (lf 7305793435686459179020) (lf 121509793849485) (lf 121509793849485)) (lf 13429788193594314358860) (lf 3424585))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (node (lf 7852236851) (lf 117661166649416) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769417) (lf 891810587452260388) (lf 66526963769417) (lf 66526963769417)) (lf 9150697582724241866934)) (node (node (lf 9731956875) (lf 16912769148) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 9002902918560800620594) (lf 1827031) (lf 1827031)) (lf 1153060609204256988)) (node (node (lf 12550627475) (lf 1080987066810892384) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964745) (lf 14093639762) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1098986069003272260) (lf 16577781927) (lf 16577781927)) (lf 3391773)) (node (node (lf 1315106069256880132) (lf 8265006121918684200988) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 1044912086343942156) (lf 131405532717255) (lf 131405532717255)) (lf 7449731119) (lf 3391829))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 30239992635415) (lf 131955220676686) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 945863679390810148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141303956283577)) (node (node (lf 1224996691971784712) (lf 1008913531397734458) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953526433) (lf 9150666034429723279432) (lf 12953526433) (lf 12953526433)) (node (lf 942183) (lf 134152767569976) (lf 942183) (lf 942183)) (lf 1958111)) (node (node (lf 121506572230797) (lf 102264245534736) (lf 121506572230797) (lf 121506572230797)) (node (lf 127556839309448) (lf 882780298318872584) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803301) (lf 14093582418) (lf 136905372803301) (lf 136905372803301)) (lf 3244331)) (node (node (lf 10994736881380117200906) (lf 1008892084881096732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 909824986230177812) (lf 120410953375891) (lf 120410953375891)) (lf 1657395039200723052) (lf 3375457))) (node (node (node (lf 5033517067) (lf 1116999920441557020) (lf 5033517067) (lf 5033517067)) (node (lf 4362543159) (lf 136354475212896) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057749) (lf 1099005860212703268) (lf 68725987057749) (lf 68725987057749)) (lf 8255135803)) (node (node (lf 5704491029) (lf 1117002671837872200) (lf 5704491029) (lf 5704491029)) (node (lf 97926681115943859833552900) (lf 1135026961187029076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 14764703804) (lf 1990819) (lf 1990819)) (lf 17249050849)) (node (node (lf 1269911) (lf 7527172381168909221904) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 129751499767816) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1098993765584666706) (lf 15906726091) (lf 15906726091)) (lf 3375425)) (node (node (lf 11142328850567594852390) (lf 123156980039726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135158293) (lf 13153894420) (lf 64327135158293) (lf 64327135158293)) (lf 16443662515) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p23792 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc221bec2f106f90dde1788376878f13041e343c589820f121e5c4c1079509d6167827484f30b3c13c427b859e09ea1f2c2f307c90ab616682ac854f0b3415342a5859a0a920eac1b903a907460dc81d083af06e40eb422b837a08aa117c1bd045d0f9e17983e6839f06e40e7433185de0cc2215c4bf085510a625f8428884f12fc2134273859e09ca13bc2cf04ed08ce0de8232845b06f41164231837a08c20f6c1bb03d90cce1778332865f0bbc197432b85de0caa196c2ef06590de6178837886f70bc41bd43eb85e60faa211c4bf0845109625f842488cb12f42324461897a118222fc4bd08bd118e25e84629a330bc468c44d189761342267c4bb099d135625d84d49ceb0bbc73a4e71851639c26e0c4bf1b81376e0de8dda9b8f0b3c6e34e7b89e2186a3b7c81d0edd39e609d81628fef14743fb4e7780ae018c1ad4e7580c615041994e738196031c01342fd85ca0bf2738c2cf0c66043c13b4d3389661be42644c2398460fcc20484051801308e61183ff07f6300a611cc23081e34ca737c145017e0632736c5150ad9396e378843b0902396c735c1950fd6055c3a2c78b0e8939460cd8e509cd304d433f83d1089d399e34382a6899b12cc2664e65887610c4538430f80820c3a731c5370ad939862e185c10a01397e167810f04e539763f1881b903a206a72dc4b3032a12042644e598a6e15a269ccc0b1a7e0fd469c4e57827202840b14e558dfa16ac35b4e5383520492728c4b30df213246f282da9c9f04c41e8844c89a712ec0d486ff09a5370e0218dc285530b341544311872e0c420f5c233004e07ac0a182aa9c9b015c0ea453f8a7e14ec3714e4b83c20a9a724c19d0241391e34382a89bbf1bf46ef42e38e020b8a1f4c2f307d13916294804d0aa6390e0358e418ff61cae3ee872a9b63043c13c47639b621d8a2fac0b7040514b629685f504c2138c0e4871f0fe50aae16682aa9c7f0b3434382aa9c7b04ec0b44e3b8a12154a71cc5cf0b96140271bc41908890be617282f89c6b06d403c81de89af1c2426b4e338daa1b343364e318dd21a82717c111084d38b601b8e249c5705dc0bf81229c530b342fd85ff054d389e0da807f03bd389628782fe8f2b1f743ca4e2382ee05fc0944e218bde17a43714e1f8f2e1cf63be873c8e4315043904e1d81fe055a0e6c6d90dae073410847ef887613223afc2cb0e1a06b417147598e1a135239bc7010d750a460cc86f5096616f416480b705221f7c3f2882f10261d1c3b1882d0e6e204470d820301ba037c2ef85e103b214ac0258079005615dc28281df0ec21d7c3ee88190e3a1fbc3ac800909c60724082862902ea1b2c09686710555386e2de82c9016e080270cc6ed05b1385e25986f50995385617d85950aa1384e6fd86fb0dc504ae386812a9c23196c33186e29c1f084404480cf06f1383603f81dc825712ec0d684d6824f049c0bc812a87db03ec1f64265858e09926f1c2c31bc52bee694839117610f7e1ef8afa9c171dfc704c82f0ec5381e0be818b01cd381625984cb02aa380e3f08e01904e1cfa6ffc1a7022204a26fecdb10f5537ee34186810a0137e62c085d283a706e40e94def810a0de2390c1b90e412ede5db8d2f1bde34825dbcdf9070a0e0c5db4df99aae0e445d54df785960b8a6fac5170cc215a26f9c685093e1aea6f8c13108a137be1c5838317410f2626080cf079137b6042837a96b32dc45bf839116b137ae6f58d2f071e2eda6f5c38d07262e826f4cbb31ae20e446954de78966066c6f184cb1bcb1e1c3f3c7e90fcd378e0cd82dc9bc319fc09a829a9bbf17043714ddd897a0b3434886e29bb7182407d822e82db17e4280862f0c3d05ae0b5817702d937462718dd10b390c762978051063937663a7872790461c9a6ebc04d00d519be34386e28cd719bc367866a9bab200c3a84dd38e261e326e8c7ff10421fb26e7c5750b3137362bb85989b9706740924dc98f22200e40c88029b8f18f408d82768f431e84410878c9b8b005400680769b870e941884dc18c7a046c2134dbf832a05d42648747105e1f7a6dec7a110421cba6ddc6570cba1b8a6dcc043061936de34284608b3f12ec26b459b8b3e136c2cd4db589ba15421e4c5d107911afe26085d107990c2e176830a8d7b1af436686be8eb713041e4471f8e3e1d6a6d9c6cb0bc220b46d8c82f101936be41087a08f330bb418847138e261e626d3c2ed1b4d1d76410875c8f7704440c6471b8e361eea6d6c52906351fde1d183108e2f1c5c3fb4dab83de30e26d4c2ed061d369e28f83109b4b00bc0158b8c9b471bbc329475790421d5a6d0c8190ebd367e0708d9d8fca366e40987368233045408c80269b33045c08980269b2f043408580269b1f1a1409e84608e4702dc06f472180c6075216dc2c305b5188e2de86f5096a02dc0cc84cb0fbe1f9439187210f9e1cdc408845101ba0e2c2ef461d8c4613a430e4a139b1e0a1413f8a129b1f28d41408a069a3304e409e837a9a1705ec0c08168837f06c40df4b9d9b1e2e7411ac235048e31025ceccb3046e3152484c2f305da342c5ce8ced1a320e44482890907a2241a6cac6d30d9a04ec1544d93889224226c7ccad189a08ec6664c258086363a200c3f1080230926c8c2e5080e0be26c2cd9117820e3c6c24d9187220e345de4d8f87360c426c6c19b05b1) (q (ReplayFast.packedGroup 6 0x3d866898bf9081e33a27afce6909913d76020830a9eb714f41984f598b5617c275bc6851d6d3d5e38484ce9eab1c841ae4f53821e04927a8c6ff1c893cde27384f70c3d079e0f38f369e9f145c30f4f4d894213527a5c1d903ed3d263e887e09e8f06740b44f4585b605647a1c7430f0d3ad637f8eb49e8302e406e4f3f83c207da79ec5951e21129637f84a49e770d841e44f39826e058a79bc227004d3cd60f08e3e9e1704bc7854f33826e04e40134f0b85723c2a798c13d02d13cbe6cd87468f5b1f443d64f2d901a177a795c13b1c7d3ca628f861e8c4704d433f86229e4f1b3c36a86ba9c7b02bc2d98e3d02d21aec09c8f258d0607b40fb4f238dda0acc7704f218c6a1b8a78fc3631e3b16fc1dc46038c061b8a78dc5bf04013c662a98f178e2e1d3a78ac7870fce1332789c685092e1aea788c0b70b7a3812764c2bf1d913c3e05b80dc9e1b121c37584ca9dd70afc7754f0b8cee0a72784c70909a93c1e28f8da88f7712fc3dd4f058dda0b6c3518f0390161e0220fc7c5083d3c060cd8e249d233a442ef4e6f8dea39bc7134eff8e2e200277ec36107713bee021830a9dbb1bdc76e4ef982e63b8277bc7550f2d3bd66ce84cc9de7382439a4ef18cfe0d8c2284eef83ca162a776c0bd07753bae0c984871c4902963488464813f029404f80269dd318ac084841e9dcf043c13b4e9d8b763a72772c0b907760d042f04ee3816e3b8616d8ea901b93b7e2de8edd9d5e3b6e40b85de9db31a8c3a2c74510553b5e09a845084e7089c1394ed582f6061c0914ed38a6e3b4602b81d29d9f171c2f84ecd8a6e074a765c51d06113b2637682da9d8f1c247224ec5827a118a761c1731d8316ec1dc4ebf8a820cc275ec18101cd3aee0d484d09d7304c423d867508a13ade1b884629d6b12842674ea5832a3a92759c37107911b0e18f83c68bc71b6c21445dd8bc61b0c2ee4eb1832a132a757c1931d5b1bdc16d4eab81720b6c06f8ea98e721e1a252c4a51d1d3a9e37c82da9d4b389c70181589d471f9c3b44e258df23892750c1271d3f043c1474e9d81720ee274dc5170ad93a6640885e09d2f16cc05483b29d2b056470184ca9d2716ec18a83ba902f1e2440b4e919d0a1332747c1a309a93a363a480769d1704c4744c67507a2113a743c4cb1d0b1f9c40a4e838f561cd2740c5bf040539fe29b8e4c9be3037c6f885e09cfb19d42274e6f8d4639a640587e09c9f389c725cd9d01bd39160d4859e9c5b068c2cf4e2585b638663c387e7099538561d983ad06e212b23a4c05300aa0632004c0090e91383e28a85689b3f367c7134e0d82ea1fc2702c0dd0bbe37c639d88169bd717142f84de9863e10a26f3c0b901bd377e3758487099136fe3bd87ea9b6303ec30482308a1b1a8428686a285230b341484dad8a0a38520f5c1bd03d536462598dbe8c4711ac3114d8d859e36c2296c1b30a5934e61a08e44906f0654702483585e2383a419cc231a7120c625a8e4e8fdf1bc43f742c38586379a417cdeb1bd1209e25e8e6e904b12d47344823872238b2410c6831bbd0c4617883108beb0b242fa475985a2392a25dc4bb0eb120761618e1890330b9471248138af238323f4c4b51be11f761738dac85bb0b0c16e4201859208020efc1b503bd07760da81dc8e47065c39144cb8966132a18bc2e7062d099e1638266839306cc0e441c78366071a101c2c904050db6174836c84c70b1c13141ff859207fa3e9c2c31b190b6616182d885af0b0c16b42d585860b5217dc2e505f51e2e01d8d9085ff0b9417f43db85d60f6a18cc2e706310c6e173831a87af0bac1eb43d985d60f62226c4b50899114625a8450877312e41dc444b896a112a3c4c78b0f111dee3c5877a8ed71e2c3b5473b8f161cea0bac7e902e91d0e3f487428f671fa43d9477d8fd21f4a39cc7e90e711d563be87548e5b1df439640098fba00223e6c7dd0f991cce3ee87329023204c40847b190261ec23b3c8130ecd1f0640e87c08edb20743b647c5903a1f123cfc81d0f3d202e41388248fa3209c3e847bf904e1efa3d4c8270f511dde41387768fdb20bc3f6471d905e1c723e7c82f0f9d1eae41787aa8eeb20bc3ba47db90161f6a3e5c80b0f951f6640c87d88f4720643d1473190321cc23e4c8230f91138e41084e28e23208438847b790421eda365c8330d9520b641b86ca8fe720c436547f1906a1b2a3f6c82d0d95138e3f684e28e971fcc27147498fe2138a0bac74b02e91d1e3a481748e3b1d1c0ba40098e3a002238cc71900111c5638a80088e231c44004473f832a12cc26587e1104e1cfc0978157104a19dc35087df105e1dd4122829b858a0a6a14ec2c50539113e25a844e883712dc20d441d896e107220fc4b7083d0ef625c83bc876f12e41db43bb89720eea1b5c2e906d50dbe174836e86d30ba41b443dd85d60f72264c4b30991131625984c4898f12cc2634401880e10023fbc2ed0fed34ce0cd8d329ccf0b34733430f85da0c3a6dbc4bd1b6d135e25d84d685c70b2c1714e4d837239326e1c2ed1b8538be25f8e2e9c8f0b347234e278332385a6f7c6f91bc507362bc8e268197032c0e643ed8c120fb26f6c2f11bd937861628de09b730bc46f7431d85ce0c726c7c2ed1b71130624f8d8e84230b4410843cd89820f32612c2f118490c36176830c88bb12f422e430985da) (ReplayFast.packedGroup 6 0x1a542564ef9802a0df275fc03d1dee0bfa75ec38f05fd3a662ff86209c3f02f478d4e0b832a378e64784ca9a2f387c0804cf3888233563e4878e99a71be46f180bd0b7e382a660c7310e5132fe62982dc99231bd47138c8f9d0a1782635c6f705ad314e74c87849867066c37c867508da0af47ea8b819e061a821f6c2f307d92d8e02c832c8d4b1bac3524b5d891e026c0c886e9057e3be47a248f78d22051c15547fd80c63afa3eec4b308fe18343f78e5d0ca51ef6381866c8cdf1bf4337479d9ec615422f9c64d0aa515260bb8ebc838f01440e344e18a6a0cba1eec7030cca0f5e36d85f0860f1a1422e43058afe0de2002c58906f5000e02180410a3e147418383050a32000c00283ff07ea35b2002c005184100a6254813d096100161f98c18800700a4006800b1a2e000c2708b87183e139c28184e5178e30840df875110061d340d882eb0be6001460885750716138c2cc8549158900162f981bf0e9a1edc389837b06f2111c1da83dd07ae001420b83310fba303238fc24317c10db603d857506d913865ad8b6304a22d72001c00f001a002c00184e104aa2d9a270c4e104aa16461228c4089c3139428182550be603b427484e705d6094c126822f09c21e743de87fd07b60f7420b844706620dec62985290682013418d855111ee2b141b1874b0b2231aa270c25d0e3e072461982691895137e34386b6839314ac7c5400380062ee2034c5290682154a001cd79170213a4273850309ca31dc0768029001e003400581b1037e09243a687531b5e1edc3958241049e01a4001804b009a137c1978331076a105c1ed83d909c2111c1bd81c906db0e2c1b644df99a632fc04b8c8e839333546608c91012f09a411740698f6e1d5c3898029001e003400582eb0e2201ec822822f04ba01a41a08cf30662105c1ed83d909be111c0e4837b192209a466a4069958a025c0345045801a002c660837b06f2111c1da83d9082e0cc465f87dd86821f7268bcc1d208a31fc1278d16a08b0954639442582221092821c39105f53e9e31e8fa6a0830cac199805906bd2d5e01a802f16ad40fe289803d037d40f637982d9103e194a598c1931e892c6e58d8b30a0771acc596c51b0c412c8e1c185750b392c6e5918b1b04762cb240fc789103d40e640f878905b940de37982dc90330e3440c5035816e3c8e0cb8f2296372c6c59150338eae071a5a8c00f003a02c258dcb1b04aa2d4416682cf1fcd40c62bb859d05720732817c21d0ad53ffe2ca8e0487430e847ff502d85a20b2c10f4dd59baa1662815c0a9043d40a629485508ec31cbc6d7836c8e671d843998fe4a04f0b44703c2cb1c0e087a812c5fd07d1408e2fe8500a04313dc0f64fdb8e5a01aa594cfdb1651407e27785b4a03b146c30c84f70b69406e7eb87630be9406628d86b30c31405e22983e49fb706240be8fdb0245405616682cf05a2073c00b823309e20742809c01703ad404677b82faa01f1d4c806c72b00d5402e026872500d540262c4808f03d9401e00787989bb337640df5005897202f40ba50038a82018c0eb50018aca19927ffc57f1bd93ff600a80b09e873d0c0ab4ffb80f61d4c399809c9ff314a418b457980b20cc203fc07f0af20dba7fbc07b01393fd628f8dc29fe70e9c3cc4ff18bfa18627f7c51906113fb62bf85b49fd70d4c186c04106193fa602187988b2f200c2cb4fe78bfe08b27f2c07901393f8e2bb8e349fc314741d183089fbf147c1874e3b867214a471d4fdd86a614641874fdb859e0b447ecc057039d3f5e2de85de9fab0af440e4fd3858a19dc3f64f8382f606047c14a95856e0af454a4ee18dee065c7704ef79dee06fa1f0c3e10855180e30386029fa319dc3514fcf97da337c12a8c4c9b1f147c6c74fcd8352044426a86cf08513e1631284370c9d3dce2a28f7306b53c7605e8f1c9ef3066405c8f85099903063758f78817f02fc06080269f971c147474fc9827204dc7e3c07100da009a7a6c6ff1e993f1675482dc9f8704bc33b829a9f8312847e044bb835a12ea7e0c6ff1f7f16cc35d4fbd8dd611b42654fbb88d60d8c6a94fb98356167a7dbc6f91f653ed60cc8f409f6706642664fb1890e056276cc48f1db13ebe2438a6e9f5b144c17e4ed985723b627d5c62704cd3ea62a68a7c9713053c0a88b889f4f046c2154fa58c4a194a7d1c0f901ea06326aecd5d17820e1469e4d859b0a34ea7d0c483090a11f44f244738cea11cc7184f9f859a04ec0c64f9d82760aaa7cdc5d1019e0f2a132c10904c91dde14e87770f01382e70582009d4f066c7534f998cfe3b5a7cbc13b1c8d3cf609884751c393cb60c886e901363cf22b8c7ed1e5915be2b784e50ae13c3604d8f0c9f2b02e4786c1911e1a3e4e6ce80dc9f2304ec79a4f8f83c20aaa797cf2f01b93e3628d861a9f17012c0e44f89832a3c327c3c6750d453e161dc87b18f621f927c1c0af02c53e061118de09eff088c14d4f7d823610a27bdc11108513de62648e699cd21a827b8c2f305e2117a132c62b04c91ebe1b88f70883f107c3d74f77821218ac7064f75828206327b9c06701bd3a0e74180de9ee31b34368846303021d6a7b7c74502b13db63a187789db304bc33b8ed902b11cfe243873e9ed704446f44f69844209da7b3c18108c53d96099829a9ec71c5c3c746d98db21aea784c1a31e11))) (q (ReplayFast.packedGroup 6 0x113a6dfcf891b7e3c2a853c51b20ad3db629c90a69e7b0ad46f08f6d1e7942e609690b8a1f3120c26550918de210d4848905c812305fc0c380911b2d1b7e37086df0b0607b4876808703193a560cc8e94a1ef183421d847f01812a5e15b8a969d2b026c2428e949f7f1b5c36884a71f7d254e15d82af12a51dc63b38770a1eb00fc0584fd58c1e1b9c0cb82851faa207c7d24cdf849e3082655ccdb0c8e337a324ccd71ada19246b44beb97d632ac1208c4aa1e716cc39b50f18b5e1402260c6f90981036606c84ca991b03ec1f54b799ad631bc5bc802f0a2232346ec50ef8022007c0584ffd80163ff2876c08b21c543ae37982d8a1d32e6c67c838519d1439e30f86b4a1cb14e41994a9d8bfe08ba4e0c0c5078d26ce4d98a9d056a270255fc6f10de62afa646c04d009632326a3cb791a8e0d046b450e38b0607b2870cb791a520cec6a350df88de120456750dd96f234a41a38d68865714e41954c119822307c1c18bfe936f0abc15d82bd136d26d615d82af136926ce15d82af1365436e2c083788103020c040818c84cb088c13250d9890a293286bca7f086629d26c8ce8521591d0623781311b21095e097861101fe095c3a08152a1ab06f413d50d385763cf2820d04106a90cbe18a832f0999424e298856a865f1ec4776401980320cba613c285212520760c982bf103a207c61350d189e213dc2e9411784ee09d408b81d29c3b04bc15a8e1c8fe712dc74586750fa21fca867c5310ad117262e685c8984f1b9c30686529813309c1f88c08a19b0bcc1778422a197151c27150c9837a0bcc3048500a18f1b4436d81110cca17f421350c58cfe04d422750c38bfa187a860c2b30cee183435050bf81a20632260c19b0576130285ec61301fe104a85dc6110c1e29ba85cc3cf08c942d61c98ba4a16710a485984229e3f2b843088ad49de335a469483391a8d3b1677887ad1e3d0eee05e810907751d1633a81310d421d140ab43bb862a18ac1dd4ca7893e3b1264fcca7068e327a855c11b04f53d7e7af86a4883b042420e4e6b9cd6132a63fc6f1150530c661890ab216a31fa663ccc718ee16445e350b790161a9285ac24504aa311a20fc6eb08fe13221ddc41f07751c9e3938c72a16704541f547279996317238ac7270e2942c6231845d02820fa2260c4850981386637c84c19c321302857c6f5099942b637a84c4a15730c45e650a996ce31741a38c7285ff00f417f50a7863e174a71ac75d1c691a5e34b87eca1270aec8495033828e04fc1f54279823609e2808d0330e99165e01e90108a5f165c3a840d99b3a03620e3c52f038d42960c98f87857e20727b7c7d10f0105760988f6f1f0d056e0ad816f02b9428e01c81be9cb703fc72d473f8dd61cfa850ca330506284284fc05f03a942766d8827a9fb71bc47ed509b89361ad2031c06303a51d063b68740a1330cdc6325097805a2d9284ac6270ca5424e6998de509813f6e21f8fdb099913861a8805909c1424672e84cca11f206c40745d98fca20442ec508d833e058a845c059065d1e763ce82fa898f11a426347dd8dce1f7280dc5bd20353ec60ca8fb09dbf1bdc76f4ee3832e3b8a39fc2b70e7d20d61688834a0ef14c483b507581ee41d2835c19920d5417e237905ea09300d40df5005806e4122337c2cd0cdd3af601b8ebc9647143c5914fc38592401278fc0bd1e3d3bc609a8ef09e1f065c7874e2583323892745c4751d1520c623a88308fdf12cc3f748f38a2623ca5abc03d16ad0f8631a83e09f830ae47e14ec98d0e3f0275bc1931d91208e24d8eb690270b9441147d3836a204a260c6f90fa512f625e84c091e700f417d48e38a5214ac645488191e6422c47182b11101422e15982bf10c123ce46788f3057221920eec0790aee0772844c40705f9421e229837a9efb18f47be50858a6214cc37150838bfe187a7f5c5191fd542062438e6e8fbb10ec3ee507f83c223da83ec4991e1141ee26587b1077541e609e8460a0ef15ec28a8500988b14e41974be580ba06325e5cc4517ca08ec5e54c45849e08f46224b6f96de41dc83c83411a5941de83b8b7096df41ec83b8b6ea0f741e468e4ccb86723192663c71f04820954663471f8e3e3082618cc31199609545f34c31848609046185079868e0cec6a5507796fa0ce45b95075830a060c839c603046141c60dc82ef0a8237ea82ec43520b9095e11182569dcb16ec05c87870f0a1ce43d988111dca037a837cc1b18e209546b945c98b921402836c49506e21ebc26a817702f6118c36b875aa0d702dc7c98e2685871be41615069817216ec1dd5067811a116c1bd4f758df61992413c1a5104e3f1c25e8f74a0cb06846fb50638b76324282fc13120bd131e21688251e92131a830c19502ad417e0ca8158a0bb1bc47d2500789d2401a7f4c51f1fd1416e1438124a0b3299421a8a68a0af17fc30d4ef79dee0bf2000c00105f941560178ef4a0a709a41475051807e039403b500f805e403a6eccdd900d5413e0218da89b3f06646cf504d845e0ab2825c09303ed3bd628581be87ab066c37c82dd1bca34ca18dc71107aa138a149c0b903323bd406f41cd85260732028c0510a5e0c6a7f9c0430a3a3fca7edce5d0ca91d2e7ed874aa0930e1417f5047850e37da2c4c08f0b120df2822c5ff04613e2e01980ed05d60ff468b88229e8b) (q (ReplayFast.packedGroup 6 0x47be27784e70ad147b627984eb0ad147ae27d84ed0b6947a627c84eb0b690cb60dd832ca3cf37043904f7d9efa018c13c42778c6609da8f2c6331b19478e79981629bab14446ea85409afb14ac2a84c09981230b469e83fd1af93026604840707ea34da83ac10f059e1b8c13d82a320e90eee2df83baa3c315dc2ce49cf939e2bbc2438aea8e2306d403c87109ebf1bac7af50118736010c05847d1a02206fa060c487032a03023e1c7d10f85477e16885cf0dc5471e0cf80a702d113468ec851f09a2133c0bb87051fe2471a8ecc6ff23b1471e23086cd099d05160a291c6a36b00fc8da51dd822244ae0ce8122a1d744ac24843178e260c5a781c6a11e0643aa8edc51b0b69476624b84cea3af1e645db51d5828e1a44154482b90561e2416d51d38a6a15e26f4c6311bd146fe1aa91bf06b9474628f8c248fff1ffc6e651cf8a3e0c228e6c5fd1c5d460e36886cf2305472e146821ea3931b441e251c78282009a8b9d1730a013d9e1e283c70dae3d9a052c147014947162c683ac8d1b1a243468500a38703141e546358a6618d428051c18fb612428dfc0410f3146f601b836b0f420bea8ddc4b9096a12dc2598b07063e2bf27dcc6ff1f7146e638185f0a36f12d4259849d09462b621b5c4b9096a0daa8dac085004d46ce25b84b307ea11048d591b18f6e1f1a8d7c0e501610da625c84b50aea0da27fcc4b9096e3fe21b5c07b06d546b60a68490a35712d425b80ed07b146a61b58daf0fa904ce026831880fb1d7403e81df02661c428aac4a722a90f9e22b83eb07ce18d47bd51a78aea0dba70cc19b1c314696804875aa347185430b85c8a3430b3c31986e2800b023c002519f8abe1564280519d8c62199a8cdc63908513c7e27784e70ad92b9e301822c95a73c7c309860f15a5180630286010dc510ae31a86e30c0a10aa18acac515c60c5457351998a6e075279ec2231e7917ee2fd85f90dc5465e2b285f0a32b0aa407e86910d160f92734c6eb08fe184c33b8e6909893a0605e8e80a32714542b351919c021e0416a518f8dee3c560cd8f14a31b18bc3168500a1e31694878518b8df646260d3828d1bed461e2dd85dea303065c8c04df1832e02e437b85bb1be146161458d8ca3070c7c6f48187079546067e280dea2fb15748be517f8d0a1a0436a8f750c2e42cc1928dfaa0bb1bd47d950398de20a1481c905ca2fb158c6fd517b8df61ad28bcc31f1f3545de3778fb30fc61f9440d88110c9e45d636485e0a2e7007c1bd51718c2a3dd28b7c63108510f8e1f18464a2db1c14267516b8afe0df28abd1571479441e29e86e2a1cf42142b350bb89ce13dc8734a9fa176441a54aca95153d45a67158164a2cf14746d451658e0a1352873c68321cd441e5368613150d0cb60dc821080bb0174196508f856e0af454c4f85832e0b6a557c54d0b7a423c7c24a9f955e0abc54f4ee5832e1bdc77282da8ec716f41018763220d458e05784a302d5441e3779106a2c3043c090515f8bfa0f9200cc4f5003145762178928a2b701dc02980590795423e84785e0a2b3016403b515794da153453551558b661af28a9c58506ed454636b86cd0be1156e2ad85611bf542be37790aea13b046c7be8dc100c642728a7c1a705c54536342896ca297157c2ac8dfaa293043c13d4f1d9c3e3c743d98768a28f06a48a2c7050b3d3b6e37b8edb05ad450e29a83510ad5450628a84ef0afa38442b44e0b8dea382a66ec2ef19b944fe50c89950562289289ec993146e0ae450b4ac38dea1bac56149bd890211a44de513b94ee2a0423d89a0a233120488c4eed82220492667cccf0686336a63ec51318f92afe3778abe994f16fc77645418a2241221f0c685194d09e631e827880c715040314115822a0f8218dc2eb063536b61728dac9c7b129c71e50d7a1ae4432888c5e52221337629c8500972733745c98391199d44e637884c89ab734ec5de83851ab544de0dd81f6a26b16041bb4d4b9a96347419e8d2ca26734a41c78bb0a2630164622512f823a06326a5c3370686352a2e9cbb11aa20e1469445318a62174a614c31f1ef920ce4198c23080e0fc46144ab9957226ec2378ab68fef01043fb512d80ae4452895c7d90f212eae1c08baaa25309545f95127807600f45e35125890211d453b453b8a760742743c6f51d0e177a891ca25148e0a0c5044817902e4412890ca250586290a846c5492119447e40b8eaca23b28c4507828314fd446e0cd81951325205e40b91029b030fd42018d80a23311a44cf51178d6e3fd435d4c7d8a1e142463e4d418a1614442898d40a22b14ec0e9511398ea0e0c63451118a62443e28a856aa2130ac488450a1a1422a0a6f1c6f51bc5435e86b8437087e29c2886ca471cca28f26fcca3d148612044ca4d8b948e28f421d8a42993f327c5b44d8396da34041a38ce49a870efc6fc43f39b0634f46a183f31a6d360e6c583f1080a360a6c5cd8b07f635f2646c6091919442e01c8b5e991701340258c8a98a71bdc6298eaea21304bc59850e580164392857d0af0a9a323a883c54d0bc1441637b82dc8b2f144c2cb42638c4e098a881c6f70bbd42b68568e859d0a177278acf151bdd3a4637a8e909bcb066c37c84cd1bca3a9a880c6f70bb543fe37b85db102e3ab287ec179030e039a20dc625083543ee17782ed06ad3c2e33a813108f6) (ReplayFast.packedGroup 6 0x39aa60ac2ed05e6300e1fa840719cd2f8e69184191a352f7617682ef05e6339c20c8ce097330bbc1788e25138221325cac2ef05e62e5420c8b98975f3d0c7c24ba5813641aa49ec07506ad114617782f105e633bc20c8cf6876f114422686c708320eda0abc1930262055a479c6750dda1a82475c2ef05e6310c20c8c3e91330bbc1798be308322f723ffc2ed05de0bcc65e8419197506160c286e28c670d5447c42758c6609d2010c13b0549006e3ae87fe8027008417682ef1de2008419a8899003613ac2798013205e01da42cc4a7120921462898ebe8ba70bc4179892124b23dc47dd845d125605dc36684d524ad008647980210ba62e946b380a71f762144235847d124121467dd88eb10aa2144252847710b123ae7dd88eb127a2ebc25d8e8f11221b3c38290cd125224ac7ea891c975f251c23b893a91d73eec252893b08e223aa5d2c8f318de13f417682f119fa093c5d78c03182a0e0c81d8c2c8ba723cc17682f10ba500865d288f306fe31bc44c8021002634fc47c8baf1a2601d40584baf84a2093c6174ba591e613f417682f11a4a2ebc81d8ba49a4b0dfc44c8021002646ba689c2ed05e243a25d2cd5d24ce34941c58ba4975f356c5d78d2507122e9267cc4fd09d61882479cc6f05da49ac67488f30f22200c6c98d1305e233e41768ce909fa13ac3108695164616cc6884d139a2609545fc4d9385da33a4479879110060bcc6838d931a260fec4824d9389fa13ac31082f31a0e0bc467c82ed19d21a545918d110d66343492c8d92a4d731bc1278251048e13f401284eb17962fbc617861f051608ba933c38324cd49a62b28354975f0e041c78baea4cf0e445d7489985da0bbc87090fb113124062de85bb1187230c92689009aff1b5436686689a7f0bb41798c231a7e30bc1fe8d7e9d8b11ac762526585de0bc44e05263816e49860cc80dc9f2706647c984ca9e9306647434e8b890e0654375842d1d163d24264525f892e4962171c1a7050e0b8a4a5d25f128a1bd44a5525f8dde1bc44a0525d9a16084292dc2131121496617882f3060d495e92b848d090e249292bc87308fe21ea92ac4991f7542be21f90aea4a70bbc1798424a4a3026c6cf524f85da0bbc8f6d1ed06a949362e882ef05e2033c1e6524b85e610e421e842f128a48944984fbb827a3dc249ec48908e224f2784c16b11d7492409e89210276235c0c0812d1e1224947dd88eb2496029c425524b8df2066c33f924d122a482c925524d85de0bc41e685d10b8a2314493862324953eee10d92490302029c425924d1e1224940cc8093027a248417682ef05e2249c37a83c7122a3eec2dd8905075216347024f09814e4924049813b11ae060442584bb11d649342528f091256249c1598ee0a49b0bbc17880b70172493235fc0cf0d7d493648a86bf1189492e0578904a49306740b346058c0a0f927a9c28b1ea544ee2ca8e86a23306747cf4d8b891a2742624cd8b189229fc21e8a68989310fc21c8a6c979f0acc87b4bc38d0a0faa11fc23f04a22fa211fcc49179e08fc5e14c49847a094c62446b1a23244ea355c6b10d561b8a923c53d0c7a15e272fc2871cbd49161438278a48706542378e6a9a6334c461083fd1ac949061598fd0a28b14f43188578a263120c23e8a6ea16f171489841ab835645127c3c4871f0e0afc85b8780a0470bbc1929023244548fe2bd857d0dc542fe04090be9def144c77b523d8a3648ee2fe8620a47316c42d38500a46f28d451182b3150d35b66b68c1904aa31ba91accff19ca0e3c5cb52338df619b28f3c3c923cd48c685580fb1b8147fe3828e2c9a8317f41f54c638db61b443364c619a8231f4631850518c13d8630a86170a013bde01e8ef697fb1c1c8ff44059ec248c45f9840517f948c6203840919d929d621d842d14e9137e38084dea45f1c5c6be522d8a7a18c41994bcd979a311e11e8c46a4571424295879ca4532584141895ca44f0e747f64f759a0235dc34d8d7486171bec35b86d51ee9000e18580030611489608892238c62109a910c1e10421113e098844ea43f02e42198e930f62417290ec19508de132a84fc10f213d42ae31e90aa8e671ccc7f15161834e45822f9c52b0be5479e8f38e74a437161422c837aa4330aa4804456789e213a42b35215a42a2f8290bc51f0c414856620824f196532e62fe8bd988a60faa121c24304a209545ec4be997d209041278cb897d32ff411d8be8a30b18cc8c252139d52036a908c19101363c428c4c2b11d5d45d609782b902b1057623d815c9fff1c1c8c4444f832a11bc70b8f49089d3c8627384f70c413bf60b38ff502c505a605781688f071e1c3d985bb01723bf405c87870f0a1ce440880dd230e024c2c683ae897f12fc79041718dd23ffa070c4e90b69036e06d817101c1195637787830f0a206c40891750ca91efe3df87e0a41f1bb4098847b1661483605c8ee0a41711ac1b192089d0702e47419068a413132c7a484508eef0ac4757812f0eed0e5679d8394a40f1a1c39b520589ca13c431050658e0e4192901ce851c4d480609e849f1be607d40b44ef39de6037a8ffc2890c6619b28fdc5bd191f1bd4647905c977347ec5dc51fda3d22eda8fdcd31072235e28fccd2d072235d28fbc57f06f545ae1d5916b076547d652b854d14a947ce1c88c74a3e335ac6a8838b1761)))) (q (q (ReplayFast.packedGroup 6 0x3b1c8a3924f24a6229c22888ff086223e2228c43722b90f6e0ce8163076f05fc09240f19c6e106407885f723620f6a0d1c42d086a24a20b8c91d087624d2073ccd505f1009617682f3004a05c425780e706fe21340d18925086225141db86b310650ede1108e71119a0bc417984a9014a088c46f41a382e210b421988f902e210d421680e7109a0dfc257846709d613e417981a30b6a11441db887e88a3039c0b88451086a12bc62141a385da0bbc0d18354876f12f41db41a382e2039c2f5884c81cf0bb417782f109ae039c0d181710bba12bc27980e7095e05c417682ef06aa15940b7cb951289039e25782ed05de05bc07385db06aa13ce27988fc8c670afc5fb45dd886610b447c45db82e210cc21682ed05de18ca0b7c4af02e22504216892681cf12bc42380e7118e151426b817105da0bbc17883ad02de270448c80bd0bba20542ed45dd85de0bc44e0891905da1ecc749893d11f9176e2c688590bb505be2c6854505da0bbc42a80b709e623f41ab806702dd176e2ed910117ee252a0b7c4670bba205439c877d01be05bc0c8887b1242127448a89251d1224ea279d24b1249039e257884710b215140b8924d24b6246437b80e710aa02e42f08df1102a019c3d990fb1d2623f2073c0c309d613cc0d280e700ea15aa42cc5bb0b7a246492688c6908f151426b817108ce0bb4178884710b247149014859885a212a423c171086610b443188f889af12bc0b8890d085a2412257cf5102e2236444c8ec723d221344828f5102e2236444c8ec723d2213448980250442218c423890f12021ba442c8417086212bc48484d690b3216425b82f105e6029492a88d3120a21a4162812f0cee10c40c889111ce23ddc4644859817202dc461484d85da0bbc1798859109a232c1c588d71745216617782f310b230bc1c28bbb08322ea246cc17111b210bc21b8cbc91b323e4218914711fd235e20c8b9e91970bb417782f105e62f8a426c3910706213242cc2ed05de0bcc69b84191a3d213617782f105e62e9c20c8bac89af244417682f123f905c6929817083470d542f583ac82e3247442c893102e221d40d184d7094a24dc251890705da0bcc49991e90b2a30220b8c859126224740b888fb087a30520b8c2ef05e23b1c4998863109a22644838171122e472472248999d8e0bb427982ef05e20eb48a38e0f06a905c60c8809b0b7602e40b880dd126e1cd492f87ab125a0d8c760486385da0bbc49e4859923a119c21d893510b230b443a4859923a13ac27e886310b223aa431c91d087624d401282211ce2232c17882f310c6029411188d890c7247421c88fb087624d4261846705da0bbc178892d10c624dc46b84a8804b494c44c802510ea218c27e84eb123a23ae31082ed05e620ca1f9c93323d2241c2ca83f291af19d41aa8357075a159403a858d126639bc426486388ce0bb417882f3094a129c1f0891d1262241c496843b126a3ffc44888591732245c1b18cf707e2338a42cc4a5126210ec49a8fff112206740b1813b055e2362012c89910c600942338859122a235c47587ff8ffe32ea42cc921085a2164439492190f6129c48648d791ae248421684311289248646b87ff125124564a3842d1255235e7ff88910566245421688d710e5245643d88df118b067473c40259132218c17882f306fe11440128915085a10c42548945128e02947ff88c511bd2456012889910c6114443f87ff125624a446bc19d11ad23161598890804b22644318ce100491ffe21a8924804b0bc444c886310fe0f8423382ed05e60edc925842d11fa251449d83d11ffe22444628941122a0d8c48c926510aa00941c58383174500960cb82f107c224ec1b18919249a231c05b85bd0dee13f40128e052036205c1c281c104fa1ffc8f2822e922b0bb417882f31a46101c60948c585da0bbc93443b785da0bbc4948925124210cc47c8fff24d2224437c819b086623e44938e170fbe1f943d587cf1b3620444a788c5122a3b0c1db48c59122066c4938e170fca366c17682ef249a4994462884b0b7a02dc7b98c90929f0d8c48a924d24ca23144258fd707163c3a43fc87b085a21ca431cf5110c624ac2189147129d218e17682f110c610c443981a30946135c8fe890490c7218c8a3887e92133ffc44881a90946241426b91e919ce495467c82bd1211339e17682f3184521fe43f84a31221218e27e84eb05da0bcc43189290c3220ca431c45106fe0bc417991ff095e3ffc05288910566218a46bcfff11220acc73c88d6985f0bbc17882f31ab210646a24899913230bc218843711f2339c44c864105da0bbc76391ec99cf22646178ce1886a2e56218892488a311445ca838517b930be44c9253185e24c421d891c985f30bc7a88936985f247447582bf0256224244cd253185e226460ad14712692fde7ff889091d70bb460a8bf717e522666178ce1113206a48a38891057e253c37f859e913313f4012875f11320a1c11748999132093c4754ce1985e2f745fb8cbda28e24a25fbc2f317ed30be929846705e630bc6218bdd19762fde60a83f117ed32ee17682ef1252249421988f91ffe22441ab80751c4a212a621cc43187e24a2621c42d128a30fe7ff82bb112130be233891d126a24c4616cfff11220aec7ff88910df23054616892d0262490a616c19505e20bcc05288d9025e) (q (ReplayFast.packedGroup 6 0x841528149110222fc02782430f0e20a475b88ef048a38043f08f88848b06ec46788ef0cee1bac7d883f30c65090e3f38021054a052444088bf009e090c7c488ee84871d0c0de81bb1d6e1e04405847b11ba121c7d89061012607dc2c686a50c16090c1228c3c88f71c541dec487091a248a027c8bf00420a940a48881118e006c41d888d111222d437681931d6e19dc09785bd0eee1c543c3877f0f02076c247847b0f6638243ba880b113622a47e0906d11a6227c2c684b9017a3f0c1de8e8121fe1a7c7e9804f0a0e14b2469c01b03f206ec81581f6918f00840a48881118e2222465c5eb03ed231e010888d11471c2438a8467099d1c5675b878110161bb409781bb24820fcc59842a5917e06f40dd82a50276008438a888d057e217238ac021037a06ec152813b054e19c438a888d115221740c9847b241e0fcc7824289837a06e41444883815e186e0d08f3082d3119c23684831152226c09e816887e71634825402189fe13b47ff861b117e22e43078021118d0a261448274877306f40dc8e5e875f076c2964021837a06ec15b82c11112008442e432d822245ba00dc8830036085441f4297858e06f40dc81bb1966327414b8c848037006c44182131119006e00d81991106236437c88cb065a3c0475383f3113d0cb644188a301720cb4441801b11960ac415985bb117e21741d783b90f6a1eac39d87df101a234c7da8e27098a0e4c44d48d3837206ec2538fbf015e49721d7c36107c222a41b1889b094e02bc2d983ae9197085c45a432d865a220a451c8d9113d0fce3c288110f0e1ecc39c84670b76483477283f30f06379c83485e10726019c189854506ba23d2196c32d1111006e00d88ae852f0a54130c29704be098470648578e06465a424c43b083d210e05c9180904b119c0b5470d83363a1a23ac70d127211d443c470d8e1a21dc234886e8e1b11bc240891e88eb11d4491401f832e441200dc01f104a02bc0de8e450d9a06ec0dc88830da208440c082ad0e1a1bfc00d4825837a391436681bb0372220c368821103020ab438686ff003e209400dc881003520962518d0a803706f472286cd037606e444186d10422060415687050e1a1bfc372885d114622fc246801b111a12347578781101622e48608888865b06f40dd82a5054e060436b832c847f11d4412401b9102220c00f821706fe23c443e894d0036238200fc8831136085c109821511b206f427684fb0376007c2c685b51cce129411f884910ba026c42b8843108216ec1588edc9093212404d886a847f16340de81bb09da13ec2da8e67116a20fc446885d11120ac447d401f8426085446c801f012643bc46584a5047e215c48d88f111c2253405c8f22847f06f447588d3047d23ae46c88ea803f236400f48eb913e20fc446887b11f9007e27d801f06f213b447548fd832e0fca47dc1971dc202cc88f85b7065923e61598f8491d700448eb48df8b1a07da46cc0cf0ba20cb20a9c24102a5143675a90ee803719dc09786ed03263adc8848f050efe1e043ba880b053a143400d81dc91af02bc2d69136848b091446348d389fe13b431048cd88f623ca465c1bd03760082464c4851e0121562d98854918f06f45f48c5a8e2b051c38a48c3851a1872459c111034e0a3409244d589aa3eda453c5d121b522664b9896b086a25ba448ce6520b121fe56e89cb08f62b62431c03b10c521ee44d88b50b2a22fa43ac6db0da21992439c62f0a8521a601d80ed10c7345c17e4859984634c240ac04100ed0b5e3768b8105ad0cfe8708815067e0cdc5b94855815e44da426c5eb176d212e15e89d2908f121c161483380261a2c347919e902b2dc419fc33f068a34723ffcb9719fe05345fa4745832a064c0c8897c8e2b06f40dd8691055918ce24386a28bef119422f86850961177615e82bb13c9176e37b8cbe8a2b14542da45d383323c4227ec47d058513e6381900089e71be478a44eb833a058a26bc4811c3913566ce8722898b16ec88144bd8de21312257c6871ca911460f78f9c87f733ac1fd8d08865f19dc0cd8bce85e71c5403540258a963742009c02500250bc63778aae85db066472541a38b7e0cba0b8c6cf1b1905be057816a804b494c012816f22da0bc40b882ed128d05c6178802502de45b4492817110f6496449d847503450bb6012816f22da0bc4492817110f60bb417992570c662f741f88d0882df009475d816e85e30bb4216843512520bb4216817110e630fc178846f05da10b426187fe85e30bb421684c3004a174c3ff42ed923a05c443a802509fa13ac17882f305da24c425d81a909aa22448b286e50d9a1bfc0c9893508ba24dc30c892d057e12343068d810e890bb60b888750902068e01282ed05e60fba0b8c02505da0bcc7dd81711f96068c496891d126211a41f7c401180a0fd469a41a3804a3f2c7dd82ed05e6068c216840112760f4460084031a69068e0128f0882e300940b881a307de3aec49243f38b76447a1f7c1a3004a13f427582ed05e610c4419894509a618620b8c02509fa13ac17682f302e2247449884d322c63b1c49b861907e50bbe1f78c00804b494c01288a70bba1144279802588a222cc2579253114e10b44939253114e10b4012809308ce0bb4177835700ce01d46cf884a895f0bb4177926908a2494c0b7c8a702de494c0d188a688a3) (ReplayFast.packedGroup 6 0x4c6cc429b8026365a08cc0130231009e00980268533004c2804297a306391214ac6fd1eb10a262e2885684eb184c23f86a084c311848b541858306061212bc2bf119909160ca84d684870e148de41fd88660eea0fdc28722c1076e0429010835f05041f141ad8c5a45c20d1c6f9158505d600981f9003639ca0b4c28104ad05660ca8e6a81b3066406c41538866068a069c19321a500860a9802101a6129445741538042054c37e80d30b5637cc0dd81f70126086c10e815902d205d4235815304360564780888c82eb06b444d4169803623b442786f91dc5054e0d781530486034c010801b059206f40dc81bb03b6029c0b481f707c2163444688b5110e22a42de86f7215607ec25a867f114a05d445c41fb837246120edc0d302a6029c0dd81f70b1a06bc0ac801b111a22d42de827f1db506be10c8152835b034c42a802082eb18942b840c5818a1d6a0b4c013004206ec06980a703ee16cc27f84ed09f613d468c9173093e471a0acc159004206ec10c81bd1cce2224157888c82b3090c157888d0436054e121817502a60ee44434153844606f490a41038dea174a069c85d01a620fc0818fb90041034e01080d302a605640d685b303ea086c121812f032222d444d809b02d22c54377824511720a2444341ad820600840d681bb03ee3d34877415981a605620cfc6ff1e2505d600d81f9043d05a6069801b03760dfc90890ef11bd05660818021003607e40dd821f0b5614340fb4153856a090a081c1bd03760084733810302a6237415a887882a705640a98103037a06ec0108e6711c20ad443e415982ea08640dd801b02b207dc049816920d620fa0b4c175043206ec0fb90ef0042119c1d790f282b31bd400d85bd02d205d41698103004216342d98e87033e056443381511e21067e0b4801b0b7a1634743848510b905d6446810310ba0ac41214153820606f40dd80211cce05d442e82b11111040e0818887037a06ec0108e6702a622220acc8e5043221120a9c1b9190a054c00d81db115e05a425980210d2a0b240de81af03fa07ec0e28159187a067c44686f91d4e1dfc13083bd025e0a641bf85b310721fb465b86290a223742130cea70efe1dd400d81c500420a6c33d82610b660a72130c6f9037a30f40108695035e06ec0fb8cb70126144442e883b221212146e8419f82d212cc10d88b50dea0a5a0acc01b03f607f425982c9052a098437c815902eb086c4464169833606640ca8865043220f20acc6f90de21bd44788fff1291040e0dd801b0772067c477887902b2214c10e893f0b7a1bdc081809303ee163476e41038206242c0de81bb0042399c46e91090916248a0acc19f077223bc43c8103121606f40dd80211cce23740a9801b0372034c04d90ef171e07dc0fe85ab127e05a48c44103837a06e4855892f096e064c0dd80211cce2374097801b0b6607dc04980a910a602dc08187871f0a0b54379827d04ea250a081c02100360b240de81b90e8605d40ac81030549067e1dc81bd03760084733819f025a0fcc1de85b303ee024c0548ea70f0e1ce423a8861107a04d47da8877104621aa23ac12d037a06ec0108e67025e04c442088db1f6a208c46a43bd837a06ec0108e67077a2344097886687e7233c0978864877b0ef4097885c877b06f40dd80211cce218446488ce833f06e400d8153033e07ec642419f877206f40dd80211cce067c43088cf0df2232446885b303ee024c4698b310dfa0ef20cfc3b9033d0ef601084670d760ebe3428474833f008444683af043a067c14e43af911a1be488d885d0966008400d82c903f206f40dc81bb043e3a9c2d5878703ee05d4049810322120a9613d84671e4d097e23787e8848b006c05b82c9037a06e45c78b9104be3cba0a9c1530436054c010801b10ba22bc45a82190b7a1bd441f8e1b0ed238243f3880d1c4e48742ef846711521634342873682a722341218153056221720a9c243115e066c75387870e86054c122829d90ba232444d4245833e00820a9c1bb186e06f464d80210b5607dc049885d025e054a121c1bd037600847338888833f16cc46941698f0a20443c38739003606ec88183f31e1d013e14d83af0539008615280210036013c0cf888d117e2224122821d11a619dc45a858d1dbe22fc010888d0a0e22bc0b4819b1e09067e02782a50042006c0fc821f11ae0084440888d117e222442e871511460ef2027c021111a0a94010801b03f213b427d81bb009e087c2da81f7014e220443d8d02809f013c152821d037622fc4448245113620fc37688f90f02202c0cf81f70b1a49041c48b96833f20fc00d80931dc5013e1528021009e067c4468245117e2224121850789da13ec0dd821d10ba029c0fb91630b69090e010801b03f2087c42e86770dda235c83e88a9107e226c7c284770f0e1df476b419f854a090c0cf447b827a4922121c243048b22fc1598888833f067c121c0211119067e45f804f054a11ec3c0880b0486067c0498507015e029c122848308fe240a122c01b048a23720cfc04f08f61e044058243033e141e43c847f10dd067e23d8781101620941214169803607e442e88af090605a444d819f11ae087a23dcea7115d090e376804f054a006c0dd82430d4616340fb80931e02237443c80a7048b40d442942438cee3c0446e404f854a013c0978888809f))) (q (q (ReplayFast.packedGroup 6 0x30c0e94be38dfa1aea5eec5070e0e1a9c3714bcf8c12074a5ddc5fb1e9d2eb6481863b11c12ea63438b0a974f1b5c35d4ba59a062e5c1c88ce4817f0b3c05f4ab9919e0faa1f1c13f07c5249604683e28a7f2ca429f43bd834a038c1de892480c30d74030812293cb0d045b343279492290c2438994864b0c9419389e488bf051422f49bd937a2ae25d1cfaf13352e7e15180f704650a9e155813f12320a9a5ccc2cf053a009c0c680f704f52e560a289069723120423f89a688f32e3c23c8a52971f2e3c4cb847d13352e3e24090d888f329dc23c89a0970317ec30c4b47871e2d1a563cac717022b325a5c343169510ae215919b05312e0e01d8b828c7318e42a1430d8a3a0c325c0c43515912736256916a92170b340c6487f8dfa17c436b9116866721fc48590df13990186030811106650f5e36783d696e7139473d437d811a05141be4b3585360492598d09918b9045e16782990c76180c08b4b27944e294c5258cd313f12c7e5128de514852c5651284f314852826512827f141128fe51f8a3d085a290a585c6fd0d6d24de29583430f39093649b824d04963082582c63b1dcd1a3e0c3817b02491a2e347868b10712c0646a8df4928314dc304894095eb1bc43738b0a95df1b6c3688668855b1a2c15647078a0e199208dc707023510862fd8f8c86eb0dd43ad43c188420f040c6483b90760cc2573c5fb0c3e139431f48879122221a56ec609039d2b0e809822e956318ec3714aaf8a7e07524f8c57d0d160a6225fc4bf0c720a623eec1990e2a1b143ee43e9919e0fa24f1cb01160a121c4f149ed93e211fc4f6463b8c7618dc14c4a75853606324f2c5df08c7051423149c18df607e400d8659133f2394009497d8b0a1b8a4a7c6590cbe1b8a4a6c8f101f9252e07e8174884301842104949810e03424a3c4011a1a102c5fc46678a0e199a4a2c61f125a1872138c1c11652180c13888ed053117de2fb84aa92871bec35b494183aa16d414e818c925f0604497493f946a10d4516493d82c2057c0c6493b81d2040249bc24d178d24d62038862926706743dd493184520a6248dc91b1a0924be0bd8166925b1ab42fd492b8bf60a623cec5090f3924a608f811d0101249e08f8925823a0632491c7bd0cd6146c28349218b6a063248fc51f24751ad637d82a50d69106614d8dca87b307a42c5424d8492093463b4007883211246d787b7234e001c1ec491d8aea375248dc25517e92466301822e836306c40d98c34922f17a484949158b0a0df2489c69d0b35244663a8c710d3a3152419c2cd10661b8a487c0e3031908de4878249046e2f82487cbed048232b2486cc1918de0904661490b890e11b44e44909828604fc013442188423d6a483c08d06f524166a58ef092070b3c087818c81870694061818c9203470c8ad48ff9eba048a47dc1a91dd90bfe28982fe91f305d4108460980be016c0c6409781f6182404b48f5880e3bda444c08b0319030633b82b90181046e318866c817f18f408d909d2462009c05f8143031920ee444883a88972224225485d91122172478c88915cd23be44490be91db222491f48eb91124462355c8890d55239644491de91c3222483a442b911210aa46fc88920e5237644490e6810322240404601911218022fdc8890bf5236e4448e8c91b322248a048d79112468246ac8892109234e4448e208cdf222433746039112180a468c8891f3d233e4448fa28e9322243a448219112208229fc8890a7d23364448e1085ab222416a48c9911236ea371c8890dc50636444818c910f221c536449f827a127c7a340d383260aec8c880d2918f28ec51c89f7148628647628a40917f13c4274856a916b1d3c457c71720510d5e1ab85350ad122a610281f6914b13a42b448a38a6a0d5a44fc4f10c3d226e0a58f8a911b0e442cb4889964e2cd41278b1e910f29d453f48818a6e15aa43ec46d133d0c7620c831c90f715344d2487780920bca437cab108da2aca435c86b08fe11a457a486b95de11b457448679502183c53f486581723c6a430c613091a1a82315c46b1c2d1076315841c90bb022c08f912e90af376c05248558d0a426a429c6e90b2a3f5a427d00f20a9211661584011809201e37a85e08f6b02dc34f473b833202dc37a85bd0f6a1eac3b5873b0fbe203470d820301be037482e84cb1fae1784025802b072615dc28283490b3a40344034841890a2e9241fc29b024520f628b8620907701845f248398ac6157414c48298dea3ac2413c6cd0dae20cc2f843a187420dec2c286ba904b3cec7cc47e9833a388c0b147c3827a127c0b340cd819a009a3bbc13d093e492238ac19921ed046605580a102311a962fe90331c8d1a8e098819524111a7e0cc8e4e8d1b1a1435b463581be0374026802b00f601ac660809c8aaf120c89d45558aae13642aa444b8a72441a20dc41b0f86112a009c0131ec118ce00992388c5b004c8784629802646d22efc0130d19174e0098634828b004c0a245c98026478a2dac0131e65156e009917c8a5b004c8bf450d8026452a283c0132319140600991a289f7004c2ad4091802602420f3c01303cd135e00985c888eb004c41343f3802641da1f1c0131f8d0ef60098fc8817f004c05f43b9802638e204fc013013d0ebe0098e6083d7004c0f542d58026384a0b6c01302d90a960098dfa853b) (ReplayFast.packedGroup 6 0x6d2182c51b0cb234c44768bdc84c32f2c674859718ad094e35c891b18ee094c5e341b5804207c40fa811d00e6047c03a806f0b92087c1688e691bbe06d4331865b0cc215ec41c8261041e06341be8145075612b42d984aa84c30b441088dcb0c0606044a541b583e201d410f8e691bbe0b44039806f03ea047c2e4811d00420d5491681b50da21bec130821106fe031c2588305174106d61aa88ed0cca146c0da8bdd0d99098608e807500e601bc0fa811f0b9239a41aa81f1043e377c91686fb0cbe1ae442581f11bbe00840fa85b30b62169c1308665036a1b36902904084c3377c36686d10cbe08446638181018e376c4e68261073a1192734ce7f0e420d52477c16102be23ba6e4cdc90b3139962ef8464947f012c2958a3e9cc3264c04d89609b1712344d04c2f985a30ba57cceb714512bde15f8f0095e313846c58af8886f2bdc21b8af08c9f1bc43274e5f816e3c32590cb210fd1393e15286b6965f18ec6c64b2b9dd228b2590c0ab01420a6c724488996422cba056c0871111028e05680a305352c86590823b1655392e38180210c2a185c1d785f09c8728dc2798a8091bf1c0c010883311bd33d66728cf50706340a6e4cdc905f5286e5138a591f3a286a71cc089031938de585868d22a5388650b82b7146d21f6243887c9c2717ac2d189229c23085c0314283850627ca51fce430aa102c604080b08c0318041f2442f885e28fa707ca25050a291a706c5111b9914be29781be99bb258c5128a3b11fa2912215c111097e10ac36d91cd19b909fe506827f14552b9e57386e29c0b069c3858df69bfb10ec5154a4f94a6293c2168a4c9bf706ec615442f9bf629c42178a689bf710cc21c8a649beb026c6ea4df1a45225ca41dc5351075379646a82989bbf17440678210922b021448a463f8dc6112c31f40e781ce1112451c8a31c1d32be657835c846730dc1194cc1998239d26e8d1871bfa41a2664c46d1f7a1a7c3ef81730f9e39f263cc0e910c530ae32e865705aa17ec41e4b098b7a3a4255fcc3704612ace26b83c485bb441416e8abf16112a5e54b8ab295430abc15e8aa08803090465843ef999230ac1208c7885df10041f7840305dd366632f85fb1b31251e4a38ce888b31ce46f343ad87660eb422c891499bf083413d4cad9f5229fa1f3c3e7138d2b061a18c7295372a6c15b8ac09703146c2d585e70bda2e025d5ccb304822fd248dc25119bd1ae648d8c5487570eac28a855b0d712e866568bab1741286e1598a1a9b97199430088389b7731a41c58c749b331a4c4a74d1b8cea1a8a68cc7cf08992f7668d853917b926e62d28d1883d730dc0f5484b90962acc16089b890970aec4254c5997ce3162676d12919d9365e36882109b271ab43538ab097570e3c5d5444d826211320bcc17f02f1360636e86d30cc9357651584f314d132be8f38062986f03cc61b46ff8e0a1bfc30e4bf197e2313c1208cae9ab7072c4394d598a163c640df4bd9a10e13dc5ec4d53953a17fc485c0f701e6242c1164d4ba3ea28e21bdc97d06f535162c08585119a47ba69fcc5d23e62e32691cd2318dd08de62d85ff046d34de00984ac92fb16044be4d358d0e18825d0cba107123482623cbe7188e3162062cb630af217340624d319e42476a695c8d7155d34960d683b917b9348e2cb8d28817f02fc0de90aa9a3f0f1c1e28f9b02f6061c36f45878b0e160c4a745e389ca407a215c5e308552e1601e8b8497f72fec5194d1d8d8e3c12333c6fb0ccd2ac61678ab0976733fc5d9814b1835346e0d6862c9a3316bc5ee4d17977a052c6154d1380c60d52684c29f204208ca277c4ef09ce15aa5c1c03717052e1601a8039170933e609d89d299ef1b54366866499df30645d8814b19f9229627888a497bb1bec5ee4ceb82fa058a43dc87b134532d626b83ca97f7153451a40e189ee03825f3cbfb049e08ec5f34bfb996a09045fd417982f2058a419c70310651a8e23786a299cf123485e486185822182434c3fd10d109d6375827497871a045e145c980421722581c485160514b62ad852c95eb1bbc57a4ce3832a377a139c11304e5338601e8fac973f181c5cf468986a2474a0d7c689035d3356229839709ce0dec00e84e907d514fe0e0853e975f06445d741b5a04645ba03ec1b500f904fe09f919482d30ad40b4470d8b761c321f3c1951f0d03e607c83e699a70adc7344cc3833640e246cc19d22d115ee2bd88d883cf06f40f34cc18792018a4f7c48913dd32fe2708b0313bd32f66e381cb219132ee068818c95f72bec6b54931827e24c265bc19d1cae106242ec08710b9316e1268fce96632cc46374c4398860af462d4cad9aa62ecc1c28d2a9937289c1428a5698b70b044df4c4393de0aec56045dd8bba2aec16089ba987f1b9c7814931804224c41554c3781ee0632617c327148638645124a1d943a299c52d89fd1d8a29a2616c99514920afc5124c23803a050c8264c15932a290c2608a24936326c415d82b5153526c64df82af13612c0e245848f1605304e8998d66980b1af434684aa98031b9c307865097ef2a0416089a0926307a449882a897d3008428686611ca9274e04581ec83fb28b45148a0703fa27d2270c4c31f4213824dbc9b7227913864e7847f0902274a094c32d0222138409444bf897e1b8a5f2cf17207d030e84f81a50c12)) (q (ReplayFast.packedGroup 6 0x407208bc2530a3600844a085ed042e16ac2d185e71c26429c5b98421022e284c444494184a6146c4a0861f133f17fc5ce49238bd6248a4a0c2530a3600844a085a50d5a141c36249419a62094a362c0211a62087c2d286a7133d09065fa8c55048232ca2e7c46b09062bfa2e6cffd1595022e0458d088653173c6ad42718b9a0ca2066c4c30199013e362804e837306e44a041bd837a09c21d0c08507412b4e65e827887831b741e0437594f611bc53f432386ea0c8c56947ff8ffe2eca0c2c5d1019e06125cfc22f045a03dc71f44c1898238e48fb4b95972a395c0558418972b06745908e571e722e46039864b80de009a199c6cf06651926324864b19552dc624292508c97192c3268d7686af0d5c1af49f193e20aaa5b7c22f126208b25adcc3704552d2e7b68422968f3b2c06149c79d3e271a59bcc19049e31ba57ac3411a911c1e3838a56881b1d6c1e385cd06610fde57a840d07ee305a58bc05710292c4e6b986471add2ab65fa83f519f500ce556803300722e32556cbc7006a2e1a3ffcaad0ffd2c3e5e38c6d07fe31da586caf51ac20ffc60d4af5984235941fc8d728c7318e41474ad58dbe0f32569c0c907952b46166822a828b05147324375804e03241ba4305860a31ba566cc51196209045f94acb80422d443144ac98b4a16bc0108bdc8d631ac437f4ac5975a0a3a560c34716c1174e2e98f7a90af215c1164abba012347a556c14f02a22e1a46ec6a70d5a2372555cbab049e08ec5f049ed97221bfa4f1c9e313da12042468b0c9553263404d89f887cb0f9442c46538de2194a383c9a5013625ca382c7050e0d2a9e018803b16b52a960508a9b8156009a54ac0a10156273e0ce883e93870abc4c8463b95320ad44dd46398c7618e24bfc60904da32ea492c18102f6058a366ce2f0dba1b32151d0dd05460d0c1a48b70854734b41a28b7c830b0a8c0c2818c8fa308f45e3462d97fe3bdc5e3453d8b7a1fc2066caf50dd61bd458740c9819203321f3c05b07950c1677b8d28818b1b442a140c381863ffc062825301860c1433081f107ce360c86e8b2d1c52451c425843912490f9e0fa80c504a6030c182851b03e20f9c9139205247a451c02280210a7a0674048453d804212b47158e6487cf07d4062825301860c14330835f0c1607c42c6827d22da48f45968e29152a05ac1f384cf85de251a1f3cad1155a0f9c56a430584a6030c062866106be16cc1828a3901863ffc26743058b66094c061865f0cc2031401089cf060a0cfa267c2530186197c01086b30b66198406281f50a7a0c145b784ce8a7b2cdc5a38b16899f09f4330835f22da05ac60a40c384a6030c30e40918122048a061c0c50fa2094c28d802103ea16cc2d286b30d4e1ab426780c305960864580853d0856270a29ec4cf0c1614f46098d4b15962b34564917712fd14f6215910c8187094c28d9083018a14f42fc84f103ea409c49680c30a9114f612986ad0d6607c428d90831cce1a9c06287d1004207d4316816b099e15bc29e8b6f189244fc67e4549843e083431c40c3843215240618639a2920a3a29ec53d089623947034329865218e24f0c5bd0b7627ea4e7cb3716860d141a18b12939b00a425841af835e08aa2eec5dd0872310a4e3c1a90245270e21790dc875742ac1d58dc09147093c1288c0a909f012c4274029805213aa3e8c8a306bd0b9617282eb1a4d14ae29587d0854706341518abe929727844dd895711fa2752302c6850c0925164a2848d091629624a2c9a70912265a1fdc3fb1a2924968478abb055e2a92485c2af154d241e108821e90972a6c15e82af15511bfe5d18a688d9b044421384bf8d9e12fa0e8d01503a11ae665f89ce8af71a1c47844bf8daa1b6c25f4579845e042c09143ab991a23dc6d841d183a22b745cf853e818b094c06286ff1c890df604d80da836b323483f8db0825b2b0462e40c5804204b419a81b50516047c2b7837d00e20854071806d120624140319247017e2e6404680c486fb04b419a81b5050e0a2c2b7811d0042087c482924704a6146c30e90830b4a1ae2199c6d50db61b7425f41b586660df408f811d025a008414783ab0a3619840da89050b4a2f7459b8b4b16850eae0718021075513062bf89068757331c19a8ddb244a0eac45f83bd921608ba1d5c335120a3604062818d186e2492199c37d043e0b440968021051e15ec14781b504a509867cd87211bbd06d619a8661247a481448292250af104b60da8261050e047c145811d059e00840fa827d075601c4071806d077a240c23a812d066616cc2d284c109562e545d08acd15562b244e182bb1cb50cce569861d185a0ccc2568d148757008410f83ab0b5e169431d825321061ae666f8d9284c306d41678261051601d410f86b904d20834663851b12891ae6145811d04a6146c30f90830c6e09ea1d5c61d04a5098614381b5836a07d41be811d023e0eac03880e300da172413081f50042094c69886b30b4a28e45d08b950c072c6c0c644c195a22b1455684c1138d09861bf85b3185a0a3c51e8405247a2cb491285ff085e09821d5c37d051e06d401081f1043e0b441d5857b8b5e1694692866104a50eae129858d240a2cb47268e291bbe2a5466e437d851a0df20dac1b5051e06d41bec2e10596008412988c30a36169435390830856221c48641b5851a) (ReplayFast.packedGroup 6 0x8742528119042e16ac37e8df304360f945268a3913f229445138a5312ca292c2df80bd08d210e40cc86f909aa0cec83d43e5894a046410b85ab0dfa37cc1678ba9118e0bdc50e42cf8232085c37e8517067e0b3c58d86a9024e23545f4856c874342cc1f241198b8a16ac37e8df3023224940fb80050eb504662e286fd1636046472a88d511923a6a08cc3a1163605840af80a101561714010921b0da606341e6811910751b4e10e88db1da918de45180d287d7012c1f443a18b8a16ac37e8df300421af435d816b0a2e0a941d08535125e0f3219fc16f00421bf42d586bb09f61af48e780210dfa16ac35d84fb094a37cc79386bd0a2e0a9429a84ed0cde0b3c19f88c6859f3f74769821b0b561bf410e818917d20a3c13d82cf033a043c72b8215031a238436a86371e9e395213dc1890436087401086db0dc2171c27680750b8a17042e18013051e043c0ce83eb02be02ac05088ef04f6005c82281ef1c7d0fae0ce810f0b8e07dc73c86de83131bf46f9821b004212940c486e11f7e171c27680750b8a17042e1913500260fac0fb81d9176e326c59343eb843a05840af80ab0142049c10a8a748313180437e8df304360874252819d031213a42af85610a2e2ea458586d507d63b9c087823107aa04821f5c21d1426049c27483d507d6335c71790d68313180437e821b00421bfc152818915621f420c4c6fd0042180436986ff1c9e067427b8f371412062409247d18dfa0084727801305322eec50985ff11111bfe2ac889f18b51b4e30086fd00421af436986bb0a2e17ec286861e8c031bf42f8452f8a2214ba2f2c60112990fd601a8ffb20910fbe1fa840707dd0fd662f83f51789168637e85170d4e16842f2892d1bc90d8e1b187350f563a722bdc3631d3915263748595230d14e629c86f518fd14e653e86ef14fd13d62ad894283bf15dc0ef447588ea3612276c6d1174d11d623a90b51a7911e62a486fe88eb0e3c1c68bc087ef1b8c13588f087d300bc6ec43e7894e05aa0ebd00307ce075a1eac00f002e01da10ac05301a106ae0c8809b02a906965958a0682a728cc1ea8a7c8287050c5c48d1682872fe45cd814d1a1904363648fda81c71bec03a857b1285034e6768c50817f13942748ac281532c4c6b3409f8a72350a038c3f7161901b64528f4e8033027c072809f00e201b400c81a50b9102363e88b1480eb1b4453840199636085400c80751fba027a03ac2190032027c046821d00ea15bc0d584f5117e01c40d280e301ca27b434483e9017e145c41e86570cba424c3718a090d4e1a1474b882f08f202a452640bf95de21644808152811b006404f821d00ea13d427781a5023a030c07180e5011902a660482ef108a251c6bd8bbd113634ea00cc019013e01d403681a5015202fc3358fdf120a45149198125240a044419840bf8152006404f807500da06940928111017e227c7ef8331120902fe00c8c5a815308640548019034a027c09280750356043c49540a98432006404f80a918b60694092810f00ea448c088821d0c3a354c7dc8a3d221a2fc45598bee8153038c04f408d811a063200cc09f00ea00647ae80a9042a01c48b3830f09ce13b4086808d8286274a00cc09f01ca086401081a5042a0874061809f023a01d4038806d01a624140718063031a050c046828f003207dc87691a4811b491c05f88e516c6023420640d3813e01d4010811d04fa038c23a80d2803301d45b1908b003213c44f6410d813e069408e890e813f0694091810b021a027c87e49ed822227b491146218cd648cc3104a09907a1aa4464492b94122a822c3c51f0cbe161c4954abd9f9a03e4212444b88960cc255cd157156703fc4f84aa19bf2448254bd11318b90dd61ba89a494e31b5c35b4a658d6233fa0a9ca6914b628ac4fe8a65147a446c37c815293a7274c0fb47d18fa22fea4f8c87b132913d627a84ed0ad527b60d284751571034e5128995147a034c520497f804227c244fc4e5113d246634290b091cb43545cc46d99b1a1b3c6fb429f853e2d6a369c6d30db110062008c5090df2f9c5e68c5886571ff41088ddf065507f60fe8b148447088c90a409f8042027a32ac8cd0add0eee2a6865483fb0eec27981fc877727fc5388a0f077629723e8c4f319591a5e52285951491022e0c68c37011509566a78c0f04aa319a1f1caab18821f4462a414382860f8a2ebc5d70d2d0a766ee826b23a909ee010829d12fe09ea36ecaa1152d1b1618f8ab2859721bc24182ca8bcf2b4448c454993da362c54044bb8026141c47243ef87e22f22062c6cf01890c1660c83051a520ff46af42cb90de11ac55e40d7832e3f1406b42419c5613aa0bec1bd1609045e0be81170b5a030c1d185b304a6230c0f88b2d1c5217fc0fa816b136e09020bec11702fa086c06182530a92147410982cb03ea1e6480e80410d6616940b584bb203a1acc84180210c3e05b42fe892d16960fbc23c8e2b1b6d0fbe44383ee8a93147416586611a622b248df417d822e094c28d85e70a9217b42d58b811fe21b740be81891686109c2cf88868a93146c80e85a50d4e1ab410f82d1210600840b685490dc5179e12981170cbe1b142d585e7165a2b2e58d85fa8d8b196432f86c4933f2cdc67e49419cca12b2210c68f0421045e08b82530b66267c596411784a6045c10d8fff229e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac4f888950126231450c832f147922565228a49144a290c4b18eeb13e2225448091211b3e09f43704901949223be23f8a3c82072c6c5248a4311de27c40818a25056600644b18e251e462c7c23680b321ae290409e89328207290c52488ef13e2291410989f702061cc4520846d20d62402081ca451486352c2ca8103120308644b148ef890e06547c48e0322e902b658d80ad03d923ae5cf8e6688ef3cb45ae89f485a30b4423b8a76805300a40b545ed8bda38b447548eda242292451c8483148523ae47281f50b5616b401448e583ea05aa470cbfb1449237e58d892921e9237658d85e911bd0436857854d021914ae285852a91a32c6c0ce89209067010441948a381d2228a463d00915a922d60108cb6914b16d477e48a38292218a2e4c19d0b91226e58d8d990c3922261068ecc8013026404a80089107125475d486b99d234444468c568a7b0b2429e485780320cfa064c3970191194e31386528a7f1aa4357853e908b1c0c767483f886a44e241ec38b1b9d03e600c915901f2236a41dc11f0b3d20ce02c834f00ed09b61368adc8c97192c5e3802d16cd154e4f08e9085a30b44435425b8b7a080a12cc25b04b209f47b445298a520cf42a947e985320a9447686ba8b9f09a454e40c999aa1e64006800f17b1022604480c906f1160e19a8efa8a630d1443441bb8b0614c205ec1bb01790b4623e85ce83d70b440f542dd9bde0b723e8c51718550b362878dc8854f0b34153475b8a2e37ea398c49d11051bfe0b98e948dc3019c59040d9812603621ecc37307b11b4e16386e70c4e1b2a361c6ef0dd22b82341cc7313ca319233dc357146e0aec4d344bb8df612ec3334289822e0a22325c02f00722d822f2c5e518e6142462e45e58a16144c69645cb95e21ae22d0c12b043d162e7198c630b1502160428021007e173414d893c865712c42568397035f376c42b80a5035d017e0e08b291ffa016c02f893c83af14fc0eb405d8ffa377c02e832a8343172c0d045638032087a112c67b044a3d92228c51b0b422372120c021152908a600c91ca831b141469c41758032045c043819d1ea63f9c0ba83350292008472b808303163fd4055883f00de3184486802701d22aac62e8935178d062e0ce802109d63ce45c88e2a81070674010816702d638ac0418137007e192a0c3c021033a2e520bac1750cc20f6c010819d02ea1984092812700e6028414d4175804205d454a824102eb05d40ce8f531cfe061c010819d00e62cd457790650032087c0f18210830f0064010807300de16d40ce811d205a06320bac0190d1e0a340ba80cf043d05d60ce818103163b543a48019004201cc0438f530d1e0a340ba8027030e0d448b786630aba158c068820f119a177c2f24175818e087a043c19d00320084166813b1ea6021c114812311d604943a4865b08a21a0c2b1868b0aba01cc466893102ea009c064885d21a2308a341c019033a04ec16688db007e39e2228c0210aca20cc2e285c71b8a03421e1c0730ad5021e0ce8087024a08a60ce80211cf2395c055829a810f08a400c819d0d060474475808702763e0c0b38d9523aa39142544229833a1a0c09d82cd0e9200841e182291cf2395c54d43c3833a04ec0b183c319ee11421e1c19d02763bf434180191ea608bc1ea8167003a047447580871f060f0c47b91ff09510f0e16682a103c2253c10a81f387860d52043c13b059a008437d86871e56058c04381f30d6e3e444a7850104291aae4c58f0112f511de3558a8108ee294a355c46b10d51a0e0ce8021152a39e20fec42f03f919be0ce80211f0623440518e788443088473845fb86e20292298c2090a6116fe8228c5a8ad3075427882328ac3030c00c81171d95156e7198c631a5512fe25f842289f7147c82744f580320d448ac44d580ae41421a0c50b20aa0d0445a43e58a1622d485143cd87320c2203bc01900ed0e862d680c286ef40a47208dd6813b01e46d0873110063f8c04e82b923c10d5e16082bd132509ee6d890aa803f484c00f41a18d063bba0c4cea31c3505ee50b84f3143d046606486c2814f094c053851f031102f61dc90e2814f094c1f3851f0f3201041204045808a02ac12980a10042029c3308418814f02f408c8045014e094c8168517004247bc2b790cf1cb209ec1ab80ab004205ec0b3806f0b6905ee053817b03420cfe0f789068373008427a4183841606e2022c0450a2e094a032c019022d011602282530cc20f6a022c16b08ce060c0bc8925093e0f9c08c80bd004212942b48e59219e01b429985350d560cfc02280650b6a13aa19fd143003215148f78569114a14cc1d08cb506ee2edc4c48ae315da418c5754183830633aa08cc51903123f7408c87e884f71abc35485fb1bc9046628c802102321bec33091551fd63fbc0c4855b211a045c35b4119817a15bc7ee8519031204648468116823314640c4811903ed062605780ab0f3104667ee81ef048102f601086fd0b56046405e84fb0d7639540c48ff51fba09020c4c021023202f427d85650ac2062479b8e548313086c2d586fd0042062413d8ab1051d0cee58d8bba859f1bcc32841198b561bf401080af094e45547df8d0b1e4e1aec28b866f054a07dc29a821720120f3419f40bd9fde04642d586fd0baa1a5405e8bff1a5e0b3c71b8d210aea317401c852e817b) (q (ReplayFast.packedGroup 6 0x2d3c1c880231692102c3828818804700440a68b4f0a1e18e408c8b3f0bfa2c6425c84b500462d3403e8b3b168a101c1a18693167a32e480b845307be0c7c567407d9632004401b833900f9008e0088023080e2d12011c6390a2e046459f8b19002205345a783910a1e17f425c84b50d262cf465c901708a6008c07a83df15d20dcc19982990a6a10a20a6c63902322cfc2fe8011163212dc259814d05fe406459e8641070a0dac5a287a5080e1c220a6c243169a18e428d8119167e2c64008803705ea12d4259838f1692102c0a6836d09221f6c3c982f9066a11447f8424382322cfc00882f5163212d4259850904860e3c5a4840b029a43ac75e42438022142431c8b1905fe2cf4121834316890bfe1ce857f210e007465c41199632004401b863907fa46ac38d879310262d3c28d81190d660bfc1c28b3d244e17ac5a682fd1689046600883fd23561ee43ec82f5163212d4259838f235a2d22008c63900220cd459c81191fbe2d1458883491699046631c8b390a3e004419a8b1902320c2431c831906fe0e5c58e8b49169e05341b6856f0baa0c921b6c4b5096e12cc3208b450806124422187c90fad0c9631c851f096a12cc192849109260fe41b643258c72147c3ea87db0f6e2014192859b06db2cfc34a8ff08633147c1e6411980220cd459c8b1902322c7459e8b4f1fc22d245a284030631046658c8b3d02322c92192c3f92355046625c836d0f4e1d542a041159b7a3fda008cb190c722ce458e811500222d240a68119239e2c645a4814d023218e425c84b5064a0e2426889d687132c645a4814d0c7212d425b829709a2279a192c14d0c72147c25c84b7096627444ec887913d20e241c98b3d169e15fc1998f6a823318e428f84b9096a12dc25981190606128c4ec887913d627a41b883251ecd128e5a486390a3e12e425b916d1d6a3fc459f83f913aa0a5c4ed4119897212d425989c5139641b44e4401180220dfc1cb83a3167a2d3c1b587a70eaa150459240118c72147c58e8da7239e003c0088b4523662cfc2fe80c91a82409459e86c50232476448f41198c7212e425984b115ca1acc1c58b4e822b18e458e816b022a369c0078041168a46cc59f91dd2049045631c851f097212d425b84b3236e0e5c24e84a3060624e457e8b072376046408a86c4862f136418b87c685fb0d0c28482fc8e5f1e8c1b4457d8afa190a099c4b9096e04ca000c4b9096e12cc19b84410f8e1f2c38987930001195607285cc85ff0bfc592431980f612e425a838923521cba03ec65500f9000600083188e5f12d4259838923591c263e584428e0b1e4c0a691c08d270e141b587a120090e3e58c8b49071e2ce232acdd31ff118e65998b5304a22c922d0c03700fb143c821404f8b7a02dc2c78593096641ac34f8e2700561f7c70487751c36096c3998fe500963f4c397807d009d14861ed84c1815622d224cc073083110360958e2d0e12087a1c1c22b200e08b218ac1ef19f2058a12ac82f09822e820c5cea1225503e61c187d317ad01de25280771d8e03e4129413989d604e40c540f982ea187203bc947126a03e4499819d00323aec4a681f700ee079476385a080ef00640ce89331d7625340fb89471cf2047424c84a5015a085c10480770caa22fc3494077803206744998ebb129a01dc0fb8947023a39e405682050412084c10b849922c60014492800b126a1294010889b0a421c1456286390d9e3234717840d10b22d8c12a4077928e24d403b80f98bda030a03bd1ff033a24cc4a3811d00323aec4a68e7922b201dc029889503ee12648b18005118e2af407c8935094a187442c8ec704ab15bc8ab8255176e0c52463c6bf118d253601f815f1129251e499894720a20f6a4a3c021001624f600a8418926b24cc8b18f5c926738ac0ce824102c524c63678e44925b045c2d98b46925700fc09349298a7a0d6a493c6e91db1211e4cd8a691456211c5374451804211423f4c6610add150e79385430fd103e658d80f884db2c6c13647e996361fa2490cb1b124d08ce58d82328ad32c6c2b4408596360212228cb1b08a1243e58d8928897f2c6c25f455b9636156a0c1cb1b0305038e58d80e287ef2c6c1fb444b9636112a480cb1b15cd0a7e58d829e8b0f2c6c2c348f196362d6a477cb1b179d195658d865481172c6c045418596360612260cb1b098102c658d80b091b72c6c58048d5963626e2215cb1b085518fe58d863e8fa32c6c3e848d396362afa3adcb1b0eb50dee58d837a919f2c6c6a248cd963625f2464cb1b155d231658d894e8c132c6c304485d9636217244bcb1b11e1020658d8080912b2c6c46d47bb96361eea449cb1b11a9212658d88d290432c6c467474996361d22371cb1b10411a8658d88cc85ab2c6c16a46439636232230dcb1b0dc50836106912c8baf0164828453d86ba413a197d1470959040e5218a49148a0cbc44a89630332040c50c88ef1126385a081c5d7148622544b18199065e291c52480cd0206024c29e8849147914f65238a430fc2202c3f38677148a12cc29e861b056e38c230dc46708da186c520453d8cee2914321853d042627da2ebc89512c60cbc5238a451492290c06684b313e20c9c7c487df0fc2202c4498a19058a19dc15c8fd10d42190c2eb4893912e224c109829113ed225610c832f803228945238a491486) (ReplayFast.packedGroup 6 0x29fc23f8f008563004454382d3057e48dc33789a4802329fc37c821d12e6066420484cb05861f7c3f2827d1c12366c0088a611f6a379c049806707ce26941588a231c4638fc79a81d910ca280a008c5a90dfa37ac1ff85a90dfa37ac2e288b90562288c34384af11260f6400844099e0229fa1ffc04513490a2609886f9043a25cc0cc82bf051239445d7840914d9095e53f825715ee2a1a12bc5a909361a145f14193843628d20abc56715062a1c51a89a5057e064c376801912e63adc5ae87870f02295c3a1877d10163aec24a846714da29ec785815707fe095a24ac49520da1e0c5304567950e28d44d28eeb14fd157e7cb821d01a22ea229dcec7043614ec52b8a53149a10ec5138c9b09e50b465298a5905a2121c83c899683cb07942c5453b8ace107428f855f0a76049a2b3cfeb024d157e7f791cf0cd50c060b583008a7720cc8df450f8b2a249a284ccd7080e2fb2272c0e511be136c5f6824f01ca237c66684db8492091c5fa44418a12110226cc2911c4d13460fb83891cd9001600281f689932c0c4f786b8897320bc7f68ba0896f3cfc4db44b580320f5425a865b0cc2237466344b58abe156446589170eb6316a259c6b70961128e2f4801089272e145c18c5c892300644c5403180622d5c5b2802b1715118e27284f10c5e188222ec0190036472a1d2c51f0bfe032a180c7ff132d0aa60a8899685131bb441588f284171a5c51c4209825e3dfa078c0630a760f2a045c08b17ea31541248ccc8117120c145845d0082008408f806f011603c40438083114a0e941c18cc681e31174037804100420064045890f004e3fcc08f811d0906451c1a78fdd0162076c18083a501e221fc8a8846314c903c67ff811f228e0a2c3208019066a008410f82090922082c4108cf119fa33ec6598aad01e108260108cff08f206b437d84ed0a85022e241845d0412047c08e828b00323f743818289092601bc00c8021022e0e242f891510946252404582a90dbd128e21490ec8927045c422420988ba120c7ff811f05160d3c00c8fdd0042087c1c4820503c2081c10488f110e6161c663449180de047c0e7820b124210a42b4448384a6147c84183e288bb3f7c1294451845e331a1b9cfdd06e510763358fdd024d08e65fa8beb049208e461e4103834e1d7c7ff845100421074081845d125624f222ec45d20a2107222ec41d08ba0904081445d8ebe37fc241441d834e1d7c7ff83db08a2040e0938019034e3ffc702856f02060e3c44a803f19de21ec6b441039c0a1d7c7ff914f083a11742b781031a1d120e7ff90d688bb069c3af8fff08a110760d38eed1ffe38143af914f21ae084c2b78019020611746c381f5177e290c5228483130e25544bb8487032a16f420e4483a40647ec0a889a888bb006422e898515b62b7c8fd8a8c88bb00645218a4512c647ec8bb869b151d114677690d68833049c01083db007e1062221cbf5188e24341a1840086330c643b3820088830d0c2f98f6305f910de10981ed071110a603780731211107637a85d909910ee688d8745137d04de6678cd681eb00841dc813681c303d42b3861501c1102e78587ad20d10ff601e8aa6807700ec01c909687f3117483c81da87ef2dec57a8d6e87eb44c4540848914d10fce06684cc87bf3e6c55d41e583ca087a1e6cb8717fe0e4460f43b78ed60bfa1d7c657119a0042018c037006200f45aa439d8d521abc30d4289843a0a22094c43520b9046e0d38111051a37a4094811a871f05dc1db408181020e2608b81f6870b069c087905a86f7364440342cb8dba212c165846b0906242a1adc35b0a3e24a21b9cfdf0cd50db65638437086610fc579436b871a31c21b4c02f22150d1603d83f51fee136c3b04339991a1a920b3c13b13260ad450b413b8576270a09bc4d70429044e28b88930ad503462ff813b045a08c40898137002e00740ce890302ce1abc3549047033a04941fb820f043e1714068413b82763cac0f784ea8343367482e4023804605e635988e4819700841d7401b83f2006c1dc4023810e008c06583da817b02f40fb413380422c82065c4c10047198432c86fb1be6008400c817901560284057802303de0a6c1bd91cb0342270400986a9019604ca0bcc19d003219640bc833923961b8c05681f68673196437d80210c2a185c1dc861b0d5205aa000c0010da50cde0008570866700046d9432580023f4a18cc0010e8d0c5e000871c8613000436542ff800220b217cc0010fe1090e00087ec829b01046d34133925e234203ec60903a9010e0008109058e1f8c3ef87c50e3a42e420e402383ea392a008c51715960a62000cb45164a00045888b1d0086101c1a28022800300045a68b1d0086101c01d84b709660d0c67982fc80030004008803f09e9010e59c8b1d002218e425b84b31fea147c0218b49080601f419a84410f8e1e647f98c251b5e0dfc5a78369167900060008b3a804712dc2598cf319c1000658e8b45004612e425b84b3066e101c22083170001008e0118b3881eb03d408c802107e503d68f585e301e9046622886a70c8503d61f98517232615f414c4023804601f631c851f209e0042011c011008618e428f833500fa0d4c5a680231ff101f600880430c72147c588813300473fcc6d38c250f362d3c1bf872f1679004658e8b19002200dc25a84b3029a))) (q (ReplayFast.packedGroup 6 0x43c4d1807714fa036453c801912e2046c5198153150a19d40ad8011057a1c520adc153150a046c51980d914f2043c4d1807714fa29ac0ad818704fa184c619415b821e268c0438a2100ee29f45358a450872334a0a9c11b1466036453c801912e2043c4d1807714fa0664535821f008a3e44510815300221bec011915514aa13f4263827d233a29ca0a9c10f1346046c0ce8e5714d601dc53e80d914f211a421d815304fa106208dc10f056a268a06cc10f1346036415a8a3281b300644b8810f134601dc53e8199033a1f0c542813d2492127452a82b10fca366c0b180930dd629ac23f80211e1e280483f8e570156288414d82b30c06386406c827d00ce3922087ca6b003225c40c8815b00220964510810f14fa12043f787e11c020912087c15b0256046c13e90a1021e394a08dc15b002204ac51986f3029209644d98a21023629cc3128a6b086200644b8819105b220743c38a850efa476411f8a7884b3046c539815b002218945358431003225c40c8861104b204ac51982bb050a40f212cc15b002229ac30880ff023629cc218801912e206440a48a7d0a7212043f78c2705ba1f8c3f08a3305021f044058a1108260b8c1e783d1150a29e443081470d22118405286c709620d841b88f7914bd056e535811b14e6451c53e842d09023ffc13a411b8236451c08d8011091e129400c89710322046c0958a3304b22a14535848d0c1a125453c82bf214a1e1c3a1815b0136220c52a44a581fe29aa24ac2bf0cea30fc247c27d11f509667a8811b803225c40c88a6b14fa120412c8a850236123c00885390fde184461387e31466206c38081a705c637dc508827d2129123e00c8971032229ac53e848104b22a1408d88b314d6120413aca330576394208dca7d022229ac00c8971004210e421d8a45002237a408d852d0df618c41968a5f1466186c18980b90df216dc83d425994fa1bac5358481022200644b88191058209640089225065a0f3c189848f087229146f48a5f017241ec7c486c70fc2202c13a448f99c61efc673425994d6184c07f82c1090200644b881910fba1fbc87b843b05021f8c3f086731ebe28443b68e010c7a09646fa815a891724c47bd447d8b761bd47bc447b82c22532238ce7f0ab511ae29b821f040a13421bec2c106f910d627084c90b9510260c8809b0a1d0fd620483f5094a119c21a8a6908d611ec533443588120fd4252846708fa11c423d8a7687eb102403b83f488130dfc20489451336123c537440988121254245843514d1125620489a1086b119c269440986fe2e3a1ffceb71ede3ae21ecca6315f226621bec6eb0dfe3c32040c1e301010dd603b8a3081b302cc06c892486d30e1c8d342dd886a3e9472e883e85730cd458b872112090ad600c8fff07c6094c068861c853f006408b8102851321ac5cd413589d204d2104c2b5041109b62d5892c81cb039446f417f82fe09b212bc5650969095601e83688417147c86141bb8bd206ea0bbc18102ed066e16982dc832706646644085873e02120bbc177053d055e25a8e62826b13dc2ff8b0482431ffc12a899681b729141058963132a28e4361921113ed004606d8a87002229fc03b89a50582187454f8d0481b700447a88a7e809f347488f4011809e130c00889e3150e269406d8a23024204d45418157043225ca0abc677025e0ae47529081012616347a58dbe826b086c090c01107b1036e02784c30022278c54389a50242036c51a81570512095c53d40db81b6280c02784c30022278c45d88b7043225cc26c821b1505048652b80db0022013c0908973043a08640ab412194060044543804f1cbe269206dc011009e084c10b81568023013c4d284c3002214e409a801912e6064c51a819b1e6a41fc0bb817f14f60dd490e82c30fca09f46cd80db14ae0df4033812081b7130c0088019032628d409a804f033641fc1ba82c3134a14e453d921d0fca366c13e8f3502fe05dc4b985b302420784033904b01b5066e0c980110ac5064e00c8973026a1a1c0088a83009e269445d88b70426280c420829114ae389c23390f2826b013c4d2819514da12045118011150600644b98e270fc2380470e4011843628d402789a514da120400882bb1c31004610d84c30022221c13e8a131b823df40da8dc68023086c51a804f134a29b42408d330fca366c00840ef8852388a008c21b146a08744b9804f0986085c50180110e0e3c3a027c149117622dc0cd8a870dd6064c54183ff0432084c4b98a0303320b2405b85bd0aae295c3988a7b08da3ef4835869f1bc63d243ef8291005614140278e090f9e288c70d825b026a431403c809d00960c5c077871887ff066c1ecca87146a0af4780847f14d9064e10e89730332066c543819314ae0ac43f28d9b043628d41ec88b9042e280c370872283370ffc0ce819b0f8629ea0cdc19b07cf129c0b7419b9f22288c09a867f0986085c1098a35033614e452b83e72416482479d8a6087ff00640ce804514060ffc10f86fd0bda38f4900855f14ae29ec5118ec51bd629821ffca0312e6066445d88b704361c045418e3d2402295c53d862b0c460a4451143e788fa29b21ecc27d0326295c10d8a3509fa29b2158c6eb21f1064e261821b146a16b40578a6d0326119c23f83b3014e2a1a0c9c19305620f6454341938022064a1eccec714da) (q (ReplayFast.packedGroup 6 0xd4c09341e58cd6147c719838f024e01040a6831103ca126c48f846483cb0cfc631866b0a3e049c3fb91b9030e01041889147003200842568fff035a118c0f28298867f0dcc093433b99b6334419e8cd682fb072c0be432f86fe139217cc62705f10c3e1a4837f23e203240018d5e861b2e3463a839318e10c060968c6e85bb35340318c9685b3183423942cf8566290a165ca53231e289a159c54d00210ac62828db50a5d0ab62828c7484ef01b4129427584d21642136c5650451074613482df05c2074212cd1b9074a0f7212bc24f0115092e1348fd884070edc101424798ba2ffc1278ce4848b344c26a423f9d3a1ec471342398c3e3cdc2fe84be846f229c04f42319fe218642fc842683c7078c47c42118bb628c20abc3f5224101b600c80fd0a2e01b40ab81270d1e0e3c01f84d5112a245c0d3833f0bde0cec01085590fa1055e03680fd0a2e055c29a856d024e14d427a82570785055e03680fd0a2e049c10881571101084607e8211190230d41248bd2842303f409381c100da006407e85171fba245c6e282310422095c321800f075a07c47ff8421043d084607e806d0a2e245c11880191b8a3f740108f1f0ade174c763821084631a3c1e542118a2e15b429988490bd6175478f83ad06f221341b68bb118de354448e8d6a837b322464183f1190d01b601080fd0a2e049c037835300da15742b2865d0cae061c007821108e2427c4448277037a235c1d782d50752177c197421181fa049c036818706a20e3c34780191ffe195c2b2855d0042145c10f8f9b046208dc3ad8210846f03f428b81bb003617fc15689b7047108c630a801b05a9083e167881f206d03f6330806d8a2e01b444f861f1e6e13fc07e417f8b7605fa01dc03b1789073e645806a830716f40bfc6ef0bc105ae010850d0c85058e3458e3282b712147c9415388663eca0a8c31f06e23d9a09ec6c10d8e1782091c21f1d9a4454300411798aa2db46428d01005e012c29540c7936e022a061c01904da094c30e8117018601940638fe122d9045e76380c6821b0b7c109817f0245031e129851b021a031c00c8117061e030a086c10d018e1582089c95112de121c4ba410d818e036400c827d0b1a01940ad810d1486258c0a98a3b033216ec109881714490436089810d07420e9c1d183f70b6605ac23c410d8626019406380190b1a03640ad813d0b1a006406380d9062616cc1d083a7074604340b587ff134e25443748dd0821b056c2d385b300ca0e840a8801912ce29740cc80c701b21474010827d021a07c4008805d04a6141c48f8e2e82a30e841d3839907460dfc0a8415b80ca0e841d383990746031c1bf8019076a0f240a98151818e044c06c8019043e02c40a8854d051a00420a8cbb518e635bc5be8d551b4a05441a2415381b21634521896313ee16cc2de8a491e9211b410f83270e62290209eca4312c628ec37a8dd0824335bc1fb90291a91046602c844a818f17b40fa81f1043616b42d58019022e031c08e811f061a04641808121246a23dc4db41198b5a17b42d584b0822717ac00c81170fd2094a085c6311ed503f62f784a281e31bec078910f222218bc08c866881e3453c010821f0b4a16bc33386a7097503860118252818f17ac2d585ad0bda086c13e8ec7185e3b2c15140b196da34041a48cfc8143042c07e405b839e016c078408980c61c843fe8ad31b81003e0078089014204ac00c80771c8a0394368868f067d028601f80190a6e01dc0d4909f01610226007812b0032087c04481e3018e451c72286d108d60842044c0a10112003c010807303522cd2050c08906a2003c0958019043e3e6c0708feb00ce09f441d91470dca47bc1bc8bb7149625944218a268113003c8a3856e801f0384044800f1fd6006405082b5021d0286089851709ce022401f800f1fd6006410f84f51f36043c6dc8cf5014200640448045007e15bc043819d112a253409e82cb20dd044e044803f003207bc10f811309aa0f5484988f88227006410f80a1811200647f5800f021e028401f81ef004201bc260819d0b6a24840c1820f0226233c41a4113952e30441278cf4821f17342728a968113003c00c8feb01c22edc41781130112007490d810f23de0de47cd8153043e0b8415a88db0965054e7f5800f01c22edc41781130112007408791ef06f23e6c00c83d500421264258914f043d043e00c80e11fd6003c5db882f022602241ea801d2436043c45386a10c86316a087c82f043e08a40108499021d044e00c83510d1213bc2b78dc5210e4892070c019022e3fac06180e08113003c00c8feb176e20bc04484ef0ade37141bc8f9b043e08a415a810fa29e12c2044c10f1fd6003c4178bb709ee419c69f8021011208da087cfeb001e34fc5db80190042044c41c88cf0b0a1604087864304962ee2089c00f1fd600648f7882f176e419c69f80210112043c12483cc811301cc0448920821f045c5c9400f821e094c00784f500da0cb4527410f84a601b4637866119ae091c67e400f801e00fc4e68300801f01cc087856f117e003c37d824d02261a1c0a940e18ade13bc28a910f01c21bec317866882a708c41f1410f821e15bc8c288bf001e054c5f68bc70fd208bc38f41538ade461445f800f02a61fa42284153989a046e1278ccc821f15bc73f88810516145c62d40d994d6) (ReplayFast.packedGroup 6 0x28e8148d7d18ca018c61a40618a8a0184051814d0d05028e051824710662d9c087c34918dd028e19a854505ea332c2eb90a880c32f1c2a28061048e0594241406198de01845b3803703de30e42bb8055043a00842ea82f5224e0b34203837f021e0dac17e814902c2057c3cb87490e7a24ec552406198de019c3258055026e175408b8c351c220ddc632403780aa31d428580550baa35ac03080c7042e00cc01a8b7f06923bd41a080370e9d018602a8d6b031e2dfc1a48123048e15141eb85d500c200442aa87030cca09643fa81ef0a3e3094662875d1952340c0e68d5680c301542a283d71ad6091c8a880210c82191c6bc851f1fea3d5c03086e304161b34443406180aa091c7fa8d711eae147c10e80211fe201841fc86b1014644aa0c7c0551ad6048c123854507ae20cc7bd81650022191c6bc8ff51eae22420b2c05504b20f8a091c50b00aa17546b583430246059464b412380a20bd42a28123042e0912091c0550baa048c5bf416597ca35f2091ce110682353208bc349147d015e02b80c70a821d3c38b85110066085c2ea8b61183a0d046be8c0d00c62f4a02bc24f04ee031c2a0874f0e2e144410b85d500ae018c6808d7d1909015e01985d519e234041a08b6c80a309dc17a8033018e0144151888c80a309dc019821700aa35d45bf834700a2018c4278c9680a3031c28980550baa4124446874f1aea22bc6a64037a45e0b72019c277006e086c0a28117029a31bc5e3805518ea04dc10b821d0baa031c01981ad18ca15443fa87fb0ff21c4c3ab8795100616841238051186a08347ec8ed100ae048c8dc827516e631da028c05518ea1754063831d00a2071c63681651b76032418641659b9e373478e4033828a045c0a68033042e01542ea883300c6091c69f922b186905366378301067a063a08bc055028a04dc01982170baa053460f8d6b1dea1d3c38b811706860cf412388331a99045e1f28116829b053402a8145026e00dc08e811f0066085c2ea80c706fe0e4412388331dea1d3c38b81ad02ca15420d6c5231da2238a0b2c33511fd053602a8145006e086c01982170baa031c0fb814d17ea047c77a8dd50ea215cc401831506ae166a0a6c145006e00cc10b85d507c6093c4cf824b0116321449b8246828b31cc60e824f1a0104de28582ac806f00dc09b81450676085c01b8137066a01541eb82470f7a087458b8ec700aa0f5c033821d043600446c68df1223a1bc40cc843f099a1f946cd80df016e0a0c4fa41459066091a09bc03705ea04dc01b8055066a0bd448290b70be21c2c8dc83d7042e018c6c68a12806f085c02a85d5018e00dc0a682f518fa47cc1c891f9207e1d3c38b8144829b00dc123837f00aa0f5c3de8011029a192201bc217018e01542ea8165006e06b42cb8c75059a13743ce41ad8b2e31ca0b2c0550baa091c29d816518e635d46ea85410aea1d446aa8803072e35bc489808a82cb059428580351dea1d443a788030e2e35f42a884dd0a4616647688c9682cb31d4282816510021c5c814818f906631920b2cc750b36373c63483971221051681481179afa0b7207bc53f1da103d600c83d4818f2e345c3824f172d02f604d8f40814b0b2418c4091a0d2314c04c85931a7101c67548de680c30fd4168405b80422cba02acec70bd617b42d180c30042248c2d685ab086a12c40088cd91ace19346b74041846a2fb4127823d1875005e0b38116802b0f8c00c8f53002a147c2ff8017153a354c7f38579003a03d469a88c4802f00542ff8f530032008409281270d1e015402082331e0e3ffc0b181eb043d005620e8f53001609f4061828d1bb601c400a81811daa3f7467b917b002e059404380af0705005e146827d001645b44234015801645b401083bd11e213c427480870d6a211a005c00b03ca0a2c00a8087045a13a40ce88f11b86249200ac017001600540f2828b00b606b4116822f01ee3cd4114405ba28e0794005828b0655005e0f2800b002a030c12c400b83ca00840058cc70cb2197c28f839d15963c84902829880273e6c02d400b802a21d4009801503ca0a34010851f002e0e5c8a3800b1b5205d4030891f240a12b40528e65018e38aa030c1ad08b9002e00b851f1fea079400a80c30016003418180411c5601840d68e470179018636b81e505161b444649147002a030c90b9205218e0cc42178d4716f1005e28f8ff500261b4400a91cf029a369c0ba8e2b001a005c72284b0802f00640d68e470036438c1c4401380421b4400b86db09f21b5c2e0851f08563b1c2e185c5002a004c8df90e51b4d004e181839703ca0084009891f0a3e0054030806f023e05144528d3680c300840308e2b033a250200bc1e5002a030c00b851f07b9005e2e280150196431c0f2828d228e0a2c2e3827d03f9005628c8015122e07947ee8ed50cc60a2c14680c30032008435080910bce225c00b82a1104e4664483409183ca03f4663401583ca198c28c865b1fba0a2c01085650aba024435082d50bbe063c00a81d50452007400681e2831f391401084a90606273c256409183ca3f7471586631c8a03f4048800d0606063c4538cc703ca0a2c6ed8383010e17da0c7c26d03c9024628c831103ca3f740108519069a3b541e385b70aca198c7228545051a09f42338dc3037602440c780d91bc608420f2c1e5067e)))) (q (q (ReplayFast.packedGroup 6 0x18e02a812b0352158c0f88f8f0302365c2cf405d9c9a388c03e405b81e6030c03281270186394c01b403d80ca00f40d4805b04de030c092405b818601740b8805a80bb06a401e405b8b3e00f60bc80bb00aa030c28d806d0bfe16cc0f890571c66318c46b8bfd04da00f413c80c500ba158a01ec1cb0ac500de02a80c30206158c02d817900da030c01b8c630a42040c05d85b303e2108415c803c80b700dc0bc806d017616c42d380c3230a04d40318089065209b201bc0c3020602ec2d985b10b4e0154387803700b6083408b8062806f030c2908103017616cc0f880670462335c02a8563223a0a6c1308199019a0fcc14980370fd508c686b80bb0b6605e42d88111046107d62a690ac83470bb482e40bb817605e60618c5a817701940fa8ecb00ca068c0bc86b305421ab435380bb0a36169414c42a1818e304c67e82a91acd0a6614c90d6834702ec02a901c8177019476580c303ea0f6c02a824700da030c63182a103ea146c258843518e212e46b380bb1add05ce41b81731f25004e3908012822b006c2b1407b81b20b6c78087870f0a1ce43d98811022a01ec0a6847f03590456531847f14b501ee78083f508ce019c7da8e9d098a024c015807b11b2269a03dc07b08da04541b4407181b201c40fe89a11332264c0d18eaa80e30c4451b814d14c601c47574311862207ac5148a310172121c34f43119d5e3bac3c38a5d08b2058216ac21f0b9e0f8a091c1970245095627682d480770ff412a803a82fb08ec5ed402180422e4208bc02102f9006600c81168473008411c40ef804203ba0b1c02102c5044e00c811281e3006407840818032020209ac02102690ae600c82b881b7006406d430f80320ee2186c019086d0c0e010842881a30064068430180422a9216ec01907110b56010854285a3008446842cd80321aaa10ac01904290ac60108322855b008422f42a58032252a150c02111a90a7e00c8e60853700646f84299804210aa141c021173109d600c874484db00843194259804218a20edc01903b5094600c914c8497008429642458042143211ec0210a0d08d60108500846700644a9422d8042135a10fc01916a105b6010816c843b0084152421b80420a6a013c021004d086600c896a842f00644ad421180322592101c01912b907f600c895083d700644b041e58032257a0f1c01912cd077600c898083a700644bc41cd8032258a0e3c019130506ee00c8956835b00644b4418f803225ea0b2c0191131058600c896e82bf00644c2414d803225d2091c01912b1048600c8954821f00644b640ed80da19b2031c01900c503262ba878d0f2236bc401836f1646111c7a240bb8686165a058c285002102a61d489150765028e2ff8219050e2a741ea8578810b3cdc30e8e4703d9018e02a821f00c3030c14f405f89f6091a02bc3cd081e2ee2029c36107fd014610381e111a500f65218a25064e30b478040398b7e2e7201bc78907b100d61778a4c8067435c182400384ee051410b806100721514019803700062d8402f8c18800700e40638037007a0e4c1bf85d500aa04dc030805120921d44401883d0e9e1c5c3a6875d048e00d401980530a5e018c7f181dd058a19dc02b8b7516f603245bb82eb01da1c4405d8003066a35f42a885550a4a149c373820280af015c1a48335007200f40308051048e0dfc8e78d6c80af018401c854500ae00da031c061007215140518033006e2da4651805f8692015a029c039018e00dc1c9806100a2015409b80a320921d3c38b82470066175426e85770aa22da46528335061d00f60308039018e015409b80a320921d3c38b8751100600cc01b85d51baa373426e8b690aa20d246514039807a02bc1bf80390a8a086c02a80a300c200dc2ea8bd517ea383440487550cf640fc43f8246807b00e40308053007e2fd41288c21007a369c123403d8a8a015401c805300c2139401b80a317aa15dc09b821d0baa0bd401e903f022e18b429787530e9e0b3424487950e2e306c6d68d7d02be058429188ef17a5014e01c805300c2015409b85d50c962d840df83410e9e303438b8e111afa2f4a029cac10b06091a01cc54500a602141518037010a091c2ea854500c2028c029810f071a0dfc02a8137007206fc3a78717043a3bdc2a884070a46048c03181d300be0482042c055026e018401c81bf0e9e1c5c3a888030436028c2ea808506fe160c6be83e5015232140318cf0815301542a2813700c200e40df874f0e2e175401b80530146086c3a88803010a0dfc2c185550c820ac46be83f510fe1a6c054835d1c2232547fa8c988153086c10e8e0f02ae103461640858a8a015443f8061006e04dc8a8821d0baa02c470681db0736286c64e405380aa151409b8061007206fc3a787170ea2200c0518037043a17540a68833011606b42a8854f066a205402980a9016238344898085194902a61bf83f51b1e139423d80a8829b01542a2813700c200e40df874f0e2e08742ea8247022e3bdc2a884070a463b44091c055026e17546be8c92822f00fc19a91591209043e81f87511006165c7068c9e8163373c7068ca0814707bc051803700c2151402b40a380c2151401980b1133e0d241278b6080c301840198b67021e0184063805500662d9c0158217026e175405187fb0e56045c51f8c34822f00ac0318dd718c9) (q (ReplayFast.packedGroup 6 0x23c0c88355038d023e0fb85891f360764033808f01b227f424880b71de6386a047c1f70b122414047835515b1023e7cd81f703b224141b0835501b2071c5458e1b0ed21df4418842515ad00ce18192188063005c1cb839f09360dfc00286a90d5e1acc0fb858907be0ce47cd803118c20d64482800d048e00cc17d84231f4e1e5c36d81d70e5a1d540e781bf16cd005e35780cb022e005c10f81ef11ee41141f14033a1ae2bec69140178066001400680cb08b6005c72385ff0c3e147c28186b308a601b412382a3018e0c14526859707dd00ce002808f001a032c22d80171c8e1abc354845300da00cc08c8dc101c100ce2ff861f0a3e241401980e181ea2a72047c00d0196116c00b8e470bfe187c28f8f350d661abc354806d011e038407b83550bfe3cdc1bc81f1063e18fc14e8273004103862ff861f0a3e0d7a00bc00d0d661abc00280cb022e01b404781f71e6e0de422d83df03da07c40fc820504260e740b6851f002e0cd418f8039910e068200bc3c1002e047c07a8038811f023c0fb40339f4e00ca065c00d1e6e032a063c247018e2e9457d83cd07222d640a5853101c1032e8338ded000a13ac25540058942125c00680051e6e37b2002c4a1092e1acc00240038006032a054c003015108260018ab881fb000c07e4071800601c203dc00300f50056001801483e3000c11b400f8006003a06cc00301b1036e00180da82eb000c0ba41e98006215a0efc0030a710236001808c8397000c4f841bb8006238204fc003013d066e001819a8373000c4d941a182ce0a220cfc69b1a01065e26f8701050e225a0c7c003045106066248d2282f7087c1174171842a24820b5c6f105863e4c05c8a2882af055c51c41438a12028209ac0b501bd03c61cf865481db09ec6e040e39dd6265a065c56f22ae3402054d07f0ac502861238b6b17da095c62640498092012c7d5409d949226545ae8a2480f3000c2b7406981260b7202acd190fbd0106025802a807b0414179402b8aee01e4015806b05e61c94394875d09c6027411281de80473cec351401d9cba194a00dc6c90bb5004e006801300ca04d41854013807a00344a18d7f0516038c663400d80da3ffc006803700aa010430b80230df61aec34386851c66004c0fc8017115241c429e80a905a9004e0768562801b08d402a800d118a049a006c235006e015402086150c2e1bec3438013001a006c82780f103f2185c827803700aa008c454801680370874343832104aa0d6c45480f0801b003400e8da705623c1a009ce330516004c11a86fb0d0e38cc145889700aa38ac76a8617043a03b413888570c0a0284020801b00461bec01b86bb17860bbc23a81430766265a02ac06900aa01a430a86170196117207ec11f002901a6011806d00d2231434380fd011604567ff816681fb01b403488c50df60a2c3438897022a010400d824b0c0a03f208ac01b008201b403486fb05162314343889701ea2f0c07ec4cf05de2f2a034c6170c2a010431080371e4d01560368c628083010400d800b048e33f42038bf480833ffc30a86170082032c08a40418d521bec30d862f118a235c30a861716de010200dc61700461bec7ff8055003603f403481710c7503f602a86fb00363ffc46288d704fe3332034c17102f5006e01b80550df603f47ff86150c2e006c06580d913fa08b42db80230c821a540b58181228e016c5348f01059a1cec42087b519223a1c55a8e9d20d214142ba80691dfe16720c0c16b1ffe185430b80cb01b208b401181bb1376275415281971c4a1bdc16d920d13be1e1c3d98eb51d3a0e2c526416b8c2a185c06580d9003627f47ff802302d606ec43688711376065c0bd86f702f2451c4ef41798522132a0b5cfff0c2a185c00d80cb01b227f4116803700460aec473863b11d2063c55a817902d629a20bcc18f1d92067c5268ab706c602f20b8c8d70c360a9c0f4823c82d70a4441440fd88ce1aea076c6150c2e032c0b5829480ab1a1c7ff802300aa05ec31d40559ffe008c076805b00aa1dd43bf87790fce1a140b880d914d23ab40c789bd1c4d03b6354916c80ab3ffc34286870ce2008c07e805501d903f631d8a99156e03f46f082211521015616980230d5245b402d86850d0e19c413e828b00aa036453491050f0e1dfc3f3877505a6016c0bc817b855e0aec4d641798dea132c37a817901fa2a4c23789aa82f326b490e8aa281fb08247c089dc80ab03f402a4171848a0152076c6d50df603b20a2caa9042d02f60c880bc826b01940dc41258006158a091c6870eb101860308736822f00dc6f9405580aa4542079c0371c2903c63538f24817702ec60240e18176358a066c277066a0316062814501c2000c0ce801500ee09f406680af01c2067400a808700ee00dc12383b308ce44841a18e4302f6357415b86770c26334c16b8374819b036413e803711da091c1a182cb1c8616546b540c580ee000c06c827d018a0f9c0a28d4b0566055a062c077000609f430e8c49153e02346bb40899a020d1c5b6407d9c5223aa031c2c705f101760d0926080b709d488d8123061d00f602a80c301e100de0618b9d006e018c01e805b045e13c406181a900b900de032803d00b6030c11780370456388c27484f100f9018e01e805b045e181c115806300ca13a427880c3006e388c03ec1f112fd) (ReplayFast.packedGroup 6 0x1bbc0f5808f132604bc1628125006e066404383350c82222c4478e2702b23a943ef87e5013202546cd80d51bce2db4514808b22f224fc43540d581aa0c5c0758876811f14840f5819901d20fd4043805f0c8209f4147808f212228b46148139012605aa074ca2701d20f9c51b40e980be07ac33b87151455039e2408a2a8183076402f81eb01b207844fa8dfd01cd023e02f86111455021e512805f010e023a048c3cf0815023e02f8641037601e46b44087887a28aa02fc01103d6017c5128013146e03bc0748a2d0866030403380871326036437a81530fc61f0490f8a2914563a2c51781eb06fa1cfc6738a27142e0f3c2fd4087819a04ca02fc0ef01d228b400881eb01b200e413e828b140e017c4c98087142e09943b987e720ba10b4515405f802207ac077805f1452004c0488a3680bf03a4516801100720a2c5038109058e03bc01b80d903d6066437a80b9011e027c51b8a270df6017c5178a2b085a1d02077c0ef002103a600880ef00220cb4189811103d6036426186f5033203a418f8a29017216ec741907b00ce44ac009847881d303a45128439145503a600880ef00220cb4189811103d60364261905d0fbe1eac8348a29021603040098067146e44ac23c8011145603c430980e881e307ac06c87c10fc6417407740e99456004491283cf03d6036420880e901e241748318c8f0fc228a4363880b021638c4060806712660d5a078d225079e0dd4673899281d3004407480efa28e28c2074c011065a0c4c0f580d920ba1f7c3d590691452042c5128347018328940f58011002628dc0cc80e9065a489418983cf145610e423f841f0fc61e7c3e086130696030420940e9944a07ac00880d90dea28b42198153243e068c3f18a29016e1f144fa8f9b06261ff48c281a481830bd40f58013146e03640cc8037065a489418983cf1d06064c5148a2f145610e417b847f081e289c3da8d9f06e227d404983b1093a115c22a899301823e3c50b40e783124172072c8a90249038e320803080f7126c01b87af00f503861408652819709f429040c78a8e16e470540438fc61f147748313078e0f1405986d70085027e04d815a80ff10fc0fa407b86e2208c42a849b060e05040a8902480bf003442a40598026310c043884a80af0c7c21240539a0208245fa403f80ae091a01ac0930729009e626811b17d9001e5e38035066a014c1bf8c6f00be0d3c123878b0f22200c203805904ee31cc003864d189a019409b8c75007e243c01380e910c6315416081ef23c230e202fcc6f04ee2f1c01a806504a60d547fa8c7108063154488814f14de029c4cd405384ee00d412980531fd20d52029cc6f04ee31cc5e380070c9a3134072803500ca04dc19a8059069e091c203814918f20c0201ac05305ea094c04985d7166209dc5e38c73006a007c626864d18dd007e0e680d900ce09f408f801f144a028c1f1405380be094a027cfff007100d66378007800e091c893840705fa1e3c38b8037006a38ec632403598ea016401a8c71000e091c893840705fa1e4440187930f961e5c39e878d0eba151409685e5007e111420b804f18d22a5c6608c35088231344878c55004e03a408090311b55013e07888a304b100d60038247224e101c17e87970e7a00d412c80e90202053c62a4035800e091c893840705fa1e346d78545025a00fc6348381006a07bc61c807f01ce111c20b83ed07c500d61238c690702119c6368035055a11241d48065159d001e1298ff31fea31d409b8c6f18e2100c0278fdf18e231a46378335069e319429487f50ff61f340038c6d0bfa111420b915f1232247a003c387000d013e8e882528093012409a40418082096a01cc013030e451c23c8039146e061c8a3804f01b2053445e88c10dea016c2658f01136e0a4407781631f1e2812027c013150100e60c3914700b60364374869500a6216c4d0885f03fa264c01c804f076a027c03d89b70d3a03bc0b181791f1e263203dc9931342016c03d8070813f03642dd8695223e1c344db80a910f9014e0c3914700b6036432080531dd607ac0478a29012302441be8a268123036437481251d660f2451783611a35023e7c487e51022366c24386e90b7602e47ca906320f6379c8c380990319014e0c3914700b61a5432080d902c228c401c82bf1d5e013c3c383b50b76483447e87b3012201c2027c695009e26844cc81251d661ac433d8f00809f3bac52e81251d660f240298a768073451c0c3803901c6294a01cc187228e016c34a80d907ea165402789b7024a03bc0b18f8e80630acc06c40179f360492002c06d002e003479b889f072e126c1bf8005006200cc01c839d013e0cc431e808f01c20f8a04fc017001a00c4019839706fe001402c808f8546060201cc3bf1df23112019c017072e0d7c0188059002e00341cf849b0d521abc3598039013e2b2c0fb858920120c7c31f8033201201cc0f34039866a005c00684a7073e0e5c24d80050d6607dc109858903c245e401c40318062005c1cb8905094e0e7c24d837f000a0d84359846718c207dc2c483df1f360ce407b808f06aa019c006860b018e04840ee815f0876309c0e980f505c62a7448640c781b2389c3da87df048e124c17281b1151226a44fe8a8d0f9e0bec226825f087645dc3c683d30cfa432a047c905011e0d544e5408f920a))) (q (q (ReplayFast.packedGroup 6 0x4199833705fe1cd43b3854b0a8e1dec931804101bd00ae0958005003a00240168fff032a036437a85bd056a069c16480110056053408982030aae189c108804d0fbe3824192824303ca19d408788f7028e07641008e1f0166078c3dd837104320594021402b856a00c406c85bd066a02dc01584871f121cfc7a4906b0f6a1f7c2c78099009601ac70487251c6a0802015c0d9108202dc0d981950dea16f419a82c91182285431381c5038600d43ef87e51c121dd41218d9b1022080409e926301be3f5c2a5802a806b036423c8e268063065406c85bd066a00c405b85f50eca1da4704876f0fce1ce4406905d1f12498c06f88070c9a191446088bd142a025404c8267009200f2018c0d90dea16f4164814d0226080c313804d0fbe3824192824303fe079433a81d911ee043a00ec2870061002615a8bf71ffe219c30e8d04800b0ad40958037005a1c048c5914f002209f4143801d141e05844d08191001229dc342868d0e6e29a4002849b035e294c8ea809b02d2287a004d18b0022077c5348131088e05840c880b7141e189c45888ad01b216f401b82c90c22449407f8f3d143e137c03e81d91c3602943b287690ece0414083881b0e860c2432881550cf219f42a58547001100768a7828704fa04ac8c581df00221c0401680d90b7a0ad401b82c9003a07f410181950c4e00d402687e30fbe206c12186710d6e06b4305843b1b4500d6233846f0069013670b80d8803b453c143827d0256462c0ef80110d2a036415a802d016e1cec026801d05ce0bac174885f194e2104450889d00f622ac23780552439013606c81b3036e221412d877104c5007606c8199229e0a1c13e812b2316077c0088701005a16f415a81a7006e013400e805d0126017c5848f49110e119c0889207217602b416e405d81b2066405b918b002216f406e805d20d61ce421d8467141a0184338806280bf462c19a809300be119c03086bd0d023ca41d9405f816e16f47138c910f6a1f7c28285471c121dd4020c0411c35007606c8a4d171e282c21d8611003a389a026c0d906fe0fd442080bb09b226444c78fe7044501161438cc71bb62162018d14f03f600c47688fff16e6316a018c1a70db100b60188017005a04ac4ff403185a60492016c12513fa085c06c81990dea0ad44c6848109961f8c40d87c1098603fc0b98fff0126026c04c8095028a004421d861122ee038420a84130062152c4f982f505f60f3c17180f3140a18744fd855305820fec064847c8037004406c801b005a038c7a8833500f201145378a9f0c3a10f46c44045808a038c1608d00808b038c03b8f5103fa269c109898d0306183c05b880f05e21d8c40d899d038249144c7862705023002016c0e3003601dc7a8833500f200b44d383571a0100b602282bb002d009605880168037013400b802500b6004407180d9005a0a1400d404581c6011200dc01b041d00b6305804d002e009402d8011049a0cd481b8c49005901360ef81a7004a00440718037066a01e4680804d05c20a1c02f8069014621ba034cc3100ea137c44b405f97ee10fc06c80e300d2044c8fd91771f66017c34c8e8480d3036407184bd06f601fc3f186c90b7a206c327819f00bf084c502404d866a040a012c2b50022038c19a807901960092022c33500f2340201ac25100c100b606c83bb002100a626a80e4804b033466d4023a442049200bc023146201dc0118a311ea228dc06c805f0dde07ac4c98191002e289c14f8595081211dc50b907f145e19ec0ae4017804628c47a88a3703d603640148a2f1456005c5148025145a122c722811106261b3c0488426804b03640148a2f004628c45158017145216ec7a88a3700be1bbc312843116821fca00bc087004628c40928f51146e19d4012805f002e0a5c1e48313145a0d841e88431083500a601188831461009623380231d7628c2011c02307ea289c23380e702de264a011c023132603640f58e270fca20443ef87ab004a28a411f8361005a28dc2a480d903d6389c0118025145208fc05c80290fca366c0cc8087066a18d2016c1eb01b20f9c1f08a270af628ba012c0290626008c4c980d903d6389c3ef87cf004a04947c886bf142e0d847cc8777145d00a60118993033a395c06c81eb1c4e1f7c3e787ab20d228a40128045014e049406785d11f22285c014849f104a28ba014c087015607a410d8e7705a100960128a270046264c06c81eb1c4e1f9440887e10f52130c51b859510a627d401a8028804b008c4c9819d00d202bc1f38e791c41008e034814902ce03640f58e270fca20446cd87e11c02021c19a805f0dde222c44780c109b223dc4fa8a2f018e04c40128a27017a2dc404f81ab145202d4011802d0cf219f409e854b0e95009606c81eb00be030406388f7145e389c3f288111116223c1bf804d0d8e19d433c867d027a00947a4404d81b207ac02f80c1018e23dc517888f111613644fa8e270fca20446cd8199010e0cd437786a3089e0d841e48a29017216ec83d817f1f6a379c1b38365009a152c04c831b201501a606c81eb010e04940478a1703c202a451780d51c4e1f8470080e9132601a482f40e981b207ac06a8e270fc2202c0478a17015228bc092805f1f2228dc16c8a2a81ab023c50b80a9145e0494237846d13263e4451b408f811e264c07380d900be) (ReplayFast.packedGroup 5 0x741478ddb0c82004c33d8b6d1a02360c01783eb07d23564023852303aa06f400c401d8062084c00880c318c20974134828b003600740028933006238ac00f81b50c3a009c79a8166803f001401d81bf0e9a1d5c77b801f00310076018801d036a2162018c01100660494018806d008900c601e8011006600c40618c610082093c01a8125007e17fc002859703f60ad41bf817b079901060928bf51a0203fc0c782b50002072a01fc011024a0114019403d8022063c00d4033802200cc036818f0c6e006c77b4033802204940e880c318c200cc00c824f1dee00d60028bd107d62d7a00cc00516da3bdc00c4033824a3ffc00d401d803a3bdc31b4031812e09a405f8859005b420c0098e98804f2fd460180ff19d221a4683401f849e301c5e881c916bd0076002891b0112034a00cc3eb190500460028126801f082c006891e800b0064002808b12360f8c28f80fd21050016007800504260064007801f00220074013800503f224340368065066a00b40f78597207e3bdc1bf874d080e13943ae861d17ea03e4041803304762f7a016c019001e001400f8011121a01940368c6100de01cc19a85c905ba124c0f081bf02ce1d4c5fa879521121002013c019001e007c008890d066a0a3400681750cf62fd447a84008023182c2ff8027000a00441c2802b1fce23ac30e401181b20044377800500de01cc08e811f04fa019c00b828f20a60204028826b1bbe008414182dd044e48c4059809301ae079410c81e3055e189466185bb18d605843bf8f51064a0532013c5ff023a047c033818f051a00340ba865f0cb219ec0c28e450069007e0078335123618dc2028ef68033003c0138019009e003a00cc0050162084c00b400f801e022c7ef891a801f003c016809304a601b400c801e805b136c260832f0059003e0338031023e036401e837f001e010400d81cd007e010c15a82130146265406d8be716e23d441674043839a0dfc06c827d018a055c7a8809c807f006c01b8637007e3bda020c037007a0dfc0078031031e0a340628253001a12dc5d2403d806203d408f8037007a01e400d85970c6e07dc02080a30039010609280c503c2059c8228acc807b00c407a8493006e0a2c0c7828d04a601b454e800d18c2031425b81bf0ea61e54486844317ea1e2c200403580b601c2018c03109b600b2018c037079a09245c9402d80ce02840a188508057081c0bb8920803b00741278400803b05f45fa400984260002002c12500030ad40958335005a036400280090dea007401581fd134e217c42d898f03323ffc0088001132211e40bc40018c4e06642de8557016e1bd41648677064a)) (q (ReplayFast.packedGroup 4 0x494000811f04fa0a3c00782530052002c2ff80510756435a005c28f1ea2048c855913f001500660028001185a315200ac075032e331a003c00700020b7c1f180a304a5002e00290d718ad001e4998001000e0a8c00a800104fa002c0098c2e8017000400a8e2b024a002c79a913f00a500560008f51185a0042003c00504fa315400380150036004c02c80170bba13ca00ac00518aa30b489f8e2b1e6a0492007c005011a31ea005c017185a29246808a431dd6072a003cf51035230b400a801a80030004005801902710006002800b000e002c007801d03ee00041468f3711862174010828705c2084c18683030d0e24840b8808503e603ec02b89008003002c007828703ee331c0158000803b003c0fb800b10ba20cc08e828d0042094c28f82391e6e00b409f830c801f002c00c812503ee078400b813b0021002e00582b5001d002e007824106be003c46c800b0315003e004800f003e3b547158011003a045200fc017001e09f414789c71daa38ac02d819b0f0e1f9c008801d055e0aec07681b9136a26c41198129135d007609281e105561b5c011400f821a007400f9053198e0d7c0ed800f195d007e08680e4803b0a2c7aa4019800a001a008cc55000b2aac12985ff000a485c0068f28800b09dc01882130022030c63080051266) (ReplayFast.packedGroup 3 0x9000a000c01b800101ea3ffc01491850016316a002c01b000601e400081030a42383c00b8005000e0aec0e54009824e000606182770001000e13b800900060194000803880070194001400b953a2e72002c005189d001e0028c4a800700940028c4d00030014000800701ea000c00d80fd05160a340c78727019a175c1298013153a12dc221400380060ad40008007000601dc13e801700220af4129802914920034068828f001e42ac86b4003800e000408f800b051a000c7a880150146312448640038002002c143828d1492230c0028001198e3dd46ed81cb161e0b04001400b8032004c00c8f51000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23792 : (runProg 6 (evenMask 217) (s23792,get4 s23792 0) p23792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1153 u24 24),(R (R Z5219 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,(R Z7131 u74 74),Z2147,Z2147⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z221 65),Z4186,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1398 26),(R (R Z5309 u20 20) u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2361,(R (R Z7336 u40 40) u104 104),Z2361,Z2361⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z481 u12 12),Z4592,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1750,(R Z5848 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2540 113),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z748 79),(R Z4861 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1929,(R (R Z6868 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z7839,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R (R Z5255 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2235,(R (R (R Z7157 u40 40) u74 74) u104 104),Z2235,Z2235⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨(R u86 Z281 86),(R (R Z4223 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1491,Z5679,Z1491,Z1491⟩,⟨Z2388,(R (R Z7461 u40 40) u104 104),Z2388,Z2388⟩,Z3200⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4656 u106 106),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1797,(R Z6186 u82 82),Z1797,Z1797⟩,⟨(R Z2593 u82 82),(R (R Z7741 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3335⟩,⟨⟨(R u79 Z787 79),(R (R Z5069 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1960,(R (R Z6994 u40 40) u104 104),Z1960,Z1960⟩,Z2781,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1296 26),(R (R Z5272 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2264 u12 12),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3071⟩,⟨⟨(R u79 Z331 79),(R (R Z4251 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1519 26),Z5749,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7611,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z657 79),Z4712,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1828,(R (R (R Z6633 u40 40) u104 104) u108 108),Z1828,Z1828⟩,⟨(R u113 Z2636 113),Z7766,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3454⟩,⟨⟨Z917,Z5145,Z917,Z917⟩,⟨Z2016,(R Z7029 u108 108),Z2016,Z2016⟩,(R u127 Z2834 127),Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R (R Z5290 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2344,(R Z7254 u82 82),Z2344,Z2344⟩,Z3112⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4502,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1650 88),Z5788,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2518 49),(R Z7688 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z712,(R (R Z4773 u20 20) u84 84),Z712,Z712⟩,⟨Z1871,(R (R (R Z6741 u40 40) u74 74) u104 104),Z1871,Z1871⟩,⟨Z2685,(R (R Z7819 u40 40) u104 104),Z2685,Z2685⟩,Z3524⟩,⟨⟨(R u86 Z1051 86),(R Z5175 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2125,Z2125⟩,(R (R Z2884 u24 24) u40 40),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1159 88),(R (R Z5237 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2152,(R Z7135 u74 74),Z2152,Z2152⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4206 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1427,Z5468,Z1427,Z1427⟩,⟨Z2365,(R (R Z7348 u94 94) u108 108),Z2365,Z2365⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z531 15),Z4604,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1759 u106 106),Z5869,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2544 49),(R Z7719 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z752 79),(R Z4869 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1933,(R (R Z6896 u74 74) u108 108),Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R Z7847 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z1280,(R (R Z5260 u20 20) u84 84),Z1280,Z1280⟩,⟨(R Z2240 u108 108),(R Z7162 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u86 Z289 86),(R (R Z4234 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1496 u94 94),Z5704,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2395 u106 106),(R (R Z7472 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3209⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4668 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1808,(R (R Z6266 u40 40) u104 104),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3353⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5092,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1971 u104 104),Z7007,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2793,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1302 26),(R (R Z5276 u20 20) u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,(R Z7226 u82 82),Z2300,Z2300⟩,Z3086⟩,⟨⟨(R u79 Z341 79),Z4436,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5757,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,(R Z7623 u108 108),Z2477,Z2477⟩,(R u63 Z3241 63)⟩,⟨⟨Z671,Z4722,Z671,Z671⟩,⟨Z1838,(R (R Z6639 u40 40) u104 104),Z1838,Z1838⟩,⟨Z2653,(R (R Z7778 u40 40) u104 104),Z2653,Z2653⟩,Z3464⟩,⟨⟨(R Z941 u20 20),Z5152,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z7047 u74 74) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z2846 127),Z3726⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4156,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1369,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2349,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2349,Z2349⟩,(R Z3120 u108 108)⟩,⟨⟨Z406,(R Z4527 u106 106),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z7692 u94 94) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1892,(R (R Z6786 u40 40) u104 104),Z1892,Z1892⟩,⟨(R Z2695 u84 84),(R (R (R Z7824 u40 40) u104 104) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3542⟩,⟨⟨(R u86 Z1058 86),Z5179,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2133 u106 106),(R Z7106 u74 74),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u88 Z2892 88),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R (R Z5244 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2157,(R (R (R Z7145 u40 40) u74 74) u104 104),Z2157,Z2157⟩,(R u26 Z2981 26)⟩,⟨⟨Z244,(R (R Z4212 u20 20) u84 84),Z244,Z244⟩,⟨Z1447,(R Z5601 u106 106),Z1447,Z1447⟩,⟨Z2370,Z7376,Z2370,Z2370⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4616,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1763 u106 106),(R (R Z6003 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2548 49),(R (R Z7725 u94 94) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3317⟩,⟨⟨(R u15 Z760 15),(R (R Z5061 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1943,(R Z6960 u94 94),Z1943,Z1943⟩,Z2756,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1286 u90 90),(R (R Z5264 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,(R Z7171 u74 74),Z2245,Z2245⟩,(R u127 Z3050 127)⟩,⟨⟨Z295,(R (R Z4239 u20 20) u84 84),Z295,Z295⟩,⟨Z1503,Z5720,Z1503,Z1503⟩,⟨(R Z2400 u106 106),(R Z7578 u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3217⟩,⟨⟨(R u15 Z622 15),Z4680,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1815,(R (R (R Z6506 u40 40) u94 94) u104 104),Z1815,Z1815⟩,⟨(R u113 Z2621 113),(R (R Z7753 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5134,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1975,(R (R (R Z7017 u40 40) u104 104) u108 108),Z1975,Z1975⟩,(R u86 Z2798 86),Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1306 26),(R (R Z5280 u20 20) u84 84),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2319,(R (R Z7238 u82 82) u94 94),Z2319,Z2319⟩,Z3093⟩,⟨⟨Z349,Z4478,Z349,Z349⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7653 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨Z691,(R (R Z4751 u20 20) u84 84),Z691,Z691⟩,⟨Z1854,(R (R Z6650 u40 40) u104 104),Z1854,Z1854⟩,⟨(R Z2670 u20 20),(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3491⟩,⟨⟨(R Z965 u84 84),Z5161,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2084,(R Z7058 u74 74),Z2084,Z2084⟩,(R u127 Z2852 127),Z3735⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4163 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1382,(R (R Z5299 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2353,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2353,Z2353⟩,Z3124⟩,⟨⟨(R u1 Z426 1),Z4542,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5803,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z728 15),(R (R Z4781 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1899,(R (R Z6841 u40 40) u104 104),Z1899,Z1899⟩,⟨(R Z2699 u84 84),(R (R Z7828 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3577⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z5192,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2138,(R Z7115 u74 74),Z2138,Z2138⟩,(R Z2906 u104 104),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5248 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2191,(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),Z2191,Z2191⟩,(R Z3012 u106 106)⟩,⟨⟨Z258,(R (R Z4216 u20 20) u84 84),Z258,Z258⟩,⟨Z1467,(R Z5656 u106 106),Z1467,Z1467⟩,⟨Z2378,(R (R Z7382 u40 40) u104 104),Z2378,Z2378⟩,Z3194⟩,⟨⟨(R u79 Z556 79),Z4636,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1787,(R (R Z6075 u40 40) u104 104),Z1787,Z1787⟩,⟨(R u113 Z2570 113),(R Z7732 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3321⟩,⟨⟨(R u15 Z767 15),(R (R Z5065 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1956,(R Z6986 u94 94),Z1956,Z1956⟩,(R Z2776 u22 22),Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1291 26),(R (R Z5268 u20 20) u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2253,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2253,Z2253⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4246 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R Z5734 u106 106),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7587 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z646 79),Z4694,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1821,(R (R Z6543 u40 40) u104 104),Z1821,Z1821⟩,⟨(R u113 Z2632 113),Z7758,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5139,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z7021 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z2811 63),Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1313 26),(R (R Z5284 u20 20) u84 84),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2329,(R (R Z7245 u82 82) u94 94),Z2329,Z2329⟩,Z3101⟩,⟨⟨(R Z375 u40 40),Z4492,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1629,Z5779,Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R (R Z7669 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z695,Z4764,Z695,Z695⟩,⟨(R Z1867 u104 104),(R (R Z6724 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2678,Z7806,Z2678,Z2678⟩,Z3501⟩,⟨⟨Z1023,Z5168,Z1023,Z1023⟩,⟨Z2105,(R (R Z7096 u74 74) u94 94),Z2105,Z2105⟩,(R Z2880 u40 40),Z3745⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4174,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,(R (R Z5304 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2357,(R (R Z7283 u82 82) u108 108),Z2357,Z2357⟩,(R u63 Z3136 63)⟩,⟨⟨(R u65 Z450 65),(R Z4564 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1734,Z5813,Z1734,Z1734⟩,⟨(R u113 Z2535 113),(R (R Z7707 u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z743 79),Z4849,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1920,(R (R (R Z6864 u40 40) u104 104) u108 108),Z1920,Z1920⟩,⟨(R u49 Z2719 49),(R (R Z7832 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨Z1129,(R (R Z5213 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2143,(R (R (R Z7123 u74 74) u94 94) u108 108),Z2143,Z2143⟩,(R u113 Z2940 113),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),(R (R Z5220 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2149,(R (R Z7132 u74 74) u108 108),Z2149,Z2149⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4194 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1401,(R (R Z5310 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2362,(R Z7343 u94 94),Z2362,Z2362⟩,(R u127 Z3152 127)⟩,⟨⟨Z512,(R Z4594 u106 106),Z512,Z512⟩,⟨Z1751,(R Z5849 u106 106),Z1751,Z1751⟩,⟨Z2541,(R (R (R Z7716 u40 40) u94 94) u104 104),Z2541,Z2541⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z749 79),Z4864,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1930,(R (R Z6884 u74 74) u82 82),Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z7842,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1236 26),(R (R Z5256 u20 20) u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2236 u108 108),(R (R Z7158 u74 74) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨Z282,(R (R (R Z4226 u20 20) u84 84) u106 106),Z282,Z282⟩,⟨Z1492,(R Z5688 u106 106),Z1492,Z1492⟩,⟨Z2389,(R (R (R Z7469 u40 40) u104 104) u108 108),Z2389,Z2389⟩,Z3201⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z4658 u106 106),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1798,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1798,Z1798⟩,⟨Z2594,Z7742,Z2594,Z2594⟩,Z3341⟩,⟨⟨(R u79 Z788 79),(R (R Z5070 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1967,Z6995,Z1967,Z1967⟩,(R u86 Z2783 86),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1297 26),(R (R Z5273 u20 20) u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2265 u12 12),(R Z7221 u82 82),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3073⟩,⟨⟨(R u79 Z334 79),Z4336,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5751,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R (R (R Z7613 u40 40) u104 104) u108 108),Z2454,Z2454⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z658 79),Z4714,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1832,(R (R (R Z6634 u40 40) u104 104) u108 108),Z1832,Z1832⟩,⟨Z2645,Z7768,Z2645,Z2645⟩,Z3456⟩,⟨⟨Z934,Z5148,Z934,Z934⟩,⟨Z2022,(R (R Z7040 u74 74) u82 82),Z2022,Z2022⟩,(R u127 Z2837 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1363,(R (R Z5291 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2345,(R Z7255 u82 82),Z2345,Z2345⟩,Z3115⟩,⟨⟨(R u88 Z385 88),Z4510,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1655 u94 94),(R Z5789 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2524 49),(R Z7689 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4774 u20 20) u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1873,(R Z6747 u74 74),Z1873,Z1873⟩,⟨Z2687,(R (R Z7821 u40 40) u104 104),Z2687,Z2687⟩,Z3536⟩,⟨⟨(R u86 Z1052 86),(R Z5176 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2128,(R Z7101 u74 74),Z2128,Z2128⟩,(R (R Z2885 u24 24) u40 40),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1161 88),(R (R Z5238 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2154,(R Z7136 u74 74),Z2154,Z2154⟩,Z2965⟩,⟨⟨(R u65 Z237 65),(R (R Z4209 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1430 76),Z5469,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2366,(R (R Z7363 u40 40) u104 104),Z2366,Z2366⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4606,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1760 u106 106),Z5870,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2545 49),(R Z7722 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z754 79),(R Z4885 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1934,(R Z6907 u82 82),Z1934,Z1934⟩,⟨Z2750,(R Z7848 u108 108),Z2750,Z2750⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5261 u20 20) u84 84) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R (R Z7163 u74 74) u108 108),Z2241,Z2241⟩,(R u63 Z3037 63)⟩,⟨⟨(R u86 Z290 86),(R (R Z4235 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1497 u94 94),Z5708,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2396 u106 106),(R Z7567 u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3211⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4672 u106 106),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1812,Z6402,Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R Z7750 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3357⟩,⟨⟨(R u79 Z793 79),(R Z5120 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1972 u104 104),(R (R Z7009 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u86 Z2794 86),Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1303 26),(R (R Z5277 u20 20) u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2316,(R (R Z7227 u82 82) u94 94),Z2316,Z2316⟩,Z3087⟩,⟨⟨(R u79 Z343 79),Z4448,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5758,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2478 u40 40),Z7631,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3247 63)⟩,⟨⟨Z688,Z4724,Z688,Z688⟩,⟨(R Z1840 u40 40),(R (R Z6642 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2658,(R (R Z7779 u40 40) u104 104),Z2658,Z2658⟩,Z3465⟩,⟨⟨Z961,Z5153,Z961,Z961⟩,⟨(R Z2028 u104 104),(R (R (R Z7048 u74 74) u82 82) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z2847 127),Z3729⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4158,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1371,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1371,Z1371⟩,⟨Z2350,(R Z7270 u82 82),Z2350,Z2350⟩,(R Z3121 u108 108)⟩,⟨⟨(R u1 Z408 1),(R Z4528 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5798 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z7693 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4778 u20 20) u84 84),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1893,(R (R Z6822 u40 40) u104 104),Z1893,Z1893⟩,⟨(R Z2696 u84 84),(R (R (R Z7825 u40 40) u104 104) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3543⟩,⟨⟨Z1063,Z5183,Z1063,Z1063⟩,⟨(R Z2134 u106 106),(R (R Z7107 u74 74) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u88 Z2898 88),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5245 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2159,(R Z7146 u74 74),Z2159,Z2159⟩,(R u26 Z2984 26)⟩,⟨⟨Z247,(R (R Z4213 u20 20) u84 84),Z247,Z247⟩,⟨Z1452,(R Z5633 u106 106),Z1452,Z1452⟩,⟨Z2372,(R (R (R Z7378 u40 40) u104 104) u108 108),Z2372,Z2372⟩,Z3175⟩,⟨⟨(R u79 Z550 79),Z4620,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u49 Z2551 49),(R (R Z7726 u94 94) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3318⟩,⟨⟨(R u15 Z761 15),(R (R Z5062 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1944,(R (R Z6975 u40 40) u104 104),Z1944,Z1944⟩,Z2764,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1287,(R (R Z5265 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2247,(R (R Z7177 u82 82) u94 94),Z2247,Z2247⟩,(R u127 Z3051 127)⟩,⟨⟨Z300,(R (R Z4240 u20 20) u84 84),Z300,Z300⟩,⟨Z1504,Z5724,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3220⟩,⟨⟨(R u15 Z630 15),Z4684,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1817,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R Z7754 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5135,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1976 u104 104),(R (R Z7018 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u86 Z2799 86),Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1307 26),(R (R Z5281 u20 20) u84 84),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2326,(R (R Z7239 u82 82) u94 94),Z2326,Z2326⟩,Z3094⟩,⟨⟨Z353,Z4480,Z353,Z353⟩,⟨Z1606,(R Z5772 u106 106),Z1606,Z1606⟩,⟨(R Z2503 u108 108),Z7659,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨Z692,Z4756,Z692,Z692⟩,⟨Z1860,(R (R Z6651 u40 40) u104 104),Z1860,Z1860⟩,⟨(R Z2671 u20 20),(R (R Z7799 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3495⟩,⟨⟨(R Z966 u84 84),Z5164,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2089,(R (R (R Z7061 u40 40) u74 74) u104 104),Z2089,Z2089⟩,Z2855,Z3739⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4164 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1388,(R (R Z5300 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2354,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2354,Z2354⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z446 65),Z4550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5805,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z7704 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z732 15),(R (R Z4782 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,(R (R Z6849 u40 40) u104 104),Z1900,Z1900⟩,⟨Z2700,(R (R Z7829 u40 40) u104 104),Z2700,Z2700⟩,Z3578⟩,⟨⟨(R u86 Z1112 86),(R (R Z5209 u20 20) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2139,(R (R Z7118 u74 74) u94 94),Z2139,Z2139⟩,(R u49 Z2920 49),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5249 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2210,(R (R (R Z7154 u40 40) u74 74) u104 104),Z2210,Z2210⟩,(R Z3013 u90 90)⟩,⟨⟨Z262,(R (R Z4218 u20 20) u84 84),Z262,Z262⟩,⟨Z1470,Z5659,Z1470,Z1470⟩,⟨Z2382,(R Z7412 u94 94),Z2382,Z2382⟩,Z3195⟩,⟨⟨(R u79 Z557 79),Z4638,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1788,Z1788⟩,⟨(R u113 Z2572 113),Z7733,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3324⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1957,(R (R Z6987 u94 94) u108 108),Z1957,Z1957⟩,(R Z2777 u22 22),Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3907 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1293 26),(R (R Z5269 u20 20) u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2254,(R Z7215 u82 82),Z2254,Z2254⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z4247 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1512 26),(R Z5737 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7588,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z647 79),Z4696,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1822,(R (R Z6575 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u113 Z2633 113),(R Z7759 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),Z7025,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z2814 63),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4121 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1314 26),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2330,(R (R Z7247 u82 82) u94 94),Z2330,Z2330⟩,Z3106⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4494,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),Z5784,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z7670 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z696,(R (R Z4769 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1868 u108 108),(R (R Z6731 u74 74) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2679,(R Z7808 u108 108),Z2679,Z2679⟩,Z3506⟩,⟨⟨Z1038,(R Z5172 u106 106),Z1038,Z1038⟩,⟨Z2107,(R Z7097 u74 74),Z2107,Z2107⟩,(R Z2881 u24 24),Z3746⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4176,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1393,(R (R Z5305 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2358,(R (R Z7284 u82 82) u108 108),Z2358,Z2358⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z452 65),Z4568,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1735,(R Z5818 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2536 113),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z744 79),(R Z4852 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1922,(R (R Z6865 u40 40) u104 104),Z1922,Z1922⟩,⟨(R u113 Z2727 113),(R Z7833 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3596⟩,⟨⟨Z1141,(R (R Z5214 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2144,(R (R Z7125 u74 74) u94 94),Z2144,Z2144⟩,(R u113 Z2943 113),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1156 88),(R (R Z5221 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2150,(R Z7133 u74 74),Z2150,Z2150⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4201 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1407 26),(R (R Z5311 u20 20) u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2363,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2363,Z2363⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z524 15),(R Z4596 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1754,(R Z5852 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2542 49),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z750 79),Z4866,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,(R Z6891 u74 74),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R Z7844 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R (R Z5258 u20 20) u84 84),Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R Z7159 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u86 Z285 86),(R (R Z4230 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1494 u94 94),(R Z5692 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2390,(R (R Z7470 u40 40) u104 104),Z2390,Z2390⟩,Z3203⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4660 u106 106),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1799,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1799,Z1799⟩,⟨(R u49 Z2595 49),(R Z7743 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3351⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5071 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1968,(R Z6996 u108 108),Z1968,Z1968⟩,(R u86 Z2788 86),Z3666⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4014,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u26 Z1298 26),(R (R Z5274 u20 20) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2266 u12 12),(R (R Z7222 u82 82) u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3079⟩,⟨⟨(R u79 Z335 79),(R Z4344 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5754 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u40 40),(R (R Z7616 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z659 79),Z4716,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1833,(R (R (R Z6635 u40 40) u104 104) u108 108),Z1833,Z1833⟩,⟨Z2647,Z7774,Z2647,Z2647⟩,Z3458⟩,⟨⟨Z935,Z5149,Z935,Z935⟩,⟨(R Z2024 u104 104),(R (R Z7043 u74 74) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z2840 127),Z3719⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,⟨Z1364,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1364,Z1364⟩,⟨Z2347,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2347,Z2347⟩,(R Z3118 u108 108)⟩,⟨⟨(R u88 Z391 88),Z4518,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5792,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3264⟩,⟨⟨(R Z719 u74 74),(R (R Z4775 u20 20) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1885,(R Z6754 u82 82),Z1885,Z1885⟩,⟨Z2690,(R (R Z7822 u40 40) u104 104),Z2690,Z2690⟩,Z3539⟩,⟨⟨(R u86 Z1053 86),(R Z5177 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2130 u106 106),(R (R Z7102 u74 74) u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z2886,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2155,(R (R (R Z7138 u40 40) u74 74) u104 104),Z2155,Z2155⟩,Z2977⟩,⟨⟨(R u65 Z238 65),(R (R Z4210 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u76 Z1439 76),Z5471,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2367,(R Z7365 u108 108),Z2367,Z2367⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4608,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1761,Z5871,Z1761,Z1761⟩,⟨(R u49 Z2546 49),(R (R Z7723 u94 94) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z757 79),(R (R Z5058 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1941,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1941,Z1941⟩,Z2753,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1283 u90 90),(R (R Z5262 u20 20) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2243,(R (R Z7165 u74 74) u108 108),Z2243,Z2243⟩,(R u127 Z3045 127)⟩,⟨⟨Z291,(R (R Z4237 u20 20) u84 84),Z291,Z291⟩,⟨Z1499,(R Z5710 u106 106),Z1499,Z1499⟩,⟨(R Z2397 u106 106),(R (R Z7571 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3214⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1813,(R (R Z6422 u40 40) u104 104),Z1813,Z1813⟩,⟨(R u49 Z2609 49),(R (R Z7751 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3359⟩,⟨⟨(R u79 Z794 79),(R Z5131 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1973 u104 104),Z7010,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u86 Z2795 86),Z3682⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1304 26),(R (R (R Z5278 u20 20) u84 84) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2317,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2317,Z2317⟩,Z3091⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5759,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2479 u40 40),(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨Z689,Z4726,Z689,Z689⟩,⟨Z1847,(R (R Z6643 u40 40) u104 104),Z1847,Z1847⟩,⟨Z2664,(R (R Z7780 u40 40) u104 104),Z2664,Z2664⟩,Z3488⟩,⟨⟨Z962,Z5156,Z962,Z962⟩,⟨Z2029,(R (R Z7050 u74 74) u82 82),Z2029,Z2029⟩,(R u127 Z2849 127),Z3730⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4161 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1375,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1375,Z1375⟩,⟨Z2351,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2351,Z2351⟩,(R Z3122 u108 108)⟩,⟨⟨(R u1 Z415 1),Z4534,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5799 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R Z7696 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4779 u20 20) u84 84),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1894,(R (R (R Z6832 u40 40) u94 94) u104 104),Z1894,Z1894⟩,⟨(R Z2697 u84 84),(R (R (R Z7826 u40 40) u104 104) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3566⟩,⟨⟨Z1075,Z5188,Z1075,Z1075⟩,⟨Z2135,(R (R (R Z7111 u40 40) u74 74) u104 104),Z2135,Z2135⟩,(R u88 Z2900 88),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5246 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2162,(R (R Z7147 u74 74) u108 108),Z2162,Z2162⟩,Z2992⟩,⟨⟨Z249,(R (R Z4214 u20 20) u84 84),Z249,Z249⟩,⟨Z1464,Z5653,Z1464,Z1464⟩,⟨Z2376,(R (R Z7379 u40 40) u104 104),Z2376,Z2376⟩,Z3177⟩,⟨⟨(R u79 Z551 79),(R Z4624 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,(R Z6059 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2568 113),(R Z7729 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3319⟩,⟨⟨(R u15 Z762 15),(R (R Z5063 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1948 u40 40),(R Z6983 u94 94),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2767,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1289 26),(R (R Z5266 u20 20) u84 84),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2248,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2248,Z2248⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4242 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1506 26),(R Z5725 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7585 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3224⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1818,(R (R (R Z6508 u40 40) u94 94) u104 104),Z1818,Z1818⟩,⟨(R u113 Z2623 113),Z7755,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R (R Z7019 u40 40) u104 104),Z1977,Z1977⟩,Z2800,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1308 26),(R (R Z5282 u20 20) u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2327,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2327,Z2327⟩,Z3096⟩,⟨⟨Z354,Z4482,Z354,Z354⟩,⟨(R Z1627 u24 24),(R Z5773 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2504 u104 104),Z7666,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3253 127)⟩,⟨⟨Z693,Z4758,Z693,Z693⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6714 u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2672 u20 20),(R (R Z7800 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3496⟩,⟨⟨(R Z967 u84 84),(R Z5165 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2102,(R (R (R Z7075 u40 40) u74 74) u104 104),Z2102,Z2102⟩,Z2859,Z3742⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4168,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1389,(R (R Z5301 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2355,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2355,Z2355⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z447 65),Z4554,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨(R u113 Z2533 113),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z741 15),(R (R Z4783 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,(R (R Z6856 u40 40) u104 104),Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R (R Z7830 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5211 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2140,(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),Z2140,Z2140⟩,(R u49 Z2927 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2212,(R (R (R Z7155 u40 40) u74 74) u104 104),Z2212,Z2212⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨(R Z272 u22 22),(R (R Z4219 u20 20) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1471,Z5660,Z1471,Z1471⟩,⟨Z2383,(R (R (R Z7437 u40 40) u94 94) u104 104),Z2383,Z2383⟩,Z3197⟩,⟨⟨(R u76 Z599 76),(R Z4652 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1789,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1789,Z1789⟩,⟨(R u113 Z2573 113),(R (R Z7734 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5067 u20 20) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1958,(R Z6991 u94 94),Z1958,Z1958⟩,(R Z2778 u22 22),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1294 26),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2256,(R (R Z7216 u82 82) u94 94),Z2256,Z2256⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4249 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1513 26),Z5746,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7591,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z648 79),Z4708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1826,(R (R Z6603 u40 40) u104 104),Z1826,Z1826⟩,⟨(R u113 Z2634 113),(R Z7761 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5143,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,(R Z7027 u108 108),Z2003,Z2003⟩,(R u63 Z2815 63),Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4122 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R (R Z5288 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2342,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2342,Z2342⟩,Z3108⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4498,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1631 u24 24),Z5785,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z7671 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3259 127)⟩,⟨⟨Z697,(R (R Z4771 u20 20) u84 84),Z697,Z697⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6737 u74 74) u94 94),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2681,(R Z7810 u108 108),Z2681,Z2681⟩,Z3517⟩,⟨⟨(R Z1046 u22 22),(R Z5173 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,(R Z7098 u74 74),Z2108,Z2108⟩,(R (R Z2882 u24 24) u40 40),Z3756⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4178,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1394,(R (R Z5307 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2359,(R Z7290 u82 82),Z2359,Z2359⟩,(R u63 Z3138 63)⟩,⟨⟨(R Z455 u74 74),Z4576,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1736,Z5828,Z1736,Z1736⟩,⟨(R u113 Z2537 113),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z745 79),Z4855,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R (R Z6866 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z7835 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3613⟩,⟨⟨Z1142,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1142,Z1142⟩,⟨Z2145,(R (R Z7127 u74 74) u94 94),Z2145,Z2145⟩,(R u113 Z2946 113),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1158 88),(R (R Z5236 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2151,(R Z7134 u74 74),Z2151,Z2151⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4202 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1426 76),(R (R Z5312 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2364,(R Z7347 u94 94),Z2364,Z2364⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z529 15),Z4600,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1757,Z5853,Z1757,Z1757⟩,⟨(R u49 Z2543 49),(R (R Z7718 u94 94) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z751 79),Z4867,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,(R (R (R Z6894 u40 40) u74 74) u104 104),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R Z7846 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,(R (R Z5259 u20 20) u84 84),Z1273,Z1273⟩,⟨(R Z2238 u108 108),(R Z7161 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u86 Z287 86),(R (R Z4232 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1495 u94 94),Z5701,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2394,(R (R Z7471 u40 40) u104 104),Z2394,Z2394⟩,Z3208⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4664 u106 106),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1800,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1800,Z1800⟩,⟨(R u49 Z2596 49),(R (R Z7748 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3352⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5072 u20 20) u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1969,Z7001,Z1969,Z1969⟩,(R u86 Z2789 86),Z3670⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,⟨(R u26 Z1299 26),(R (R Z5275 u20 20) u84 84),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2295,(R Z7224 u82 82),Z2295,Z2295⟩,Z3085⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5755,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u40 40),(R (R Z7617 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z660 79),Z4720,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1834,(R (R Z6638 u40 40) u104 104),Z1834,Z1834⟩,⟨Z2652,(R (R (R Z7777 u40 40) u104 104) u108 108),Z2652,Z2652⟩,Z3460⟩,⟨⟨(R Z940 u20 20),(R Z5150 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2025 u104 104),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z2841 127),Z3725⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,⟨Z1366,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1366,Z1366⟩,⟨Z2348,(R Z7262 u82 82),Z2348,Z2348⟩,Z3119⟩,⟨⟨(R Z401 u104 104),(R Z4525 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z7691 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4776 u20 20) u84 84),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1886,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1886,Z1886⟩,⟨Z2694,(R (R (R Z7823 u40 40) u104 104) u108 108),Z2694,Z2694⟩,Z3540⟩,⟨⟨(R u86 Z1057 86),Z5178,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2131 u106 106),(R Z7104 u74 74),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u88 Z2889 88),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1165 88),(R (R Z5243 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2156,(R Z7142 u74 74),Z2156,Z2156⟩,(R u26 Z2978 26)⟩,⟨⟨(R u65 Z239 65),(R (R Z4211 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5472,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2368,Z7369,Z2368,Z2368⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4612,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1762 u106 106),Z5872,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),(R (R Z7724 u94 94) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3316⟩,⟨⟨Z758,(R (R Z5060 u20 20) u84 84),Z758,Z758⟩,⟨Z1942,(R Z6921 u94 94),Z1942,Z1942⟩,Z2755,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1285 u90 90),(R (R Z5263 u20 20) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2244,(R (R Z7166 u74 74) u108 108),Z2244,Z2244⟩,(R u127 Z3049 127)⟩,⟨⟨(R u86 Z293 86),(R (R Z4238 u20 20) u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u26 Z1501 26),Z5716,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2399 u106 106),Z7575,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3215⟩,⟨⟨(R u15 Z621 15),Z4678,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1814,(R Z6450 u94 94),Z1814,Z1814⟩,⟨(R u49 Z2610 49),(R (R Z7752 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3372⟩,⟨⟨Z811,Z5132,Z811,Z811⟩,⟨(R Z1974 u104 104),(R Z7011 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u86 Z2797 86),Z3683⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1305 26),(R (R Z5279 u20 20) u84 84),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2318,(R Z7235 u82 82),Z2318,Z2318⟩,Z3092⟩,⟨⟨(R u79 Z346 79),Z4470,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7645 u40 40) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z690,Z4732,Z690,Z690⟩,⟨Z1848,(R (R Z6647 u40 40) u104 104),Z1848,Z1848⟩,⟨(R Z2669 u20 20),Z7795,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3489⟩,⟨⟨(R Z964 u84 84),(R Z5158 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,(R (R Z7052 u74 74) u82 82),Z2083,Z2083⟩,(R u127 Z2850 127),Z3733⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4162 u106 106),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1381,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨Z2352,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z2352,Z2352⟩,(R Z3123 u108 108)⟩,⟨⟨(R u1 Z421 1),Z4538,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5801 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z7697 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z726 15),(R (R Z4780 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,Z6839,Z1896,Z1896⟩,⟨(R Z2698 u84 84),(R (R Z7827 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3575⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5189,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2137,(R (R Z7113 u74 74) u108 108),Z2137,Z2137⟩,(R u88 Z2903 88),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5247 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R (R (R Z7152 u40 40) u74 74) u104 104),Z2189,Z2189⟩,Z3002⟩,⟨⟨Z251,(R (R Z4215 u20 20) u84 84),Z251,Z251⟩,⟨Z1465,Z5654,Z1465,Z1465⟩,⟨Z2377,(R (R Z7381 u40 40) u104 104),Z2377,Z2377⟩,Z3182⟩,⟨⟨(R u79 Z555 79),Z4628,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,(R (R Z6074 u40 40) u104 104),Z1786,Z1786⟩,⟨(R u113 Z2569 113),(R Z7731 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3320⟩,⟨⟨(R u15 Z766 15),(R (R Z5064 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1955,(R (R (R Z6985 u40 40) u94 94) u104 104),Z1955,Z1955⟩,(R Z2775 u22 22),Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1290 26),(R (R Z5267 u20 20) u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2250,(R (R Z7191 u82 82) u94 94),Z2250,Z2250⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4245 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1507 26),(R Z5733 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7586 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z645 79),Z4692,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1820,(R (R Z6542 u40 40) u104 104),Z1820,Z1820⟩,⟨(R u113 Z2624 113),Z7757,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1998 u40 40),(R (R Z7020 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2806,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1311 26),(R (R Z5283 u20 20) u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2328,(R (R (R Z7243 u82 82) u94 94) u108 108),Z2328,Z2328⟩,Z3099⟩,⟨⟨(R Z374 u24 24),(R Z4488 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1628 u24 24),Z5775,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z7668 u40 40) u104 104) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z694,(R Z4761 u106 106),Z694,Z694⟩,⟨(R (R Z1866 u104 104) u108 108),Z6721,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2673 u20 20),(R (R Z7801 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3498⟩,⟨⟨Z969,Z5167,Z969,Z969⟩,⟨Z2104,(R Z7080 u74 74),Z2104,Z2104⟩,Z2860,Z3743⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4170,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1390,(R (R Z5303 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2356,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2356,Z2356⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z449 65),(R Z4561 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1723,Z5812,Z1723,Z1723⟩,⟨(R u113 Z2534 113),(R Z7706 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z742 79),Z4803,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1918,(R (R Z6863 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u49 Z2707 49),(R (R Z7831 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5212 u20 20) u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2142,(R (R Z7122 u74 74) u94 94),Z2142,Z2142⟩,(R u49 Z2932 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5254 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2214,(R (R (R Z7156 u40 40) u74 74) u104 104),Z2214,Z2214⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨(R u86 Z276 86),(R (R Z4222 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1490,Z5671,Z1490,Z1490⟩,⟨Z2384,(R (R Z7446 u40 40) u104 104),Z2384,Z2384⟩,Z3199⟩,⟨⟨(R u76 Z608 76),(R Z4654 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1796,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1796,Z1796⟩,⟨(R u113 Z2575 113),Z7739,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3328⟩,⟨⟨(R u79 Z786 79),(R (R Z5068 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1959,Z6992,Z1959,Z1959⟩,(R Z2779 u22 22),Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3982 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1295 26),(R (R Z5271 u20 20) u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2259,(R Z7218 u82 82),Z2259,Z2259⟩,Z3068⟩,⟨⟨(R u79 Z328 79),(R (R Z4250 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1516,Z5747,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7604,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z656 79),Z4710,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1827,(R (R Z6631 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u113 Z2635 113),(R Z7762 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3452⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5144,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2015,(R Z7028 u108 108),Z2015,Z2015⟩,(R u63 Z2826 63),Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4123 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R (R Z5289 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2343,(R Z7251 u82 82),Z2343,Z2343⟩,Z3110⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4500,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1649 88),Z5786,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2515 49),(R (R Z7672 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z706,(R (R Z4772 u20 20) u84 84),Z706,Z706⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6738 u74 74),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2684,(R (R (R Z7818 u40 40) u104 104) u108 108),Z2684,Z2684⟩,Z3521⟩,⟨⟨(R Z1048 u22 22),(R Z5174 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,(R Z7099 u74 74),Z2122,Z2122⟩,(R (R Z2883 u24 24) u40 40),Z3758⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1395 26),(R (R Z5308 u20 20) u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2360,(R Z7291 u82 82),Z2360,Z2360⟩,(R u63 Z3140 63)⟩,⟨⟨(R u26 Z478 26),Z4584,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1737,(R Z5846 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2538 113),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z747 79),Z4859,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1924,(R (R Z6867 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u113 Z2732 113),(R Z7836 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3614⟩,⟨⟨(R Z1151 u24 24),(R (R Z5218 u20 20) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2146,(R (R (R Z7130 u40 40) u74 74) u104 104),Z2146,Z2146⟩,(R u113 Z2947 113),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23792 ok23792)
