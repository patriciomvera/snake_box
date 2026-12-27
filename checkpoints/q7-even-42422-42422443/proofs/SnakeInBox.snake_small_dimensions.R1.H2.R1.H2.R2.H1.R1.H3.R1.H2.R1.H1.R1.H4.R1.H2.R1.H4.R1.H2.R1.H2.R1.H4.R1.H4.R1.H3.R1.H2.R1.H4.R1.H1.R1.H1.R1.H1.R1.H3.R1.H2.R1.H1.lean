import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 990873289667346452) (lf 90117)) (node (lf 1564815) (lf 8043699229632225706000) (lf 1044946171204403274) (lf 1564815)) (node (lf 1663171) (lf 918833285130879028) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1044957721042681906) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3178861) (lf 990882084149723172) (lf 5033517067)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 8265105228598277226574) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314358860) (lf 122608700784708) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 7305793456577180106802) (lf 10134659219)) (node (lf 33538661720085) (lf 12482723880) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 122604942688268) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 1044956072647655516) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361547) (lf 1008918477656555596) (lf 8560172059089269456956) (lf 10537361547)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861196) (lf 1044957720103157796) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8657969249) (lf 909804096448970764) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335431) (lf 3293509) (lf 7453286336677250744356) (lf 1335431)) (node (lf 10805780625) (lf 9298140877041540218896) (lf 127550597431376) (lf 10805780625)) (node (lf 1035945575865442498) (lf 1008906378532094006) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 127558718357668) (lf 105015709204536) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 9887797112474035109892) (lf 3252619) (lf 828753596807315494) (lf 9887797112474035109892)) (node (lf 11745452199) (lf 85769960357916) (lf 11745452199) (lf 11745452199)) (node (lf 990904631520952460) (lf 981902374564741206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 1004418179181199434) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 11678277678) (lf 990889782341763122) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 981883680853491752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118211661586583) (lf 1004411578487455764) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 8559955859918876213260) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 1135024766928781398) (lf 103361878294588) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 13825065024) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218701) (lf 1004413778718703654) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178765) (lf 990868891083964428) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3277139) (lf 846766895268331556) (lf 1351813)) (node (lf 10773348921001831055364) (lf 1008889885857480728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237858288402502) (lf 112158239719488) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 62129454243881) (lf 105015977639996) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3154239499) (lf 878301992559493136) (lf 91267250389030) (lf 3154239499)) (node (lf 63225878454323) (lf 8264952078723155656732) (lf 63225878454323) (lf 63225878454323)) (node (lf 53331750412365) (lf 122607895044152) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 127556167467088) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 15033720928) (lf 882806689282687032) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 1135019264605519912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 122605479493652) (lf 8120901657) (lf 8120901657)) (node (lf 1056887) (lf 801717704855011340) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 7895909104260166680592) (lf 7748542345840383574084) (lf 121506572181645)) (node (lf 68723570810909) (lf 131955220676686) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 1004403883382341674) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 6936777493816350752788) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 891802892078989348) (lf 13355835527)) (node (lf 56628540137479) (lf 6715425574329711493144) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410416439435) (lf 8043744298613848326220) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 945863686705791044) (lf 7315742795) (lf 7315742795))) (node (node (lf 1225023081257508878) (lf 963859940656201752) (lf 8560172049193664806954) (lf 1225023081257508878)) (node (lf 33538930286643) (lf 8265105201110486532124) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510223377) (lf 882810539720867852) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 115461539594322) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988180) (lf 1080971125167358006) (lf 101162318168120) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 102266258800686) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675210) (lf 891817740586237988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 846753703007846412) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 131951059927056) (lf 1044942872938086468) (lf 188431)) (node (lf 516143) (lf 6862999539014284247086) (lf 516143) (lf 516143)) (node (lf 942187) (lf 122606955954218) (lf 942187) (lf 942187)) (node (lf 3424553) (lf 846758099712180244) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 90119) (lf 3277117) (lf 7305658340891777351716) (lf 90119)) (node (lf 2214830097) (lf 7896134284241535614992) (lf 990902975944425546) (lf 2214830097)) (node (lf 15369609413) (lf 1135006070465888308) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 122607492825138) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3342701) (lf 8560280132286187012132) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 981868289704280088) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625501773) (lf 8265123242996786741326) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927727) (lf 1004418178912763974) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 7453376416366379712562) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 14362001448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787653) (lf 1004393986301149204) (lf 14832787653) (lf 14832787653)) (node (lf 8389615675) (lf 122610311331932) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 112163273244748) (lf 8117459208518689669180) (lf 14698111123)) (node (lf 67623924949035) (lf 113261912113206) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 122606553301028) (lf 15101305051) (lf 15101305051)) (node (lf 17249050849) (lf 76971720179724) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3457353) (lf 8117369123332002562084) (lf 1597579)) (node (lf 319523) (lf 1080943083460100112) (lf 115455969394770) (lf 319523)) (node (lf 8486466157489704943750) (lf 918834387595395126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927719) (lf 105015709368376) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 3506553) (lf 7231970444888118886438) (lf 86321394720901)) (node (lf 16040452263) (lf 102265050841116) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 9298167937122211463254) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991568) (lf 1044957722653294666) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10268876947) (lf 12215148598) (lf 846777890384609336) (lf 10268876947)) (node (lf 31339772796967) (lf 918834384642424872) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 122605479264276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 7305649320498383061004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 1135026965952036954) (lf 103361341489212) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 16107044928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832738461) (lf 1004418176765280294) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 6567779561946705330196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 846766897684250660) (lf 13221601413)) (node (lf 125356406513826) (lf 98966247473176) (lf 125356406513826) (lf 125356406513826)) (node (lf 58829979639883) (lf 1008923970718318656) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161833) (lf 105015977803836) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 91267250454566) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 1008892084880932892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583965263) (lf 860268902083624972) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681444) (lf 7248535632) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 1597560) (lf 891813887195267128) (lf 10268893331)) (node (lf 1515577) (lf 117655797940264) (lf 1515577) (lf 1515577)) (node (lf 104575551798932480008470554) (lf 1004393987374891044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 7453313345080875483148) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 9664004112) (lf 909834884116725828) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 131955757547606) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537184) (lf 1004411579963850794) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522845) (lf 801722103438393364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268844167) (lf 3408225) (lf 909817290051633188) (lf 10268844167)) (node (lf 100617059360903) (lf 810731503863889944) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058123378647646346) (lf 9298122895628379537484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 107758515585092) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187983) (lf 1008913529116033048) (lf 945849388021465130) (lf 1187983)) (node (lf 33538661834789) (lf 8855419025868775440412) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 105012756348940) (lf 1728595) (lf 1728595)) (node (lf 1112522164304265398) (lf 120959097602136) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 963877535123947578) (lf 1044936275599753272) (lf 101715094462613)) (node (lf 66524279119897) (lf 123156980039726) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 105014366961700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 810727102059282448) (lf 108857557385286) (lf 1319067)) (node (lf 11806208975238779568160) (lf 1135002771931004974) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 1004406082942500914) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 882786898610257940) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 747687705345048612) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 927820696129224720) (lf 1044950569250865232) (lf 4362346521)) (node (lf 1630279) (lf 8855364995867386429492) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 882806688410271800) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624369291) (lf 3482023) (lf 90167738990628) (lf 13624369291)) (node (lf 1053937981793255562) (lf 810733698323644444) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458639373) (lf 8855446074954330406990) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 1004423676470984774) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 98966985670696) (lf 97862441107506) (lf 14161436819)) (node (lf 103915996995749) (lf 983080) (lf 103915996995749) (lf 103915996995749)) (node (lf 14765670596) (lf 1004400583371014164) (lf 14765670596) (lf 14765670596)) (node (lf 16980599003) (lf 127550597431391) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1008919577168183374) (lf 7748542341442337062972) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 12214796342) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 1004400584578973734) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 76973599227916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 7231952429390097743908) (lf 1409392645)) (node (lf 1368227) (lf 702645109048705048) (lf 127551134302296) (lf 1368227)) (node (lf 5973352519) (lf 1008908577555349562) (lf 5973352519) (lf 5973352519)) (node (lf 15638257863) (lf 882808887433527356) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 8117414160427787976742) (lf 7526974222789667537028)) (node (lf 1425552) (lf 119857237147676) (lf 1425552) (lf 1425552)) (node (lf 131405532717255) (lf 1008926171352268890) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 115455096930384) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 548928) (lf 846777892800528440) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 123151745286184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 81370236518420) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224522429) (lf 738667310608580620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 1044938475428446268) (lf 121506572230797)) (node (lf 35738222026781) (lf 117661435084876) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1004423674323501094) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7305649324896429572116) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7748515306650433257508) (lf 1105927)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 1135030259721961536) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957033582820) (lf 891820484734795844) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222795) (lf 10939990040) (lf 6936804527508742930474) (lf 11745222795)) (node (lf 102816619585683) (lf 8265060165114212745244) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 860278797688422412) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798452) (lf 14966227024) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159251) (lf 918833285130903604) (lf 909828285704781880) (lf 12282159251)) (node (lf 66524279136309) (lf 1080987063388209192) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 1004400584444756004) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 8560117989505461846028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 1080943082922639376) (lf 1044942872669454404) (lf 8117414157133615890572)) (node (lf 1135011022429913244) (lf 14630715482) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 123709958095008) (lf 105014769680426) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9664774276) (lf 3514795) (lf 945846087204864036) (lf 9664774276)) (node (lf 1035927981061849222) (lf 1008889885857677336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140427) (lf 9298140910026889052236) (lf 51132727140427) (lf 51132727140427)) (node (lf 1126030764498567338) (lf 1044942878508122180) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1319057) (lf 89620666974236) (lf 7748461271151486107698) (lf 1319057)) (node (lf 64324987412517) (lf 1008892086491807772) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470404365078690807826) (lf 105012756414476) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122649) (lf 127550328922200) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12416393365) (lf 13087211584) (lf 990893080876646456) (lf 12416393365)) (node (lf 66524279021593) (lf 12080119860) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 1004418176631062564) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 882782500026875916) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 819734305072136208) (lf 1044943972449714246) (lf 1826977)) (node (lf 11806492703664705568800) (lf 819754092523339828) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 1004411580500721714) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 990873288056635412) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 6789203550022498926628) (lf 1335429)) (node (lf 6510092321) (lf 8855401004873196158992) (lf 7785349200) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 8265123228703135580212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 105015709139000) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3228021) (lf 801731998506172454) (lf 42333143965709)) (node (lf 25841409253391) (lf 963856087935942684) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 9298239990318203011150) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 108859436556358) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 123156241842216) (lf 990889780731117618) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 98960341893160) (lf 103916265447573) (lf 103916265447573)) (node (lf 14765555860) (lf 1004406080929234964) (lf 14765555860) (lf 14765555860)) (node (lf 16846250203) (lf 127558315049064) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1008923975214694486) (lf 103359999246396) (lf 33537050976269)) (node (lf 138001394393243) (lf 123157785346106) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 882810541465698342) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 1044912086343942156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 8117396144929766834212) (lf 4630683653)) (node (lf 29139809902597) (lf 819738698689347608) (lf 29139809902597) (lf 29139809902597)) (node (lf 7047094341) (lf 963882476215304256) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 103360469008444) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095555379332) (lf 3408255) (lf 91265371340838) (lf 918820095555379332)) (node (lf 1966224) (lf 138548935098396) (lf 1966224) (lf 1966224)) (node (lf 1071978770998050958) (lf 1080987063925211232) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 14965997648) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 13825761358) (lf 7748515317645549535288) (lf 10537312389)) (node (lf 135802102669479) (lf 981896874993221672) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 1044940126843371540) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606779068) (lf 747674509326467084) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638221) (lf 702640709391581200) (lf 8560181070686570725444) (lf 103914654638221)) (node (lf 68723570860061) (lf 13691191372) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 122606687453222) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 738671710534139924) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3178845) (lf 882795694703280164) (lf 1237127)) (node (lf 30239321546759) (lf 123155503644696) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813212455051) (lf 8265069198701746569292) (lf 113813212455051) (lf 113813212455051)) (node (lf 16108036324) (lf 1004413780731969604) (lf 16108036324) (lf 16108036324))) (node (node (lf 13892968591) (lf 107212584779800) (lf 828755795830571050) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 8265069172313467502620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 860288693293219852) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1004423677276291154) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 107214598045750) (lf 945857082321141816) (lf 14429905047)) (node (lf 31339772715033) (lf 1135039055815114792) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 1004406082002976804) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 846753701128798220) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 9664200720) (lf 945863681672626244) (lf 778273)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1044957720505810986) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3260771) (lf 90167201890340) (lf 1138699)) (node (lf 57728185999399) (lf 918817894920978456) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 1080976068808933452) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408036) (lf 107759388057668) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 828760195756130354) (lf 3422724115)) (node (lf 64325524332597) (lf 1134992876326813724) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698602707) (lf 1044957718492545036) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 14966161496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959660571) (lf 963882483530252364) (lf 7305793462074738245692) (lf 3959660571)) (node (lf 12416630964) (lf 119858847760436) (lf 12416630964) (lf 12416630964)) (node (lf 68725987057741) (lf 990896932388569124) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067521) (lf 891789699281633292) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 79172890787856) (lf 111057922818122) (lf 1826971)) (node (lf 614467) (lf 9297978767246163886132) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1004418177570586674) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1044916484390453268) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1044916485195890708) (lf 155653)) (node (lf 1826959) (lf 8265060158517142978576) (lf 111057922883658) (lf 1826959)) (node (lf 1728707) (lf 981883680853590068) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 105015306715186) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3244397) (lf 1044925280483475492) (lf 9597722763)) (node (lf 58827831894059) (lf 963853891194765336) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132727140421) (lf 8855401038958056620110) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 1004413780866187334) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 882803388868755506) (lf 10403094675)) (node (lf 64325524299813) (lf 524328) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309182611) (lf 860277698713649172) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955257345633878072) (lf 1044956066809110620) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550643867) (lf 1008918479804039244) (lf 7453376421863937851452) (lf 12550643867)) (node (lf 33539064487979) (lf 102266795671606) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406604316) (lf 105014367191076) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8657969217) (lf 8117477196528920117260) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597575) (lf 3342661) (lf 801730898994544676) (lf 1597575)) (node (lf 15100813465) (lf 8855446040869469945872) (lf 127551134302288) (lf 15100813465)) (node (lf 963883583311200390) (lf 100063611715638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 122607895248952) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 3375481) (lf 8117396146029278461990) (lf 86321394720907)) (node (lf 11745452175) (lf 1134992876326158364) (lf 11745452175) (lf 11745452175)) (node (lf 112713499443340) (lf 9298140915524447191126) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722695761) (lf 111063492919370) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182836931263069331460) (lf 11677491246) (lf 1044932977870307378) (lf 10182836931263069331460)) (node (lf 846776247694688404) (lf 1008905279020367912) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1004413777510744084) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 6125057699778824273932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 1008926174237950042) (lf 945859281747066940) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 14362001472) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890863261) (lf 105014501179430) (lf 123709890863261) (lf 123709890863261)) (node (lf 3244301) (lf 1044912086612508684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3293523) (lf 846766895805202468) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 1080947480969150488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1008919572671742016) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 122608163684412) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301723147) (lf 918841536031588368) (lf 945847187119161382) (lf 5301723147)) (node (lf 32439284424723) (lf 9297969746852769595420) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843434573) (lf 107764958093380) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 127550328922192) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 15033983072) (lf 882806689819557944) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 1008919572671741992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 105013293514772) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 6936804511016068513804) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 8043483056850111528976) (lf 909834882774548548) (lf 121508719730837)) (node (lf 11658900734477227950108) (lf 13825409102) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1843297) (lf 882810541734133802) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7231925398996240449556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 8117459195324550135844) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 810731500105793560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478226456770) (lf 8265105227498765598796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023081257508876) (lf 963877532842246168) (lf 891806192492920874) (lf 1225023081257508876)) (node (lf 31339638579237) (lf 963856090218020892) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 882782499154460684) (lf 7583965201) (lf 7583965201)) (node (lf 16577781975) (lf 122609640243282) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028833030774806) (lf 107214598504502) (lf 101162855039032) (lf 10330573028833030774806)) (node (lf 66524816023605) (lf 11677466670) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191345281055680184474) (lf 1004411579561197604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 7305793435686459179020) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 9664659472) (lf 107759925035076) (lf 778263)) (node (lf 1564859) (lf 810743594733699118) (lf 1564859) (lf 1564859)) (node (lf 942115) (lf 860288695843356722) (lf 942115) (lf 942115)) (node (lf 3506473) (lf 8560136008302017871892) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 747687703466000420) (lf 155655)) (node (lf 4362346525) (lf 8043708236831480463376) (lf 1044946172009840714) (lf 4362346525)) (node (lf 13758931077) (lf 8265060178308352278580) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 860290895269298232) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3285391) (lf 990882085760368676) (lf 11476787339)) (node (lf 102816082649227) (lf 1008889887468552216) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140365) (lf 8855419053356566134862) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 108864469663814) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 7748524321546269409330) (lf 14161207443)) (node (lf 103916265447603) (lf 14630469672) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832787605) (lf 860280997248581652) (lf 14832787605) (lf 14832787605)) (node (lf 8255135803) (lf 120959097798748) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 1135019264605519907) (lf 8560181066288524214332) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 117659958689846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977997) (lf 860280998456541222) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248952545) (lf 990868890010124300) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3162443) (lf 8560090981101837107236) (lf 1597587)) (node (lf 352291) (lf 1134986279257047056) (lf 1044956066809086040) (lf 352291)) (node (lf 5436399685) (lf 8265123229802647207990) (lf 5436399685) (lf 5436399685)) (node (lf 6912794663) (lf 122607895412792) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479126669) (lf 3539321) (lf 7305757421183091310630) (lf 112710479126669)) (node (lf 131403384971407) (lf 10469507100) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 1080981566367072342) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194345) (lf 122609103372362) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312403) (lf 12214362166) (lf 846777890921480248) (lf 10537312403)) (node (lf 65424767508531) (lf 963870381587218472) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 945860935041040404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 7453223273088327909388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 1080987068958376032) (lf 103361878360124) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 983104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 105014501244966) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 6789140490831622602772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 125355399856260) (lf 100065759117336) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918146) (lf 117655797940288) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121032745) (lf 122608163848252) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956871) (lf 1008895936393117712) (lf 8560280133385698639910) (lf 9731956871)) (node (lf 102816619602099) (lf 7600977378459460927516) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 1004384090159480844) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389300) (lf 14966161488) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268893319) (lf 16912769148) (lf 8560181064089500958776) (lf 10268893319)) (node (lf 35737953558581) (lf 1135024762163740712) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 860280998322323492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 828739302619283468) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 810727101253877776) (lf 945863679390908484) (lf 8117414157133615939732)) (node (lf 139100905971869) (lf 14362280022) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095471648) (lf 105014769614890) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 8560090972305744085012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268844165) (lf 3440993) (lf 7748542328248197529636) (lf 10268844165)) (node (lf 819750800901554310) (lf 819738699360550936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 8265123241897275113548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 122608700555332) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 1080953530968047640) (lf 6936804531906789441586) (lf 10805715085)) (node (lf 33538661834773) (lf 981870488727535644) (lf 33538661834773) (lf 33538661834773)) (node (lf 63228026216531) (lf 76972189941772) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 120952655151192) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393367) (lf 1008913531397734458) (lf 101162318233656) (lf 12416393367)) (node (lf 35737953443865) (lf 11677925422) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 90166329475108) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 882782498684698636) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 7527082309176361648144) (lf 1044943972181082182) (lf 1319063)) (node (lf 11806492703664705601592) (lf 8265105211006091182126) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 891794097865015316) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 747687705881919524) (lf 1106053)) (node (lf 6509830169) (lf 9298086833846011674640) (lf 120952453791824) (lf 6509830169)) (node (lf 5839118407) (lf 9298086853637220974644) (lf 5839118407) (lf 5839118407)) (node (lf 7315693605) (lf 1004410481391730744) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3539313) (lf 6936741474914936373286) (lf 13624500363)) (node (lf 1053944578863022218) (lf 819740897712603164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 1008919574282502222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 1044943972181205062) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 102265520603176) (lf 1044932977064804402) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 16912449576) (lf 103915996995733) (lf 103915996995733)) (node (lf 14765670548) (lf 860288693830090772) (lf 14765670548) (lf 14765670548)) (node (lf 16980598971) (lf 127558314983528) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 909830484728037436) (lf 1286173)) (node (lf 138001394393267) (lf 138550679928886) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 860288695038050342) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 8560235083095773691916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 7453313358275015016484) (lf 2483134469)) (node (lf 1400995) (lf 8264843990133075312664) (lf 7785513048) (lf 1400995)) (node (lf 7047094343) (lf 9298140900131284402234) (lf 7047094343) (lf 7047094343)) (node (lf 15638257831) (lf 1004410481660166204) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 3416479) (lf 8560136018197622521894) (lf 918813498284261508)) (node (lf 1966254) (lf 123155772080156) (lf 1966254) (lf 1966254)) (node (lf 113813078204559) (lf 9298167939321234718810) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 122609640030288) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190661) (lf 1597504) (lf 7305793459875714990136) (lf 99516071190661)) (node (lf 101717107957927) (lf 131948912050216) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 122605479329812) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754468946140) (lf 8560027917512914272268) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121508719730843) (lf 131954482544752) (lf 7453376426261984362564) (lf 121508719730843)) (node (lf 68723839311931) (lf 119860458373196) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1044940128051331110) (lf 794719) (lf 794719)) (node (lf 3227925) (lf 738671708118220820) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 882795692824231972) (lf 2617368583)) (node (lf 30239724216359) (lf 113259898847256) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 131949449314368) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582820) (lf 1004411581708681284) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892706443) (lf 13087473688) (lf 7231952432688632627242) (lf 13892706443)) (node (lf 133603213631667) (lf 8855355975473992138780) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 1004393985764278284) (lf 6510223437) (lf 6510223437)) (node (lf 13724936103172250566708) (lf 115461539430482) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429642899) (lf 963877534721294388) (lf 8560199078488010473528) (lf 14429642899)) (node (lf 35737953558569) (lf 123153356161064) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 860288694903832612) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 828739304498331660) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1134986279256391696) (lf 107759387934788) (lf 270363)) (node (lf 138551150198940) (lf 138553095848026) (lf 138551150198940) (lf 138551150198940)) (node (lf 1153045214564941984) (lf 122606955724842) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178789) (lf 828743700665794580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10201645188) (lf 3539297) (lf 90165859713060) (lf 10201645188)) (node (lf 8486322024707295297670) (lf 1080947480969347096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 8855446073854818779212) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722712141) (lf 1044942872669577284) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1204243) (lf 10940022812) (lf 828760193877082162) (lf 1204243)) (node (lf 64324987412501) (lf 9298167905236374257692) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 122604942458892) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621122617) (lf 127558314950744) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12416458905) (lf 138549404860480) (lf 1044936275868319800) (lf 12416458905)) (node (lf 94300641405253634983526424) (lf 112162266251316) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718605901) (lf 105014367027236) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067577) (lf 882782500563746828) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 918813493921579024) (lf 111056580640842) (lf 1269911)) (node (lf 1597507) (lf 7527091336166825705524) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1004413779524010034) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 1044916484390387732) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 6936777502612443775012) (lf 1597573)) (node (lf 10805813401) (lf 9298122862643030704144) (lf 1044956066809086032) (lf 10805813401)) (node (lf 127008023109831) (lf 8855446060660679245876) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 122607895183416) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887580933094851559428) (lf 3277173) (lf 6936804525309719674918) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 981870486713860124) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849485) (lf 1135020364117508174) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 122608835002438) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182728842672787832836) (lf 131952334995496) (lf 1044932977064869938) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 918833285130780712) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 882810540257738772) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 12818743404) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 1008923977362178134) (lf 990895278289190972) (lf 51129237020685)) (node (lf 102816351084699) (lf 12483231802) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 1004410480183771174) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 76973062422540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 55528894308389) (lf 83567179005976) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159877) (lf 981896874993221696) (lf 7047159877) (lf 7047159877)) (node (lf 16577781927) (lf 122608163618876) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3506559) (lf 990883183661285414) (lf 1171471)) (node (lf 1466419) (lf 6715425576528734748700) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 9298240000213807661152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 120952655151184) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 14362632278) (lf 882806687940509752) (lf 12147990677)) (node (lf 100617327796375) (lf 1008918473160097832) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 1044916484390510612) (lf 8120967257) (lf 8120967257)) (node (lf 139104999932092) (lf 747674509863337996) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506840682637) (lf 85771570872336) (lf 891820485607211076) (lf 121506840682637)) (node (lf 35738221977629) (lf 138552156323916) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 105014501474342) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 747678907372978196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1368199) (lf 3195229) (lf 7453376408669798318116) (lf 1368199)) (node (lf 30239724199943) (lf 131951596797976) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314784459) (lf 8855365009061525962828) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 107757508788287) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 918823944382414872) (lf 8560118005998136262698) (lf 1187857)) (node (lf 8929061900174174208146) (lf 8855364982673246896156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395921) (lf 1004403881369075724) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 1044950575089516626) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 918841538581725238) (lf 101160975990840) (lf 1253401)) (node (lf 66524279136297) (lf 138546787581992) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 882810541331480612) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 7748479264659274694668) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 112159850332176) (lf 1044942872669519940) (lf 221207)) (node (lf 532543) (lf 16107110512) (lf 532543) (lf 532543)) (node (lf 876645) (lf 105014769844266) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 828743703081713684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885787659) (lf 3309923) (lf 90167738761252) (lf 2885787659)) (node (lf 57728185999397) (lf 8265069170114444247064) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 9298239989218691383372) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 122608700719172) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 89620667170844) (lf 7453331380370105925682) (lf 5570207763)) (node (lf 31339638464533) (lf 11677319208) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 105012756578316) (lf 16309215443) (lf 16309215443)) (node (lf 66527500640313) (lf 12818743384) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107144219) (lf 981896879892283468) (lf 882808886426894396) (lf 6107144219)) (node (lf 101717040857240) (lf 123157382692916) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555702301) (lf 1004423674189283364) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034801) (lf 891789699818504204) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 1134986279256588304) (lf 8560235117180634153034) (lf 1237135)) (node (lf 680003) (lf 837768491032854580) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 105015306551346) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 81371108933652) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 6936723459416915230756) (lf 286725)) (node (lf 8191210140627507527822) (lf 8855355968876922372112) (lf 111058459754570) (lf 8191210140627507527822)) (node (lf 1613893) (lf 1008905279020466228) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 122607492759602) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3260781) (lf 90167201955876) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 9298122867041077215256) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928820162629) (lf 963883578008715342) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 108858027147334) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 7748515314347014651954) (lf 12013707411)) (node (lf 64325524299797) (lf 13690830888) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361377491) (lf 1004392886789505044) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 1044957723861254236) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 1080976073842098252) (lf 891816085681651772) (lf 14698127515)) (node (lf 67624059232299) (lf 12214337590) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861148) (lf 122606553235492) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657838145) (lf 909804097791148044) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7748434241857140441124) (lf 1204363)) (node (lf 15100813457) (lf 1008885489422041104) (lf 7785513040) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1135007169977516086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 1004423675531460664) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3424633) (lf 828753598149492774) (lf 112709673787531)) (node (lf 16040452267) (lf 98966515908636) (lf 16040452267) (lf 16040452267)) (node (lf 120960038027404) (lf 8855446079352376918102) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577312605488510992464) (lf 111057050468426) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321931657363) (lf 12080930868) (lf 7231970454783723536440) (lf 86321931657363)) (node (lf 846777897163456660) (lf 1080962874132037672) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1108007568553951430) (lf 105013293219860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 6789140486433576091660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 990895278289256508) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 14630469696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 122606687223846) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260685) (lf 1044912087149379596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 8117414159328276348964) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 83570937102360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033081294923) (lf 1080977167783411776) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098345) (lf 1004423675799896124) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 1044926379995103270) (lf 5301723143)) (node (lf 63225878470707) (lf 8264979100320919928860) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523155985) (lf 12818571352) (lf 44535523155985) (lf 44535523155985)) (node (lf 1126035163082014898) (lf 127558314950736) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5838675991) (lf 16107462768) (lf 7453376419664914595896) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 113257751363624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 122605479559188) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 7231952416195958210572) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 8264843985735028801552) (lf 8117477227315245695044) (lf 121508719730829)) (node (lf 103916399665309) (lf 138552290541646) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555800657) (lf 882798991828877354) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391773) (lf 7305712375291212873748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 891802893421166628) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 7896017195049270280216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 8855401037858544992332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956877) (lf 981891931351760920) (lf 93464394596394) (lf 9731956877)) (node (lf 31339638579221) (lf 9298122869240100470812) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 1004410478438940684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 115461539659858) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028833030774804) (lf 1135014320695902262) (lf 945857082723811384) (lf 10330573028833030774804)) (node (lf 31339638497305) (lf 112161863598126) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675162) (lf 909832139095752740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 7453367388276404027404) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 138548129792016) (lf 909835983628353606) (lf 778255)) (node (lf 1564855) (lf 9297969756748374245422) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1004403883919212594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 846758101591228436) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 747687704002871332) (lf 548871)) (node (lf 6509830173) (lf 8265069165716397735952) (lf 111058459918410) (lf 6509830173)) (node (lf 15369543813) (lf 9298077846437966217268) (lf 15369543813) (lf 15369543813)) (node (lf 7047258149) (lf 1004406083345154104) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3375473) (lf 1044925280752042020) (lf 13624270987)) (node (lf 837765199679471754) (lf 1080947481506611224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162573) (lf 981897976518230094) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 108858027212870) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 1335336) (lf 891810590539431986) (lf 12013756563)) (node (lf 101716973740197) (lf 15033172008) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 1004396185324437524) (lf 14161584277) (lf 14161584277)) (node (lf 16980599027) (lf 122610311397468) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1135019269370642508) (lf 891816087560699964) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1004396186532397094) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304157569248) (lf 1044912086343876620) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 801730901410463780) (lf 7158066364012550996100)) (node (lf 417827) (lf 702645107438092312) (lf 120954064437336) (lf 417827)) (node (lf 5973270597) (lf 981884782378696758) (lf 5973270597) (lf 5973270597)) (node (lf 16040927463) (lf 122607895478328) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3187075) (lf 846767994779959334) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1135024762164019286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952553) (lf 122609103437898) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321931657349) (lf 12483584058) (lf 8560136028093227171896) (lf 86321931657349)) (node (lf 30239992635415) (lf 100063611633704) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1004418175557320724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 738667310071709708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 123156242038880) (lf 8560280145480326545468) (lf 103914386186389)) (node (lf 1548349) (lf 16912449600) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 122606687289382) (lf 139103053652125) (lf 139103053652125)) (node (lf 3490065) (lf 6936714443421567451156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 7453367401470543560740) (lf 13221666949)) (node (lf 1026919682161262724) (lf 102264782405656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 1080987063388209216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205487820840) (lf 105015977869372) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 1044926380263669798) (lf 11745239183)) (node (lf 100617462112403) (lf 7896125283639350624284) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192783) (lf 860277698176778252) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681396) (lf 12818743376) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282175639) (lf 918841538044854318) (lf 891813889074315320) (lf 12282175639)) (node (lf 31339772813353) (lf 1008926169741606952) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 1004396186398179364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 828739303156154380) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 927820693310341136) (lf 107758045757508) (lf 8117414157133615939724)) (node (lf 103916332548252) (lf 123159932829786) (lf 103916332548252) (lf 103916332548252)) (node (lf 106390194929471083827036192) (lf 93464864358442) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3440927) (lf 801722105317441556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 83572548485252) (lf 3473761) (lf 909817290588504100) (lf 83572548485252)) (node (lf 1035927981531652258) (lf 819738703118647320) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 8855419052257054507084) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 990899676537126980) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187981) (lf 107212585238552) (lf 7231952437086679138354) (lf 1187981)) (node (lf 64325524299827) (lf 9298140883638609985564) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618214931) (lf 122604942393356) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393817) (lf 122610311200856) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10805780629) (lf 107214866939962) (lf 101162855104568) (lf 10805780629)) (node (lf 66524816023593) (lf 100067638165556) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817037) (lf 122606553006116) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 9297969740255699828752) (lf 108859436433478) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 1008901982096457774) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 882803389875388466) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 8560199058696801173524) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 7305676355290286866468) (lf 1138821)) (node (lf 4362346513) (lf 8043744265628499492880) (lf 127550328864848) (lf 4362346513)) (node (lf 56630687948871) (lf 8265105214304626065460) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 1004411580903374904) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 765703201487142950) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 85766202261532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468941) (lf 9298167932724164952142) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 1044957722384859206) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 10939269160) (lf 97864320155698) (lf 1220629)) (node (lf 99517816152213) (lf 819754091852234792) (lf 99517816152213) (lf 99517816152213)) (node (lf 14094467220) (lf 1004403881905946644) (lf 14094467220) (lf 14094467220)) (node (lf 16846315739) (lf 127556167565416) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537051025429) (lf 113262784872526) (lf 8560199080687033729084) (lf 33537051025429)) (node (lf 103916399583387) (lf 12482773050) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766861) (lf 1004403883113906214) (lf 139103053766861) (lf 139103053766861)) (node (lf 3252619) (lf 945832894810177548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 828752496758816804) (lf 4630618117)) (node (lf 1466531) (lf 702645112806801432) (lf 127551134335080) (lf 1466531)) (node (lf 7047159879) (lf 9298167921729048674362) (lf 7047159879) (lf 7047159879)) (node (lf 16040911047) (lf 1004411581171810364) (lf 16040911047) (lf 16040911047))) (node (node (lf 918820095555379338) (lf 3359103) (lf 882796791798988838) (lf 918820095555379338)) (node (lf 16107552912) (lf 131951865233436) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998051014) (lf 9298239996915272777818) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 12818514000) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 13691543628) (lf 7453367412465659838520) (lf 10268876933)) (node (lf 101717107957911) (lf 8053588008) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901719) (lf 990896931314827284) (lf 8120901719) (lf 8120901719)) (node (lf 140754468946108) (lf 738667311950757900) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 88521223348365) (lf 138546787582019) (lf 891820483728162884) (lf 88521223348365)) (node (lf 33539064504349) (lf 123158993305676) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1044957720237375526) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 738671708655091732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 8560172045895129923620) (lf 4765048839)) (node (lf 25841275035655) (lf 117657945423896) (lf 25841275035655) (lf 25841275035655)) (node (lf 120410416455883) (lf 138546787582016) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638249700) (lf 909834889686761540) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745222791) (lf 878300893584719896) (lf 7305739408983605051434) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 918820093944234012) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583965261) (lf 860285394758287372) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 115455096979538) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1008913530995081268) (lf 909828287046959160) (lf 12282159239)) (node (lf 35737953558553) (lf 1135030259721961512) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 1004403882979688484) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 828739305035202572) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 98965710602256) (lf 107759924805700) (lf 270359)) (node (lf 1135011022429913244) (lf 131956428636256) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1153045214564941984) (lf 1004423674591936554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 828743701202665492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10201727110) (lf 3162467) (lf 990882084149657636) (lf 10201727110)) (node (lf 31338833174565) (lf 83570937298968) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 1008918474770874444) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930637) (lf 1044957722250641476) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 13087506460) (lf 8117396152626348228658) (lf 1543675923)) (node (lf 33538930286629) (lf 1080949680529866780) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470512453668770955282) (lf 1004423672578670604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077785) (lf 12818677848) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 828750302635278484) (lf 927853678659469347) (lf 1044936276405190712) (lf 828750302635278484)) (node (lf 101717107974297) (lf 113261777895476) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398229021) (lf 90166329540644) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067569) (lf 7453376395475658784780) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 927820693310537744) (lf 990902974870585418) (lf 1269903)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 105015306485810) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 81371645739028) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7231925407792333471780) (lf 1138823)) (node (lf 10805813393) (lf 8265123208911926280208) (lf 120953527566416) (lf 10805813393)) (node (lf 118211393151111) (lf 9298167918430513791028) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241445) (lf 945860937456959544) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3309941) (lf 7231952430489609371686) (lf 81000833945388945089052676)) (node (lf 11142328850567594852366) (lf 1008892084880736284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 8265123247394833252438) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 111057050402890) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331474) (lf 10939727912) (lf 97864320221234) (lf 10182836931263069331474)) (node (lf 103915996881045) (lf 927840484519739432) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 882786897200971796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 14966227052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 1080981571400237142) (lf 1044938474622943292) (lf 51131384569877)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 1004411579695415334) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 76973599293452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3162451) (lf 828752498637864996) (lf 1155205)) (node (lf 10773132748219717271556) (lf 918817891967893528) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047159889) (lf 1008918473160097856) (lf 7047159889) (lf 7047159889)) (node (lf 15503777959) (lf 945860937725395004) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 1335363) (lf 1044926379995037734) (lf 3154255887)) (node (lf 32439284441139) (lf 810733699129049116) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1135030259722158176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 122610311200848) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 14362894422) (lf 8117450199120411656248) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 1080976068271767592) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 1044957719029415956) (lf 6510288921) (lf 6510288921)) (node (lf 140754468700348) (lf 8560036924712169029644) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121508719763613) (lf 6641530507245635469328) (lf 891820486144081988) (lf 121508719763613)) (node (lf 68723839311925) (lf 117661569302606) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 122606687518758) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 747678907909849108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1630343) (lf 3244381) (lf 891802891542118436) (lf 1630343)) (node (lf 56628540203047) (lf 10201530392) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221707) (lf 927853681478058060) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449976939) (lf 107758515519556) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080250851340) (lf 918841536568459288) (lf 846770194340085802) (lf 1225023080250851340)) (node (lf 8929061901273685835922) (lf 927827293198991388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 860290892316508172) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986667575) (lf 1044950569250971730) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 1008906383028650038) (lf 990893079265935416) (lf 48932092846101)) (node (lf 66524279136281) (lf 98967723868206) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 882795693293994020) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 846753701665669132) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 113259361976336) (lf 107759388000324) (lf 221199)) (node (lf 516155) (lf 138554572243056) (lf 516155) (lf 516155)) (node (lf 942181) (lf 122606955888682) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 7231970434992514236436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 945846087607533604) (lf 5033271307)) (node (lf 1333122668064743462) (lf 927825094175735832) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59929625469003) (lf 1135019264605880396) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408012) (lf 107764958265412) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3422740499) (lf 918820090991108124) (lf 846774591849726002) (lf 3422740499)) (node (lf 64325255864357) (lf 12080021544) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 122604942622732) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 7785406552) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 981896882039767116) (lf 7748515319844572790844) (lf 6107389979)) (node (lf 12416630936) (lf 131953475846196) (lf 12416630936) (lf 12416630936)) (node (lf 68725987057693) (lf 1044940127917113380) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 909804095912099852) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 7600977371862391160848) (lf 945866979670638666) (lf 1564823)) (node (lf 1614019) (lf 8264979113515059462196) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 122607492595762) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 81371645804564) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3244349) (lf 7231871364596804927524) (lf 548869)) (node (lf 2214830105) (lf 918813496874467344) (lf 8560280153176907939914) (lf 2214830105)) (node (lf 11953940561512599404548) (lf 98964100087860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 105015306780722) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3309933) (lf 90167738826788) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 8265123213309972791320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388872717) (lf 9298122896727891165262) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 122608834707526) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 107212853674012) (lf 882803391284674610) (lf 14161191059)) (node (lf 64324987297813) (lf 13825065000) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056095482002) (lf 860278798225293332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 120953527591004) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 112158239719459) (lf 891816086218522684) (lf 12550627475)) (node (lf 32439015923739) (lf 112162400469046) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492374438441746460) (lf 105014367256612) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17249050865) (lf 945832893065330700) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3424585) (lf 801730899531415588) (lf 1335435)) (node (lf 303139) (lf 9298167898639304491024) (lf 1044950569250914386) (lf 303139)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1044940129259290680) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3449251) (lf 828753598686363686) (lf 112710479093899)) (node (lf 11745419407) (lf 100066027552796) (lf 11745419407) (lf 11745419407)) (node (lf 120960037978252) (lf 1008923972329013334) (lf 120960037978252) (lf 120960037978252)) (node (lf 13577380161132323209296) (lf 122609103208522) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 99516071190675) (lf 12080144436) (lf 7305757431078695960632) (lf 99516071190675)) (node (lf 1499191) (lf 100059853537320) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 81370236452884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 7231862344203410636812) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 119859854639194) (lf 1044938474623008828) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 15033172032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 945860936248999974) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 76973599457292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 8560136017098110894116) (lf 11074117765)) (node (lf 98967120789636) (lf 1134990677302902808) (lf 98967120789636) (lf 98967120789636)) (node (lf 58829979623499) (lf 981902372551442496) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642281) (lf 1044940129527726140) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 91266713583654) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 9297996768450533867548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223439) (lf 12818743391) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867061) (lf 12818677840) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 1335416) (lf 891813886658396216) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1008923970718318632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 860278799299035172) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007727) (lf 7305739392490930634764) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 9297861653864642740240) (lf 8560199085085080240196) (lf 6936696433977169445004)) (node (lf 139100906021045) (lf 123159664394326) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 1004410480452206634) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490077) (lf 801722102901522452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 891802893958037540) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 963882478497087564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 107764958036036) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 1008895936929988632) (lf 1044928579018293290) (lf 9731956877)) (node (lf 64325255864371) (lf 8265123215508996046876) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553901350691461298487312) (lf 1004411577950584844) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 122609640308818) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 102265520652346) (lf 990893079266000952) (lf 10268893333)) (node (lf 66524279119913) (lf 117659421818926) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 1004413778584485924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 882782498147827724) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 6715425569931664982032) (lf 909835984165224518) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 882786896194338836) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 8117315080136474017828) (lf 155659)) (node (lf 2214797329) (lf 8855364976076177129488) (lf 115454627168336) (lf 2214797329)) (node (lf 1026932878448541828) (lf 8265069185507607035956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 882810542673657912) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3457393) (lf 1044925281288912932) (lf 11476885643)) (node (lf 1053944579064422562) (lf 10469310492) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468997) (lf 9298140911126400680014) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 122608834773062) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 548904) (lf 909824989048946738) (lf 14161240211)) (node (lf 101716973740181) (lf 16107044904) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 860285395295158292) (lf 14832672917) (lf 14832672917)) (node (lf 16980599019) (lf 127556167499880) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 891816088097570876) (lf 14698373275)) (node (lf 103916399648939) (lf 131953610063926) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853197) (lf 860285396503117862) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 76973062357004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3408207) (lf 6936804524210208047140) (lf 1089541)) (node (lf 1351843) (lf 85772107743256) (lf 127550597431384) (lf 1351843)) (node (lf 7047012421) (lf 1008906380142968886) (lf 7047012421) (lf 7047012421)) (node (lf 16577798375) (lf 882810542942093372) (lf 16577798375) (lf 16577798375))) (node (node (lf 702640716170477700) (lf 3219847) (lf 846767995316830246) (lf 702640716170477700)) (node (lf 16174669969) (lf 113260167282716) (lf 16174669969) (lf 16174669969)) (node (lf 100949364644900102929432590) (lf 8855446081551400173658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 115461539381328) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339658901) (lf 1335360) (lf 846777892263657528) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 112155286831144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 105013293285396) (lf 6510288983) (lf 6510288983)) (node (lf 139105067049149) (lf 7748371178268217606156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 123158389522528) (lf 1044938474891575356) (lf 103914386186381)) (node (lf 35738222026805) (lf 113263388508236) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 990896932522786854) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3522833) (lf 7231862348601457147924) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 882795692287361060) (lf 13221798021)) (node (lf 1026919682161262724) (lf 10201071640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 123153356161088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 122608163913788) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 1044926380800540710) (lf 13892722831)) (node (lf 133603213615283) (lf 8043699236229295472668) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 1004392886252634124) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316468) (lf 7785406544) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 909828285167910968) (lf 14429659287)) (node (lf 31339772813337) (lf 1135026961187029032) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 860285396368900132) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 8117396131735627300876) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 1008885487810969616) (lf 990899676335702084) (lf 8117414155484147122316)) (node (lf 138551150198964) (lf 131956025983066) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752589668572) (lf 122606955659306) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 6936804515414115024916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 83572548485252) (lf 3490145) (lf 8560199067492894195748) (lf 83572548485252)) (node (lf 1035923583015338118) (lf 918817891968090136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 981896877006602316) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 1004423676336767044) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805715085) (lf 1135014318682636312) (lf 7305739413381651562546) (lf 10805715085)) (node (lf 29140480991253) (lf 8855446047466539712540) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470512453668972421186) (lf 945860934504169484) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393785) (lf 127556167467096) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101715631349909) (lf 1135009371618508858) (lf 8560280143281303289912) (lf 101715631349909)) (node (lf 66524816023577) (lf 102266661453876) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 945860936114782244) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 8560172032700990390284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 819734301314039824) (lf 1044943972181147718) (lf 1564833)) (node (lf 11806492703664705601568) (lf 6863008549512073887796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1004410480989077554) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 81369766690836) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 7748398213060121411620) (lf 1204357)) (node (lf 6509830161) (lf 8265105194513416765456) (lf 7248478288) (lf 6509830161)) (node (lf 47834057990151) (lf 9298122882434240004148) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1004413779926663224) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3195253) (lf 6936777503711955402790) (lf 1155085)) (node (lf 1433647) (lf 927827290380107804) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1080977168320561230) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943791) (lf 122608834936902) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 119857706909736) (lf 945853786067976242) (lf 29139004497941)) (node (lf 103916265447589) (lf 837768490630152232) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960373522580) (lf 860290892853379092) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846315707) (lf 127551134302303) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537319477269) (lf 981902379597906006) (lf 945859281344397372) (lf 33537319477269)) (node (lf 138001394393259) (lf 112162668904506) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733389981) (lf 860290894061338662) (lf 121510733389981) (lf 121510733389981)) (node (lf 3260675) (lf 945832895347048460) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 828752497295687716) (lf 2483200005)) (node (lf 1351717) (lf 10200875032) (lf 1351717) (lf 1351717)) (node (lf 5973352517) (lf 927853678659469376) (lf 5973352517) (lf 5973352517)) (node (lf 16040911015) (lf 1004413780195098684) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 3383707) (lf 8560172046994641551398) (lf 918820095354028164)) (node (lf 16107552912) (lf 10469965852) (lf 16107552912) (lf 16107552912)) (node (lf 999912930287337614) (lf 1135026961187274842) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 6376063056) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147957909) (lf 13691805772) (lf 882806687403638840) (lf 12147957909)) (node (lf 135802102669491) (lf 138546787123240) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 1004423673115541524) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 6789149493632830849036) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638229) (lf 138551552344184) (lf 891820484265033796) (lf 103914654638229)) (node (lf 68723570860085) (lf 131955086458956) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 105014501408806) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 8560027921910960783380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3539291) (lf 882795694166409252) (lf 1171591)) (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206509478091) (lf 8043708269816829296716) (lf 129206509478091) (lf 129206509478091)) (node (lf 16108036326) (lf 909834883244310596) (lf 16108036326) (lf 16108036326))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 828755795293700138) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 9298077833243826683932) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448785) (lf 1004400582834143244) (lf 5436448785) (lf 5436448785)) (node (lf 8121147507) (lf 122609640079442) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 1135006070465912884) (lf 909828287583830072) (lf 14429642887)) (node (lf 66524816023607) (lf 131949449314344) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 860290893927120932) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 7305757406889440149516) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 100065222246416) (lf 945863681135755332) (lf 270351)) (node (lf 138551150149788) (lf 15033368672) (lf 138551150149788) (lf 138551150149788)) (node (lf 140752589668512) (lf 1044940128319766570) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260709) (lf 8117396136133673811988) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10201727108) (lf 3228003) (lf 1044925280483409956) (lf 10201727108)) (node (lf 57727112241189) (lf 8265060162915189489688) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688581) (lf 9298167931624653324364) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623630630988) (lf 107764958199876) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1812111379) (lf 878301993364799516) (lf 8560118010396182773810) (lf 1812111379)) (node (lf 33538930286613) (lf 9298239962830412316700) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438020456222074355730) (lf 1044940126306500620) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 7248535640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 927853686511222860) (lf 101162855268408) (lf 1269787)) (node (lf 101717040857240) (lf 117659824472116) (lf 101717040857240) (lf 101717040857240)) (node (lf 68725718605853) (lf 122606553071652) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 891789697402585100) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 1008885487811166224) (lf 1044946171204337738) (lf 1564827)) (node (lf 581699) (lf 819754096281436212) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 97862910869554) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 990873288056700948) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 7305712384087305895972) (lf 1204359)) (node (lf 15100813469) (lf 8855419019271705673744) (lf 120954064437328) (lf 15100813469)) (node (lf 127007486173319) (lf 918834384642506806) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369543845) (lf 1004418177973239864) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797105876965343236) (lf 3342709) (lf 828753596270444582) (lf 9887797105876965343236)) (node (lf 11142328850567594819598) (lf 1080949679992406044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960038027460) (lf 8855419057754612645974) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 122609103142986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836929063844724740) (lf 138549404860456) (lf 8560280139982768406578) (lf 10182836929063844724740)) (node (lf 846777897163571348) (lf 963869282075574312) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804116164807) (lf 1004410478975811604) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 117660831383638) (lf 103361341423676) (lf 51131384569869)) (node (lf 138001260109979) (lf 13690830912) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304989) (lf 909832139229970470) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 8560280119092047478796) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3227987) (lf 828752499174735908) (lf 1220741)) (node (lf 10773348927599102173218) (lf 963853888912687128) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12101532535098593296452) (lf 1080976068271767616) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1908841) (lf 1004418178241675324) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 10939924496) (lf 91266713518118) (lf 5301739535)) (node (lf 32439150206995) (lf 8043591149838238384156) (lf 32439150206995) (lf 32439150206995)) (node (lf 5436465229) (lf 105014501302310) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 127550328799295) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 14631067738) (lf 8560172056890246201400) (lf 1237015)) (node (lf 7010591510958326464662) (lf 112158239719464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 105013293449236) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056891) (lf 7305712370893166362636) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 702640711002193936) (lf 909834882237677636) (lf 103914386137229)) (node (lf 68723839311901) (lf 123159127523406) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1004400584847409194) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 6789203541226405904404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 7748524313849688014884) (lf 11208351879)) (node (lf 56628003266567) (lf 138548666662936) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314800843) (lf 9298086866831360507980) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 122608700489796) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389081661512728588) (lf 927848735823216664) (lf 882798990822244394) (lf 10035389081661512728588)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 1004406080392364044) (lf 7584096337) (lf 7584096337)) (node (lf 16577880279) (lf 1044957723190165586) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210772) (lf 1008913531129298998) (lf 1044936275599687736) (lf 84628054252200188107210772)) (node (lf 35737953542185) (lf 100067235512366) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407790235) (lf 1004410480049553444) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 8560136003903971360780) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 123154966773776) (lf 990899677409542212) (lf 778267)) (node (lf 516151) (lf 16912449656) (lf 516151) (lf 516151)) (node (lf 942183) (lf 105014769909802) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 846758099175309332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885804043) (lf 3211625) (lf 945846089486581796) (lf 2885804043)) (node (lf 1333122668064743460) (lf 8043744270026546003992) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 51132458688525) (lf 8043744299713359953998) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590604) (lf 107759924928580) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570453523) (lf 918841536836894748) (lf 846774594265645106) (lf 5570453523)) (node (lf 64325255864341) (lf 12214255656) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309248211) (lf 105012756643852) (lf 16309248211) (lf 16309248211)) (node (lf 113643491687329514818043960) (lf 14966227032) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361555) (lf 1008918473160097827) (lf 882808886963765308) (lf 10537361555)) (node (lf 12416614552) (lf 12080578612) (lf 12416614552) (lf 12416614552)) (node (lf 68725718491165) (lf 1044925280483532836) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 7748542315054057996300) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 7896125277042280857616) (lf 945866980207509578) (lf 1826967)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 990896933328093234) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 8560280123490093989908) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p31884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5635a86b722ca0444879529f81ca40dc95d8fd5006e45b493492d3044e181412187d70f32226c3ea879511064a9489d916b253e11b496b92d522cd4b5e39186d0a53f039481b92bb1faa00dc8b6926925a6089c30282430fa61e4443a87e50fae1e642f785ed254a44ec021802d22d6179c711929f21b2198c96b915107f202042f282870c4a0a5c8a48273084e13f494952d78c0a17b42f48841908211a294fd2690bde179c94f52bba2da49a4072903725a617bc2f692a52276010c016810521e61adc302916b25764b5c11fc227047d4aee072903724d217bc2f38e211c4609dc850826f054e4aea96cc2270066091296bc7d70f32226c36887230a1e459a96ac49722b6454435186610cf54b4e2f785ed060e0bc47ea90f3007e041401652d1807a03b405947b5844e091494a82f10f6a3f52963c22725470c0c12247b5820a43ca072d2690bde01048b5861f227618140728f4d092600d43da92c52546091a962c3f5080d4a8e16f861f227645ac24985ef0bda010401680f322da18142f4881b103a1e443ca87ef11064a8c18890f3045a1adc164838105264364961c6630cf54a8e8b5916d22561c942ed47b5a54645aa072d2690bde17b4020802d22d6187c89d80e522564a3c95187b4a583086c0ba47b5a2d645b439280ed0bb6187c89d83f5008245b42f788830f2a207494c824700da049c7ea40e5a4d217bc2f68041005a03cc30f913b07ea45ac8b68e211c4603947ea80392582064c0e29167091e4a6440f87990f6a048416f8246a583010496340e5a4ee06fc08080e5015d49a62f78013258645ac960912b258a187c89d803924d23f52962d2c3206e00cc7a6916b25824b1489552c1a5824364961805d2292189402d90a100b2015c028801f0026388471192d325a240da969c663000208a48b686050bde17ac13b8303047e1f4c3c887dd0fca1fbc133828924ce0c9c1c082dd21e54b0602d90a1045245b430292d3206e09dc18192c1047d4b4e961805900ae004c7108e2325a3187c89d803500723d347ea80ed259f02bc0d581b504094b361ca8204a5874b0c02d90a1048244ec02e842f22914b2e40e92c99142220a962c05900ae004c7108e2325894b1e07680aea4ef06e493b52c581da02bc0dc81af0409090611486050c3e40dc13b8240a58701748a4842f22764b0c30f9036a587007c028805d229210bc89d916b0fa61e4443a87e50fba016c85082290c4a0fdc009916d0c0a17bc2f5827704ce0c9c96090d90cc6179435b90f305ba0e04144807b01023d348a880ed093202ca960c5e90bde01748a4862500b642843e987910fba0144114827704ca0a5c14852bf86064af639286d0a57717bc2f6803f005a04040b680f100d94a862f785e704ee4a8295cc605080e4a3e242915a9083210444d928f0da21c8c8b352b78f32226c36852b38c3645a411386050bde17b42f585e71c42388c94a90eb048a3f5413b82df0606013408290a105b60b64895805b067609bc1c8802d01a208140db816d02794ac681b803322da089c30285ef0bd60fd420284930c424acc9589295048a43cc7ea82df0606041416d912b07020e3c86c807b0cc64ad614487e50f22206c20352b389260fd430287d90f3a208420352b1845a181430e903722da0bc412252af8dce05641a152ad8bde17ac188838f05b54aae21c9168a553181420352a78c3e44ec952c43922b54a8e351915aa543428494fc2a104dd4a768b5861b22d218142f3807907f2456c351929d0cf6496c227529d8052007425484ab084a452294dc16d02ce081294cc6150072101a94bc0fb02414a5630b830704894a4e37381590a514a4610681e70b921f2c45b8866a51f150c2a79165251b0fec35a80fb09e94a2e09092898fae4a1e44587b4905720ac45687a0a50b01242075283828a1b64940c1630e0222a63df8871115149fe1ef81430db60cc438087f9116e228a93ec7110ac91a0630e824880ef021c057407580ee004c03a467d8b76175a2edc6810bb619f293dc66108fa19fa93cc13d004a040493bc0ef015d04060818101040949d63f788ad11291cf634e84b88e771cec3a9873ca4cb001c0009264a4e7170425c488d8ea21a9c45a88b7111949c6456882a904b1e444125267800a000c1769266a4df22b43f2526d800a00043318286a4d7053c1025269863a091a43fc79910811e4e3c9887ea4cf0e0c35b82c88fe71e643f952658cc2113a931c22f0636091a930c82d114220fa92fc61d0495497633f925b905622b444047df915e1f7a92cc22f048d092e117824aa4af22b43ee5255845e093a929c86d0f5722443d5525182a6055c016524f82aa0544016524d82960524016524b8e2206142b2524980ce09c2923c5bd08aa12e21f7c3db07dd4916922836306960d7c5965245a48a308c1a68b34a48b0d441b38b26869f49141a7836906a229aa1a7d24518460d3c53a524586c60d2c1b08a6ca48707ac0f981cc98cf29e463a853318cd49060c0818508d148fe91f9155092644d291fc48108f6450291ec6090dee1b2287cc43d230143ae113824085c30b84875923d20920b8c87f42e1a1f20be417082f5205948f617382fd203543ae87590f9a1f20bb41819018a1f340fc17490f8a1d740bc87582f1226148ee26f84c918b148e626984d7097e283291bc21907d9) (ReplayFast.packedGroup 6 0x141e201850684d708c4135442787fe109a296c5bf0a5914ae2df852a8a5316fc294433f87ca0cfa1a1c3e506850b7611a82dc85af08d416b42db846a0b6a14ac233052910a61ff8428884b0ffc212442187fe1082211c3ff0845119e200846688d3100423445258b7e1492293c5bf0a4d491e34892468ad316f42b445658b7a15922b1c5bd0ac5159e2de8566a483100492045d18b7617422e7c5bb0b9d17562dd85d4a66f0ffc99b4f8384663e0a126c22f04994a4e2df929283a308d40e852af87ca4aba9a1c03f263204f29a0c86b0f7b229c3de47e1914e1f8298fc14f263d2136438884c8ff7229c3fd533da67a1b3a99fc183038d4cf6410889ca6770a8c0458290a6731edc44e533780ce18f4214470d846a1c4c38682dc81ab0354068802ca66b006c2f6824aa66716cc3c285c88ba716742e9533184160ec40bc81a2a65f063406482048f9320643e4531d84324c72996c713074917362d985cc964f18cc32a468d8d1e1a343014a6b87ca053419f4a3b90d6229645388a4947329ac5938a3b06ae28e2593c36f06ba2c9a535c37106b60db4535532b80b64ca601f806ca64f0a8414752f98c3e4be2992c7550eba1cca536ca7514d94c8e20183fd0a294c866118ab6a63f16fc92493130dc614aa98ec5b30f0a172494783eea6371004337860298472eac1d88b9a966b011403b43a787c60e9a596c2230ba51f9e40587e694eb29d41b58355165929d659a8359184529b65368a4506a629d2988d31126254c6600f806ca62f0b74016828b03160ea298ac7570e714c4e02d8270a62318ec31b876e858f08b4163530f8e260e9a441c78711054c361a2814d02aa01ca136c2310c6609b2985c21d079216b498543a987c60ea2985c18303993e0e33780930525301e5308a6897ef1a6c34b860294d308ac03d82888baf1e2c2eb4a6394c629a47b684791f4129a65318a6908ee3dc2534c47d14c73e147c1848f1ec9298693787a0869f0d3c5308a6317e20dbc5fb4a6386aa0d746034a61869e29a4530835714c54c260a78528a60f11fc23d91dea60b00d4203530384560204144424f845e093a203c611080d4ad624986110cc60fd4115807b006a4ad2410c8651041093630f804f04994c0607d8037060e4a5497fd289023d1ede43287b6a5fb1ab4355876e848f011c12352fb86e21b3a127c047049d1ee640587b8a5f3013c12552f78be217cc38e52498c7a492225cc5bb019e12e297ac77907d94bce30787250cfd4bc63098663045601ec96c828725df49bc3e952ed8d6e03e408f82c725d71fbc3d852e987fe17042df84288fdf22b43f752e7845e0c6c025824ca5cb4b9430b861323c54b9682b860f20b14b8e0888506865f0f7c19750d987b64362970c33324914b7e8e684931f114b760448464a5b706140c08464a5ab20343f4c8b70fd11f1645987c481731c3c3868602816b02d400a80b884df08c413752d38112119a924c23124914aee7be91d3255246fa7becf7d08f611e47c74f7da3f2124c7be52b983ba037a959c7110b321ce2958c17b0a994aa624084791ecd1cf62e080d90e794a9e0448468a54b19ac30152a1a542474c2488f8ea543123c24a8f66a53f3e2c90e8493239d4a762d9821921b2172c947c81510df21c443752698c3a459e023824aa1b308641f848838d1a1dba420c5bb0b3e174a3f2c5bd07c61c6c3b747b5809a103a0e8c6c302220b620e7c1cf03d207423cec5e5108219fa3cac2f301f204823c8c60d048500362f585ef0c0a00348b4861d0c3640dc8b5913b22da089c01d92b11e9a1e74963912b251e4a5412287b51faa0b7c1789269008a06fc879881b103a0b6c3c8879507020e3c3f2888321b2198c144867f00f20204391915122ce126c05b528f801a45a48b5861b251e44ea3cec00d22d2186c89d916b251e00348b487d90f3a208430d913b0c3a0fd481b803b255149a600691690c3644ec30e916b07ea40dc01d92b8a2cb0a5c06d82b48fbb1c4c3b747bb838a02da3ccc7870e65178e96487d48483211c45b87ba81cb1c8c24a867e801b45b42f785ed0bd6179c71080e5003a009403c800d0bbe17842f186b50d6e459487992a52276187c81b916b0f324544049808921b23d3401992b30fa61e443ee87e5051209041c090a105ba09dc193826700aa452421385210a3e0d123ccc0e5254a44ec3cc916a801b45ac00692a7206d0036072863f046e18843cc800c92a31794420c881115a21d23ccc661253a11cc8ad400d8c7e08dc31080e522da18148a880891e9a00cc00690a104821f943c887d325664b6417890f2848303948a8809321b2198c1138079003a17bc2f38287052e09ba006c0e501123d34019809321b2198c31f82370c42089c03c8025003a45b430285ef0bda17ac2f3862704ee43ac3e987910fba1f9443a82890bca0e0400683f707f6099c8a49165064e109416e845921e6456c178850d091a0c844a840e5a2da18142f785ed0bd249a40729037044e4b4c952913b008645ac01692bb1faa00dc96a929f2142189c12087d30fae1e443cc887511364b5c8b3884107f219842f2529fa2da49a42f785ed01ca40dc96992a52276010c01692d525763f5401b916b044e18142f485e7253e4a8413790d9052e198c12287d30fae1e443cc87e511360a1c96b808122ce21068a884971081)) (q (ReplayFast.packedGroup 6 0x5249b793ad258d500627c85630a5211749284849803e04f2418c849106120de3e68836a7ff062410253fd83ea49ca9fdc045015d4fe60fa8566a7ef13e494953a1a7420fc29fac03f260200b29f9d30100d94fc63de881107e14fbe31c8426a7db08942eb53eb8f12173a9f4c78b0b9d4f9e22a85d10b9e07a43a98566a7cb05340ba4869844a1742420c85110d1087e10f878b10814eee10f85a327754f8e1f781a527c31f1c40a53df8b4e129a9eec17f030200b2417c851105d4f6e05093d98cfe4f5e3d48888a7ab1de41d99390a7a71b7c3b753d1888a4f3e34584aca79b1af43b7429d8d160a729e5c04b24a94f2640a886f0b994f1e02e806ea78b13e42b2875d0a511636388858d0e714f0e3c787d304894f063c485d2a7070efc9c153bf8eca0ab29dec7770b954eee3c585d4a4d716fc93553b98ef21cb61f7872d276f222c4074829905221b29dac12d024a00b29d9c50100592126424851ca69f1e249a753b18f521f429afc21926bd4ebe9a08162a75b02b409c81c88b431e242d09352a75707749c853a98fb6208a9d3d2530b994e9638584450a994e8e1f693a18f7e058a9cfd24f06894e7606384aea7371c6c2b453998a5e104c36e81470a394e5e272935ea72b05341a15393808a02c29c8c3ef26c6037a9c7c14d06894e36319938b80b609ba95cd2b903494d463c59350a7131a4c35753878c6609ba9c2c14502c54e0e3bc83eea70306142b3537f8c7a109a9bec21f0ba14dee0bd857726f31c1c2a653778ad617429bac21f0b3e17429b9d2d926e3178c33f536f843604c40e4536d844a4dae2cd85d48f83063c38d85668d531f0442b46a58d521d0c352536984164d9e3c183eea6cb089433e53638f5a2052925c5bf09f2492a9a7c5a5269d4d863c283eea6bf1e141f7935da51e172a9adc7ab01c14d660679246a6af223c3535355811202da9a9c2250ba94d4611285d2a69f087c2ea47bf8f7e20529a6d30100e11ebe3d780e0a6971a2c14f53498c664c4a997c61b264f18c432a531f90fe207a98bc7070a954c4635082b8a61b088c33e530790421f3a3f3c7e70fa14c16025861d24a94c0602b805904094bd63cd87ce9127079c43d47af8f5e224a976c69109754b5e01e80af259f007403652c7814e00b295fc6910d5d4ac60209258a5531ddc950c57d0b910a06140838ca53f044436182daa53b08d498b5279808a49e294ac045259d4a462d99290a50708c498f527f87ca4c3293bc231262148de11692ec94db14e49414a3986ba49fa45dc60f25ad22e630b92be81cb183c07243db87b64a7245bd2a1253d174e2dd85d2916b16f499748b389024c1a458c4932609220e3878882915f08c499348ad947229b2453c3db25e922861139300880f0fd4203489b8b6a4ac2448c037252921c630b92c68f23089c3c8486588e64aa242ac03d24ed1e5601c8794847b089c11e43f187b60fc214ec3e105390a161158284851308ac144428784560a1a229c3f908a5172e2d985ca86630f7c19842678452099a131c22904c509961148264853f0f8414f444f87f2113a121c227048509161138244859308b4164481987b648da1f6c3db07d90fae1ed83ea87d30f6c1f444f387f613ca20cc3f7083113be1fd84ee89ef0fec27b44f187f613c22a4c5b50a9115362da854c895b16e425647cd90321f3240bc819102d1f0640c87c08f5f20643d741e790e2079a3e3c8710f8d20d64388834901721c442a47ad90e21eb23dfc8710f7d004640580108fb7202c3ed47a990161ea23cdc8650f35218643288608f4f21943d3484390ca210a447c891111d20ce44888329053224441447f7914e1fda424c8a71091209e4538826911722cc458485191662142401c8b3100521e645b88788f3f22dc3cf484f916e213a423c8b7108d200645b88008ff322dc3fc487d9116226a42fc88b10bd202644588088fff222c3ff485d91422172416c8a11059201e45088068f4722843d14839915e20e243ac8ad10e91e3e456878e907b22b441e475191721d4243dc8bb0ea121e645a87508bcb21e42f2487790ee179243ac8750bc91f4643e85e48f9f21ec2f241e78f9e079a3e6c7d103cd1f2e3e681e68f3f1f2c0f340118f3e00423cdc79b00211e5e3cb80108f1f1e3c0085347894e11a2951c2270c1e4a8a1c5c3dd07150e361ee838c8a9716d42a5451d8b6e1472257c5b9095d48ee26a923a889b0fe4226445187f21142225c3f9089513d61fd84f48b9316cc2e4533b84664cea999c21926654cb61f1932ca4fb16f493e45d78b76175a596c5bb16594c563af9314a62708c498953098b7e4c2298dc23326354c3e1f1930ea61702ac98552e18c7a4b82123c22f048d43663c290d8a607199498152db88024b6a96ec40125b94b8e36192e2a54f1004953529987ea4a6296cc61325b14d1610f88408d0308bc34052d388024b4a3dac3fd0f694a161fe9284a497166492552638096498a156c3e7055909261178248897b170425e428d84660a32148c23305210a3e119828e881f0ff420745618b7a1582235c40108d51196200846488c7100423144b78b8212da25ac5c1096912ee2e084ba86830f941a0434587ca0d121a3c3e5068d0eae1f183aa874b0f8c1d243a387c60e8a138c23104e109ce1188272852708cc14942d5846a0b5216cc23505b1) (ReplayFast.packedGroup 6 0x36eaa54d48b0fea351ca478daf06ee0b7c96c87d5259203946dd54a780de528e00e80b0a91f0cac6838dab291d51e63e987d90faa49c43d392c9089e027c268867a9b57368c21b8daaa7c34f840d1546d80fa365e3ec87a70141364e2a792a69b1f0174213468981021994228432ba8da528c3e987ef0fae21f41bb82df0fea351c01b87d90f6e048408f94791b760cac105837705be1a2436886cf077e1de41b78d9707da364c408830b0ff6363ca1d82c6a8f31fd4a3c8d46a94b07141e954a38fea351c01b94790fea351c1bb82df0489528697f8244a93f1bd43674931832624c2a3ac3e728e90cae3fa8d4728f20cac6dd549d87962aaaa21c3b917290cae3fa8d4706ee0b7c1958037048a1f5c43e87d90f6e51b41f2868928862e12344c6b70d12363aa36c0fb01f2369c6c58d8ea8870ddc16f86cf0fea351c01b811f28860d746c954438fea351c01b837705be0f9408f937182b60df26c5c3e307ca32fe08886c305b93096021840e92631c7c1e9468987c60f9435886b505ba04446d3432b9a0e36dc3fa8d47184a36ec30b868906564dc466846899b760f8c38f872307a6070c6d7432b9a0e36dca458377184a0c4c6c78dbb0d6e1fd46a383191b260eb416f8cbf0ec60f8c3ad83d907ca0f9c04b81bf14ea0f4c6c587330ad62d8c4988b95170a2aac1c483870656069c3e18bab0c2e089c379835b10f208fc3449442984b51b46c783e307ca041416e86b10fea351c1bb8dbb0c2e0c3c6cb82df1b6e1c946129491a56e1f5a612c7f51a8e36ec30b837705be309411f5371a9161fd46a3837705be4b64a489370a8db365c3fa8d4706ee0b7c6db946d19a24b64a4887d52592522c9798dbaa917198ca458d8aa8db51b46cb549ba59219e2a4cd485013d524624a94911b5d51b61f18b9514ea51b2a4bc72517bd1fd63fa949587ce520e07682b094eb0f8c1f394828feb33441bb8a75063a341c01883111b1e36eca4a8d9305be525c3fa92fb1605525e6dd8615293129d66688d97292a364c0f781f707ca29d468381c703322a9c5558353151d29d66dd94951b260ddc025925f1b661bdc1f1932114ea04bc52e4a7587ca29d2a4ac377062e0c3418d8d971b76363c683949519a2525ca4cd2f91b31525e0cc83f50f2a4a1c40f88b11b6d52563b6875b07ce49a4a3a47f58d6e03e462a82c70fea1fbc3db8895023e0dbc3674c5586ae0d5462a52fb8d6e03e4a4a82c70fea1fbc3db889525f6047aa4ac35906b6315608f93390d9d30966cb8d931b761d8c3ad83e51b6e1cd43928c2506b63152a49c1bf07995246249948f8a1e3662a46c07b0141522e1f183e70cb6198414a80931b3d52261c194878cc629a2a42c7a30fa9520e043828ca903047c9448790a8f700dc08f92890485519e35c80ff09e52c66a39824286ef0ddc6c79467163151ce367946990fa1f5a1bbd4691a8e0f9458c82ef05c6341c6c9817106ed2c661f28b1916d951b61c18d8aa8d351fc6c7824d1b3251ec58c83e51b7651a46839473007251b45f886b7058e1fd43f787b7112a047c367815b06de0ddc6c9547f87c60f94a3ec2d705aa17ac00b9254a8db519c1798d8ea8d336ec1f183e5280e51b4a348d8ea8f736ec30b86151a8e09346cc54798c2e36eaa3bc6b70d9d51d635782b2a8e70f8c1f280f301f20b546c754718d9e51be44f946b8fb6091258cd46b07ca2dfc1bc8d9306ae0d6c58c546d9b760f9402592550c3a36cc5bf83790dee364aa35c3e528ce363c6dd946985ce0de46c9546787c60f9416b82d5280e17ac00b8d0724aa36ec1838d46a8cb04dc0ba546387ca0f9ca30c05b04d5517e1de88a6a8bb0f743848878a8b71fe44065391842a4e42a2cd3a921d54f3636093cca8af3f4c8b183072069069604c8209034951563c59352a8a73e640cc8ff8a8a307cc2b453cf818e4f3a2a6c86f1016172c0e9854ca88b023404184a2909702ac10e81cc8e8702fc42588471066219c25787432889032606480cb0059513e0c0817f289b01ac034802ca8974d8c1f8544982f21c241c554478eee15bc2e55445842e13842e654438fb61f42a20c4df282950fe26f84c715b550f626f8cb4a8770d740a186db066148d6a1d91730df248d2a1dc6f50df645da540cca7151614d45404ca78a6e1504653543997ae150452c4ab18ade15f455854378c8a2d6a656c53b0a5e32842b78caca85f14f4a17543582b214b2a19c21302c550c61099384a85f14ec541c52f1505482636c86fca38b298c45991c509264822633c53f18cd50b6087810b040950ae9018f9b08f64772a14c67517bd509e324844095db15e42bd856d15d9509627c8524a84704ec0e35421a72a05341898174a83f060c1e281c6a83b08441de877906c20fb2a0dc3e303060812a0cc5a9015a102c25354179456133c64d5415898e325aa09c69d01b212ea9b0c2df280e0b82512c21926c127c64f88a250996324a4f8c4e1098e284232cc34b13e1195e32b85e70cb14ae610487ad0f8e4ae206fd25301bd50460a386dd03ce1ff41974135825204d4016540f807a02baa06c4f90a51502e3368292822f045c10381a295ab2b54578857f18e92b562be857915a95026419886ca80f041416a540582b214aaa01c14f0a555006a0084f90eba15929d6c4030802158a963c1830395052e2d481f30296))) (q (q (ReplayFast.packedGroup 6 0x33546648cdd19fe03e412286b71baf1f4c3ec87d70fde1edc43e82c90f2a0ee43684dbb8c32366601d82449a4b1934a4a84470c3200ec6c98d991a7e34941224d999b26186401d8dbb1b323c6c12287d910424b142428ecc9b3303e430c803b1b3136ee30c803b04da08a47018e0711221f6441092c5090a37d26c9cd931a1e0c1c7034d99848a1adc6cc4da784164f8a6ccc3e312631f643eb87b710fa048449886d09b270bc41778d429acb186401d83f50452094c12d8d989a9f03fc35c84f49a5711e4330867e84bb09b411483e307ce09725f1c26d04520f8c1f382c507622f8c12ec25d04b61f443c7865b00f20a52689cb6f16e20ec45524cfb801e0b22677c3b316e130ce40b88aa962f0e0c5f08b1717dd2b1e6198c350ae22b1a58bc253162d33a643e888498ab126c6c94c238efe0fc25f4c3bf173919363268d5a9577064c1e6407f845201fc0298010912f0f8c1f28bef17e20ec455d47938a8a13d2339c21527a919366b484371ae5111e223864d1b0e111c3268d83088e362c3268d6f0d6a3c54666867305be356c3c994811a060f8c1f282dd002e03cc01288970da21c7c66c88bb18452f9e0c980b6912f00e444e87b71042048494c819308da02da3c9cd830bf236ec6a586630f26000c6a78d030626355c3928be910422f9c96247938bf236ec6a586631b1635bc35a82df112e340c1898d570e4a1b445f4889910864b2427a92f30a8611b43c948978bf2362c6b786b505be225c44e86d10e3e315244bc6b5112d31561f187250e46308e6ab94a51af119ce6c583e307ca0b54a0380f30ce60f8c1e681c50a2d225e410889708da4a625f4c8870cfe2f9e2428d68912f210c41084f52532150c3c9c479254e3592339cd871ade356c6818d570f2619cc6c147938ec61d6c39a464d87c60f94326947c8ce700e41f183050e4a33645ff8c09113a0ec46d3464d984652e478a8d8b05be0c441868cfb0c9a383c6898e1d1c16336444e88212532121470c464d99f60c4416f8c2329723c546c5826d045219346708e611c5e29d41fd86b519b2370c44a866310ea189c9348e708c9b0b7c136822907ea19346958cc91a2e1ad453a87251a161b44331889510ea49a43138d388c9b0fd43ad87630e6a0b7c1f280390c9a19cc35a80fb112e29d49348dd71c8e1c9466c8793112a2f7ca5983571725225e66e8cd9113a208494c848519d11e4e1f283e717d231545f346739db649a4677464d8eb61d8c39a82df04da08a431382790dee193435a94971c7919361fa86cf112a227444b887510421e4c94c86730c9933ee1f3948319fd308e78d94b91e2a362c1f18e771a7e33ec770803901f61ad4a3f8e2905fe52f41888e4924d2308c78754bd87c60f9416b85eb049d51fe186947ea977495c13254b987c60f9418a940698471bdc61186cf2672048278ac4471e2a182430a8e711ab649a46704f15888e39f43058d8719fe49a478a4447888e18643098e76a96f007405954a7807a529aa5ac017004a02c295ed2c5259619ea692d2bd090a349295ec7d910424b12223c4471b16145266cc6b52579111e2238cd9292952ce136822907c60f945c28b951dcb097414188749d5f198c33c4cd987ca0f8ca03830f05be09b41f3803b1d5e227c3ed824304ea520c66c4eaf87ca0f8ca038313061e52042f585f31d5e3b94a598e0b0df23902a59c6b1117217ac2f986551e1d3b9632a8f149b770f8c1f38dba9d5f0f941f1940705be520435886cf1df610dc766444784da0f8c1f28277292a00ec2239481280e1ac416f830f0f221f5c43e84391d9a3864354c6f70d9d111ea4a844708723492223d49500760fd4136862704ee362c11494b50f221f4c3ec87d70f6e208443e8ee5253210e421d8eaf107a03ec35a9297023e21d427984f50d9e1b441038145088e1c1c2ba889b0dee1aa40b14ee59dca10e46744ee59dca29d421c8dca9dcb00ec13682770f223b943ec88210f6e09b431383e307ca03ec09092c5032611b4a5982dd002e009407680b0a9671ac4a5954b5a92a00ec136862704ee0f8c1f283e705be0c1c16a82d7004a1ac42fc82951bbe43aca59c3f504da08a43e988750cc63c6aa4ad49519c152c633180e4a95f15142285475847e178e2f1867a84db1db43ad826d28e952b644387a71b6d3b966c58ee49a9f03e407d8d4f1b1635ba981c07b00fa370c6d98e548fcf19943f39302a95749bc14454a986ba0dbc5c2548f87ce0ac2a45c0ff0f1d52061f183e5020a0b726f1c8a902bd36ee04382949b6f01ec04f4db387c60f9c6d7c66f01260a52426c84d10f51e6e3cd84f29b5711cc33d432b8cc621d2136c26d0655369e3db81209b4719942274d9f86f6378a6ccc78f0fa6090a6a3c53f19391fd630482f30fe9341e2998cb099a303e417794808feb1adca4f479b90861f621bbc79b0fb109b61f283e704d90caea478daf1b460cac2448db686570cac6838dab1b320ddc3da8dab1b320ddc6d1948f0ec61db43ad861b1b661abc6db87330d4636ec63d43778fea351c2368db70c26522c6dd925d1b5636643fa8d4706ee00cc6688db72916523c24c8d9f000211b46d7832b1b4e341a1bbc3771b6d369e22885450a1a369a1bbcdab1b32523c6d787f51a8e0ddc16f94a919a212646cf8dbb24f7184c12285e324f536eea478daf0e46) (ReplayFast.packedGroup 6 0x4b8c6d88def08921ac42f5822d10ea225436782df05e209246af4d0783fe16ec2df87670b7a328465889a70a2214cc9718db1151217cc0b883432625128667c811b0c1600d499c88230fb6341c25086f70dea388c70092631aee09dc3c882f127aa37f2700cc851b59128656e84a09acb16fc2e08dad266e3a3a683c11b08763bfa642c03f02e231be02d807295bb182c2ef86270c4a29ec01a85bf0b824ce440f887d0d921c8c6dc93371d2d29ee2df85c11b7a4cdc74d44a1892200d430583f5012e16fc2de8d071d5a3bfc99c881b24e23594288840325c6382411688750892128463744498b7616fc2e08449192632142b8853315ba04c453d4db18b7e16f47664d658b7e16f42f086b11aca3b347734d07806a182c99c881f10fa341c2884d3d820a0b6a683c60b0b7e16f420192e3020e141c35885eb0d921b3c39182df279636141788e0499f3046c776843518cf51fc74847b38b7e170431386251b624cdc74847b182b6105600b9318823750d47628415023633e42468f1282371054236811b0b7e16f42e092dd1d5211c478285091de6341c76f844528fe3a5428d8f0b0a7e321220ac4151de51e8ea1e8cb2882b1e8c20a8e751e32046c3b087590b7616fc63387b1093a1eca633c53702351e8e08d8ef30a6e3c6420a8e7519f23bcc3ac8d070f463aa408d87610b7616fc3d884970f673c147628f130e6617143918ca88f63056c2dd85bf18cd1e8ea3f8e9502361e8c78285091dbe146c3d884ab1d891ec62df85c1194e32123d1c07d28fe3a541fb804307fa046c0ad85bf0b7a151476f92e30a1a380469e822d05e603e4018819b02421ec43d9878f0f46014404e80db00d91e5e43f8796a93f084c9f1c77d25d317246a3ca3b0e01319e6338c629a0f046c2dd85bf0b7a3bcc6a38d071941351e2dd85bf0b7a14e46a3526588f2198441f887f105a207c2288001080d3c5602e92e88237046ca1a4415a7c63bca08dc11b1dbe3c54779851b28fe3a5208dcf131e32183c1fe811b1d5219841fc8f150b7e16f4971850d1c0234f411686b701f20bcc2848f0508fa22eca3f8895113a3a5493888750f6e1054932811ea8ff16fc2e08e18a56f4adc40f53d5a76e14426ecc47b2589366696293a91b31046e2df85bd0b8251e46ec93d51dbe51f408d8d3d0a1a041c2858e750a0e3c1478c85f90c2a11ac0448cf9006a4ce440e92c929623c4aa3ec5bf0b7a17042328463004a36062fc850682373c4c2368d8119f200c4a3c8dd900f616fc2de840127aa3b7c9718e0101f251f473a84971e0a066c05087a5250e046aa3ecd8119f200c42df85bd08024f5476f92e31c0203e41fa8f1911620bcc44bc897104536062df85bd08024f5476f92e31c0203e42e092dd01123c4c236849908d639d42f4861100724b1441187b9023e0b7c177824f1b0151e62de85c128b3024c337846aa86b3bcc73a93e3886e3b129eacf151de6146c2118e9494fb00740574a7b8b76170453d853114f94ede2df85bd1ce1108e2df85bd0b82108421185f1003a11aa9d5c7610eb21cca9bfc38f07994d5e01d945925894ce624892c4a5ff03e435b8617006e047c975d3390da1295e52b856f14bd4af60ff81f10a1e05d214ec0c705393c2e2df85bd0b7632742e08c8118c64b74785525da4ba4af294bc5bf0b7a15bc2be8ade9e2b3c5494b52bd8b7616fc2e092bca52f3b142dd85bf0b824a5c95ecc810992329294bcec524bb137c2df85c1098e320a78ac76b0eb21aba787d35710253c2e2228ea89dc34edc3954edb8a6a14ec5a34ca78b7616fc29f8ca69d9b041c2834c158a723052738c40325c538f619382c69c530c1c1214cd399ce4cdc6694e1d8b7e17042178ce71c33017421147758afe137404c82090eea0efc9d593e29c1705143bf836f2741381e38d818f07511cb63bc87070e59380e3308611257937d6033937e9bcf0f1c98747dd8f0e1f726ebc0f90d6e0bcc08f92eb059136ae2a0811e9b3f1824a4f4d978f6e210c08f853909e5364e3198abc9acb01f423f94ae9a8701f433094789a4b18c42124d0f85b633fe2fc829299ab0e3c7c14cc98eca1aba4a8c95117dd331e1c7829297fb185c1818d9704892fee1808199251609125f8c66f08d12fbe24686a30cf52f8e03e8481013d2f8633086a31b55113e03e8661089d2c5e1828cd9033222743db9296957b0ccc138444f8902113a44bc7b9023d201e97f92d886f71d743aa8734865b1b9ca1a419780fa1984240925d089d065612283c3100e1f52060c64d088e5254692861900760f8c0f781f707ca0c8c6c98cc90182379c70382450fb21f5c3db887d032a225c5f78bf1039616ac1d98bf8832b065c6f38d0f032a06741dc83b11bfe1b4c604859d1bf614ec60241959a1e07bc0fb8123032a2af40e5859f180a14f46fd419582b60f940ca419787c62dba0cac3551b3d030630c803b07ea09b41f183d907ce0dec6a18e4d198e03e412287d30fb21f6c3db882102424b140c9819d032e065444b8f0b065a2c5c5fd8be1077e35945ff80c10b3a1f345fe887309a61e142e54b178326225c1c18be31bbd0dee13683e307ca0f9c1bd8d1714ea2c5c685437b8d6e186401d826d07ca03e466a82450fa61f643f787b7058e047c194815b06f6382a66ac0f90d6e186401d8dd7048933266c986190076)) (q (ReplayFast.packedGroup 6 0x206c43a86270c4a35924dac7a1023651e44da8d8c95bb1c8c36449b58f42046c4da86b11b62369458c8efe936b2ff43d0811b0c0e1d843ac8733136a373c56e87b2936b198c1158607094239bc74084950e4626d43ce4dcf87ea198c1158dce9b4b198c11586071b4a0fd468687b31db21ad46e7d30711613696331822b0c0e39942508da51cdd2ff63d08bfc9b4b0fec24a87230d6a1e725fed47902362ff437a8dd31cd63bb4686c3f529624b2c4584bfd82362ff4735842f08463a3a5fec11b163310ec74047a18236187c28787a11dfe2c649738da096333c3408d876b0eb216ec3578ed10d46171465c47a18eb21d84287873328f2046c2dd87a11baa374c39186f5197a17146e747a18ec21d6428787330a1a51e408d87a10c3e4f2a563c61f25cd1e86331822b0c0e025c3b081f103f20b7c18e83150636508c1d48da10f420fec35a86cf112a226443a92c901ca1eca3d0c5bb0b7a38fc76c8df90e4a0e0c56344eb823613ac00246438d6a1b3a224c00502361124275c4231d2e10d477c44498c86046c30682270cc61e8467c84491a5a34a408d876b0eb21abc27544498f42001408d80970ed61d640f881f928fa342468f84971a5234dc0e486a30d5e112455a44eb87f616fc2de86a312a22f242758bce8f43190c00287a10b7a170423185f108ca009400e801528f2046c3b587590d5e2c6424a848d09263af42878e5e9633198c019860d0b7616f458c87d90faa1e9c964948d17de19fc0c9871f0b5e343258cc6630066183487592d904f609dc16f8bfd1de62c625fec07b1102221c93787a7050e523414b819304de04f40b88d949633025c3b081f103f22fbc33f8e1b1b4a397c38f8171157a143c09e83ab079e07323d0c6430cc600cc08d860d08da1e840c9948d0f521e9c44487d90cf6192487547a188da190c33180330236183458c8bfd291a1e843d487a724de22243ec948717de19fc96c83810e3e0b7c1e88e3a97fb00145fe8642996b32d42b88cba9a1b198c03d80331d7a380c440888724de1e9c6864e03a9623b42686c28722ca36da5fecb1902361dac3ac8d0d17fa125c35785a702363c2c6d08bdb0d463c625fec46d0cc618347018bef0cfe2ff475e4e039102222493787db290e4b641c082df079934363b087590b7616f468687391c8a2ff46eecbd90ae22f4a686c4971de638ca5fec5bb0b7a15dc5588bcc963311b403d803302361dac3ac86af16322ad45fe86a31da12c66331860d16322fbc9798ed096332204444926f0fb6521c1da92d88c870014a3c8d0d28f200cc6ee811b1c063b7c6ea8b190c1a1dac3ac86af1b9e1a8ca1e85db11121f6c321543d8b7616f42bb857d195d3b7e08d94790a1e3632701c495092637542878dc6963300cc30694790b7a170470187d90faa1e9c96480a100f211ac32d8b189c0700cc3068643a1d609ec3218dc0963351e458c4d8d9de6371a58ccbef1b9d190e019860d21d609dc6428d8c8c8305c409e44498b7616f45ea8571179d001e082813c800b1124646811b287a00140038b190902143c3208d5f1c061a8c6b64641a87a1984002811b0c0e142c113864107f21f4c3ec88211bb2399474084a10d6a21d2320c11b287a181c00290eb04ee09ec11384810cc20fe404b876b0eb21abca4b84a325463b7c35a94a50c86190463c54a58c0e254478c4edf8a1638fc76f8e1ea92f181c7688a7b17c25246255888124e2113a789d47f1ac52c66002943d1ace046c7568f13163238da789c50b1d421ad4303872525460c0ca484b198a163a8408d860716323b7e18c817106fd2c6675686b50236385c13d86f705fa2c62003c449191a001408d943d0c0e142c025850f000e3b7c789881f1d423ab443e92630d6a385c37b86cf05be4962789c449191a50f4330807d0a1e001c24980050236181c04b85bb0b7a3b7c411881d0f524b24050867f03261c7c70040078096046c3b087591d02498c92c8e13063a1bdc39a94971c65001601a80050a1e3962002c033006a50f424080050a1e357a002c661000e0014017811b0c0e142c28784a11cca3a0435a879d0e4a3c4aa1ec11b0a1e3bcc73d543585fa2dfa9d3c04b26330c7492c4f199de6397a789d259063a38ca785c31907ad3c1677386f71c3d3bce21d84391d713b7e6ec92c5090e3a7a766c6270c4a352499b8d629d8b08643c283f1251e4cca700c4a30b5d342621d8d32889311246464cf98b7e170431386251a124cdc6904c8d823634cc41bc43528fe3482224ccf9089220dc700850d02363234754c50d1d52151421a947f1d113aa62dd85bf0b7a32c474ac52f194132362dd85bd0b823b5c2a28cb1191a3a462638eb89c0333e422488370a1a046c70086f5023639d6a3f8e8f08663ae2700c5bb0b7e16f477f8ee70a8a14ec29a8c9c9b43368437b86f51c45368677f86fb1c5920de08d88371d4d341ea3f8e82906f10f474f44ed8b7e170431386251b424cdc74144ad906e12b220bc4ed082e1e3a616d3a701c112862df85c10c4e18946cd93371ca5112667c811b0b7e17042508e591d0239ac37a8449185a151473284351b62394c2f98420985b366c73581ff0b7616fc3b385bd194232c44d385110a664b8c5448def068e05c461683291c2511267408e6b0dea18241fc85bf0b7a170499b8e530c4a341c2a28e650806) (ReplayFast.packedGroup 6 0x89c44848198f0a20624b7c04124bd133e08a84ce9213033c97648fb9a8236d247cc8fb11f225bc1d8890891f30ecc1df88f891f7259c4b983b911f54cde49c84c712814cae11a823326330f3c1eb818307554c1e024849926a9366630c8d98a5c701ec3318286a517153c23452638dce501291ec62d0c5e1dba91cc61b1849482636d832ea2cb06142b2435986b250ca7e5c5f50bda193a78cc64b0c8a246a511c1f303d60722506cf19141a132c2718c90941b3c6450684c914453f16333846a9e33138426f84c7141d3c5631a842498b301841024a03a4723c5450184cb18b13c5627084c713f93c3678684e109be134c5024f0d9e1a288c26a8a029e1b138c26b8c729e13132c62140cb843a032c10242658c4e0992782cf0505de0c1c88a4f059fea0bc47e34ef39de60bc41778fea9de73f14183910c9dbf3b7c89183071f953b7e17882ef2005389e136827704ea389a76cc1f903ee3b369e682da9d531704067820491c715c42e448e191c2238c3014e1d8a623872737c85d107d399634a86028b17162c9f343db8f0a0f6a725c0910aae11a26ccc03b1b31391604382929c7f1d5c3af87329c7b088445a944d1c6f16f49ff4e25841a068a70ec77d2411380e439881721b137e623984ab18b537862848eec9bbb3ab4a3c8de09bab1adc1634dcf860e0bcc6a84da9957a369621a8e748f2703ec3c94d8d806e4a2c1214d7b837e2cd2423c8471145359617d824294cf00f402d8a669a8334dc6d643d5871e0f5269bc4351579348e0128017015d347e2bb8ae09a130ccc1bc4abda8fe3a1c55e876b0eb218fc35785bb0b82332e5ea8bfb898e2f0255ed47f0d463a5a53dc03717f51ece0df93fa8c4b192c36744ed8082092a250c03d01da01c2172c63f0c46189c3128f151b3a128464684ed1a120b946428ce489db188c31386250f66339468f8a7a8943189c31284a105be188c6ce84ed199609242f58a7b05fe0bcc6728abd1a1113b617782fb1a1213b467245d98a0e1452172c4a10c7e0b8c17285d8957b367419982d9003e2af2684c5bf0b82342268fc4a10c7e0bf417f85d88943189431384a11ac933e60218c6e99a70c5c1264a83a8d2090a2ecc8371995128654186250c4e188c25085d90f6751fc6ce84ed80b62af2250c6270c4a18fc53d86f5000a3234669843b0942143c5e987b31d5213b22ecc6250c4e29ec37a85d90bbe1b3c44a87ef0c4651fc6ce8df1262603e471e4ce9806e047a541c6270c4a347c67c8ce50c7e2a0c41b8ccb04f632340028cd31aca17642ef843b09422f4c2768a7b19d2225444f883d0fb6090c00184f50a8a143c3d94d1f8c7e2a0c64686270c4a3594286843b094134266f893371b212a0e0ff81f1022a05d431286271aca33940ae86fb0b762a2c2df8a8299f316fc2e08da9266e3a2267ac03d00e533a62ec85df0d5133962df85c11c2a4cdc6ca4cd38b7e17046694ccb8b7e17047664cb5810e0a4260ac1bf1e15299e076806c94cb299460a8a6694cb14c429f8a649937146c6504bfd82e203b49954bd38b7a170424c92dc906f046c26792f91a12347a267c4cf106e070402387610eb216ec2de8bd30b5e4c6439a4bd38236133c41b8bd31de61dac3ac86af093a046c2dd85c11cf6384c72f86a31d021bdca0a8cb897a7133c287811b17a62ff474384391ca52ff62df85c10842179c9734bd3899e143c08d8435085e39aa41bc4cf000a20dc6654a2b8cc221d241bc11b0a1e3874672432b8456181c19544cf8ec21d6439984ce89d70ca413144cf906e001426784eb19ea33f43918d0089d713ac5158af79e3a3c343948e4e94572bdc391872719fa28ac7254af799ea3c243928e4514570c740df83d689d70c7412344cf906e001408d9263099e3c3471286f717bd133e025931924c6046c57b84eb17a633a465a84cf1c7e3b9c7828cf8899f046c2dd81f90b7a17042a28bfd1c9e38dc37b92dd197a326c4258e3b099e28aa5fec11b0ed61d646918f1d0d5e2ff47684d238dee33e617c813b16fd33a66d8813b0bd64f2a65ace2b02361dac3ac86af1c362ff63518bdc97a716f45e94af78b7607c40fc85bd1a02336c0e686f7197a32dc2b88af892a33aac2a28ee2906f001408d87610eb216ec2df81f103f216f42e08ccb19f2350469b80470c0e35143998723106e4b7469183f90cc211f44c5898d18e231dc2b8854515ae34b40e592e31a221adc2f2887d247a26d468a48379a6e35046a287230ec21d6439980051996011c08d85c1106e254457b857117fa02ac4da8d150dee505c6944bfd800a332c02389b51a8a046c68a86f715f12bde0028ccb008e26d46a2811b0b7a345437b8cb692a30014665804712a226d618b925892a3351408d85bb1a2a1bdc65e48379a6e350408d876b0eb216ec0f881f90b7a072c3578d290d461e8665a8af689d716ec2de8ddd15711126025824a800b00146998005106e046a002c4eb08920014a3c811b0f4235344da8d7b12a2357c2868d711aee362430386f50d6a52c46748adc936b143c6af8951887635da3d0c11b09d6181c00294790f4226d42858d8d17fa371c2508e650456198c1fd89511cbd2ff608d84eb000a1e844da843b17f936365fe843b1b192ff62858bfd1dae1ad477f4d8d8a16399435a8e8097fb39aca3c8dd307ea181c11586631162)))) (q (q (q (ReplayFast.packedGroup 6 0x2dfaab2c2cb2aca0e9aabfc6db06ae50baa81c03d00dd27b610b877d09c2351a4dec9ed077a0efc4de49ed938e0eec4f64a13898e284a784c58f0bb127de78489f6a947004ca5154dd91b20d5c46b497192e20d544b1511f8eda1dac3b28347040a53747ffc76d0ed60424a8148299ffe4224177911e888320a42204c31959230c41dc8c50aafb4454174907aaaf7410487e82f1234154ae06784b6a9c313642668c5ca85f1dfca704a31843208341098a308d3f179c34f4a77aa5629da540d42f15011d06a9e8740aaf329c41038ac8aaef55d4abb89aeaaeb14ecaba4ae38a5e2b8aabbc52f133d55d629a899a8d3f17a434f55738afe15dc635520d8cea4832ab8c66708cd4b3604280830409378e3b6876b1bc654b496649cd939e131c4e6556f821a0e4416a556d80c21092ab5c669052155a65a9852f16915326a1e94c8995714ec2978caaaacf0b2c6f3956583e60d0aa9dd53b0a29310e62184d3098e30da621cc43097e30f2ab1c1592a760d1aab0c59f28a916962d29454aabf04fc1a34de38cd20a3a4accde30e01057e0a186db02bd236646c835d12b150261d78b00a73b131c20985cd28124e72aaec4e113b912be06384c7095d556e10583bb07d91d462dc817d0e161d42aacc36116fd4e9626093a495532aa455283b116dd2aa61dd83af155105561a1834102aa09baaabc3b3170555560c58290a4131d7c3ab93968f9748243e542d38ebe1d94169954f068d554e27d8528aaa31424984527d83e649f29a0d3410b91553e0f983aaaa9b011409e554b83060f1416583a6aa9316a40e75547846208d41a048518ebe1d5c1e587348ea321443a855458c5a193a732c6991cc9550e55a83bf17b95506a9e86028b47168c9a9553f87822aaa0abc5290a4a055c212553d88060ffc292553b846a100c361860291a7234446986029293251c4a48602928725044a18602aa730d5ca5e502785e6409aa9bc065068d2f2ea9a8bd70a5e2f2aa9ac53b0a6a2f1aa99c6450c962c3a3a0d2510a551c0e27d93088dff1c0c3a086feaa63088c2eb552f815606140e449dd898e2772a96c08b052147a690a91cd085e47a2a95c54118e920be0be882f27490d660a18358895f051c2575529828a4e8aa93c5a9094d12be20986dd095d5496a928bbf097e2ed2a92c4d3098e2eba524d15f228e10bc89b436986d20dbc1b18a4886d3293c1b48b70a83b0efc559535d8f0a08442bc935d2839548e0c285970acd16662cc9380aa430e3c147551f8efa1732815c4cb09ae2eba779c159068d3b7e76f8ef32056423a782cf0520f63ecc1799022aa3b14cc5a4551b85ba0c82a8cc05d096d40ae1798307205520c60f48564895f20c425742418482058aa8bc57d077e4ccaa8ac59b0b9d544e2648bbeaa230b2c6f3950f83e60d1aa86c78526ba2062a75cc971972130463c451d8db214727dbc7810b993bce76f8fb68ff73bcca7543318ff60cc2a2dc53b098e516aa85c03b258954262648c42aa0f1b6c1ae8700aa0b10243105503821a0812a80c435237514de29b8bcaa503132426f8bbea47f1b6c0a19280915348fc7a98f4508f23d2237ec53f0efa058c45486fca9ff05641a254fd89be277aa7dc03b048552eea5d87d2a937526c3ea526d9102222493787db24da43aaa7cc1eb0cf928e62a08a38a9ef1fe419854f5821a5372453c20b077e229aa42c851101d06a60198db7290a43aa0d3c38f064105960d381d3035105860b281d502c153ce1838d98a4131fec90454f1871e0f4a4f7c9ef06a227a2a77c77f274529ce1b88a72a9db018c13853a384224e8aa75d0671f620bcc80f54d3810a534aa74d29f068d3cd602c852c9e4f3c9c82b84871e69539e18b92b0a9cb165439954e3831e0eaa626c06704dd311662284c7189950ee3bf8211287553861f694df98661c02a63c75f0eae531aa6ec39105b5057e3de87fb114a48240af82f30df9536e3b986c70df9536614894d7802a007403954d58ee6224e36d8143112529f60098a7c832f1b1c0cb54d3835e02baa61c04529854b2e9658406a99305ac295545b84325322967c015259d50eea1d945b07d9533ea678b06905320a42e648ab914622ac3fc8817066207541f654d1872a0a4aa67c4131611533608282d8a997071405a5333a6664a3c40c54c98f0a4f2440c54c78b3a1ccaa62c6f72465530e0df813d004a02baa60d42d0a0d52fe09b83249a8f14ec6a385cca97b1b6c38054b380ba3492a57c53d149d28ee51d85cca94b01e404f549789364b4a1dbc3b7077a0ebc5ce43b7972a0edc5d6547596062c4c1d98b009e4f12142468f26a41b478c906847b1f4d518e01e80b2a89308740e3543d80ba1092a10c0f91ba9505e5898a8f077e2c0aa0ac61328e9201e01988069a8711cc6a147e787f21f9a97dc2ff25f550462db9410a80b16b439d46a98c121aa21acc53d06b12b763078adc9c1714d47054cd9860a336258bc60f162d2fbe3038bee8e87132c3a14cd1806e33429ffc3752841052e0f5814aa4ef518c93b523785e648da76cc10d1db1238e10688e2a7cf03b4a0753d1806643aa6b2c0371ac9376601a8dd88fbb0f8c3ee5339806a4ce2695c6111a552f863038be0a74b031c9e8417d82fa4e929cbc5a70e654e0e10b93969b6b0ee4a244d418b3617424b9c20b270522c61fa88b09123) (ReplayFast.packedGroup 6 0x2b1461853ff995e32ec2bb8aeea7b3493471e53ad844204bca2781c6a577053ca325291a26e10ec8af4cd98c1e336258bc031162d48ee30c95ae9fff1b7caa945d38446174a79ac61327a1166638885988e071b7c3814d978dce53fa626c63d189912b62dc84ac882f0fdc20b4c4381f6365a5fbd3ad28011a3602e8f3483531db43af876b0eca06a497e865683532fdc97c81a90d1a088462180e92412309409b8ffe97ef1d5c9b2920917ed310e3af87570eca4ffc39a4bf78d1a01a403580ed03521d94ad4927f18523c545248b29147a199c2318bf70b2222da5fbcb29097e134c62192911685292660f923b14911a360d4876529ae577c346804300e6016c02e927f0e8222b49048c252bce0032346c0ed0d1a535c25384a30b2a30a47e2468d8eae4d94aef94d701da06a43b28c291e2a55c451e8683183e2a04ac3953d0a4a010427d86210d1a2fda614c69d0d220aca60fd15b22d210e489d4b29965230a460f8c4098530d4c1b68c28983f0d6c60f523baaf210dc89f5135a2d240dc13b90a09fff17ac1928321078e3ffa862d0c504f609e480650c5a10609d48624f49891a11cc7a44f858d0628f695d88659f0a12144324683947a44d43418c40a26b0db41b88a6ea14f457c84f827720693d4e7a990a7090a12347a250a79e96124c89b4f53a2c245042438f5297ef0acc85388a9126e24d45fb50a78d3a1004af09570a1471df42e4500f88e644d253cc1851095291613c827b201d21468538277207d1a6e24884831e951a3e851916f04ee40e2341c36b14f10f7600b801f00e506a6904876d0ebe1d5c39a83dd0ed606a43b292fd27da1a4434794c90d2638fc2b595bd2b9e0d245e593d887bb06a43498e3f0ad6573c34883490eca5474ad093ed027e2a041e383ad0d361a0c5d3949d172a2d8c5d0877d07ba291234dcbd726662eaa341d33329de29620d4d5ab1e2a56f471f83490ebe1dac3ab87650e6a21441d681a924760dd4a019277298e1a6c2b5868324124f6463995692b7654d4324959717554f66a9295db2b6948ee021807300b60164a8e469b8c5a186c32941a985661d7c3ab8735075a38fc2b595bd01b61d9434b869b01da4f64adf923b29924d9432b81a9241216442318c73257654d45dc41a9ab86485c96f81a8a4771d7c3ab87351e2a4f64076869b0d2e0eb44288e3f0ad656f41a486830eca535c9b2923b0c7e4824ab895252ad24aecacb8b9ea4770eb4310923b2b8647a2af3d4c71501579630195e391a6250c299893aa6ab126c9aa559787b62b6c559486590ca12347b251c9973e565c5564f859f0a11d424391c89f0b3dc42378f84abc3009c5fb556384ee3e3291dc37d1502558c9494c91992246d421a91d0992310ec21691ea98e731cc91d8c91098e316aaefc019004201caaeed1a7087245fa78ac05d1e29576e83990b904ee4852aecc16b0409575e216843b086e47aa5a3cb53168e14e452041a9a0e642e47c490e5242a183413b81a8aba3469c8578277208531ce91d8c9118e542b685695d12081575621584392315574e11f94690da5574613b919c992348ec26984bf19211efe0b187bf07d1573e02d8636ab9b07cc2b255cb8b02217440e455b8122156c0c8409d83360484007809cab93413c85a827723a15476a8e837cab8f131c5d055c586da2a2aa8ec75f0eae1d941a3830b0e694a461a9836d185d29160bc80c7252128fea8e8a450a6228faa8ec53f2a39570e622931d2a262f52597cb0316220d5c57f4b29967e2cbc1ab8b28ab832c0c51b836f162156fe15282b2ab7b1d7c3ab83170e6956ee58183db161956e624684731f01324e2618c92aaab55545d355b78432083454a4e0b8422382a6d1c0811b4556d65818ec516194bd602a92f4947b28f459f836f165d56ce1b6835b170956c61928333064556be308860b211956b630686130c32478231bc63704dd56ae34e82b2ab5318dc154826eab4f1adc36855a58d6a1b42ab4cba907b62f5276dcedb2ad1568e586931d160556861be830b1de5567e34a92a72a555676ace853b0a7a2912aceca410a822d4a9ecc2a905654da6325864918f14b963098242a4f700c4331807b27b2027a787c03724f528ce30892e4946328cc5184adb8f063c3c9b44acb95b613542648aca95b72b4c25f8adaab373d4c23a9154ab33461c8cc8433234d55e65248439086644ca518ca312af1565e1d88b9693f71dfc4fd83f0ab2b1d5c9b255098db250ba4b8c6450d4d236646c8970988b311426f95088ea3257c4c98903130625ac4d286db0aea1d42a6ec78307e12366a6e836f11b1564e9e490d8a51f08643c285cd251e2892aaad5551565564629e8a5caaab0ec45cc530fa65a55549874c358a7650e2519ca310422082c5194ac5986a0ecc1df8ac4986b30d41d88af2ab1f044428a4fff9ffe0b72aa0d40d0b5d5106a208cb90992324aa70d4e129d525c64b888ec9c3b1c0caa04a3b8efa14c451d8e1ca38b07cc0fd80952499298e2c887329167298c8e288b3092a12448e449fb98661bfa4f4c9fb078227a2ac6c05504cd562e09d81ceab1304ecaa452a18ee614fc95055878e822a02ac2c03d0161560e208832cab030c047fa49f9a2be1bd48b149efa2b6486437b921493cf08642e640df81be172a32cc65913de27e232cc65906c60d5c4f346598cb2)) (q (ReplayFast.packedGroup 6 0x16e464085b5193a266c3af86911cca329427f84d50ac21c662c78c628e2b1c5438c860292b31a44939474d8c2e1c9c18195a483c71d340ec81e30e8a256242dc6152671216606784ba907716e42db85b318c6320426a84d7194a242450b44f780ba03aa273c0352589114e2298433087a3a32229ce7f107610e422984f710b2139c24484f1087a3b5242cc453107601bc73f843d184a3b5423684971d4a13bc930844a89cf10f47754453887a20ec21c8e6909ce122422948398932103a273ce7f107610e473486a30b7216cc021805d0a123bac081885b1072139a229c5091dd502062dc85b501021994229409f85fe1aa2037ce7f00de186c04f8f11107710f477b409f8c3e186c30285e7013e35fc77884311d26363c2048ef10b6a16cc41d8edd0a1213e478184890e4631ac9f58c7090771ad46e284ef1e06211441e850f0f72225469d8037060e03ec6d586ce881b112c42c8102813f1a8c21e8433013e10347468ed500ba142477584890206217c41d409f8c3e181435a843d1aea13bc6f68845107a143c3ed8895013e34c26f6c43d1b8a3baa04fc037013d371624484f09abb01740394d1d80864f223c8c4b32ad901be0378e7e81670224059462583824fea2c0c307000501be0378581087210dc778458180de39cc27bc43d1cd103ae0208072813f0c1c312879080df17bc2f685e90bce01bc6618e79013e11b4246848908e6338c7368e5701123154a4b92a71cc613bc41e889509ee39a42188e51007a12cc02e8d8f016200b492880eb1c6d13de0e081c51a3a336471844ef8d6a16d42db84ee813f01bc04f8e51086239a2278c5b50b6e1ad40818e6f09dd040e2da85b30b01027e037861d1aba027c73181031a3a13c4083c8450fb62242081c06f013e398c35a8e790c3a357466185ef0bda16d42d885b72966017401f810719c6371401680f3020613dc41f882d0896395c2598ded0201371602e94b3198616c40698085253633d2647c0890059041e35a85b50b6e38443e9883d09dd027e0378e790c3a357466185ef0bda18142f385b12a6a52cc02e8c8f1a3a00fc083802d00f2034cadd8ce3006638446a187d90faa395c3d392c90126027c6e284e32585384601f92d905fa38440b88072ab7702149668deda53603aca814c8f80de18746ae889100de39e42da85b30fb2323c43085811cd9323e30e806f1aba00dc1838e791cd2179c6c794b3198617ac2f486050fa61f643eb87d524e21e9c43e92c90896395c2598c5519c656ec3928e312b7a323c2a086f9100e384400780f9013e37b406d830b00ea53d40b9926aab7b01bc73c85e90c0a178435b867b1bda138c6db809f1b8a01e466355bb8da217849b9406f8c3a181421b842b2b5e3bdc7468d75296600ec98f8ed5258a179ca9a805d198a17bc2f685b50b6216cc40d882324e21f6c2258ea509662244698803f020e00b4048845908c2081494d8c6b044a01ba98fc5b50b6e1ad498f84068b031c8c2c0531fa63e13baad7c4851ded3c5e041808924e5112e2dc85b50cc2112a77ec04300e13a6613d8d64907716e42d9883b09cf139c06d80708b07066c2c144f18b6a16dc07d84f0889b113442cd27110b139fead78e7f2b763c5c77e861b08624c9c74c55bb887a3bf2adac107005931fe25d8c7eab5f10dc77e55ab8d720b1aad4c66108a1565e3c085caaa1b1c9430786788247031c09147cb8432543207ac0f701ea03e43e555078a82541a5f8c09317e1564e2908ea8aad3019cab4557984461742ab8c3cb0e753f0e00c802701653ebe7d7830705e23f0aab4c63d08494bbe9778244aaa73b7c21a87faa8171b8c295501d872e502a7d7cfaf05e64072a38c5f10bd21952647c61728e131a62098c8e959b2b342bf857315bd2b366308c690aee2b32a25c6bf0d761dbaa24c6df0ede1afc296534b891e36628b6c3170d013c6e38983aa81c3085426580e09c4704ac09c80d49c43031c9a547839c463884102474b8f06086426f959283c30fc40f088110f7a1d2a757c6d90a721c026efc59d0b9d20ae5f1882b089d376e10a944b01c114760a285390a391d2e10781628d4f1d2c3534d3f86de4362326c7870d222424076864d0b5a1abc99784a69a17186c32a464d8d221e1c35780cf01da242402e83ff0d2249cc2e087870d42036c3188d8f0c9a34fc6854dcb804e11a269fc03f00e64a6ca2785fd2481342e10e8dcb1a16072469f87329b97512439a8d3f8e1e4902685c72f03661dbc29182048c9b25bc91c871f03261d8c6d9864d0e661cd40e183cb018234fc6e58ddf1a16376c246830716e534fe060803300f6026c3d487a711121f6469f8a331d5d34fe69f88911e3543ce879916d05e240daa9ac52100ca109aa8ec6150f2a1adc97553b58c721dba096c12d024a0f9c06a820503024ed2592c645164953fe11882aca9d33e0c15654dfa77e0d1a944c21507dd25c63bd897082471a2c9e78123053d046601b824325120462a4ec13103955006038805700ba12ea677c29305592dbe5b78cef17014f2602e8070a6cf537c1f84a398c9628e26d4c5ab0e75200e3af87530d5d1fb60ac926325263134a7447eb8efe086486c853b27910e360a6837e83a71fac3f48803101a0e340e99366824720d43f6411d9b52046a001c12300060472618c6310ca50dde1bb823c958b) (ReplayFast.packedGroup 6 0x395473b8ce10cb60fe436f861325b200cc9b987d30fb60ecc12e8b62847b0b7c3a487191ab609b411483e307ca0f9c65f84471cc200cc1fd883b1a360c3c18994811c1e38bc35885f91cfa09d41478617047a370c3e987d710fa228c4648ee516c523261d983570d95228e16f83e5170a0ec41d98aa70d9604bca548a4a90770b7c3e283e507c632fc73080fb088e1c646ad81fd0ed20f9c15882b31cce4fb42948b8d10762e2a3e2c3e507c632fc73080fb088e1c646ad826d03fa1da41f387c504a60ac41598e6727da14a45b48b67107739dc29988068f8b0f941f18cbf1cc20fec38c8d5b04da111c019930301f608a41f3823d0fa61e3c12d8afa8e931d2413683e307ce2d843d4c25316011d261f183e517051c663b6875b07ce0acc4b786ae814300c40cc80a08e2b184c2f18f348dbf0f8c7c18a751caa12046704483880a22dc24384831f4119fe91b815b00e9194e0a683e50dce365c3b7834706ea0e7c76c41d58a761df4325835b04a652f46a388a303aa53da2e8c6630cfd162e025925e8ac708a497a452d85be09320c6c5bf0b820632282c6330ca513d66d8851089631ea4a52445f9d7a3bb42188c6688b703b415c44538c2e2a0cad244218d6a13d220fc499009202c220ed4bb21d50636318842080df063403741d9807a323a0c4c59b2af1055e2cd886882a7063c38d83a681731a6420d84ba80c302e4030815302ae018405c87550b1250340f585d082af018405c85b90b6e055c2c485cf0ba21e2c1128c8309c628220abc061017216dc2c58589143e173c9be85d10f1608940ab89ff09c631920abc4d70b6e286c50c89c10cea15fc78341538b12173a037c1890059018605c806f0b7216dc2d98061190226444c9815303b21074612858f09f21b8c38a81570c06116c2b0441d8b6616e403081530b6e3204a1280b882af14140ab41538b6616e403089910b6e320420e815282af1b7c0ab441d817201bc371863112f63094021858f281a07cc5fb4153a87a018605c815309f201820ecc1d91cd210ac74641d9886210dc72841a58d225512030c0b9034a11540ec806112f6078e3188d8e83b316dc2d98d7480c302e40d2845502a601842848d4280c302e40d284550b6e16cc4cc815300de0764213806103c507662018699083e49cc06980432765069603781d882a702e40378153034a11540ecc83b1b1e18c40ec41a582a602e403781a50ad207d40f1cc6324e5069605c85630b6e16cc0a9875f24e6033c50b84d70e31054e05c852d02a61d943af84b128a214a20a9c52d08360ffc05c806f034a07ec939845502a6155438a8019081e14420a9c0b9034a07ec939845500de054c0eccc2512f5054e29681a50a4602e40fd927308c211540a78153083a106c1ff929303c600b4037814f0b6207f43b78c2508a601bc73f81d90b66193c3c3845f18ee30f453b8c271dee1c94abf8c7488bf35fc67141e380de16cc00c898111ce103c4d68d7f0a8239a20d2c52d08360ffc05c806f0a521d7436f81a524e6117c22a86030032103c4bd852d083601bc32a41a583ea12cc2b440b988a601bc2dc85b50b6e16cc46481a5193a32240f1852d08361d2405c89a30a52033c3aa8a1d09c61f123a4c1a51192114c0378748934716cc0d285b5119216dc64e85b9191214b420d81e313462694229806f24e602e429487550dbe180c22b8c6b09aa1f1656f8cae817316d42d989a5134616dc64e85b91912106c05c85b103fa053c2918a870ede32c42a087870c9e3bc2296c5270a4a07ec3b284ba83c739fc03788c9034a16d42d98cb30b6e32749498c2b0b7232242298cb10d8e30640f185130a2a309402184970a5a1d2493980cf27911d262da85b3196216e464485b7193a1d9434893092a8a2a1c2a08ef083c716d42d98115026e2a1c1ae81e2834b16d42db8a01194216dc2da8a1f1402311c4648453034a166cabc851314fe04543e241a58b6e16d465181a50f16327c6238c6109ba28549ba8225159a1d242e84a019402322c464852903d619f43c5875703f601bc6128a0a9917232429481eb1a8128063aa85cf26ca1b8c3b2806f0b6a166c56f8a0098ff372c3014adf8caa1aba3e2c36f03c715040f147498b6e16d49ba8adf077e1e2c64f874903b2166c6308675277106962db85b5188e173c9b293450ad6285456f83bf034a1f144078972834b16d42db81df034a54546304a1f8f12377a464cdab00de16e42da85b71b8a23242cd95790b9e17443ab878b03d6089450f864f0c62502c63f4a1f88a63bc44bd843108164f1c74948c99b5637142da88c90eae1e2c50082250ba21424505c06f0b7216d44bd864f0c6212ec62b84d5191525ee2298dec919336ac6e2840300de16d42d885b726ca19f450081ef14161a44a2592730976232426b8c6112f6287a464c5b12896100c2da85b71192285450fc51f08364a943b74a0b8b7216d462b84d7141528067088a1f09aa2802708c4d709c631b26f6cef1086e39ca6e2c1ed0ba219f43c5859b1b8a16e42da84d509c6315c0678a009b8b16e42da8c8b18da033c26b8a1e9b5716d42d98bcc9aff10dcad74ce39cf2123401e8ce28a5b12d425b876503f614b26bac4b52a561a4450b84e31949350e25a84b70ebe4fe22b1c5610ac61d7c9fe4d3b9a864b62698c18f2735318e2db85b31332))) (q (q (ReplayFast.packedGroup 6 0x7ba12ec3e7089e374403d84471ae600cc77a83d904ba1f643d3809b01b60f8c100807f1c820b2430987d525920adc350825f0cf109762238d731dea097477d444f9dea111c6b980330c260b241ec807f1c8208041f183e71b5e3a8c1e7807d09021c7c9ed43d980fe390410083e31575097612e92d885930f8c1f386630cc237446d78ea284bb08041f183e5138107be10083e300fe0f34720407f83de34bc10083e307ca0f9c77d8305088e35cc01b861700fe09143e987d70fb621f477a872519b22ffc4ab8bf917ca3b4c6c58dfb01f21adc1c1825c80ff111c6b981ef1a5e3bec18283ad00fe03f43b1875b0e3e1cdc22785091da507be03f80fd0a1e0f8c10083e5280e37ec77d82ed075a1d8c3ad81ef03ee3ba439b872717fe30241c183b11ba22b0c53a81cc84bb09746e8420184da07f410081ef03ee0b7c1ec8dfb1b163b4c1648ee908a239042548d2f29720c3c6b987831df609d43a686170c53227c3ed823e89530b241ec8dfb1b160454289445187b237ec6c582c90626144a164c3d91bf607f410081ef03ee0f942288e4106260c2c16444519df60f646fd8d8b1da60b7c03f80fd03fa08040f781f707ca3bd4392850f1a5e113c6b9830d0591113e35a8617006e51bc36843d987b235cc223c07f25f203f21ecc3d91c820b7c1f183e7088e37446d7828f14ea3bd4751865b19e2184c24093730e4a3bea223c3d91c8209b41f183e507ce0e0c5b087a917050f660fe820103de07dc1ec83190f060f9420bc13711590f6669780f907b235cc01b82df07c63bec35b88910c2e24c21ecc1fd040207bc0fb83e5063a0c5c164c78302ea22b203fcef500fe3bea130d48905d249bc3e992d884bf1c7c1e7407f8c220fd41f183e507ce01fc6e88daf1d46198423c8a7519e200d4458807d1036208c40f92710f7221f4228844f0952097c697826105be0bcc1828dfb1c820b5c2fc952084c320f4330826d045233141ec82611bf6362c76986b501f613ccad28547082e21d4367811f0db214743908629109909863f782290d6e03e443a878f04c2375212fc7db04da08a412f8d73297237ec35b88750c56189c74594b31ddd097e1f183e525b20b7c17889ac80ff01fc3f98ed31346097a03fc6630c22331413683d91a5e0b2424988b113fe01fc6b98a011bf50b2669786630c221014662826d07b2111c6fd807f13464a6203fc2f301f21adc01c83f50452206c411881f0fde21d43dc807f10fa375416486290f2a047c36786d102f20e2410394d49347121475a47f38fe6123c50447f39b1637ec35b86630c220fd4136822907c627fc6b98a0b19e2268c77786270656179440d87f3258a499c720831d2925282e6868a098a163ba24d1c9ff24d235ca12fc9ff1ae628046fd86b709d203fc4d1825f1162459c678425f8cc618441fa826d0452206c93788750c4e3bbc9348cf100f64b8c12f80350f1d28063318611080a0fd413682292972362c2238d2f1da600d403d88b101f61ad440d878f24de21d412f92e293ff0f8c1f28d9905be270618382f11a5e26b6a038dfa934707f43b4852907c60f942f385eb13463bbc30e8d731b320b7c17882d71bf5268e2178d8f1d1526662f985eb0ca926062df93d292f74f3416e434f96fe0d3ca2f492b8a324a2c28a426f854e09ba0ebc21d0395038e01f95b481bb03740eb80e28d4f1dec4088813114a223c3538700924f07cc1d349238ef205ec2bb8da6921f14f42e643778c260dda46ec25314711f163e28fa71ee612147c848db91ba236c01648c982c208449f848a3891612247b8483b81fe56aa3e2c7c5090e124c91247c5a3c612348ea47c38f86121c24992208f87478424691d08e931d94ae783448e3346048bd843322f1120e24284828dbf0ecc5cb4237846e3ebc88382ef1fd11946243849320f1193e96f848d090a3daa23ac36d14e50e1e546836b18a50dde0198d3a86130c24adc91f309023e22184d2171f3611d490142cda8522f6a163d187233212ac8c942c58bee17bc32842c38be217a432742bd846653fa12dd263189a365a12cc363077a1b1c1844255859a0cfa11ed3dd038d074e027861f081d068613b8cd081fb1c646ad83e50e9203f4a4a9303006608f468d81a11bd639f418387c516d9068613683e505de06840e98b6c847b1c646ad949500664c0c07e874904da0f8c1f294071bd606840e98b6d05e239f20e9c22905860af4129825b124e0dda0d0c3e507ce2d7415e8b5e81fb0b7c3a487191ab6330c13683d907ca0f9c11e8deb04b22d7c5c281d319c2030453a81151b860e0c1c382991c5e0c640df8e0f1cfa2a9c13a86170d6e082c11f81a10fa61f0c3f7879f01fa0b1a0e9c2df0e32356c0e992d91ced074e98183e504b22e141f38b5f047a37ac16f87490e32356c1f187d30faa49c4964825501f2346c1628dc31f060a3c72a8e770cb61b7c309844f26e656a433d829d07661c1c0e942c587ca096411e8deb0e921c646ad826d070638bc18c8e0f04ea2bfa12ac7d30e32356c019930307ca096449583e716be09b4114878f04aa2bfa12cc23d1bd60b7c3a487191ab609b41f382c30652383c1628e2f0632346c0608e7d006e4c0c44887d304b2248c129890e84b309b411483e70f1e096c12c8afa858b1d2416282c30e32356c1f183e70706370c7c18a75051e) (ReplayFast.packedGroup 6 0x23621f6c3ed0ffa11ec46a48d98ff20cbcaba88c787fa10042cd8a3d12f11fe6197899f11b2231c2ce87f912652366463825907da1ff446a847b0b1216742cd8933032632ba46bd1c10a3646ca46ac3fd07fe100c8be851b22f1231e332832f118314bc49e481987fe100440c952b118d20669c18c6313391ff61ff84031eae146c7ad47f9877e26da332c5ff0bda17ec2fa894287db0ffc20084032306146c8c8432f8ad60ffc2008403065a54f42938bf70daa1d743b2813f03e607ec2b484bd11b2174c19787fd0ff2203433289a7132a20644838933114e26dc2d3859d131226bc22284c107d920661ff84030a4e07ec200953d0eca12f44ca81f30eba15a44d38bf711da1b5409f85d3065e1ff443781eb0eaa1fdc33e89ae8fef084c2d485ab131226dc26094468ccb09641ff8403065a2fdca9e852703d623640fd84010eca12f40f9875d0ad217fc01580230052006c40c853f11ca237c33288cf0b52508c46d82d90fee2352332c3ff0806149ca9e86d5027e174c19787f9101a0834332481984b21cfca9e86d507fe100c1968bf70a4e07ac46c813f0ba60cbc3fc880d03f610043b284bd03e61d742b488e9134a264c40c8903040e199240cc5ff005610042d4942313060b644aa87f7888a443c87d830320411dd62cd859f11fd1cfea9e875507fe100ca7c85268ccb308c49945d387fe100c29381eb2a7a1d545fb832d11ae258c29f895f0bae4d949a2859b0b3a258446088f712b625943ba893287db21bc405873e84b3330c16f825917ee323a12cd3230ba6330c16f802b07fa006c20081c3027a096448085311206166c2ce82230bae23fc48589050d8e483212cccc30ba60b7c00d81c3005604f408a83ad0ad624cc1b1877f04160fb440888150fee1f1c12c8ce112d214c46718cc51351174e66182df075a15ac015801b0802100c3328349264604540e1813d1266241c2e988150f8e4cc4670896d1a62269a2e9c819114e556c4d789b70ee2174a4b4c40108064cc467089691a62265a671c3ad0ad61cc42e9859112062694670c20b02f6068a662c401080634c42c983d08ccb330c662899f0bfe0b7c01582db071e0e041fe840108063384671851b23fe3e5c83f90e90cca4762671c3fd07fe10048f38f7b237a419c871866580fa11ec01986190cca33c49624ce187fa0ffc2008ce119c6185c17e91451e8e4354899807d1bb21994678d4ab1035338e1fe83ff2096405479492b520c933861fe84010806146c67082fd20a241ac79790170c2a11ec6ec881b24e2368c255907099c30ff4201842d2271331666183ff080624f46628ce305fa3382671c3ff0806445c28d910c99c343bc28d90f0998b0ffc20190250a36407a647d3230056006c6474cc3a646070c6618cc5026e008c00d8072998b00ac00d813d17ee254a661ccc3062614d45bf4cc399860ffc20084030a6a10b4884901f22163cfc88686190d6a4cf46ec4cc387fa0ffc20191050a364402657c56b07fa100c47f897d131a1454105817b12e604549f04ca1855e01c264fc1f90edd323e0e1813c991703b4a0792952581322630c94fa98cf47a4215843923dd24de01183fd0036100403880ed0946319c49b4c83844e00cc03e93c2990318649ab4c6b86060c047fe4c67a856319c8e184811ed5319e23c84931f01249e1658341067e1d744934b8387fa1004251494d8d0e1a144a68b8312ed3196315958c905f15b4417473f91361cfc3d440df842e037a631c3ff08022d9a12ec25f04b931861ff84030b6e16e446f8be5131d314e1fe84011c01311e84582ef224130ae61589af0f0226ca615c77b0efa26aa613c47923e9306e1fe84030a212ffe29988ce97f3422c81482e720712fde1ff840317cb053c2934b978f5a03725c5c7890ba52e0e34e8b828e87104c9cc852f0e852e0e1ff840101b212f25b3c69109692d8610d812f0395069e0d3832496bf086ca0d4b5d9b3244da5a3d16320f60bd48d04b21802e00540d9819095bf2b7c181825c95bf2b7c7dc82ed1f512b7e1758305205907be0bc81ee959b2aec1a24ac385960dfa55dc6390dce363a0eac6db03a92a9e94d81c8951b15b459044418a76192c2204a8780d64f62541ca831e5600d48264a83806600ec7b24a7f812211aa53bc5590a2d29ce2638c1a94971a4478a42379f5e08da51fc53f02860d74a194a399ffa3ed41788fc8943728dc5868b03151e2c44589853f2a2d1f164d186f50f8928662a581112525285e23c914e942b56b491d90570c0e4152505d0830dee421a504d4c5245d04b610d812d02e928061f380d1012208124ffca9d154214fc51649c1947e2d1a4d6c1bf2a99268e3e18fa30f86268c7c64957890a255a4d1c7c3090a3dba4abc473238d24c62d7854f0a29213630a860b22e9210681d86f5207d201e1c18cfb0511090629c8145048214723f9c0cf12b11ea610685710b951e562d684a683df1c2c0f7474d89be3edc435882709be509a390c2172a3d19e60a694ec8a971b9c7794237846e4162254c61d25cd1146335855508d1113e049866f0521111e1c083d287b31edc00142c9860e201a12fc2f106060c1c7e0425d84ba0bbc18090fe84bb3f941748fcc84034d8c06e41ef841a15c4acb88410a9501fe03f8e4103de08041f183cf0ec61d6c39941ef84ba33c403f8e41038a)) (q (ReplayFast.packedGroup 6 0x8c41198693055a02ec3c2875103ea20cc2b586010bde17f42fb88d3129615bc49f847b26de24b404b8672906702ec3a881f50c0208d42f785fd0bee08cc78d892d11a620cc9c8809726dd20ce1d683af16c22492417cf392ac63cb240cc921099a0abc45f47f79242133415785d70e8e1fdc46584c711891ff61e58b608fef24842eb874709c2132c4c847cd8f0e1aba266c9210bfa1d1c01384cd08ce17bc00c82b901da24d42078a3c8ee702fc6ed44cd85721dcc3fb894512421ff42eb87470f9a24e449788f312962504266857d26bd1f3649080cd057a1dac1f380ab043a165c3e647fd875a1dd42cb8a788ff342948b9827720791fde3b985951242033415e81a908f61d7c3b5875707ce1ce41e680ab043a1f360c2802100322a9c039477381da248401385fd0e8e11ac252856b0b521dd42eb89210e8e4cdc497935f1281175e49085d70ee6033415e875726d91dd61d687750f9324bc3d4c8f3076224b23cbc235046208cc0f981f529bd1dce49085d70ee60ae23bac23504660e8c1d281f50ebe0af23b9c23104661a4c3c582ad03da4daa2ebc921046208cc49a85d70ee61d1c3ba478187664a223bacfc326ea287c4a287750f023e3c45f809911e51e0626184dd11891dd633a894a8ee70334aca82bc8baf1a4c15681ed0bad1d461b58dda8e8f036434e82bc8e7f13843f5470789b215ec9af469785fa2fe2332c235045e17fe09b832088f7063c23d45fb844a4dda2fac697055917b63bf8dda8ba70b441d545c98efa52f22cec01101da4eb22b4cc7518ba1334a75454d874e0e8c3368cb48a3b3abc423851c8a9337d4299cabb271d12f63bc8ee107d512be3158562895b3d648cd819b1fbd11ee11a82330e360eaa201c0d9019e0ac21ffc7ab07fd100634584ae87ff204c1f440c58f0a03121fec83527490fce31580fb0ac50fb63bb85c886cb0944493435b842253721a7c4c1105d0cbe1b687ea82fb192c1ad89ec818b380c4f340c38efa238a058c36506e22dfa015c68b273900a61b6951680370f149634011926e306c0088665018a2302008c01100564fb4014801b0b3602c2015c0c5127a0ffc0be8fcb0b3a14d44d989b70cea030c015842d23e102c62cf80b082fb05f4062853512790cb61df8922818b0ffc201852703d654f43aa867d0bd902de2d380b6804707cc0ba4011a66a004401180c484b31de46ed4117887a46e207fc781099a1a1408b40c597060964008852f1305008e1fe83ff08060cb401180c5090203fc7b4432d87fe100c06188d908f63e5428d8f7884b300443fe853502fb166c4c440ff8a363d8a062c3fd07fe100420188d68047124c23c802281870ff41ff840323ae146c8dd402b87fa0ffc21d950080470ffc20084031eea146c7bf401187da2fdc00880c50eea00ac0118029003603fc06188da81ff03fc0be85a9119d05f629f85a9120503fe2d48906818b0ffca9e84010806149c0f9875d0ad2064c06280ff18a5045e43d886f0f5103fe5fb802b004600a400d80ff0b36236a07fc5d30b36081c1ff953d0eca1004201852703f612f40f9875d0ad20f7c0f58755131225f44bb898d0b6a05ec3b987070bae4d944c288c3129a02fc44940c58b3a2fdc01580230052006c06285a711b503162d380c3930614fc4c4401187fe0fb4a9e87650802100c29381fb097a07cc3ae85690ba60f7c09f8bf7065a09642b583f307fa11b406180c5185605f42998193040e16bc07f89af134e26544d984d90f5211144338a83109e004207fc207032611b420084030ad20aec1f983fd0a7e26944c989ab02f611142618685150600443a88857074e379c3e483ad022e2552062c73f07d9030e1ff83ed2a7a100c29381eb0eaa19f412c83ed069e0ffca9e87650802100c29381fb097a07cc3ae85690ba60f7c09f8bf70ad60fcc1fe8533040e030c4d789a7132a13042228a830022213c433832f0b95030e09f83fd080214fc4d28993088a2a0c432817b0b6a081c1ef83f30022214c42b88330f9a4f3c05f894f055e2332008c17b045a226c2a4874701fe519c2568845018603140084533845a0fcc1fe840111d223b447288df18c21df4106817b098211143d48a8310ce213c3cf85490186031407f879728cd0d3e299817d87fe54f43b284010806149c0fd84bd03e61d742b485d317ee15ac0be88e9119e23b447288df0efa16ac260844511de1c1c2a68815126608641ab83f082fb0aec0be853f0cc905f61ff953d0eca1004201852703f612f40f9875d0ad22fdc196856b135e241c4d38995042616ac3fb89b710ce21cc427881702fa25b449983a7078a0d3a2f6c5ed0a7a15044d745ed97ee23a429d88ec8a670ffc201852703d6175a1f6c8c72aed0cbe3c2893284b30cbc3fc8259120216a44bc859f133616ac4d0856b0bfe17b42fd83fd0bea100c48589530a2a04c44708933077a20649ae84c1131d09663fc88d504b20fb401580230052006c47a85a9130614cc46d48f597fe240a1f6c3ed0a5e240a1f6c1312645096612c87f911aa0fb447a88f7120a199429988ed136e04c410d81c7030623fc4b6490b82764c8a482c5390a6223a44d881310436071c0c1896b11ff0ecc49948f78ff216ac47a48d987fe100420188d891ab166c2cf88d491b347f428d91e491ab23fc3fec3fd080228f23fcc7f90a6a) (q (ReplayFast.packedGroup 6 0x8e613b9220816322fc0708253046a00841188019125224940f38a6b067e23440588239047701b4063823a847303841298929067e24b41188235128e29ac468854b127622f412b822f0466251416286470ef6436c87b8f5120761474141807b047108ee1e6802683cf009c1d680e1052e0d241bf82b3056224bc0a68947018e1dfc0f383cd11e60fac23d820b102a24fc4379351128208ec2b890a2917f038414b94828baf08c411a80e104a624a42a5893b113623440a28027075a0a5c15982b1125e251c2eb834e913708d4118837514d5224e3aa867c8baf4fb42eb433f81c20a5c11a82310bee08cc19f488b83521f323dfc2110f7d0cfe19f815503e61d741d5487bab2634920a3c147094521e61368d7d04f2354a438cf3704ee3d42423c1f7193d079e11a823106f2079c42344cd8bd613323c0c7790f0105f636d817c90cb0eb456f48578426243a429c71114c510062978400908f4cac01345d3830e174a41ac03310e11fde3068e98883f022420f425582a20952030c0611a4d1f9e0308e5c8f93018476147a980c23aea3cfc0611b991e260308d6a8eeb0184675474780c23b2236ec0611d391a2e0308eb08b2f0184767458d80c23a122b1c0611d6d0356008829701c2035204ec031013914c67848518899b17cca9d415f86a2057a233d59f10b10f7e3348de2805714bc015434f86de53ba1a0c61324d908ae11587e686630f7ca0842c1840e4a8215fc35528750a7e3bf953883cf1d741a34147894e165c23540c7843a031c01383ad028e252c0f3829f126a02ac497935f0ad615bc49f847b030a133214fc0c7028e079c4a58027075a15e49af892e828f051c0f3c21f1281051e10e80c7004e0eb40a3894b03ce289449741e781c208d4118854b1252094c13686010bde17f42fb8811102a20343de880b0fd2388449c80cf0fe6110c2698359126a234c9ac926b127e05dc2b79378828f079c01383ad01c224ec4948253028e1b744978a2506a60cc440841e7818e009c1d681e7125e0864512881510de170c4a5892d04760fb423d856f127d079e49783810b86031c11d8027075a4c742b5821d004e252c1e7856f0af224fc49a813b2a5d031e01383ad01c21cac2d2864d125e250449c8219144a1e1434580c7102a079c4378253125208ec99b85cc847708d4118854b02f324ec4a086010bde17f42fb85311291009e1a081790ea2009c326872a804f0d040bc85fd053e009c23385990b1a038449a8939127e0d3c9a78940847308ec11c82c1057e158a2c6c23504660d04996892c853f05e4a028340853b033c939417991e605e41a0829d26a21d4214ec8bf053e24bc14e817902f616d410483410b1a08d411887751252152c49d81450e8d1dd60a187479716234214fc17906820a7c49f458d81c202f41f0879f101a4a243bf8946853f1e242c6429d853a0ec4497429d846a08cc1a0932d0f52259a14dc0611bed0a662b5873a83cf289496a829e82f305e411a823306824cb43e44179928223cc106823504660d04996892d02f20a743a3823504660d04996892d045e406c1c480e10462401414c829b0eea24a449785b301c20f8411a82310f0a289440a880d03ce1fdc43c47758eea03823a3c94111e6083411a823306824cb4496829d04621cac3a39097071223cc1a080e1046224bc5128815101a202c3f48e211272033c3a887f30886203c49f9247126a15ec2c890b0901f15c444d474781c21d1c11a82310a9624ec497890d04ea09dc4a385312a111d1e3ba8928853b08d41198341265a038414b8231125e250448682b105661ea43c290930e8e094c40689290fd2152c14e880f121224e2419c0611c7120663c5936c8e57038414b82b0874706142c9936e86830d0439580e1052e23cc15880e1052e558415943418746038414b8235046224bc4a5890d125a25043bc83b304322894408880d0f7a1f843f4875105620d0471089391212203c2a5892906a609f43258946901f00842fb842686831fa40708235004208c42fb82531252152c1a0829d1272109c4844341802208d411880e104a624a42a589410b6618042f785fd0bee0a6ca2e86d5068e0d0409f814d06922344af281628fef1b54aaf47ad843652723a3c23504620fbc1f58a2504220d2448c874711cd1cae1d1819311f2252c3d68235045e24bc49689410ef225cc38481790afa2054406880f0f8e20044458e250e5636d23d6c94b0746064c47c80e1052e08d4117892f125a1de44b98709102a203440787c71002222c6da8751056251542b593310e571cac08a82f3064624923a8c0e1052e0aca25ec78b2a290e8e4a5823504660e8c0c188f3097a0efc49744bd81c21d4425e877584a624323a8c751125112f6118822f200a08d484b823321260e8c0c183a50e0a11ec1c0892f121a24fc47983530aee082c49184bd0e5a00cc178861725de521a3a8c235046208cc1d283a30eba543a37ec1450eee0dc436c86fd28661c9c9a0474786a629ac4ae4673a18a44d22ebc601046a17bc2fe82310bee152c2eb83752bc5175e11a82310a9618042f785fd0bee29acaf140e181c22432266c1c902760f3a070c5d7128220643fb8231046624842668693055a02ec10b892f0f0a03842e5935b10d9038611882330d260ab405d87470ce61dd4512881512721eb407046738ad6) (ReplayFast.packedGroup 6 0x16ec2df85bd1086328c65485710b8a14f45728a85026234a2421c5bb0b8214bc2098c948f2714ec2dd85bf0a6a32a2198c243013a25046a48d051b12361439183310c1e11c4236884312a208a44a94423982a333a121c09d128211c423682431b1235246c2860f04521c8c4a8894d0f26359c2118d6312a70fdc315879c8f2736244a682291b0a254c3c9494d8d6a1adc4a68d7092a718ac421c18d1ac51e4e1fc89511b12183c3e78875108622543c988bb1ae24edc48749518cc2198c6b394791a99090e12186130c2e3c72121c09d0486063474d87379dfe10c47684243860e00dc04e847108da090c39187371176178432b86a10cee51ac44447f58b7e16f46f98e711d411cde183803728dd090e1218ef887c3329c3674243831a3a5c07ac4311d9502764a0811b11f6241c1f08277013a03d4238803704ee11b418382430fae1f5443e92c90fea1cdc2f086b5128a1c8c36986450ced25162df85bd1c0a39c477147379b3e1cda3fac03704ee0c1c12187d710fa1adc3fa873791763be204ec11b11f60f8413b8941013a241c2b587610eb2323439b89451c9e1ccc60a49459282046c48388fb013a0f8413b8737191a15ac3b587610eb216ec2e08733182a1abc71d8e430f471bd4a204737991a0eb42b589450ec21d642b583ad0e6e046c238846d0ed616ec2de895509321434357895b12a625443d18eca92a70c0c4a9495b9da210f477f495588e211b44aa93571d012556238846d0606253c73d8953847e1f5c3ea887d25921b442f092f2929f542c9d48c8887c3250447d80f701390cc635886b51b6235c207bcd89023611c42b5876b0ec21d642dd85bd0b8235b439986af1b0a283439186a301561e8204ec11b120e0274789811b086635b204ec11b0ad616fc0f881f90b8209dc04e8d01000a066c08a81c928fe3a6c54b8413153103d62dd85bf1db63bfa04ec11b04ee0d242dd85bf013a03d46468cf302e22a0207ac115060e00dc12187d710fa03d49db8cd70fea33ca07ac56b0a25027608d827705ca11c4236856b0b7616fc0f881f90b6200140cd8033022a0c1c0e48d8d0486002c07c80f70fa61f643eb92570f6e1e9c43e826504ce000c04e83e1017a083c19880f515c24a5c369494da76e35424a5c2f32a3925264e389c30ade27124a3c6450c922a824a2c72715ed225e94c8039112d25064a184a91281250e26789418ad64be428c493d863a24f249fcd0105e2335a49ed3cb0c3a133a49dcea70a8a3b5a49cc0ed126f00f4a5b8070926b2d042b78b3892670074038492f85e23552492c92d15ae15bc567447188e216ec5da856b275616f42388924925b15c42be8c70925337f41778d76924b2ecc2b78bba92473b9c1838d709243243c6a28d0505e23442487cdcf1c120bbc6c444f589ea1462486c5bf0b7a151464d490b91c63072483c6090c1a3622482d3b71bdd11c64828471091211f474f44719d5611c476549058b7a170496e890519fa122c76549058912125467649038b4e4c92480c345068e0dd416d48ff8af20f6a2aac55514ed21e6713887891f309b472382771aad102e205955100e501b600a801d011e01b40b995d891ef00f49f948f58b865382479c2110efe48fa477cc4d24c523b60dc8076900f1adc30787250cc61b4444a926f0fde201a474c0d301ae04d230ac1051359101e30a848f0e464adc20348e78936532a472c18f0e36381c1d3844f03a234c2471cac10aee30621c6c38d068d23861838fbe91bf1c44a7248db8a7254a246cc21b26de04c4011417b8aee05ea344c5d124b61a2246bc019121923560328c5891a714740e448d1843a02ac2d488cf8d7e0722466c2db05c1232e82482f32035231e06b802c918b0dd49f248c38b4e1cea460c21b03e6071c05180a9058922fe2c981850f59229e27c940d0b2249f20bdc17b262e52144534839989a1cf4ab446a9809220e2314c61705fa09ec31486a88ca707e432948bd90a60642455c7110e69226e3bf829f06ae1b6c455482b8b1217540f5940c8f5f083c3d78970901f0c7412647518c6a4ed2220c77d04261102008c011150d04b6008812c81c7004407141d980220762037c01100dd08f6008823c8e17004471146bf80224f72323c011273d180e00891c48c03004473245fd802238f22ebc01128991546008944e819300440644135802204d20a5c0110295147600893f4869b004494e433f8022493a162c01124990a0e0089250805b004401642578022180a0f3ca6516fd068e35f85510a0d031e39185da816300dca50401981c20a5c158801901620d4c49740b18162079c06d81a3125a009c1d680e1052e17bc11885f7056624bc063825711e6082c1f48815101a202c3f48e2112721fcc1419359126a251c32a93ed0c96250426990bc8507004422186010bde17f42fb893f18fe1c2c2d0880f1281068e01383ad01c20f141e3847b11e6252c49f892f041625cc2bb832d0e5a05ec40a880d0f8e202c3f481a326f6388411dc0311055079e00c8027075a038414b8925069a0acc158892f018e0f341eb88f308f6082c49f83e9102a21bc9a889410f0a238c29d8946803308d40108231003224a414181e7067e29ac11d8750850708c411a89290a9624ec14189471c1624ba058c5d701610a0e30085ef0bfa17dc494889b11a5095e01380c707a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f42df8e711c3e1ad41fd88370c3e384c20b80ff08da4a6440d832b1b820e3c9568025052503fe07d860905ca1ad41fd8cc10b7616c42de85c108c6385c33084792532206c40e883d10ea4b24210897511fa261c4bf86770a8e1bac07f4417813a16ac22f43d59456206a1d5c5e9023603d404e845f075620dc30f8e2b1c260f540e285a901ea336c7098e2b1c5a046c30482e50b7a16fc05b8de51ce2387c35a83fb0b82118c4548e171bb2198441087cf13161b1c4c343d585ca03d42de85bf016e37947388e1f1c5a1ad41fd82df013a117c2dd85af08da4a6440d832b07aa37021d5c0f51c5a027422f82e99aaa0c1c68a850f0c4102de07a80b705da0bac1748d451b12105c26740b7816e0bcc72780b705e603d471680b705de0aec1d5811b29ce24a4214c4351e250eae8b681150576248205bc2bb01ea10a405b8d15124245b464640b781ea02dc1d58471127a3552238c09d08be02dc1d581c305be12a46bb81710a1e357c238861580262122211c09d0a1e117a20bce2d095236221d5c09d08be070c15d80f505be0bc47168eff0756143c7408423127e553400f8417085a3a6a211c09d08be143c7408619038616ec2de84230b5e1c7c78e8493116220749648d2b0ba23772211c09d08be070c2d38f0a87570bc407a81711c5902de07a84cf016e24bc71640b7800a0aec211893f013a117c02281c305be1d840fc8f0b079a0eac04380b68847027422f811b099e241c172850b045a35c46c483fb0d7235dc37a84230e3e1b246c2889512a221d2214c0f51c1a34643c98d59095220da07ac0f5023b047407bc2df0d0103d607b835f06ce03d42dd85bf189614bc62740f781ee10a2238c41708e110a62148d8905fe3412214c2fb05fa351207bc0f501ee10a46c486f91621145ea598471885a358a214c2fd0663027422f850f1d0210b419840f7869210a404e845f022a0b7c08d800501ee0bf417a8d011c12393c30a92bd163103de08d8115000a027422f8349199e354402281c1000e4af421d8d5e81eb3bfc17e8d76813b03d404e815b023616ec2df88e2813f300c602856f1811027607a811b013e1834238846d0ad603dc04e827b0d9e045417d8cd10a2e253c48246cf813a03dc04f80f50ad616fc2de8c8d0d9e0bf417187f71c111b3e07a811b013e027413d80f70c1a11c423685bb0b7a253c74086f716fe04dc09d8a35151215c4545409d81ee03d408d809f0c1a0274238846d1c2638b4a85881f10fa22646f282f10d6e368436748998ad64f523fbce710a210f66189861481ef0274a3f83d901ee38521ecc0f511323234a3f811b013e183413d82fb0fee3344a3d87d701f621f41ec86f70da61c8c4a24899a8fe03d404e809f023616ec2df8da111322dfc09b88e3950239d244cc0f5013a143408a80050236368444c82fd07b1226604e8471040607fc0f881f91c2a336c70f87830932243470b409f81ea250c04f43d981ea046c74d84331da103de70d80f50866046a04fc0f5023602746aa8d8901ee253466780050336027c17f83d911391e3e471857d0ade2afa27ac3291075105e2df85c1082d10a617382e31b11105e318842881eb027410181ff03e207e40c680f50f0638542188e1a81eb1e3c4a084311132105c08a89230ad6266427a80f51ad9250644c84170f1e248c0c68d9d1ac609d42dd85bf1db524ee2188d2891331e3c0f885bb013a16fc0ff817515011e3e491818d1d1e36b449d88991aee3be469982fb006e09d402a822907ee16fc2de861325ca1f4c92b8c65065237f47388ed701f636343c78193033601e49f38cf291332264276493b9276105e04e876703fe248c1a28899082e4f2a49dc115124636b40c68e8f08e211b46bb82751dfe0bf430b894f01ea39aa04ec09d157a24ec08d4843807e04f23c9c7931c9e0ba4704409d813a321442148998ad6226249dc09d124715ac59388999332186c27a48438ad611c404e88430a32102459348439b4a046a3fad42124ea1b423cece530862397a211cc8d000a108a3c9c2f1060637a2203c40716f11cde0b88074880f2dec2b78b80848716f42df89211ce2248c696409d813a101c1218331831a3a6a121c4070662090c3ac87610ad61ccc04e847108da185c39b879d031a348474b850d0e463a2474786b50f261b2444a889924e220f496487f51d061514007d5a9001e10823fad47917a63724a588ce68f3b06347294737880e027439b8723031a3a5a39bc47108da0cc430b950b103e21f42028407013a15ac3688511276e06346f846d18c2e0bc4ad344078662090c07a87370f3a0fdc2b5851109ea13a49db86b10da218ac6dc8d9b1b2200ec17884068da3185c113847108da1fd4a858e7b1bde0bc4368889510ea19843318e5928f2371a3fac617044e206c40f887510fa1b4417889450cc2198c3fa94791b7d1e764a08243066203d41fb822708e211b42b58dbd1e3a3a043158a332a16206c27a86b10f391cde4a08243066203d41fb822708e211b42b584f50d621cdc51987231b7a3a04315950b10361e7643a86610cc6377239bc243066203d473d842d1df103d639b80f51df11cde11386130eb21d842b587330e6e0fdc2de85c10e46210c6d68d330c56143476b86b512a631a4238846d127651e46e986630f39254e2dd85bf0b8232a47488c869087) (ReplayFast.packedGroup 6 0x4a609488af85b20b84454c3cd05ca0f5a085c51302ea042c28381f3058a11742b347fb9e7209d47a547dd8cae3bf402180730ff6342c31794b328060dd40b592390bee04dc468862d0be608840ad87dd01fe226244fc725240a3e7490c8377210d226631785f7044203a4174811b0bfa4bdc441c18b1093061c01640ffa4721e1c3d188df0a2603a407f47dd92de4fb43ad876300fe03b43ee87a30e651f761f183d306460b7407987dd158a20de29d93208ff73bf40218d0b00e604dc31786330be6088493f87fb02e920761f187630e660f4a3fdc1fd0292497c1748321064a0e4c16e47f796f614bc5bb42c78ff610c4782425f858e46ac821825f16e91f767268cdd1a2e39241648d56834b186c0d280430dd51f3ea058d0a8f73273426584e116851e8e2d392388a47148c9f7479d88da12fc26a952527da2f023c9c09108d1057689b815d1fcd1e0e64891e88edf2dec0be8b6c8ed71384062476787ca053408d474d84261d323b0c127026603523acc221019a046a3a8c25d11963eb2375c8592801063e07880e90126516400880730406063c7c146cfa636128a364c38f253d1b1e2c4940d0eaa175235cc2230d2b053c0ba46418c32542a315c0d505591706150844e89eb0b9c27a406380c6017c08d45bf83ea4b6c9208695097516f617994208b7706ac08d45b1811e046a2b4c61705de00dca3b92fb113e1f6c6b245478dce05643f68a19005a03240c5811a8a3b1d9431c829d0849146e309823e800b001446a4517800a23da279c0050ea101b6002806c899f001446944a9800a322a238c0051401117e0028b5e825b00140964429800a25ea211c0052b7510860029448882f001476643e1800a4b321eac00528950eae002934c8663001494d40cb800a032a195c00524790ba600292fc85cb00143ee424f800a4f32121c005283508ae002942c840b001428e4203800a4c020fcc005110506360029276820300140804123800a49e208fc0050edd046e002820481ff0014a2594c081eb2bb449240b78be61aec9c58346800b001405b85bf0b8210ac21b8e191d1d02de75c80b701ea34dc08d40b7885a001204ec253024500160c6809d08be07e424e8497000a047c97c8d76800b03fc0c681f9013a117c05b8497093a25bc218947f000a3a5c6738d0706ee3c4a07fc0ff016e1dac3ac85bb0b82046c35787a281ff02dca3f84311d3502de0c681f91da23b2c75c860f01fe02dc75940ff831a3b4435a809d08be1274676947f1d0e146c2878d2901f600c407f84f283f30634a3f9239023607e410184351d0d080e0fc818d24721d643b586af023616ec2e082030d463c7437a856911ea324a101c1f9031a48e43ac876b0d5e046ca3f85bb0b8253ac37a8e9b1e3a37e4756947d24ba146c77341f9831a48e408d82e50ed61d64357947f013a16f42e08de11dfe3a3c76b8ef91d720fdc35a86a31bf23a9ca3c8bd308c6374c679865b03f106360c68e6a83f30cac4408bee83e34b640199498831b17042df8e190f39047e0028ef91d4e33cc1bb8eb8823b084c36c93e281ff03ec35a8005108a20f43dc889507c2047a07bc49d250903d60c68e86816f0274284845e800f1c7c1eb4005823a001407a80b705be027422f80f7000e37f46998105038600fc320400781ee001c2e08c8d296624ec6904007800a03d405b82df013a117c2df85c1038600fc0b880070a1e37bc2168e191be103de07f811503e2145400282df013a117c91c85a701ed07c60fc85bb0b7e07c476d41f99dfe0c1c6bb41f1921e03d416f81f11a1223ea0f8c11b04ee10a46bb40f78b520f5a002c1f101ee3624727800506023bfc1988d44800b0c0405b8e091a8a03d416f809d08be00146808045038205c400341f183e2390c0f881f901ee35641838d19013a117c2e094b31c6a143c2168e3283ff016c6c941f9816e37a407b8d59060e346408280f505be027422f800503f2337a0f8c0f701ea02dc16f809d08be0c0c1828d511a0a04140f88005199e07e60e081712a9907c607b830303e2357c6bb85c10a2d07c618183050846341207fc09d08be13a4285824281ef0b7c95840f581ea0b7c71680f71c1a0c0c1828d551a2a4c1441b40f781ea38ac07a8e2d01ee35541838d15013a117c16f8767016e37940ff81f1068a501c1c081c30a1e384c2de85bf1ce2387c6ca824f1b82185c07f86b50b824ad466d804526aa385ca59822b0c5638520f8c0f504a2339404e845f1c5a03dc6aa83071a2a080c0ff81f103f21e0c287842d1c25093e07a8e2d01ee35541838d15016e379416f81ff0ece0e3ca038d3d068a17e445740f781ee03fe07a82df01fe093c1248d54849f093c07a8e2d0236182417285bd0b7e02dc6f28e711c3e1ad41fd809d08be16ec11383071a2a001417481c319b6384c2d7846d093638aca8583d51c2d093e07a8e2d0236182417285bd0b7e02dc6f28e711c3e1ad41fd809d08be170438f8e2b049e35541138307000a336c2d38da125ba1b2470b8a2b1129093e07a85bd0b7e02dc6f28e711c3e38b41d58e131c5603fc08d82e50d6a0fec16f824f19b622c440d832b1b820e3c92a8015002e343a1d5c0f51c5a0b7c1748307049a3552174c09d082e117a07fc0f51c5a02dc6f2809d08be0eac07f82e8882f143c68a40ff9c561c7c2f4811b05ca)) (q (ReplayFast.packedGroup 6 0x23d48d886f9234d23d637b86fb2355238e10d81c68e3310e4892442f8e3257548ce842f23090486975812091ab44c489686f52255234e043854d0519021604280ae916351c4149489f93ee131c4fa489983ea07b40e5487f837606c408d48778bca3eca3f2c21b24d51f7689883071f9d008601091a08f9f0b1422f47c182e605ac1f047a382e61dbe0b5811a85ff0bfc82447638d7e046a3a1c105005903be07780e702351a0602b95188cef301c6db4671858a4b021a8c351184118b69228b6d16e20d5c5bf44a993b2275c1ab89e287ef12a41fb45ff87ae53c419045f7a8062f2a14ac5f10529179617d82ff20f515963948727244912a6aae84cb177d0fde4ee89de858f1d8c2b3425f8c2e00dc714425d8506149a0fec6b528e5042e048808d066103ee839921905e24442010c3071fbd004630d94b300220144010805700b607f43d185090a1e48e424e859b092e01643e783f70216163c00f801d0b5206444b78bcb04ba0b1c30984a904be3fbc9078f8923e603ec1fd8c82858f3ed4830906d058e41f2254cc6b11960e447f083072355097e254825f055a0fe42b2839905661ab419586548acb12a419182cf073e19c412b86570d5a0caa1fccb7b098e2dd212fc39b072a0c8c12f8c13098e307212ecffb24663e6c9019229210a03ec1fc8617060e320a085c3f72966004402c81fd0f9e48e424b85a90b36127428785090f46186c254805b00ae007c10180f100ea056c0b985650bee25bc15c82b10d5a0ab42f283d7049e0b84085825d031e097c8b590c704ea421212fc89f04bd097690c8fef241e3e2490b825d20e517de30d801100b60fdc10180f100ea05cc2b294b300b207f43e792390b52166c28787a30952015c00f896f05720ac435682ad0bca17dc127c24f05b117de1eb82e10fed17962ff8325049e0e3c16e4565a71e18bc32a43f7a966004402c81fd0f9e48e42cd948f00fe01a454041fd8022008400e94b3008607f403480f107ee080c3b4875b26a6561c03f455d8992131c65d455989922b622a2c545099229ca2a2cc1109be303a257c55f08150fde30d84a907ee18bc68544a98d5655121fbc3f70d5a195a1fbc1f703fa03b4008801d2472047c1fb84a5081719ac23543f783ee047c2af84a483fb186c008807505721ab435581fd02e61cdc28994b300b21f3c00f80430caa266431785070592157442343f38ede2752164d48f075507f6008861b0caa51c415c86ad00b2015c00e9239291e0cac03a84a903fa129211dc137063d07f6235855f0ab20b220c7c18f192a132c513418f89c2284a085cb1f163a2c545918743139503fe03e81f08023342c317804300e652cc00894030a1a042c07f92391dfa17dc3ee86810be603b406d846d094a063c6c38ccd1af2360c6d98d4b1a061c8c307927a831f03a403982210456063c04a401183fa042c07f87dd0d02342c2fb85f11dfa010c03992391ade00420fec10b01fe1f7434081fd1af213a468585f70be23bf402180732472004607680e9094a004453f82c883fb08ec1fb810b01fe010c91c8efd1a1617dc3ee86230be203b4274868100e611b425280e9002211aca2c8091059209b46a582291b06198c6c386b503f90b261988512802301bc2b2845d0ec6004211dc10b01fe010c91c8efd00e6342c2fb81290fba1a0431786330c4652cc2368d6120ce418c80482290476416c24c8f292af24194164905f07f61ad40fe8663031e405211dc681201208a48338043247201cc236823b20c90b2682e850d1f62500c830819b0b8a2b8429a8af084770fe422190630cc2003c82f940303fa1adc80f929f0f8239c20fec60f0e4621dc96486770d42195a007c60f0cc20fe42a286b510ee1794416887f001d042e07f92391dfa342c3ee86810c66188c06d94b30a12143c24e8497021607f411d42c781f60fe433082c9086241ec79682c720150b2633080fb07f240347989087058f01f401886b50c1e12ba0fec1fd07f2419c794906520be402435a860f00622f8c3308229276107f61fc81fd20f63cb483c907120161ad4307807d006219841f941fd895610c40fe423ba0da41a4218905a83fb3cc411d908482173ecc7da84311f6103fe02192391dfa01cc68585f702521f7431780ff02161e8c2cd840b03f9097607d82c883fb09745bf410ba4723bf432b804300e6342c2fb81290fba18bc31688b124723bf432b8d0b01fe010c03985f702521f74110810b07ca07f41bc82c70a1a05d2163d45516fe18bc039930904bb2f2c014cb81154a2dc45bd802915f9042e02192391dfa01cc685865704ba0abc2fb862f0c5a17cc2f894b32806042c0b588988217144c1108175021605243a98507012a1f94147425d82ce226204ac0c9005a141c052806f08ba025207fc0431dfa01cc68587dd0d0218bc31985f3044252cc07f87a30a1e097493f817502920b64163425d8cae01cc0b5825d06f122be074811a81ff010c91c8efd00e6342c2fb80ff025304c446840ff82521f74685862f008601cca59940301fd0b1e16388ca81ff010c039816b02e218b477e82210cae0de41f280ff115d232e51c830705de4472457c04304bb0f9444c41298fba1a04685862f0c6618b42fb85f31dfa010c039927f0cae04a445782c511620f5c12e82d707c62262458c2e5079a1cea457c025115d) (ReplayFast.packedGroup 6 0x2c42169d3ed115a0b4c00645c79eaa12548b843df80ca0f7c07480f111164fb446b85c700d201ac4b685d9179601fc4b287830eb7386408b45d98eb649aa2e3d3ed115a307c28bcc352b2250e21efc88b135203a407680f100ca235c3ad86af0ee20f7c034806b12da25949358331004a045c70c8d8f0fe611842f985d887bf0abc4568f53160a2d945dc8b8711ba294215fcb65173e2ee45c382bf14a10b4eace8c352872429c2698bb883ab526c12240c1a06e366489d40b7818202da08ecba716d22c345c68bd704a6226a060c1d50b8e131c5d08bc32afe2e2205bd3332b8d026e518811c80cb02dc04d8065079a0f8c38980c1051e240c174428f8f0e482435740c1851e026c05b806506f20f3438983e327da1e1c06082e90dce51c45e587330ad626840a688d701da03a455d85fd0612242423140c1851e026c05b806506f205341e682210f0e0abc35783df01d2573c169406581360a3c3c381a906ea145c03280c111be20744d2c0ed12c2129a40ed3ed01fa51c44cc82210f0e1cbc372832b0c5e19540a7861b01da03a42518a7f02350306032809b051e145c1a481a906320dd4a38831705be4fb43c3871f055e030499287990e2226ac5e5814f127a5322060c0fd0ad61cbc06040fd8ed201fca5985f681835494a38899911ae047c195862f0caa053c30d80ed01d217f4231809d147a1f2c5cf4065813602dc147851728e21e1c3f98909265e019440e87990e22030407684a681830884234809102d63aa2032c09b051e145c484932f0fe6033c0d4831928e20c5c16f822127da1e1c39785a71c96030403f806481832f2c93580fd018210dc6b48ec70926366228bc88b01350a3e05b93ed1462026c3c3871f06920abc1bf837d05be06a418c831706160f9447786af134e18fc08e875d0e1e1cbc1478711134a24244d58961093e145c25349abaa4a118c7f79073242e484c78791f2934b31343189537084d0476399811f0ad61b5408e942f1d8a2f5a05bc09b07960dfc10e88d701da15440b885ab0391026e05b809b11ae1e961e983e30edf0884074806b12da1dba200d3330801026e9f6809a83ab03145c28bab160607545b1445f835e03ba04dc0b71356053c0c9822102b6235c06d94e701da03a4034806b02e2269422f88cf0ed20b7c294850909fa03f406085d7006a01e404d87a50f4e4a1c3ec80031b76340a4d5c0b711ae2f2c03f89a5844203a42a8876e813b2ed45b48b0d171a2efc04e8bcc8e2f3b144d28a5902862e32200cba3170a2d8c2008ba0816f235c1be80b7008625842aac979121d02de15780ed0aaa128c22784a706fa0dfc185831907ba23bc2d483d30a62145438b954f016d155646b85552472010c4bc890f06f919ae5cf8bb9175e516c5da455581da0d2415793ed06fe0df418c830b11de2a042aa87bf1212193ca9292168aab535c02e8e19084e1fcc2f8892a87ab047c1ea85550cd526a6525811691df23bc2a549a7a7da2a0208eca81174e2e8c5d5811d149d1efe5288bb1028a29443df8b9e934b3b144d24241842209024d2c7bf14b126865da931d173d267e64295b0933b426c13b912c858f07dc163499b8ada15ec54d498f8af2263a4cbc39f021a0b723c9c06f0f2526560a187be93270f5c1e98991859624324c7c57f15392636218843d22951e0e22c87f2822f1e0c08b8c67236e10cc8ed4117abae10c408b44218842502c12b498b80763c924c4c0431ab9261e21b92aa930b42748188277227d260e13c827b200d260613a90ce8d371a6c8ae84871e9d21c64388f2492ff1a4cae7497d92da1d9a4bdc7870d5e1d7c39a475b8eb61db4357497589da01042f3897492f31d5466442bf84a60afa4bbc101045614524bac05d01d203c4a1e8d8f00e64afc3f9814f0eaa1d6c08d80910bae08ac9844345868a2b0c1a34971867e0b141be490f98de243a4b6c0690aa2220e44183d288bf0f3c1eb837f02d6117a4b5c46b0aae129a4b4d5a106fd145ea3892d3011211ac05588df07ae0f4c1858516921f535c19f890e92cf0c2ca7a466b8cd61c724b2c2c5005a04040ba47b58f6a143c252493b927610c421b904a92c710b47bb496180224cbc0d2406580ca047a4afc66d023d2576ae28a7092b751c4a6c45c9a1b230cc2e444459e92566a04ec445013925565aa928f166d254e04785d692a30f940ac86e702360e8408f494f8a9655a493142d385a6447a0d1c1a30a2918be31786e8929b09a401648778f0e1cd22f2c8770bca0bf47fa46e18dc24e524a2c1fb03da05d24a1c08f29a10b5e1c782d70bf239124a0c08f05250e4e1c985d2927f0b2c1e947a18f4215f42b78ae8927b18c4a05493ba0a610ac830471ba26e1bdc8ea428f8cda0a3a28bc71b29c50e5e01e94d30a2d0a3e1cb828e925f1164939406580ca12cc08d49299f321bdc7ce41558bce0552492c005084d018e031826a924708740e443938eba0e4c1a346e58e5e1b9208cc60d0231248681f901905e63eaa487c345068e0c2c1bf490d86ea4e52483c339023d24164c086e304ad0d461a88c4e846f3b7c11b843b119728e44659027210d23d62f888f491fb48d450446e58e62047a279cf4d0dea3d4203bc1c500ed109627984248dc31b94370825691f701bc2b348f78cd6047a47ac5f90dd1148e374811e80cb019429148d591aa))) (q (q (ReplayFast.packedGroup 6 0x13b2273c43912c203f403284e68873047407480ed01e203f403288d7055e10e43ce83e5029a1d9c2fe8155121210bc97c84c12716179c2f88a7f0f6a05d221cc0fd00ca0abc894912d0872449497c84c1189a10cc893411d81da03f403282af0d42036c4b68f430a8e4e344b78961225e3d4c08e902f224a1844251803b089e4344a5692c28a8f019407e896d22520abc8968439224a4be44c484c128c2498c4d3912a89db026c49d8275215e42ac21690a889cf44a4892843722551306260902f200a09e482344c1933a09ec13a90b288634fb428b41f18efe0faa014c02916fd03f621884c1121251c44b080e901da03c41a4806511ae0abc06d93ed03e205ac07e85fd023629fc51e84a30cd507c64b7895b03e1130621882af29661fcc227805d03c625844b7938d01da03c403288d701b64fb40f8806b09820de4267c3e50a8d13060b8896f0646145402e81e31b1621ec087889a83e30dfc28b82df21ba46647ae9043235245fc03d848703e110c62188065055e4fb426092f9085d1306260926317965662260d461215a057e0af95d0886301741578c4d01e2019446b93ed08620dfc1bc92b100d60f94ae88547179510c646b897527da0abc62680e901e2019446b88f92ba2145c5e5837502e249ac218943d0be618e4984822b0bae0c8c0c582dc88631fcc04885d7021e25e4984428f976a4a3c5cf415f887a10c48c540c1830e175a04dd199230a10b48bd406580ca030404d8b0315fa057c588877f06c60fac408880d114a1fa420084b1051e18fca5e870115fe1b549c7428f80ca026c0af8b1109622c0c0608afd06c61dfc1f5880d0fd210041478aff12f24e3a147cb0306c61dfc1f58811114a1b6ca6d8b1317162c34ad180c509820a3c58244c1898215ec583864d151d12c69f683618a762c320afc0c101362bf45818065146e08441b083e9102220343f4840116221dfc169815f1c161552200c2af0f062bea169c53f016d049e29e80b7a7da2c3204dc0b70c7e030403282af01e203b40748961271a026c4cc82bf024e26942b585a700ca03c407482af271a266415f862d00d601a446b83d7079e17649dd83e324d6100215fc76729ea29aa093c62d1031026e05b82af271a258407686ad0d5618fc032896d1ea604744d2871707ca0afc6cb85a10e5e16b44d3809a823b25b416940b7816e030403282af256212c43169461023a049c3e685a10eca292c2fb9134896303a411088d7055e05344be83df8e921f32093c0b701824ac403282af0c5a5184853811d0f0e4afc35794c72a49047615794610c5a4ac443c806b00d203a411088d70bb249ac9f68bcb226902de4b680c100ca0abc07692b110f2047405b82bf0f9a1d94ae78127008649fa15fc0e901da03c406088d707ae0f3c0c1824302a216a4a6b84ce816f047406092b112da01941579461214e0afc3c385a1257e145c05b864b07bd049e3c392bf0f9a21c423680db0946129c4c28595006a049c7e284b110450afe06092b100ca03b408e887901e20f5c1e781830406549c0218072824f2134273411d81824ac4076896d00ca0abc15f8787024e1abc3a495cf02b221c485389a7023a1efa15fc065018203a407680f112da0abc1eb83cf04860afc0ac89a709d90afe958812792da518415f8871214e047624687f8818303044b0811d00ca049c060478384a231347108909160d049e5888b030c7e235c15780f101da03a49c68783146e049c1ab8aff04aa2684441ca3d09462c12093c63f16062c44157938d0f0628dc07480ed01e2235c7a98b05134a128c09382551341049e5818b110c7e0abc9c68783024e28da3c1c54106de382c47985559612365c57f411d818225842aa40b78a2e02dc08e45558aaa0304a38806511ae0abc07880ed01d24e344d284a30f0609546cb81e31212220c4d0c767113702442eb4883a9ae163c23547838f061e76ad98bab06a62e423c1c0c10aaa269438b8065024f15ac07888d727da10040a78175024e142c2eb85270f0652ca200c2af0c7e078c5e589090802047238bc56b055e4e34032896d055e4fb428b871721422e141298b628aab155411080c100ca0abc9c6879d14d60c4c462479d855e4e3407682210c7e206459492bb03c624249f6879d1796193c90b48199ea62d945cf8bb9170e094c84e909f086e226a2aac0c100ca0abc4b680ed271a3d4c169c2bf177229446cb85410f7d03060608b1105a6222c03282af0aaa2c0c3bf88d701e203a44be8a370a820dbc9d18a49027e05566268acc81830b4c445855511060b4c44588d701e203a44be896d1032235c169888b01e203a44be82af00ca055423682df0a2e0302441c2d31116220c2aac8d701e203a4021897d0aa9220e169888b11ae03c4074897d27da220a4bec06b12f9220e07682d300ca0abc28b896d04b6220a276d15b1e9a1efc246916a82ab13b4188897902a925b64b68bab06d629724b6c36d06e2293a481cb6b1c422f0a441cf530f7d20763c392be8bb31afc44143df975629744ca8b9085a701941ef82d311164be49f688d7055e03c407494610086240c034896d0bb22f2c03f89650f06386440e90c5165d240e9f688ad0a2e262440ed14922b610cc8b442d387be019497c93ed055e03c4a308043081e179c169813702ea053c5e58d8f001a2424862952513de) (ReplayFast.packedGroup 6 0x2e620bbc38b075a1ce42b58ec50b5605da08ec141013a1aac0158065075a235c1579471005216741d6811d03ae1e741b6932105964c3a0ebcec50ad607c20a0c02b00ca0eb446b8141027e05dc0eb88770e2620da0ebc34f02ed050604e802b044201941d688d71796053c49e81370caa231430e861b01d2145419184fd197e362c2eb80cb831649aa04ec065075a00a40658141071602742008176813b05041c580cb005200ac1108065075a0274200814d16f60ebc5cc80e9048505064458028823b55545598bd705ca082c1b6877f0c961b549b340cb805600a45e5888b0442235c157806900d6032c9318c4d099d032e014888b07160194065817721b220343f482af103a14ec13f40cb805601941d681310b5603b40e740298056019421c8141023a15540ed82bb043200a41b683f11d8a2044452864b053e1bfc38087270daa2ae45c9890d0762032a08ec02b00ca0eb41ac838b026222fc0eb8ec50239075e1d6856b080e075c0c183b687170d7c1b68b7e86cb03bca0f4359805601941d6835391ae16720a0c065028215541a7c53b05772adc1df8bde828b0ec45f44141805601941d688d7027f04c4076855111c502763268065075a0abc04e840106be0d4c5b6409d875a2dec1d78b9926162394a92809c81fb0efc55240cb85962e72015d3ed005618fc03283ad055e03f45278b63174e084c0658bad12da2eac3be88dd14da2e145d1873b24c6169c2088b9f09a61102065c0fd174e293c0658aab0afa52bc15d837d028a1b9c0ac85ac819725b407e8ba7295e08743bb8a4f04260abc5b1802b0c7e2eac0a088dd14da2e145d183e502b2032c7548d2524c503f603283ad01fa25b409f843103e215ac762955504831c4c43b41f1875a1cea09fc0fd00ca0eb46d440fd80ca03f42aa834f0a7a1e141b588c91d8a03140ce84c709a62ae45568aaf26b22ac207ec96d043a00ac31f8065075a235c157843108720fb410883f110221f84452813f16d203f45ec8bd70b2a541c1de83b309ce09f45c68b7b173212c41b2413f8872019421883ed04220fc440887bd0056090448481e3027e0df41f2815909d905861b580c482ab03145eb402ba7da05541578b63149e05845d394af03e22aac15d8bad17561df440e802b17410aee10982af16c601941d6877725520f041dc802b10d62dc45ca8ba10f7a24241ac8c4d124e2e120f8c155174e05840f8864d174225b45d584c7057507c60aa8a4f174e084ca5782af16c605840328bad0eee00ac5d08909189a2eac46e86fd170a365c5d1402b8426131c01588571746219c2fe81f08577192c8af4155a7da058403283ad055e25b421882bb07be055440e838b08022f5c5b4955515661dfc46e83bb171a2dec373956687bf0aec518843112da151c03242bb886225b40b08065075a0abc0aa82bb0c9a0e2c2008bd716d21dfc46e8b8d02b20f7a200c4011d890e2e52c8a53098e031215dc155043a10c44b6816100ca10e41f6821107e220443de813f04822f6407682ba84830eb476280c50ad6184209fc211043a019415780cf121231346cb8163027e050c121955717250556218896d071609044848154848325b41204611aa4a02ac425924303ee13b22cacbd9077a1de41d988c916f62e6408a801a87db0eb452c85951d8a060c2b5884b07d910062b58400828b293c5d18145174e084c5d5853f12da4ebc85145fd84a2094c6cb8b8488031e1c3e6875f0e710fb652f857914a109fe5b58b9104a6240a0bbcb7b07762aca0b0d3ed08022eac3258a4f08620df41f2837f06922e9c3be821314da2e8c373815902c217f45554161974e2eac1a48161028216820b0c21d115d0506109864b0efa29b40bb8185174a15bc1f6949f10d6219c36b87bd0fc22294427943302c209fc37f931702821e6c44845fd8b4216b61578b63149e2eac03282c10772219c5ca87e9068a09446268e2112122e822d0c88b175910069f684008b2b297c1d98a4c880310c41bf80650802222c51883490a8d1556a0e8bd88a8f0d3c21c80f101da23242738ec5033a2adc55c864b0e4e27ea200c37f111610c41be840102b20f941a48065087213b610e83ad01da03a408d818509ce3b142b58a57039e045446444e794b20aec5ec4401a7da1002258c0a3015206c44b880ee88731dfc3bc8bde88030d24200438b934e0e2a200c9a7048224240aa838b97ae29645e3877f042205149d042418822090402e89a71d8a15ac4c48073007e1462120cbd714b209045e342bb877a0efc3bc83b316f62acc46482bb17310d3e52f83bf145d0aee08a941e83e31fa471041db877a0eec55c4155a1b2031440887bd098e294ca188bbc823b2f641de8b7a81fb0f9413682531719019607e8155023a03a4581806511ae2c44258877f22560d8c1ab8afd15fe16741f2814d151e17f41058b0b07de205443780c3016d055607e8a371622047407e8b0306de0b4c3bf81f111b626544068b0915fe1fa42008d96823b03b407880fd1606019446b811d02e201a403593ed047a2c3454795b7144a20544378b110a76428c7f0819b1eb9047607e8b03069228dc10883e9101a1fa4200880100ca2c441be82d30efe0d3c46d813f03b62c24373854b068a0aec580838b0e0a1c2443b8b1281fb03f403282af023a10e49c6896f12c2139c3ce814d02aa)) (q (ReplayFast.packedGroup 6 0x31bc19f820329be1ce41ca85e90cde0f4c61281bd094900ae1bf837d00ea00a432b82b301d200ac50f8727133e2a04a09873b0b4e5494323402b86fe0b7c1be807500520acc07880e901da535c1a48309082201744c487171b1e0a746fa8073055a17c401f8f83283e0b2c0a9851908d215ac23686671502286c05b802b01520ff4243430980ea00a432b80f101da0f74a6b95df022e010c0168c6f067e080c18484e710d24d942c48755068a0642184c07501da00a41598657022e010c637941301e203a454085fd0612191c2ae95d08e9b3e0c39e47419b1e0a742f985310b490c26ac4824325b60c2239ccc6f00ea00a415980e92bbe243c4a193be8e4f06a455d829d1bea5444a7447198e2e2aec03a8029056603a4a6b943d2ad217c41a28cee8e2f30a478a4705a3b636648414553887a10dc8f090e10aa63dba380d5dd086e43e236acd99087641da2aecc4508de0efc2ae8c990e963252351d1a90d46469a184c3090da91a8e3519198847308e485f46ff86065602010c0212081120e45b84831146477c2468f6c8dfb574437e82772462489c9178f99162e3fe237ed0c92186431c7de8b171e751b7e90d90bb04ee41d236cd0c104ee488a36acbbb173e1b7c3df45f58be24c4c2fa46cfa3aa0bc488146c59f763fcc13b8fb28d5f09dc8d6464d8c9a0ae233bc02905650f0618783c0869b04241a6466b90ca1d422accf270ab1199e2cd84a68ca32fc439e464f805219369c482b083d707cc0f541bd837a06cc08d41af846a1afa086c1b9035e046a084c1090219191eaed85fc8c230e440d983d08bfb533c588953323dd14de2fe853714b917f629a854114a917967ec903b05de43da2d6c55508c5169628a85191256153c6c045a196fe192c592459da6d22cf43228b3e8b2b15542344559a09e194479645558cce23da2a9c6630ced153681a835916b9151e176830320450a7670c8d8f0d320a72276c1052b1d139e2cf958a899f466c7c581991fe111d62f885e90bf21b3a220d2cf0e810e1e1c38a4308822cca1c3c475070d1336a6b8c6f04d5131e192893f0641075e336901d03ae0a4a218c43115a512c63b2875f0d8a1802243cba91d8a2f52237d43f0ab22bba232c94715ea192c54f444186de2d5a210c77f084110c663d8c3f02f631b20f5c1eb038d108e2e187a088430dbc46d4407829a2402200c2ed100d0ee604183b8847b009c11e43fd8a7a1d321f6c6130ba10f7e2bd892c878317e426641a5834a00421dec3e70eb10eee36089968773007421143b78dce1fb21d8c30106063f6a1d7c2bb17550dc632791dd1f36121c90b436b92da57021b4c369090a285a1b4d15508de4582036c08b00d90d9e1ba938e86cb145428c85930a0d0d662f2945686a725ac25142d3894611ac2c784a6853f0054499428385060a7c1de83bf15810abe16982ae869f0dbc54a42d392ba0dac1b88c4e855f2cc45a9836f14810a7e60283c115910a0e5798c510776307213fc5af0aa61452135d5470c8d084634d821109163d1212dc71922590436086811a84a7053ca0187690841084634d913c83e3082cabf942f0db22caa0edd5531195075e1ce8322839b0a0c29441a3843a164c0e640ff890203fa0bbc1a30a31058e1de8b1282870da452e955917550506482811e827f032493540fd970203f45b84133876e2dba097c3c7048102de05b8a58824f2f7c1d98b9a823b076ca9f8bac816f293c52f9517145d02a62aa8ba68097012c18a925881470c841e382dc813b0d9c1c58baa80cb02442324063814602a4016402ba08636648bf402980ca0eb40148b03005602dc04e8b1300c60eb446b859d02662bf40c19408816f00a45818065075a28dc05b8b1300c600a458180b716261694586811d1a7e2c4208ec029016e2c4c2d28b0d1606084403283ad102a21bc58882d303ad02de015802916060abc03283ad077a0efc1d98afd151e2c0410e818305961534a11402b805202dc0148065160600ac04e8b13075a018c0148065160600ac04e8b1315fe0abc57d83ad0c9a2c1c1a98afd075e0d2c58090d92616239440a8b0507fa2c2a04ec221075a235c1de83bf07662bf45478b01025e0f8c0c188c106c900ae014802b013a4d44589409d80522c0c03283bf2ac22a3a031ca8f07620904580402b80522c3457f8a3702862c0c1aa80291606436440887bd0422049c0b14029a7da0abc032802b005202745d38bab0efa0474031878716e20d9c1d688d7028204fc31f86ab02ee2aac10683b5172a1c4c17287390daa15ac97441778aa204ca09fc02b0052027408e8bab16e20d9c03288d70c9645a409f8aab01da05c4a29413f875a04fa0a0cbab16e20d9c5b18b8506f2094c034826b2141018e5d58b7106ce2d8c1108bad076e0f041f18aab030604cc5c2837900c6094c8504133844203a43b3411d805202745d3802b00ca0eb4157811d175a05dc31f8bab0efa088446b859d155607c443588a502820dd4462806902664e1c1bd927e83e308340ebc299214505de01485a1023b00a45d38bab0efa02740158065075a235c157859d1556083495483b910d62e54452864b023a2e8c0a0837504b505065d5879d297a2e1208ecbab0c961b6438083490f3a0b2c11d409d80522e9c29d8baa8053019404e86ad028204741c5802902ee1c4c0eb8b7b075e) (q (ReplayFast.packedGroup 6 0x13f409f88ef0a960ef411885d703160f3209fc221046a0b6c1c8813e8feb08849e0871f12c209342898029121220a447285a10fee48c47fc90830fea446a472c9090052232c76f817911ee22d4472482992c2093401480b70fee20a476d447b88f622d2484c235116a39c2482c08f09e50566013815901e122d61108501116a175a262c8cb098a3c12481c8e511ed24068448275219523ce81c90f522de3f5c3478cd0911730c40d240c18316030204fc90b1116027c211852f0e9503fe8ca91af208e03fc7af48eb84da35e413b8f008a534c245f288f30a5120a641488eb11ed23f61828cad0a6a32a468f8c9c91f323f429a8c4f15e223e45f648fd98922b845f588f98d0e2b6a47bcedb0c9223d205bc657016e1684915446f833611ba47acca50a6a32e2479c6e3287a017422b851c91cb14ec47248eb8c9232aa472ce950ae22b8a471c181248223d42ca48dd962615f458648db8aee15f45a648c996162c342b78b1290973cb47c883071e3d19a6395802d0cd202ba127c84b049d231e56a88c718f922f605f80de833f263c45e8aa281eb067c07a8ad115e615cc57348c795aa2be42bd8cbc9183228c0918b7e917b15ec5aa46afa1621abc82248b7a356468c82188a11fc11d860f681fb0ec205d235fc27920ed19a635f8112801f11f40074141828238721efd36105650bcea5182f2833f0f7c0cf41a3830a068a155c669055512be04884ae916715ac4594743846a1d0a3d7c72b005223aa2fbc72b0052246a28bc5f70a2d194611089a08aa7138c3d744cf869223f2182c30515e22be42b78aea87630acca6682e0850f01eca468a61050d04e609c812b00590e7e691954c860b154c2be8571196d06760ce84ce85ff026458242fb8ca2157217bc69d01b20e7a155c2ab2a590ace15982fb05ee0bfc7d642f785f20bdc7dc42b385660ec481f83051f5505063aa81408247048c5a382f905fa4102451c9ef114627e2091cb47024640d2451c6f90df6488a17dc2fb05ea0bf47f2471b8e364742393c72722a1226e08482d4833f55cc0cf44d189a23172445c78f182d1a6693984b70d32109a43dcc47200121e602d8efc90cf07d43c984b6898b10f476f40d78e7a313406b44c389d205ea256c4ad09ba131464b44ad9452130c508419d833a12b2432c3e506f106de0db81ad040512fe26a84bf09ae283a427c10f0059213606984ba8d9f1b3c827484b87c60b52424c02d01a624ba31ac6351b1d18de06981d9096d0bce39594b503b1067e63b8575196506760ce819f1e3d0bae1758fdf23420bcc87e45538aa632f2176c6f50d95035e25b84b501ae18da175c2eb1f8e0c1488a42eb85d60bb47fa483783ea07b40e3439f873e211c08d481d964615f4548481989c2137c4e845478a8e16843fb921481a7034c4634807a8d210422a3c0211a7a151a353c6f508210e361c683788a53050429445478a8e55ea1fac3f507f6472a20ec62708390e7e08d839f05610d6e353835a8fe750dc5ac47eda5260de22adc10f0ab51fa601a8f2c8a8f151cabe41418eba1d943b481408dff504c924855c86c70dd4015402180421bfc83d83051f65027604e8362874b0b2c4c8875d07491b862f385f10be634f437047e193be0264559479b8df21bec7d245db8f0e193a1a5c34b16fe30141ab8bf486c72c0c588836315f90d465d38bd706ae2e321a5c35106960d8c61745b1a596176a141c28309c21e6a045c08b0b611f7626984d713bd1f1605680a705890f861f093fa882f041420b416395fa058c58147bf961a031458145e38cc6178a3d0c1c127251e6e4de89e9137d1e0e53a895f1c891d6658684e113911c2e0f6870b03911d46555809913b1154e2bb8cb08147028c19245218a2a14842a945e38c26178c1224741a1da40c417891428e73485c7c4849524250da61b49141201e44da393d1530dea455a38cc78b0c991c5e3ce8b2e8dfb19245ed46d58902453a369c0290cad1b3610f82b88d371e2c9c44677961a2c44581853b251d199e34880291e2e4fea323c26901e10e2e3188924813b0e2c04e8b708c772c3426f8b0e8bfb12ec06b93868bbb06fc05a455d8d3a036415645538a2a146428f95408a4f0a8407845258e7a03c2205c49f0112102a279c0f10572033415642b5a8260ad2273c5a70a31121e044849e88231b4c2ee86cc87fb13cc7aa4123860644a2073c0e702450f7617182fd22390d1604382a52ad50cfe2bb8a1c861337d494992490a4a149c31d94ec859b0a5c07842b38fba40ba158c10905b50846108869b226d05660ac83a4805700ac020925f25f203ac12bc05d022d05661d3828b109100ae015815387ce03c633b82b0817328ec5d140b7a2323fdc1779080805f1bf4ae8908520fa3ed48438b171e6100ae03a95df29ae036c01480ed01d203c4159865706fa0dfc16f802b0dce0564931852927ee046c7ff805d13121c5c38c80e300e61cf405c802f0c424c6c12b82ad08ae1554ad885190e622c841c080b702a6268c3e2843b087a0b348e941538cae16742a986d523a102de32b83710b3a1c12015c37f06fa01d40148657056603c407483dd29ae577c0158319061602dc39383cb078e045c021802d121e080c3aa88bc816f01d4014865707ba535c05b8741022d02de03a8029056603c407480ed07ba535caef8043005a) (ReplayFast.packedGroup 6 0x32405bc221278201ac034816b02e20d2400c85190a2a162405b402f8da600bc0b5817101ea0dd41f28027003200a428a8a15076e242433585a10fee3fe48d38f992236420c07c8a7a81eb0de401780c9804e01ac0b58171003208841918515078213b416e80f51b160324060926a8197006428a88b5044200a4074822b12ee046c94189050bad00be035816b0442032c1ba83e501d203c408d8797005d032e0b581710032032c1bc85190a2a03fc2d783d307c611ea07fc171003214640d487310e5e06340a9816b0032088401480e901e213cc4bb811b057a254a065c06b00d205ac0b883490032146428a84e70b1e02de274826d0ca102562ab8064809f2e541da8aaa805f0f341ca818703160e444a694de803300bc027861f045e0064098806911a23092017c0ed005208840178019019604c40358069047a23640ba85a90b3e05240a68c250bd617bc3388095078a546a04ac22102ea07ec034802901290066076801903a602dc0178137064a0eb41908c250bd6179c01480cb044223140ba931302920b740d380f109e61bfc3ab936518e6228c07f40b781d2006461285ef0bd6074c01480cb00d601a4017822102a6259401280b7278255e433e83d70a1e1d4c159817516fe07cc0a688d505b205e205bc02f044201a40358019184a17bc4b285eb0bd2074c01480cb012a143419880c10f2634f405b93090a3a2f9205bc699016d0256012815b02ea053c0a682d9016e1a642308507098a068200cc409003201ac12540198052032c0358069005e08840c480190a1e125c2d3817503f6053c34c8095064a199419094f10c0502560a6814f029202dc11a82d50c060e3c15985451181006600c8167081201a411080e902a6025408d40b7979602dc2d08545242902de07d944121e60f7450540958f6a024446b81348033062401480cb00d601a4017822102ea144c0a4814f029a00643328321197e0b3c0d38094803305340a7815b03a207c400c82c5016e117425240b7829a07440a7814902b6141c2f9867902261fdc05b41139196044c4818ede83e33b6c13888cb103a23920d7c9010d1d06862d081a116fa137c5bd41299c3250f43719308822721ec34b88f2805f03b4035806902d600bc08981af027d044e0358221005e04c4034816b025230942f78551119e142408980c903df054c08d412991ae04a2086c1530219076e0ed908d0c1e423a0edc60d0c12181c848402f82e200ba0d0d223242241dc4508ff282f319ac1d38d12821354cc58840ff97562adc5ed8bb90e0e2f5a04fc19b0b0d00be97c802e80ff137c90a402f813e01fc0b580ff06ea0c8c0178c250bd601ac034822101d203c40a983bd07760d32017c32306ea009c01480cb0a1205ac110815b092e166c2d38409093a1e34294829d01d203c40a983bd021203041dd8429031a1d9428b8179005e51d207fc09f004e00a4065807f0a1201ac03482210fda03fc9e085a7184a179c2f485eb084e0de4074876710ce0304639854681ff00a4065886500fe14243f6809f004e01ac034822101b60de407680e90ece030409981a1184a17a42f5879301fd0686284815b0b3605e65e588b681ff0ac433585a101fd027e669807f0a1201ac034816b0442027c9848be50eaa1d743b484251d5205e461285e90bde1e4c28e4179892e147204fc09f06ea01fc0bc873103521cbc2d38c250bce17ac0a9852282f30d2403f83ad013e0dd43d280290bde0064612891d11e224542cd8f1902f207c204fc029019601fc28487ed013d032e30d888a813f01fc034822102b600a404f8379019606841e8871f2782169c4728c250fee179c21381da8343088407480c10ecd032e00c84c51221027e03f806b02d60884014809f07ca0cdc06585a70dca30942f594f5077a3aa434f40cb846a08841e8861105a203243b3409f82d655bc1108865115d01fe035816b0442144c04f837500fe009c0f784fd0192175c0d08d8b019632fa0f7c51301ea068697c832281eb362c484407f8052027c32b83750a2613a41a48317061601fc27c84fd250655e407a81a9078e068400c85f711e2245c489891909be07ba0d0c15300d603242eb82210052241493540f584da175c03580c9044201a401481a101ea02942ec926b0eda21241638ec119ee11bc69c42c7860a192c3f941a182b60684163426d803223c448a891702f6247a0d0c26d1af237fc69a81a11e010b1e03580c900d208842ec926a80ff027c01483750a2605acabc807f0352054c1638233046213ca163c8b5045509c676d8ff7210248ac6689118845701ac034822101d203c4115811b0bae141c04785f304e218aa03fc09f062e0eb401486570a2601ac034844707ce01fc76d817911d623f416384ff0a0236cc04a85d7118e118429d8c7311ee23e447a4447813e0c2c18b851302d60d24223878f0ede00642fb89190e9624523f9c7f311b611923c7c179116a23f2223c15b088e05e43c744479fee420488c922d006e111c6eb478f80d601a4328c5d9027f0ef407840b7816e1e3c472409f827e009c289816b06920de44328327076e1fd404f43b780d6088427e80c90bae49ac328818b253e0edc39e894e813f144c01388b5049a242433595790052027c41448e5919616849188ff921064bfc88d413f87ae144c035816b06f2219419387f509f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4211c60f0845111690d8509242110c60e9907687c711b41f181d31e650f9e7cf84891f190f8e7c684891f3e0f8c7d284311e420f9c44844319f1a12242878f9e884b184ca358844883314d420c43e78c260f7c7cc43e38a123e4a1f0c3e108f211cc8e883e108e648541f0847307ce488c1f186130a1e14247f9921108470f7c448441b810e1eea139c32704e50f9e1f0847308fa486a1f1c3e108e611e48e883e108e641dc23681d287c347dc4ab8489240e0f842878fec87c30f849004107820e4a321f0c47312ae11b41f081d320dd0f8601b847312ae1224903920b060e183c12283df0a1247ea1efc7d710fa1f6401b83070d6a310c321431587f60c520bdc48502f50ee60a983b8849f1d94127426f80864f1a02fc05f04dd0566371815887bb1b4c39b43c78da601d2057c045015e0f060da81530b75039e0a980e6877b00f431b42ed8c120bb21ddc15307c10ede51b8019139102ae05588591312129a17fc11305fe27221dad28119950eae2f882d2873f0e7ca89802917a90e7e01484df17f5032e065905487370e6c83b860b209d0e6e306861923a10e467fe83911fd210ec1cf43918722010c80180711fea01741cd43a781121cac01e82f306b60b1443f439f8722400a1cdc4331fd50e464b08fe91fea10dc7fe435f807a02ca1add503294e015c02c887e867f2ed427089da863b108c9ff431b8afa0cfa18ac22d291508ee1ad8247062a0c6c18e823b25ad0d6e09d8246869b15e464042ad857203c434982ac812302446054337854603c218bc31716aa15cc59d43178ada24d2186c0190e560812182c4b5055612da16cc983130906760ce811285ab504c16942d185662dfa167c31125610b1e22291610daa3d2a15ec55904f6268a154c0190d99093e3aa8337049d0a2e270828a853b1dfc1b6936685171df429d8c2c84ff2f2c5c5853684e3009400a828b0c5509b602d8267808601c2125c05b00e108f60cc8112846b0d8c98941a5834a448c88a843d223908c60b8802a837f1b4c9e441a5834a44543698d1d037d06968868231034a441a118c42b222906fe88384372239046e02d8231007a299c0768bfd02d605cc1158669109e046a073c0e7073d049600c81251a4501ce0df80e7298501c6038801900e508ae3e092ce844300f4a69829f10aa0eaa107c755071907ee014807483ef00cca3693d083e752349eb85d080cb4b7403281c883e300fc0ba41af8d1e29140d741e190821bec37c908e83b71b4c0e8c041279103d612180f4825304a45f2415780320ae2089c157145e006415c81d102262ada0e8c1572a6228ba089cab3022614ec5558a8f018a0db455b411382262aca0abc157156607440898a8f02c22aaa0e8c1570a7a2aca090c6b701f204820abcab703a2055c55a8029097a26ec26b8aac82af138c26a89bb02ae2ab20e8c1db03a226ea0edc54100522ad43228aab06de0d6a0e8caab041e15043bf836f03c2376a089c11309c200a44dd41a98efa1ddc5ef41a78032095c039413f827e047a0d0c0190055062e30b861922850626403825e830f474c8df847d239d05ee2478c2682f3494c06e41778b1213e441585d50eba20c200fc017003e01c20acc41b0a55050620d814081cf00640734155809a047209fc66d0521047630d840e8227137c55a410f821e134c26a8bd4821f2ed426f8bb682130cd4017811a81ff05545d540fdaa862ea2027caa9009e344a07ac2b1068d03a6a218bac81932e7c3e58bb48183189c13340b78a3e18e435d86e881234d7c600408f8c26076a035c09100d6211a037c74d0dfd01ae2af846880d30aa4483402f811e0e6c67f82b08033235c017806f026208840ba80e900d201ac34a801900520b140a680f501e101be0b5802f044203a40a9811b01e201bc2a8402f81da00ba04dc11d01f900be07480b7004e00bc11080c907ca05340ba813701360edc949409b816e009c064802f044205340ba81370ece03043708d8f016e00bc110806900d6009c06483e512ca1d9c0a68175026e0244060801901fe28f42518b9f23922c141af9125225610dc04d40c980d600bc03480b70032088406492b1049604dc18f85150bd605d42768d8b029e05dc1a680f0819300bc03480b7044252fc0648703029e0ec40ba80ff804e04d400c822101e211c42518a3d16e5032601780b7297e00bc110806900d602dc013815312ca03c400c80c902ce0cc423880c1094628f41ef8b72819300bc034822100d602dc0a9801912ee00a428a817703a2056432b862d01fe03242f240ff8cae1684689912c816f01a405b8019044200a4074815301e21d9c935811b052e052407085d701eb03d434c80930dfd03d632b875a8193032408440cb84ea42da064d5330df902de01780b703e60884a3240b7879a03c4060806f852e0382017c16b027e03240b88019005e1454274822f00d601a41a4822100520304037810f0ab6175c04780cb02ae4f04958830d0cae00a49b28a3d0eae167421884b9016e488c8739221222610048ce40cb805e08bc0b880190a2a03042ad81f70a3203d406584a304fd032e1ba816b02e206a411780ca81eb4ac401740c9a9ce00ba05bcacb0992315c61b817b18bd00be014865701920dd41f2802f016e009c014815702d605c400c8515076e242433585a113462dca064c379005e) (ReplayFast.packedGroup 6 0x13fa117c949063628842b88a26830f1964270834a82f705ec0c341e58d1a540a0c8c1910591077e043940e83b304dc014801f063e0dec43b83670e19066e195865482ef0a8c146415382622a02083c019026224dc0e7406180c22232081c42f09c2138c5ea40cf80b24ca2065c9df0032296204fc03d037d024e0bb87550ea60cd2040c15b005501f602c805707810186049807d0eea1d1c2cb809f0fce012424e80cb0d1613bc41f883d105a2254287806119b220cc20d81c50f3e020498386dc8197024c04f85090fcd027e049856b0b2e1d1c307807d0eea16d40ef8745013e1e2401d81030d16033c962881b104649c43ed815325461b74419849b0a9e07145678da70195033e081868b08da142c03088910fb21edc067819b032616040ad835a819f11e436e8c550be211b42a792dd08ce033ca9a85470335040e01d85b509de4c7c932846d020e109436e806105e20c0c04487a1053620cc00c83d8813f01f43ba8047045e024c2cb87470c1e16d404f806102061a2c0f28193037606c40e2820310661c944a5829b022200b40ec80870dba1e7c23c868883cb011c0cd9299103649c40a993550db9066e23684790dba048607682f2820700e402385b509de4c7c41e926508da225436e8cd901121eec419409f80fa027c3ba40938b2e1d1c03e87750f52024c3f3848f0206217c40f864125321e24030809f81da08ea049c7a90e8e165c03e8775013e018404985b5250a179c2f4861b0c3e1f243c48307024211f408386dd0d164a9c27c8563086a363c2c641218e46040c430889d0d4e158a049c46d0932024a04fc07d0eea01243d487470b2e1c8c2da85b30a1a1a2c27884ef08da11f441f86dd10ba02245f385848127103436e407d8b2e1d1c15e868b070e1ea439182af0fce079416c87890e460abc3f3852d00fa1b7439184950b66027c42f888529621e7c049866f10c222740cd80310c1e22ec09085e105364bcc663883285b30af434582d910c6217c43087db110a227496c88352962145c16f88330f3e1b2414d43878b2e1d1c2b183870fce10ec3e4844b07be1e22225c3870fce00d43078493258a208c3ed82bd0d162244285806087bf10b40ed858c870f0af4284868a857b0af43f383870f52158c287806108464be43c44387892a13c215ec03509264c7a03ec07d0b7216d423f844d05790b6624a8102857b16d42d9847f0b050abe2da85b310b61244ae541e58a1a01820e9c61707bd054e23c844a81d705f45d340cb8e9e03ac0658c3e81d716cc61e85b7187216d461d878b02ed032e0f280eb13e6032c5378553188103ae06d8501188215042b140cb8b6a30ec2db8c390b6630f4111814f0d8d01fe03f801901da1b4c1a480eb0196074c2ad82d90ab2123434140cb80fe03b410e8019019613dc0a985bf1f09032e1a480eb0da6156c0658437218903ae03f80ed0da600641a4805b18de03ac02182bd0d0501fe2c386d3003200a41a483870c92163c6cb84cd055e2a0403f44cd8032168c3aa84cc8b1f0064a0c8c6e899b50642664587803222b228bc7230da112ce21384b30a2d15b6401879888a31d7c228927289fb00f40d882c883e3053c10d81f109f9157e08f87110a510e462af873a834b24842b6839105de06922b6c2f111c1157e1e687130e65082e089820b0412276222ec55b214d0b6622e88708197261416c80ca8ab7156c13a827b2179156e35f900a8ab3156413a827b2199117622e827504f63cf22acd08d04f2404222ecf3304f23c8a15ec2bd1ea5054e0a9845c8aaf054c3d1430d82a60c321d3c153074d0d6e0a9835a8457054c115410b82a6042a0dbc153036d01ce0a9807281eb054c07a411b82a6046a017c153005d01a60a980688aab054c44d455182a6238a17bc15305ed105e0a984168a8f054c43f42b182a60ac21c5c153071515160a98594837b054c0de453782a61552294c1530b590f560a983d488bf054c22f452382a61b921cbc153072d14760a987e481df054c077400582a60012036c15300d910a60a984288a2f054c935433182a60cc2195c15306550ba60a982e8840b054c102420382a6080a0fcc15303f104060a98100823f054c08f44e589ca4a3a19ad40d09f25732161c89f09c227da127c05d094105169a28112827f20644e784e316a103a6089814501d104260a9822b2b09022e1878105049e145c045830f06f1022e0a983350212022c99d82a3027e1ab4161451782de0dfa20ec60d08391406537801913e513fe0a9808b12c913f60a9821b0ec5132627184c913f913ce0a6812c8443054c1104477808611820cac301006e06520bdc17b23f211dc90e43238646121418f4305a826113c18244ed8d22504c2fe40b3893202ca274c4ed1fc613a44b08fdc89db3f7c21e8fe089d33f7c21b8fe089af090445844d585ca1e0a217d4fd13c10aae0a9842e827f054c155813e898b1c8c2448c7a897b492407882ad0dfe55b2037c06f01e10a7610a86db053912e67b3819922f512de1058c22885f4b44076822a834f069c9e4842e84af010497c896f04ae01c2242c04125f225bc23d80292792045a23dc1a1057111be01581730cf9118602e807088bb080c07543e587ca1b9c0fc4447893a532a218c87d11710f8e1f18495091a488c2188ff3088b143c90d4431891a12542368445242a)) (q (ReplayFast.packedGroup 6 0x55e459b94170842291a0b4d579145a150c0b489b9162214e40bc831f153d05e633a84dd242d05be0b78a1f161905be2b585c30af6266c388816f145a084c58889ff0efa1e6454f84d91f6e21ac41388a5069e11940bc83d92a0e123c54c8a93087e13e4ac1417990da223c0d4416f8af615ac4cd801913722c44388816f02f106a623286a5153d05e639d8799075a2a7c2728a9482df0d842b5957882d32a640498a9a824f2d3c0498b4a81b72c342b5812701b627240148019161e169c58284d916060dac1ed40db81b6049c0898b0d0b4e0bfc0b48785160505a658685a7160a136c106856b02f2172a093c11316262c343bb856b02d227241db8029161e137c093885682d32c343bb820d09c2172c093c873102e25cc58140ff803205bc0b483ba81d704c401540cb8b8e45da05dc37506920aa400c815b0176119c07f80cb01d6277c4f185c913ad03ae3b58bd7053a2e32065c9d9170a03ac5d540bb86ea0d2405d40bd830a0f7a05dc1310552086c00c8bcb0e064a0c00f845f05ba06ac05d806f07ed02ee1548bcb029e086c00c815b0176032c5ec8ba7173209643c083b30e12077405f80bd101a2efc5b488010502157205dc1a90a762eac4f18bdf024e4d7c6ed856f01760d2c5e840ff8032056c233864b01fe2f5c27089e288cf1efc58684e1076d117e00d84fd283d113691a84cf001909be99282e4808f011c242802904dd04060dc8101072d011e023802914fa3284078444b8f0e1352173c0bf042e0a2a005c2e7001507de24081f68867184c961410981da0422035c53700d5108e07692d6804b0054012422b81da08aa017c1f5005d107639580190f5d00e601c867e882b06142a844138ab21fe2207c27708390ec616f83b0872f03b41cb43e781da0882017c1e9005d0b667d9827b1fe50b2616c83e704f60b2218ed163226e53cc81a422f845e138c18e440980320df21f3c981211d026604c89e2877b0f9c7d143a78b361292186c50f0cd50bce91c82f3061a0bcc97c802910f21172186c8a3167d0bce91c80290e32103ca9242bda2961bd48a6419d839e0672012c025010e18aa137c03d0e5601d4080893684cf185c3099224835704ec1e58322824b03b405a4101814e19c410d81ab024a0c3203ec03d03be35ec03e810084bb42d463291b484b71bb4030416782ce00ec0198f6682cf1fa482740cf82ce033a0fec859073d079601488e7016602243d98518839b132462d84cb1409057e7868b671405004e00e801310aa03b4a69820281a7004412d40a5975200a44ec4027976e00a44ed4011804e0684013847725f20294008887901a6054c0af87b882a711bc3c5847a804f4be40a9850f0e76029400888d50a1a010c0138267003a017402d825d09822d145ad8b490826463c8c687232311054e05292f9002207f2069d185233a10d48cc40a58086009c0a981cd0eca1d5c3af80a50812034c038801d00ae1a042a280ed074e0c5a069c02702a6073405284090c36187c3ab8765008614340fe807101da08ac0848681057a01d2052c0430d5203dc3008681014a144c28184fb01a61a62052c6a90d024a143b280430a1a12c405281050c6a0ef20e6c1530086073461285e908ee009c25a8859109a4a9c17988bf0829073624c8524814b4c240e680a503c9054e97c81530812103c137850f0a1213a4219810f233e46648d090410846465a219c153008609bc30d850f03fa00ac00c930d0eae5002137c1530c3610242078043004e1cec219844d089655e42e78869082a1d5c137444da34a10f48d6444b889612242458f608897113422591af087a46a2226d1b1087a46aa225c4c50e461a8c2e28c7688671cec8cf919d23363d648d084950e4631ec3248b40881f010c0dac0290781054e021840f036a115424b802712c211dc03886eb00b2016c3ab8691262a18047ff85cf089610ccaa481532b31112e8d286af1db510ce18e88fd0d4506d6021868100e104060138b35010e06ac0da8743005a234c151810083fb0c940fe42d1a33a410413d912883fb235416840c183fa097a005c7ef24ae0ca413c8dd500160302054c3af0a7602a2217d2bb1795038e0a780e30a5510ae4748944818f031c37686f10cbe197403040418082092a085c10b026910a600c872b11d2256204cc099022510962ae956c883f00349488987087a44fa20dc2fb05421bfa006c00d22d2456c20d8433227611dc8a4441ba2b6261c006c00d12c244ea006d15b001a10ac9939148881b18cc33c83c68127162404943df829e4f121ecc2130a6a1df42e6886b0f7a4e1218bc56122ca107a14dc31716720a6c5a743c18d2250021c3c543254d0d9e16f88cc8167012405942d78e46466a158c1f50e1507de30981f682ef40f481984811e4905467e9817702a23f620bbc17712c23f420bbc4371fa9054621e8fd481df0e3c722808705ae17e40bb82db29ea0ac400b815101de23b21add21d0e4a487a1a5c18503dd0cd62d595710285018e22f815100c50cc6009801d0c8e09aa195c78725650c7e2c493e8804707a4011431ba9222f8216cc85122e901ce01f807301da1ecca69808381060cc2164c2792025038e00c872b029e4c240ba805d053e038a15ec8bf0a890abe0bc8720853715e45a6428d88520c8a057d2cf019e4ca402b80ae84df09bc426423b82da) (ReplayFast.packedGroup 6 0x45411e819d12de47448ea87250b5604a48e6413b890a44dc09d917b013a0c444b7897906d64e5438b413ba3a647541d6872512de25ec38d8bde826b0be48ea407f801a228c90a807f217100c68b08f4b21ae0544018866303320a1a095c50f02a104a637a8bde823b0da40448f528197085410c89de817302e45d540b7816e047a051c61303a902560f3800c80d7028c319802900be01ac33c807480d70474014806b016a230c0518029023a01ac53e93870f0e02d4593861b012a079439e409591be169c205873280d7028c593861b27be01ac0f780950e761e1c1bd873501462c9c30d86ab025213b4065855f147904a60149569053e114204ac0a30f0e2c9c30d86ab0052025408f85230e22120c0658839053e1512065c02909da276c5d78bb9160a2e7c81580bf06da17b204ac0a3164e186c01483ad26921b9c6fa84ed04fe02541118074812b54941b8828e80d71e1c0518b270c361aac08e802903d2032c120839500d619f404a40cb83d21e1c0518b270c361aaca38811d0052250403593c1012901ae06584ed0e7a1bfc6fa86e700d5025604a811313b62ebc5dc8bb5041202fc145411d814618cc014934f28e22c9c02f861b081a04740fd821b03de04a43ca924101ae276c5d78bb905ce2ed2094c46d248228f208ec10d0a8e1cea068c28d06f10326318802901e2109415640a3802e0246250805700520a7c03a872b007a0b14110873b0a8e230cac240178d56032400b80d10c3607ec9ef809100520a7ca38872b13321e1c42985110a2a11a4291816d085204d409b812900ae0afc3174091802e03440fd95310d5600a44cc80c928e2187430d93df003e0a7c3c3885308d2141c51e8d9701221d7439780e302da1462048c507075a047c399851f0ad6142c0af80a306b20242068c0c90f0e066c39787110e2625840148519078e0a7c00f803f02da04c40c840c9918651c4120837b0f0e22ac00b8029133225844b7829f003e01d41b38469271e54c40ec8a3d16362fcc4f58c0b02fa2dfa00bc961002e09041bd87870e6a22ac014899907ba047400f80752612101c09d870d0645005e06886ab002e1644355878701a2005c397819b0c36148c2b583ad28e20d244cc8231023a1b9c1be953101e20bec2319525147a032208ec0290a2a007c283401780521cac4cc878704de1ccc9928711002e146409583190719005ea388155023a186c9978513002e141c129896881a300a43c393df0c36066c38985a7094a3e0c388932f28e203c4156941301a211aa09dd29f071904e626988fe82570c3c20b40ff844e08b481140e781d603fc0734127800a12ca085cb7f07e62bf2083c0ed007a500c22040fd81da077a070c10b126103361ab8262812b120c04a8a3c8197313427640c38456503a058cb7116fe275439f8b7a815700fc03881b70c29024e09f83c10f7101fe13c8b1080d3113458840658c1a02c2031c06500c62f22032c06902b6024c0618bd50a7a032c5d48bd5161e01fc0628065076a043c2b58c290155032e0618bd50a7a040c58781611751030e9ba80938226081c0618bdd175203f40498b8f06aa03845ea80cd019503862be8064819b25cc40a880b065a15dc396937b012e0194221848117aa0e9c5db409397b6030c5ee8113175225cc40a886f05820dbc5ea80932526130c5e740cb81262f3a061c0c3143e2f52061cbdb019a044c0658b8f018621cc40b8d3f1751030e29f80c327ee2f3a065c35d114e2f3c2b880ca819b044c3738b8f17b60d745d484b710221ef450f8a3f17a9032e0328ba880d3055c52d40659d8a170c29e8a5b0032040c1ed40639752055c52d8e0b17b500762b5846d024e04ec0b480f1052e03840328019066a0874066810707920f2c03481a100c6155400a801d034a04ac0d68204803b091c1268210802b005400e807080c7006419a934f00c61b9c0b7406381e20a5c070846d02d20cc4031801500e1018e03183cb00320cd423681391246288c0a8834329ea17e42f580cb08d209241838176820f0a6409d4065827615ac032873a80d3049c09d934f151a2c8a032c1270ad604ec032810701e20a5c07082b900d20ac419a869308da05a40bc856d057105e63c3846d04224cbc1639325097614a2083c12702760f2c032837e80d31cec0dc839680cb049c09d846d0ad601941e587fd2b16060496840658ad6049c2368107024e086c098813b05721e1c078856b08da05a40bc819f17e2019406c855d03464dbc920870f082a01a41348efd013a08420d1d2a7021a17c433c419f88da24e4093856b01e20a5c07082b10346067c15641a38ad64dbc23689430bd2309445941798ad6086c09880f105721a4c3c3829701c211b434a82ab26de0ac40bc819f0ca60de20cfc879116505e69208bf107ca17d20b4c59902d200641af83a282d305a41e5833524964d3c1bf816f938200320b4c16906560ae20b4c0ed034504ee09d816902dd04ee09d82b9043e049a0b7c12726ea04ec093846d0ad60a6c4e98b5509b64c445ac81fb16aa22fc1d68955017a14bc5a5413b824e11b42b580290bf60a6c0c2816f16aa2d6426c8b550032291c29e813b12a905be2fd81698af22c3209dc21d075a072c09d8162824f15ac0b7819f10d205bc0cf856b024e2a8c2b981691535049e0b7819f0afe15d4093856b1622))) (q (q (ReplayFast.packedGroup 6 0xa5c00480030326002c417849d0211002e0c9896104724bc40cc801106164dfc005400992c2002407c805280ab068443c4053806e33a4032928724421f5c309824480a3013c0d0896100a221e43624051809e06844b08051060e21e436c4051809e068443c826708ee258411c86d92bb61c8c01b82450fa61f5c412887d117610442f085df0dae1acc37a86f101463afc8f590bd00c201543428418809f010c4b0804584961172020c2d902a100b690d827b22b900760278da90265004e30d8b268017439c13b90948013444c13b90988003002c00090df0082002429395c88013004c4418009008a000486f8f83071e440c016847b226d00268e9800b209e004c7b38f350fb21e9c3e99257008a018c020839b23a2000486f917b003a3f9c25c81f7237e113c2e08f83052e42d41c08265032a002433a80a0805b474c005904f00263d9c79a87d324ae01048e8800121be113c2e08297216a189c275401d805a474c005904f00263d9c79a87d710fa010438d801c805b45ec01691d30016413c0098f671e6a1f5c43e804123a20144187910323aa1c9435b82ed2399014657e802d8016413c03d804508f5004e00090df0016413c00982df005a45ec077910305de0b8c7f3805f226d00b616f800b209e0bd4180913701ce3f9a009c00121be021c02091d10466002c82780ed007a077ca31807d03263f9c009917b00a2127c0d881bb040600b407987b102310146005904f23a601041cd800121be126c7c191cf07021ca40ca40138002437c076807d1fce077c0c98087007a002c020839b0466413c009805100590116020897900521a8400090df00a63e0c0368045068a021c01e94630896127ca3a807722f501b602091d10002437c005904f04f6572489b82a1271601b414a4053808225e4014800121be08cc00580f1052e0a8415282a304e242d4ae48b1100a600f40ef87cf005644dc13588ac80a701048e8862723a6002c8278f6702ce3cd458189c9081e1f4c0299257019a17b2022d1d3237e1984005904f1ece28f438a40418082011489b808b08f601cc03c408ba3aa000486f800b209e0c1c367808b1fcd01e602091cd008a44dc00090df0d5a1aac369806d00ea51c40b9930d26760a4c1bc89510fed01ce35686d30002437c02091cd008a44dc036807528e205cc0b5930d26760a4c0f78243025e250c054917a808b000486f800b209e09d429390b480832c448ea80450da6474c8ea800121be01b4020917b0e4a2c4c26b82b88083000486f86d300da4734005904f23aa185c118802b066e40747f3847b02b6155c12f830703a651ec17491cb01f21aec4b39102803b47548e9917b0e4a002c8278303082100068e9800b209e0074020807322f602ac07680eb226e0bd48ea86630c261c94088926f0512000403c82450fae1f5440492c907864bcc0c9846d27250446392880511020f0c979819308da0492075c0ab01da01cc8bd804102e203ac9a1830f220610048ea40ab80e645ec00e800b209e3d9c0b3948724de1f4c95191d480e7010400e800b209e01cc7b3948724de1f4c96c82df015605c403dd13705fa4752039c0730081017e18c80e6809700a403140419fce0074331800b209e475444887d324de0b34142401d8016413c1c0804b1ece04a409a9137003a01048e586c3253e32fc088832500f609d413d90b523a200f419e833b14ce18cc02f81bf021a500c298812480f70c9c005904f23aa3f9c44887d70ffe44dc17e807b022a0dca03dd1d5008b01ec89b40418016413c8ea8fe70082224200ec04b1ece011409a91370016413c00e8275049642d200ec00b209e475409a913705fa146c3ea92c90252012c7b3866302760c4c8bd92f308da00748e781c1024904ee005904f23aa04d489b82fd15f904d6094804b1ece04d418780e6826b475409483810016413c7f38891026a002c8278363239a4a7c0e991ca826b002c8278cbf23964dc445041298016413c88181291fce00dc30982ef048a1f5496487d710fa1f4c3f7804b1ece0e0c8bd838123aa1adc45d85bd239e0c9c0e28135226e0f4c38f83ed08da102405a413586920c841e6412980963d9c1c1917b00e701cc009813719e901ee37c91cc8097012c8ea405181e63632025c04b1fce08c4028910300963f9c005904f00660e0433186131cb644dc17e824525e21f5c3ea887d259252c48e7807b22f60e14392950d0d0e104437786f30dee018203dc1050626070c16d94070d6217ac35e86c100f64e3c421407b80f60ba4282407b8016413c89b862923a101460258fe700f6002c82780330702198c309822705e209841c486b7048a4bc48bd87d30faa1f6c14b87ef259252c48e78135226e04a41fa91cb0fa20c5427a883b0c46014413990b4826b070c005904f0c2609143eb887d1cb60c641e891cd0e3e0bb405186cb0d0e1dec12d41298016413c178804b1fce00cc30982450faa4b24a58850b239d04560ae91cc8097002c8278307059a4bc2020c1d32399002e00581150252440c0258019090a44dc8ea8041216a0ca42de87f10fbe25bc27b91d104f20972094c2cf001504569d38fe6809704ec15c400b80163d9c09d845a8017474c8bd8485226e04d408a8fe70b16112402591d10e36181488191d50d6e1c94365889524de002ca4490b50a4e437a08ad17b012e) (ReplayFast.packedGroup 6 0x15ac016803100220004023827b00f101f65eb8ba7161a0db403d4077a6be01260528bad0083037410b9253277900b631f80f127121dc40198017012e1a4c3e6869b001200c440180290d420eb40208001008e09ec03b88e700f601e402486df005a504c06c92e1023501ee5d389df04020faa03cc6a100f22eac0528bad055e085c391857d0ade14fc05c8113174a02f4527407988764a3a03bc0090c7e03c434d86930f9a0eb401488030066005c0208001008e09ec9c48771012e00c4350873d00e601242b5848f093e2e7c0138773175d01ce5d389df0ee62efa024d35f014a22f45d0404796062c34589834d26bd01061d68405009202cc223800300822c0c58688c926bd00e601c80ae80831cac47d938114f900e609880cf0772503a004c021049e0024019c047004100c690b803100062c4437a9224806310ec90b402181e2005c4b792f9005201f200bc03100722c1400b8961094e00a414f947105aa00a400b80752a620084018872b0c62363c02e814f025a036a018c017005201d414f8003080a008401c80310a9a02743ce803300d6131c15480528067129ca38809d0f3a01ac192814d098e051c06c81bc806300a403a801f053e000c20294710d261cac01f816d040a06fc375953106a6014a010c017078e00c400184050082128c0198349002e51c44cc869300520a7c00f817302e205ac356806b05a61454298941302b2147c093811f07aa0e841cc84bd00420e940584041806600c401c8052806300c4019c78b08dd00c60198b10802f1a6c00b8b11006200ce1a48b030fd62c32018c01716221a4c3e6869b12f2200c0188b03161a19dc29d80c528ea058cab2871680631a6c00b83ad0ced005e34987cd0d3625e401c82970052005c0018405006a014c253807308ba0a8403a805b00e200fc01885a907ae264c16f8717006500c6020801705a200c40cc809d2b12044a039c003080a00e434d805309461a4c3e6802900e601dc2e08f83215a01d411881732bb64cfc054407780e61a6c34987cd100600a403b90ad055a07d40f682310752071c07440778006101408b8349005218f49708231046a0bac05840738006101401c869b00a6045c34987cd100600a4039807724924b841b1931880ef000c20280390d36014c08b802900e6128c156855d288a0eac3c840738006101415184751286155c03a4053973e2ee41978bb480731a4c03980390f9a25e4401807700a619dc1a4809d0e2e0eb4ab2947480ef005c00184050f8610ec1b8403992c200e2029cb03161a04e45894039947a11b4a388483002e01cc01480390b26014a01cc46d013200e417f407388da005c0398029080a000c10f82fe80e71a6c2368029147a120ca38858900a70a7c23440398ea20cbc3f040338d42458481a85e321ad005e7c880811f1e1a84019840500fe059c79680171eb20c0c02940179f12020401980731e9610ec7c680391e8207fc00b80731e9600e47a0830b006601fc79684051f1200ac0b8884b08763e3478f807900ee184445094f30aae3e1c2368f7d011a51c49454039810200cc03f84050d423e240398f4b005605c4425843b1f1a3c7ca988079083a00a401c80f9064e10b4035889706f23ddc2368f7d090602ec02e80e080e73e24019807b00e63c7c01f8f89006606fc4b140739f121be403f8f2d05fa0d240198081087601cc2b48f8d1e822c445bf87fb271a4d244bf833d054e0cec1658523037a0f4a029d2a300a61f5c2f0843081033e24019865700f501fe4b78033080a045c03f801909ed01fe4b78033080a01f60e8811680f301e47c4407b88763e3203cc15b006610ec1e38f8c80673e247c88f6700661bd44b08f8c80673e3c0198f1f1f22000c03c8f2d04be212c7c487d710fa074c7c38f6708221c8c2848f8a80673e447b392f900163d6403d8f4b1f121be401980031f1e183c0098f2c80f700cc7b3800300163e3c3078f5900f63cb4181823f0fae21f4ad2850d1f0d01ee5638f6680f34be47b340779f16129c7c784830e463032039cf2d1f164d2c7c7402f81b21574017876680db1a743a44065829605d2031cf1728c5018630b80c080bf086c28e838a80ab457c8a384350019014e39280a280a3050c04a404f95020032026c09b030604ca022c6450c922c42019c033001600de01b800f05ae468201bc00f233d00ce287800080270c0cae9400f8aca0d6a005c0010006002c6428b110026228a005c0030002002c00780330dea2c42019c00f086a11dc8f6400f901e25849108ebf244641dc019911306261434007921100be1ad47c68f350fae1f5443e92c907c6143c90d8add018e0392019d22120ee185c178823f0fae21f428b8444801f488c8af88a32869002e90c80010006013400589b5006e03fc2868961242a42e48889073242e03ec30486270a1e483c1fd86b724261c8c00786d108a647cc44a8033107a21d47c48d4f0cb612641c34037863214344b0804d020a485485c9073241e485c30482290c4e05c4287813d135a484c0c98f890e721c8c007803323e607cc66a90e4801700044b0807e80070004001823125f2258402680448007000497c800101e22584001907708ee002682e843520e5000e4b0804f0342000c43c86c5060e1b62001c961009e014402a86c50dbe020401b89610472184c12287d90f6e)) (q (ReplayFast.packedGroup 6 0x95c02e847706f22aec00d929f008204c411b8b7f15fa192c00e802c8037086c3f68309084e17cc07a401986f20aa401286910262006441b84ba80330534008c2a9004a003c2018546801f04c400d800f039e1eb40488037002206040c281cf01222264a3889990e3a0ba419c8018806f03c4098800f0f5a05fc0e7809100361a4c00886ad01a1003e01b80bb0ada003a01bc0bb003604c4154821b079e26641bc80910f324c940a68037039212bc2528024803704c410d81830036072c0e482ab014e02b4032808306f203c419b82a707260352008c0bb001f003c1d6804d0f59003e098821b00220f3c0c181c90556019408680ad079e0de4401864f01e2003c2e980d4802304c40e7803d0022069a03dc09f00f500ee1fe879b1251006600c803a8053006401440a580320cfa051c019031d028646b8106813f006425f409b80321d6204cc0190215025e00c822e812700640494095803202c2046c01913e1022e46b842a810f006418b408580320ad2041c8d70f9d020600c818680ff0064081407d80320b0a03dc019039901e600c82ac803f006400f407791ae050203ac019095901ce00c828280db0064254406591ae1f12031c0190f71018646b867080bf00641fb405b8032500202cc0190571015600c82b680a70064503404b860e0182024c01900e900e601c803f037d00e60f181db003200e402082b3064a0f1c35c809d016101060f1851f00820f1c1a486312a6a52cc0ed80190cae54c402281ff0cd602c2022c6570d5a0de44cc83c702e6152c17b80f08083006400f8631064608d41b1865713320b74174839d019100e69978514806f1e1c3488523165a4afca38839101e2086c39e80d9282603d4238810d265e00da00cc1a1003200e4369841e803300641b540398082089401c80430032005467c88ad112609aa020c4050da60064020804b00060114ace921480830064021807100b211dc01c839f03fa01b4456403988ee1b4c006898d00a900b68ce80110e0100ae076803880531cac067802a804f009c020846d004200a40128691280200b40218f52804f07ec10d8131004e4f943164041808207ec10d813100521cac0324041960a0084014833f00a5009e0fd8021043610bc0068029004200243ee83f70d22010439586a100b613842548049004d016e014802100121f741fb869100821cac1a88bb50093095429994191099011e2368029023a518c7a9404183f603c4014872b00b613cc38b81fb00521cac02d80f1054e07c40068021179500ee14982ac806f00dc0a38024806f18cc33c84ed01b2017c0de8185268d00ce9ef85fe80634bb4012402d8d2200a4031402b807e08ea012d52500110086014953100e9005e0b680e2801f149c077820e801300a401980090056008404b8017001e048c4ea803d064a07043128423010a020a007c021012e005c004856b001e00a41a483db13b1005e004856b002e01040074017805600242b58025001e00cc01489e50042025c5d6878507b6037c1a4809d017e0c945e281c10ccd00260168017069200dc39d80090042025c01489e501ba1eac40980f1175a085486c803107d100de00b83490042025c0168029075a00dc4f28bad01ba08541ff403780d6002200bc033002e000c010802d080a00a4023803700760d6405a804917760f2c5b94049880a00a41af817a808f00cc010802d00521cec0918b8100720c9201dc01700061014014872b093e022401e8101281d00de01487b3090e1772016c03700570f9c0104017806603c400b809700522724581821516221dfc03b8b0316221dfc01980f1002e025c01489c9069202741b580dd0f56204c94483ad297d00260048029244200cc0788017005611b41af83e0805700ac007803301e2005c04b86930f9a1a8401d8349009100ae07886930f9a1a6c0198017052e002483b88030ad600b401d804721ce0a8c0158b0d162623744648b05069a044ca918499000100ae04380290e56000c202803d0556030c015849f0f9e3e0a023c009006641dc91086a10866221c1a088210c82000a01dc0f1001200cc83b922112f21a848af809d0e2e0dac16f938f0542439c33185e3282a00ec001402d801248841f08009244200a42b58495091e0ef40598000804b01ac2ed400f8052003c3c3806b0c99003e078800f004a00b4586836d17ad00b6a98836a804b00cc00b8029174e087c53e953119e9003e0198017005a2e9c012821f175a003c014859b0169009658186a1014a00cc00b80970d260024014821f02264ae43f1827d04a20094a07402d805a00cc00b80970052011c0398bd90ef201ea039c033002e025c01480730006101410f80b50226082c23683e9102a1f1c0b28153063901ce3568033002e025c01489c9162608543bc83ef102a4ae40a24047805a00c621c8033002e025c0148031043e01cc04f94128063044c15d84b7077e20545cb89e4805b00cc00b809700524e2434d877117ae2e9c58689df01960db403b400980521a8431f8803006600240788693002e4e2434d87cd012e1dc40168031008e01245d389df019601de10083f080930f6c024404784f6027438b94172a9651d2018c02d0c7e03c434987cd001200c435087291626000c01d848f0b6100b6350863f001203c434987cd0066005c04b80290d364e243b8807d00ee) (q (ReplayFast.packedGroup 5 0x4e5a00dc0230036176c1eb4023804600c40108025005200b44bc814d068e4e3c0788173005d00b61bf8d970286013a014c015003a00a413684a6805300a4004825700420054016849701ae0c341fc402d8012007c12b80310c42005400e84a312f200940108457005a0b849ca92af00a100b61bf811700ee37d2014c021005200941998257056600b400a956900ce20e422c803f0e8500c612b8021005a00c404e8095006619ac97082b28067005400e932f094e142c1844031805a18c401280491b1e50f455d8533029a0112016c021001203c4015d41300bd00a604e8094804b095c004802100be0de40108009004a020434887cd000a01cc0694025804226641bc83b10131008e010805f0011007e010805e802b00140118043007e005400f8021004a00a42d285210a2a24ac28f81f880530054011803f0086009401480230086045a012c0210a4a0092014d4711255008e038805708c20084018401d802a4f9c002c049000a009a00dc00506fd0066046806306da01f2001c035131500060058257000601648a0800121a6198c818818b22861a8402386ab0d5a19ec440888924de1f6c448815100563d1453492d907020b7c20b87408003000407e802700b100060008f530027004c03f80a5078e005402f802708ea0a4418280d90072017401480328027008402c400b883e000e97c801b0006002c02c80130032127424c8477001a2584010880312f2009c04880490142007447e8567010e1434011401d887a45ba00cc01312c2006400e82f300b1007623987268033010c090808900320122009c961003a004c179848d0075004e009801d092e2584010804304da024c0d7856d036a028c39182c8803b004c024801d08ee25841da808b282612ecae7810f092e115446c863b035e38fc04b401d809211dcabc849700aa504c03d401388ee00344b0808f057a078401d872709560ddc0cb801c801700344b0800b005a010c00981b500420232009c037009200f424b8075002500f6abc83b4806f11dc042402d887a454a009c2f318f21344029400b88ee110c02c802116ce0232001c96122c6457c30390350006003437a802d22ba1c8c01b800b002644a201bd03502a20d640c4402d800614248ac804b025500764b09175063611dc8a6401b92c209b42098068803304c4030400f80b20016002800f078a0dd4154801100de0092007c011001e086c00281b306f21d9c154840300490016002800f05520044012837501e2164c20d40118b52003a002c00f0b52003c098821b0032006c0d88005002205240a784270bce17cc07b83648023004400dc0190262086c99f883703d6) (ReplayFast.packedGroup 4 0x2c800500020024355800700060084005800f12de003400c805b00d600fc263400f8002008400a801d12c22f2c9ef801080170004004800700060054236801d009225bc078876112c24d24009807880030024000800f000e005c202800a802f0004004800f000e107a007c02106a213840364001801e001c000800c801f008400b8787257e003a00bc007004e012400380110a9201240038979022e09b49c740118dce001c001804904ae005c263400f80320022000c007000210dc004400781e20024003802100be11dca094007804a001c1be8015001e006c273400f81e21a4c00a800706fa0044001848505be0084236801d0012128c0119249003e115422c84570aba036409b80292a0a155c00789430e022f2c1d7864b0e0900a60038003090a1ab40eb80b70a29008e010802a803704dc001400f802a0074251847500ee5162003c3630007012400a800700220de40018339004603c434988a8800f000c0118021000a25fc1eb83cd013a1e1c38982e5001a06343738bca8007003c0118021002a11b400e86a10036095c0028025082619cc5e58d970c5a000400180070b610096010809b0011006e0358023000a0f5a007c02300420de400d802d001e00a41e680250e260ba2014c00f07ad00963c380150eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31884 : (runProg 6 (evenMask 217) (s31884,get4 s31884 0) p31884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h84 h86 h88 h96 h104 h106 h108 h118 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7169 u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4871,(R Z7809 u108 108),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5533 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6440,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R Z7283 u108 108),(R u1 Z213 1)⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨Z1934,Z5824,Z1934,Z1934⟩,⟨(R Z2779 u22 22),(R Z6568 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,Z7588,(R u65 Z434 65)⟩,⟨Z1305,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1305,Z1305⟩,⟨(R u106 Z2116 106),(R Z6100 u122 122),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3096,Z6690,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z646 79),Z4606,Z7694,(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5339 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2369 u42 42),Z6224,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3272 63),(R Z7011 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,Z7219,(R u65 Z26 65)⟩,⟨(R u79 Z789 79),Z4897,(R (R Z7830 u104 104) u118 118),(R u79 Z789 79)⟩,⟨(R Z1812 u100 100),(R Z5604 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6474 u108 108),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨(R Z272 u22 22),Z3854,(R Z7338 u108 108),(R Z272 u22 22)⟩,⟨(R u88 Z1156 88),(R (R Z5071 u84 84) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1972 u104 104),(R Z5855 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,Z6608,Z2859,Z2859⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4254 u22 22) u86 86),(R Z7629 u122 122),(R Z484 u42 42)⟩,⟨(R Z1338 u122 122),(R Z5230 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨Z3188,Z6898,Z3188,Z3188⟩⟩,⟨⟨Z692,Z4692,(R (R Z7717 u104 104) u122 122),Z692⟩,⟨Z1493,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1493,Z1493⟩,⟨Z2388,Z6264,Z2388,Z2388⟩,⟨Z3372,(R Z7032 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3703,(R Z7241 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z887 u22 22),(R Z4933 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z5723 u96 96) u124 124),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨Z2654,(R Z6514 u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u15 Z314 15),Z4000,(R (R Z7382 u104 104) u122 122),(R u15 Z314 15)⟩,⟨Z1242,Z5111,Z1242,Z1242⟩,⟨Z2032,Z5906,Z2032,Z2032⟩,⟨(R u113 Z2956 113),(R Z6642 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4298 u22 22) u86 86),(R Z7650 u118 118),(R u15 Z513 15)⟩,⟨Z1389,(R Z5284 u84 84),Z1389,Z1389⟩,⟨(R u36 Z2262 36),(R Z6164 u118 118),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3233 63),(R Z6964 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,Z4762,Z7742,Z715⟩,⟨Z1519,(R (R Z5394 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6304,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R Z7260 u108 108),(R u65 Z127 65)⟩,⟨Z937,Z4966,Z937,Z937⟩,⟨Z1912,Z5802,Z1912,Z1912⟩,⟨(R u49 Z2706 49),Z6546,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4098,Z7450,(R (R Z378 u4 4) u24 24)⟩,⟨Z1289,Z5179,Z1289,Z1289⟩,⟨(R u36 Z2048 36),Z6062,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3057 127),(R Z6666 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z589 u4 4),Z4460,(R (R Z7671 u104 104) u118 118),(R Z589 u4 4)⟩,⟨Z1406,(R (R Z5315 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2342,Z6198,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z6990 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4796 u22 22) u86 86),(R Z7766 u118 118),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5419,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6348 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3510,(R Z7123 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3602,Z7179,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4877,(R Z7813 u118 118),(R u15 Z760 15)⟩,⟨(R u106 Z1755 106),(R Z5541 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2543 49),(R Z6448 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,Z7287,(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R Z5049 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1938,Z5828,Z1938,Z1938⟩,⟨(R u63 Z2824 63),Z6580,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,Z7597,(R u65 Z446 65)⟩,⟨Z1311,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1311,Z1311⟩,⟨(R u106 Z2167 106),Z6108,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3128 63),(R Z6696 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4616 u124 124),Z7701,(R u79 Z657 79)⟩,⟨Z1465,(R (R Z5344 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u106 Z2375 106),(R Z6232 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3293 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,Z7223,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4901 u124 124),(R (R Z7835 u108 108) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z5623 u124 124),Z1817,Z1817⟩,⟨(R u49 Z2607 49),(R Z6486 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z284,Z3863,Z7343,Z284⟩,⟨(R u88 Z1162 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R Z2885 u24 24),Z6620,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4262 u22 22) u86 86),(R Z7636 u104 104),(R u106 Z489 106)⟩,⟨Z1343,(R Z5238 u84 84),Z1343,Z1343⟩,⟨(R Z2238 u108 108),(R Z6144 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,Z6908,Z3197,Z3197⟩⟩,⟨⟨Z697,Z4708,(R (R Z7725 u108 108) u118 118),Z697⟩,⟨Z1497,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1497,Z1497⟩,⟨(R u106 Z2392 106),Z6272,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3380,Z7040,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7247 u122 122),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4938 u22 22) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1885,(R Z5739 u96 96),Z1885,Z1885⟩,⟨(R u36 Z2666 36),(R Z6526 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R (R Z7391 u108 108) u122 122),(R u79 Z328 79)⟩,⟨Z1260,(R Z5144 u96 96),Z1260,Z1260⟩,⟨(R u36 Z2036 36),Z6030,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2986 u42 42),(R (R Z6647 u104 104) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R Z7655 u108 108),(R u79 Z539 79)⟩,⟨Z1394,(R (R Z5301 u84 84) u124 124),Z1394,Z1394⟩,⟨Z2317,Z6172,Z2317,Z2317⟩,⟨(R u63 Z3239 63),Z6974,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7746 u118 118),Z719⟩,⟨Z1536,(R (R Z5405 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2477,Z6316,Z2477,Z2477⟩,⟨Z3458,(R Z7102 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3759,(R Z7265 u104 104),(R u68 Z172 68)⟩,⟨Z960,(R Z4977 u124 124),Z960,Z960⟩,⟨Z1922,Z5806,Z1922,Z1922⟩,⟨(R u113 Z2739 113),(R Z6551 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4108,(R Z7478 u122 122),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1293,Z5184,Z1293,Z1293⟩,⟨Z2083,(R Z6074 u104 104),Z2083,Z2083⟩,⟨(R Z3068 u124 124),(R Z6674 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z594,Z4492,(R Z7679 u108 108),Z594⟩,⟨Z1410,(R (R Z5323 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2347,(R Z6206 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4815 u96 96),(R (R Z7777 u104 104) u108 108),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),(R Z5463 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z6408,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7136 u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7186 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4881 u124 124),(R Z7820 u104 104),(R u15 Z764 15)⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6455,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R Z7292 u118 118) u122 122),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z5059 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1942,Z5832,Z1942,Z1942⟩,⟨(R u127 Z2840 127),Z6588,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4198 u84 84),(R (R Z7613 u104 104) u108 108),(R u65 Z452 65)⟩,⟨Z1319,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z1319,Z1319⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6120,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3153 127),(R Z6703 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4634,Z7706,Z669⟩,⟨Z1479,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1479,Z1479⟩,⟨(R u106 Z2380 106),Z6244,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3318,(R (R Z7021 u104 104) u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,Z7228,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u96 96),(R (R Z7847 u108 108) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1823 36),(R Z5659 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2623 113),Z6495,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z295,Z3874,Z7349,Z295⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5083 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2015,(R Z5864 u124 124),Z2015,Z2015⟩,⟨Z2912,(R Z6631 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z498 106),(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z7642 u122 122),(R u106 Z498 106)⟩,⟨Z1366,(R (R Z5264 u84 84) u96 96),Z1366,Z1366⟩,⟨Z2248,(R Z6151 u108 108),Z2248,Z2248⟩,⟨Z3219,(R Z6912 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z706,Z4720,(R Z7731 u122 122),Z706⟩,⟨Z1503,(R (R Z5384 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2401,Z6280,Z2401,Z2401⟩,⟨Z3412,Z7044,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7251,Z88⟩,⟨Z917,(R (R Z4943 u22 22) u86 86),Z917,Z917⟩,⟨Z1896,(R Z5749 u96 96),Z1896,Z1896⟩,⟨(R (R Z2695 u84 84) u124 124),Z6535,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4058 u22 22) u86 86),Z7423,(R u79 Z340 79)⟩,⟨Z1273,Z5161,Z1273,Z1273⟩,⟨Z2040,Z6038,Z2040,Z2040⟩,⟨(R Z2990 u42 42),(R (R Z6652 u104 104) u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z4387,(R Z7662 u108 108),(R u79 Z550 79)⟩,⟨Z1398,(R Z5307 u84 84),Z1398,Z1398⟩,⟨Z2327,Z6184,Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z6979,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,(R Z4781 u84 84),(R Z7751 u104 104),Z723⟩,⟨(R Z1549 u96 96),(R (R (R Z5410 u22 22) u86 86) u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6330 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),Z3763,(R Z7272 u104 104),(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R Z5008 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1926,Z5810,Z1926,Z1926⟩,⟨(R Z2750 u118 118),Z6558,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4122 u84 84),Z7572,(R u88 (R u68 Z396 68) 88)⟩,⟨Z1297,(R Z5188 u124 124),Z1297,Z1297⟩,⟨(R Z2105 u42 42),(R Z6082 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3083,(R Z6679 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4548 u96 96) u124 124),(R Z7684 u122 122),(R u68 Z605 68)⟩,⟨Z1414,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1414,Z1414⟩,⟨Z2352,Z6212,Z2352,Z2352⟩,⟨Z3264,(R Z6999 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R Z4836 u124 124),(R Z7794 u118 118),(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),(R Z5510 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),Z6416,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3555,(R Z7154 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7215,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4891,(R (R (R Z7826 u104 104) u108 108) u122 122),(R u15 Z768 15)⟩,⟨Z1791,Z5577,Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z6466 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z262,Z3845,(R Z7325 u104 104),Z262⟩,⟨Z1141,(R Z5067 u84 84),Z1141,Z1141⟩,⟨Z1957,Z5836,Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R Z6599 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z480,(R Z4238 u84 84),(R Z7623 u108 108),Z480⟩,⟨Z1326,(R (R Z5224 u84 84) u96 96),Z1326,Z1326⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6128,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R Z6708 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4678,(R (R Z7713 u104 104) u108 108),Z688⟩,⟨Z1483,(R (R Z5359 u22 22) u86 86),Z1483,Z1483⟩,⟨Z2384,Z6254,Z2384,Z2384⟩,⟨Z3324,(R Z7028 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7234,(R u1 Z44 1)⟩,⟨Z878,(R Z4924 u84 84),Z878,Z878⟩,⟨(R u36 Z1830 36),(R Z5719 u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2634 113),(R Z6507 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3882,(R (R Z7378 u104 104) u108 108),(R Z299 u86 86)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5087 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2027 u104 104),(R Z5869 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4282 u22 22) u86 86),Z7646,(R u106 Z503 106)⟩,⟨Z1376,(R Z5280 u84 84),Z1376,Z1376⟩,⟨Z2252,Z6158,Z2252,Z2252⟩,⟨(R Z3227 u118 118),(R Z6925 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z711,(R Z4751 u84 84),Z7738,Z711⟩,⟨Z1510,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6288 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z7052 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3742,(R Z7256 u122 122),(R u68 (R u65 Z116 65) 68)⟩,⟨Z925,(R (R Z4948 u22 22) u86 86),Z925,Z925⟩,⟨Z1901,Z5792,Z1901,Z1901⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6540,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4080 u96 96),(R Z7429 u108 108),(R u79 Z346 79)⟩,⟨Z1285,Z5168,Z1285,Z1285⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨(R u63 Z3024 63),Z6660,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4428 u96 96),(R Z7667 u104 104),(R u79 Z557 79)⟩,⟨Z1402,(R Z5311 u84 84),Z1402,Z1402⟩,⟨Z2338,Z6192,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z6985 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7758 u122 122),(R u15 Z730 15)⟩,⟨Z1553,(R (R Z5414 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2509 49),Z6340,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,Z7115,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3771,(R (R Z7276 u104 104) u118 118),Z194⟩,⟨Z979,(R Z5027 u124 124),Z979,Z979⟩,⟨Z1930,(R Z5814 u124 124),Z1930,Z1930⟩,⟨(R Z2775 u22 22),(R Z6563 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R Z7577 u122 122),(R u1 Z414 1)⟩,⟨Z1301,(R Z5192 u124 124),Z1301,Z1301⟩,⟨(R u106 Z2110 106),Z6092,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,(R (R Z6684 u108 108) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z621 15),Z4600,Z7688,(R u15 Z621 15)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5335 u22 22) u86 86),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2362,Z6218,Z2362,Z2362⟩,⟨(R u63 Z3268 63),(R Z7007 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4857 u96 96) u124 124),(R (R Z7801 u104 104) u118 118),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5520,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6428,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,(R Z7164 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7171 u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4872,(R (R Z7810 u108 108) u118 118),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5537 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6442 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7284 u108 108),(R u65 Z221 65)⟩,⟨Z1038,(R Z5045 u124 124),Z1038,Z1038⟩,⟨Z1935,Z5825,Z1935,Z1935⟩,⟨Z2806,Z6572,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4176,(R Z7590 u104 104),(R u65 Z437 65)⟩,⟨Z1306,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1306,Z1306⟩,⟨(R u106 Z2119 106),Z6102,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3097,Z6691,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z647 79),Z4608,Z7697,(R u79 Z647 79)⟩,⟨Z1452,(R (R Z5340 u22 22) u86 86),Z1452,Z1452⟩,⟨(R Z2370 u42 42),(R Z6226 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3273 63),Z7012,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7220 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z791 79),Z4898,(R (R Z7831 u104 104) u122 122),(R u79 Z791 79)⟩,⟨(R Z1813 u100 100),(R (R Z5606 u96 96) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,(R Z6476 u108 108),Z2594,Z2594⟩⟩,⟨⟨Z275,Z3858,Z7339,Z275⟩,⟨(R u88 Z1158 88),(R Z5072 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5856,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2871,(R Z6610 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4255 u22 22) u86 86),(R Z7631 u122 122),(R Z485 u42 42)⟩,⟨(R Z1339 u122 122),(R Z5231 u84 84),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨Z3194,Z6901,Z3194,Z3194⟩⟩,⟨⟨Z694,Z4694,(R Z7718 u108 108),Z694⟩,⟨Z1494,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1494,Z1494⟩,⟨Z2389,(R Z6266 u104 104),Z2389,Z2389⟩,⟨Z3375,(R Z7034 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3704,(R Z7243 u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,(R Z4934 u84 84),Z888,Z888⟩,⟨Z1871,(R Z5728 u96 96),Z1871,Z1871⟩,⟨Z2656,(R Z6516 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z315 15),Z4016,(R Z7383 u108 108),(R u15 Z315 15)⟩,⟨Z1247,Z5114,Z1247,Z1247⟩,⟨Z2033,Z5915,Z2033,Z2033⟩,⟨(R u113 Z2958 113),(R Z6643 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4300 u22 22) u86 86),(R Z7651 u122 122),(R u15 Z518 15)⟩,⟨Z1390,(R Z5288 u84 84),Z1390,Z1390⟩,⟨Z2295,(R Z6166 u122 122),Z2295,Z2295⟩,⟨(R u63 Z3234 63),Z6971,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,Z4763,(R Z7743 u108 108),Z716⟩,⟨(R Z1525 u22 22),(R (R (R Z5395 u22 22) u86 86) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2454,Z6310,Z2454,Z2454⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,Z7261,(R u65 Z128 65)⟩,⟨Z939,(R Z4968 u96 96),Z939,Z939⟩,⟨Z1918,Z5803,Z1918,Z1918⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4100,(R Z7460 u122 122),(R (R Z379 u4 4) u24 24)⟩,⟨Z1290,(R Z5181 u124 124),Z1290,Z1290⟩,⟨(R u36 Z2049 36),Z6063,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3061 127),(R Z6668 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4464 u124 124),(R (R Z7672 u104 104) u122 122),(R Z590 u4 4)⟩,⟨Z1407,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1407,Z1407⟩,⟨Z2343,Z6200,Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z6992,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4797 u22 22) u86 86) u124 124),(R (R Z7768 u118 118) u122 122),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5420 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2522 49),Z6402,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3514,Z7125,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7181 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4878,(R Z7816 u122 122),(R u15 Z761 15)⟩,⟨(R u106 Z1756 106),Z5555,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2544 49),Z6450,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7289 u122 122),(R u65 Z232 65)⟩,⟨Z1063,(R Z5052 u124 124),Z1063,Z1063⟩,⟨Z1939,Z5829,Z1939,Z1939⟩,⟨(R u63 Z2826 63),(R Z6582 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,Z7599,(R u65 Z447 65)⟩,⟨Z1315,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1315,Z1315⟩,⟨(R u106 Z2169 106),Z6110,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3140 63),(R Z6698 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4617,Z7702,(R u79 Z658 79)⟩,⟨Z1470,(R (R Z5346 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2376,Z6234,Z2376,Z2376⟩,⟨(R u127 Z3298 127),(R Z7018 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7224,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4903 u124 124),(R Z7843 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1819 36),Z5643,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2610 49),(R Z6488 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z288,Z3864,Z7344,Z288⟩,⟨Z1171,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1171,Z1171⟩,⟨Z1978,(R Z5860 u124 124),Z1978,Z1978⟩,⟨(R u88 Z2892 88),(R Z6624 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4263 u22 22) u86 86),(R Z7638 u108 108),(R u106 Z492 106)⟩,⟨Z1345,(R Z5241 u84 84),Z1345,Z1345⟩,⟨(R Z2240 u108 108),Z6146,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,Z6909,Z3200,Z3200⟩⟩,⟨⟨Z702,Z4712,(R (R Z7726 u108 108) u122 122),Z702⟩,⟨Z1499,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1499,Z1499⟩,⟨(R u106 Z2393 106),(R Z6274 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3395,Z7041,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,Z7248,(R u65 Z69 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4939 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1892,(R (R Z5741 u96 96) u124 124),Z1892,Z1892⟩,⟨(R u36 Z2667 36),(R Z6528 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z331 79),Z4034,Z7392,(R u79 Z331 79)⟩,⟨Z1262,Z5157,Z1262,Z1262⟩,⟨(R u36 Z2037 36),Z6032,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2987,(R (R Z6648 u104 104) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4310 u22 22) u86 86),Z7657,(R u79 Z543 79)⟩,⟨Z1395,(R Z5302 u84 84),Z1395,Z1395⟩,⟨Z2318,Z6174,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z6975 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R Z4770 u84 84),(R Z7748 u104 104),Z720⟩,⟨Z1545,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1545,Z1545⟩,⟨Z2478,(R Z6322 u104 104),Z2478,Z2478⟩,⟨Z3460,Z7104,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3760,Z7266,(R u68 Z178 68)⟩,⟨(R Z964 u84 84),(R Z4980 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5807,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6552 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u68 Z390 68),Z4110,Z7567,(R u68 Z390 68)⟩,⟨Z1294,(R Z5185 u124 124),Z1294,Z1294⟩,⟨Z2095,(R Z6075 u104 104),Z2095,Z2095⟩,⟨Z3073,(R Z6675 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u68 Z599 68),Z4500,(R (R Z7680 u108 108) u118 118),(R u68 Z599 68)⟩,⟨Z1411,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1411,Z1411⟩,⟨Z2348,(R Z6207 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z6996 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4817,(R Z7779 u104 104),(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),Z5495,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3538,(R Z7144 u122 122),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7187 u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4882,(R (R Z7823 u104 104) u108 108),(R u15 Z765 15)⟩,⟨(R u36 Z1770 36),Z5565,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2548 49),Z6456,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7296,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R Z5060 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1943,(R Z5833 u124 124),Z1943,Z1943⟩,⟨(R u127 Z2841 127),Z6591,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,(R Z4206 u84 84),(R Z7615 u104 104),Z455⟩,⟨Z1320,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1320,Z1320⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6122,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3154 127),(R Z6704 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4636,(R Z7707 u108 108),Z671⟩,⟨Z1480,(R (R Z5351 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u106 Z2381 106),Z6246,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,Z7230,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4917,(R (R (R Z7848 u108 108) u118 118) u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1824 36),Z5701,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2624 113),Z6496,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3875,Z7350,(R Z296 u86 86)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5084 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2016,Z5865,Z2016,Z2016⟩,⟨(R u49 Z2917 49),(R Z6632 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z499,(R (R (R Z4272 u22 22) u86 86) u96 96),Z7643,Z499⟩,⟨Z1369,(R (R Z5265 u84 84) u96 96),Z1369,Z1369⟩,⟨Z2249,(R Z6152 u108 108),Z2249,Z2249⟩,⟨(R (R Z3224 u118 118) u122 122),Z6914,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z707,(R Z4724 u124 124),Z7733,Z707⟩,⟨Z1504,(R (R Z5385 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6282,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3415,(R Z7046 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R Z7252 u108 108),(R u1 Z100 1)⟩,⟨Z922,(R (R Z4944 u22 22) u86 86),Z922,Z922⟩,⟨Z1897,(R (R Z5750 u96 96) u124 124),Z1897,Z1897⟩,⟨(R (R Z2696 u84 84) u100 100),Z6536,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4060 u22 22) u86 86),Z7424,(R u79 Z341 79)⟩,⟨Z1274,Z5162,Z1274,Z1274⟩,⟨(R u36 Z2041 36),Z6040,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2991 u42 42),(R Z6654 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z4400,Z7664,(R u79 Z551 79)⟩,⟨Z1399,(R (R Z5308 u84 84) u124 124),Z1399,Z1399⟩,⟨Z2328,Z6186,Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z6980 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4783 u84 84),(R (R Z7752 u104 104) u118 118),(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5411 u22 22) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2503 u108 108),(R Z6332 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3488,(R Z7111 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),Z3764,(R (R Z7273 u104 104) u108 108),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨Z969,(R Z5009 u96 96),Z969,Z969⟩,⟨Z1927,Z5811,Z1927,Z1927⟩,⟨Z2756,Z6559,Z2756,Z2756⟩⟩,⟨⟨Z406,(R (R Z4126 u22 22) u86 86),(R Z7573 u108 108),Z406⟩,⟨Z1298,Z5189,Z1298,Z1298⟩,⟨(R Z2107 u42 42),(R Z6084 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3084,(R Z6680 u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z608 68),(R Z4550 u96 96),(R Z7685 u118 118),(R u68 Z608 68)⟩,⟨Z1418,(R (R Z5331 u22 22) u86 86),Z1418,Z1418⟩,⟨Z2356,(R Z6214 u108 108),Z2356,Z2356⟩,⟨(R u63 Z3265 63),(R Z7000 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4850 u96 96),(R (R Z7798 u104 104) u108 108),(R u79 Z747 79)⟩,⟨Z1659,Z5512,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6420,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,(R Z7155 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7216,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z4893,(R Z7827 u104 104),(R u79 Z785 79)⟩,⟨Z1808,Z5581,Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R Z6468 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3847,Z7332,(R Z268 u22 22)⟩,⟨Z1142,(R Z5068 u84 84),Z1142,Z1142⟩,⟨Z1959,(R Z5837 u124 124),Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R Z6600 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4242 u84 84),(R Z7624 u108 108),(R Z481 u42 42)⟩,⟨Z1328,(R Z5226 u84 84),Z1328,Z1328⟩,⟨Z2191,Z6130,Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R (R Z6710 u118 118) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4680,(R Z7714 u104 104),Z689⟩,⟨Z1490,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1490,Z1490⟩,⟨(R u106 Z2385 106),Z6256,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3325,(R (R Z7029 u108 108) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,Z7235,(R u1 Z45 1)⟩,⟨Z879,(R (R Z4926 u84 84) u96 96),Z879,Z879⟩,⟨(R u36 Z1832 36),(R Z5720 u96 96),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2635 113),(R Z6508 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3885,(R Z7379 u104 104),Z300⟩,⟨Z1235,Z5102,Z1235,Z1235⟩,⟨(R Z2028 u104 104),Z5870,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6639 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4290 u22 22) u86 86),(R Z7647 u108 108),(R u106 Z504 106)⟩,⟨Z1381,(R Z5281 u84 84),Z1381,Z1381⟩,⟨(R u36 Z2259 36),Z6159,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6927 u108 108),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z712,(R (R Z4752 u22 22) u86 86),(R Z7739 u118 118),Z712⟩,⟨Z1512,(R (R Z5389 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6290 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7061 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3743,Z7257,(R u68 (R u65 Z117 65) 68)⟩,⟨Z934,(R (R Z4949 u22 22) u86 86),Z934,Z934⟩,⟨Z1905,Z5793,Z1905,Z1905⟩,⟨Z2700,(R Z6541 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z353,Z4086,Z7431,Z353⟩,⟨Z1286,Z5169,Z1286,Z1286⟩,⟨Z2045,Z6056,Z2045,Z2045⟩,⟨(R u63 Z3025 63),Z6662,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z565,Z4436,(R (R Z7668 u104 104) u108 108),Z565⟩,⟨Z1403,(R (R Z5312 u84 84) u124 124),Z1403,Z1403⟩,⟨Z2339,Z6194,Z2339,Z2339⟩,⟨(R u127 Z3252 127),Z6986,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4790 u22 22) u86 86),(R Z7760 u108 108),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6342 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R Z7117 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,(R (R Z7277 u104 104) u122 122),(R u1 Z200 1)⟩,⟨Z985,Z5032,Z985,Z985⟩,⟨Z1931,Z5815,Z1931,Z1931⟩,⟨(R Z2776 u22 22),(R Z6564 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u96 96),Z7580,(R u1 Z415 1)⟩,⟨Z1302,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1302,Z1302⟩,⟨(R u106 Z2112 106),(R Z6094 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3091,(R (R Z6686 u108 108) u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z622 15),Z4602,(R Z7690 u104 104),(R u15 Z622 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5336 u22 22) u86 86),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2363,Z6220,Z2363,Z2363⟩,⟨(R u63 Z3269 63),(R Z7008 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4858 u96 96),Z7805,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6430 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,(R (R Z7165 u108 108) u118 118),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,Z7177,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4873,(R (R Z7811 u108 108) u122 122),(R u79 Z757 79)⟩,⟨Z1712,(R Z5538 u96 96),Z1712,Z1712⟩,⟨Z2541,(R Z6444 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R (R Z7285 u108 108) u118 118),(R u65 Z225 65)⟩,⟨(R Z1045 u22 22),Z5046,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1936,(R Z5826 u124 124),Z1936,Z1936⟩,⟨(R u63 Z2814 63),(R Z6575 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,Z7591,(R u65 Z440 65)⟩,⟨Z1307,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1307,Z1307⟩,⟨Z2121,Z6104,Z2121,Z2121⟩,⟨Z3124,Z6692,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4612,(R Z7698 u104 104),(R u79 Z648 79)⟩,⟨Z1456,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1456,Z1456⟩,⟨(R Z2371 u42 42),(R Z6228 u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3274 63),(R Z7014 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7221,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4899 u124 124),(R (R (R Z7832 u104 104) u118 118) u122 122),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R Z5607 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6480,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z277,Z3860,(R Z7341 u118 118),Z277⟩,⟨(R u88 Z1159 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5857,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2882 u24 24),(R Z6611 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z486,(R (R Z4258 u22 22) u86 86),Z7633,Z486⟩,⟨(R Z1340 u122 122),(R Z5232 u84 84),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2236 u108 108),(R Z6142 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,Z6905,Z3195,Z3195⟩⟩,⟨⟨Z695,Z4696,(R Z7723 u108 108),Z695⟩,⟨Z1495,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1495,Z1495⟩,⟨Z2390,(R Z6268 u104 104),Z2390,Z2390⟩,⟨Z3376,(R Z7035 u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z7244,(R u65 Z66 65)⟩,⟨(R Z889 u22 22),(R (R Z4935 u84 84) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1873,(R Z5729 u96 96),Z1873,Z1873⟩,⟨(R u36 Z2664 36),Z6520,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z318 15),Z4018,(R Z7389 u108 108),(R u15 Z318 15)⟩,⟨Z1248,Z5134,Z1248,Z1248⟩,⟨Z2034,(R Z5935 u108 108),Z2034,Z2034⟩,⟨(R Z2961 u122 122),(R Z6644 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4302 u22 22) u86 86),Z7652,(R u15 Z519 15)⟩,⟨Z1392,(R (R Z5290 u84 84) u124 124),Z1392,Z1392⟩,⟨Z2300,(R Z6168 u122 122),Z2300,Z2300⟩,⟨(R u63 Z3235 63),Z6972,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z4764,Z7744,Z717⟩,⟨Z1532,(R (R Z5396 u22 22) u86 86),Z1532,Z1532⟩,⟨Z2465,Z6311,Z2465,Z2465⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7263 u118 118),(R u65 Z129 65)⟩,⟨Z940,Z4973,Z940,Z940⟩,⟨Z1919,Z5804,Z1919,Z1919⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u68 Z380 68),Z4104,(R (R Z7469 u104 104) u108 108),(R u68 Z380 68)⟩,⟨Z1291,Z5182,Z1291,Z1291⟩,⟨Z2050,Z6064,Z2050,Z2050⟩,⟨(R u127 Z3062 127),(R Z6670 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z591 u4 4),Z4468,(R Z7673 u108 108),(R Z591 u4 4)⟩,⟨Z1408,(R (R Z5318 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2344,Z6202,Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6993,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4798 u22 22) u86 86),(R Z7774 u118 118),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5430,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6404,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7127 u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R Z7183 u108 108),(R u1 Z11 1)⟩,⟨(R u15 Z762 15),Z4879,(R (R Z7817 u118 118) u122 122),(R u15 Z762 15)⟩,⟨(R u106 Z1758 106),Z5558,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2545 49),Z6452,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R Z7290 u118 118),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R Z5054 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1940,(R Z5830 u124 124),Z1940,Z1940⟩,⟨(R u127 Z2834 127),(R Z6583 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7604 u122 122),(R u65 Z449 65)⟩,⟨Z1316,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1316,Z1316⟩,⟨(R u106 Z2171 106),Z6112,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3151 127),(R Z6700 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4620,(R Z7703 u118 118),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5348 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2377,Z6236,Z2377,Z2377⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7019 u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7226 u122 122),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4904 u84 84),(R (R Z7845 u108 108) u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1820 36),(R Z5645 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2621 113),(R Z6492 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z291,Z3866,(R Z7346 u104 104),Z291⟩,⟨Z1181,(R (R Z5079 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2001,(R Z5862 u124 124),Z2001,Z2001⟩,⟨(R u88 Z2903 88),(R Z6628 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z496,(R (R Z4266 u22 22) u86 86),Z7640,Z496⟩,⟨Z1355,(R (R Z5245 u84 84) u124 124),Z1355,Z1355⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨Z3201,(R Z6910 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z703,(R Z4714 u124 124),Z7727,Z703⟩,⟨Z1500,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1500,Z1500⟩,⟨Z2394,(R Z6276 u108 108),Z2394,Z2394⟩,⟨Z3397,Z7042,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7249,(R u65 Z70 65)⟩,⟨(R Z914 u84 84),(R (R Z4940 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1893,(R Z5747 u96 96),Z1893,Z1893⟩,⟨Z2669,(R Z6530 u122 122),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z334 79),Z4036,(R Z7395 u118 118),(R u79 Z334 79)⟩,⟨Z1264,Z5159,Z1264,Z1264⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨(R Z2988 u42 42),(R (R Z6650 u104 104) u122 122),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z544 79),Z4336,(R Z7659 u122 122),(R u79 Z544 79)⟩,⟨Z1396,(R Z5303 u84 84),Z1396,Z1396⟩,⟨Z2319,Z6176,Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z6977 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4776 u84 84),(R (R Z7749 u104 104) u108 108),Z721⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5408 u22 22) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2479,(R Z6323 u104 104),Z2479,Z2479⟩,⟨Z3463,(R Z7106 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z3761,(R Z7267 u108 108),(R (R u68 Z188 68) u84 84)⟩,⟨(R Z965 u84 84),(R Z4989 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1924,Z5808,Z1924,Z1924⟩,⟨(R u113 Z2744 113),Z6555,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4116 u124 124),Z7568,(R u88 (R u68 Z391 68) 88)⟩,⟨Z1295,Z5186,Z1295,Z1295⟩,⟨Z2096,(R Z6076 u104 104),Z2096,Z2096⟩,⟨Z3074,(R Z6676 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u68 Z602 68),(R Z4508 u124 124),(R (R Z7681 u108 108) u122 122),(R u68 Z602 68)⟩,⟨Z1412,(R (R Z5327 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2350,(R Z6208 u104 104),Z2350,Z2350⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4825,(R (R Z7781 u104 104) u122 122),(R u79 Z744 79)⟩,⟨Z1629,(R Z5504 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6411,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,Z7149,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7193,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4889,(R (R Z7824 u104 104) u108 108),(R u15 Z766 15)⟩,⟨Z1782,Z5573,Z1782,Z1782⟩,⟨(R u49 Z2549 49),Z6460,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3842,(R Z7300 u104 104),Z244⟩,⟨Z1075,(R (R Z5062 u84 84) u96 96),Z1075,Z1075⟩,⟨Z1944,Z5834,Z1944,Z1944⟩,⟨(R u127 Z2846 127),Z6592,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,(R (R Z4210 u84 84) u96 96),(R (R Z7617 u104 104) u122 122),Z459⟩,⟨Z1322,(R Z5222 u84 84),Z1322,Z1322⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6124,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3162 127),(R Z6706 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z677,(R Z4644 u124 124),Z7709,Z677⟩,⟨Z1481,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1481,Z1481⟩,⟨Z2382,Z6248,Z2382,Z2382⟩,⟨Z3322,(R Z7025 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7231 u104 104),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4919 u124 124),(R (R Z7852 u118 118) u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1826 36),Z5704,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2632 113),Z6500,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3880,(R Z7355 u104 104),(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),Z5867,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6634 u104 104) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4278 u22 22) u86 86),Z7644,(R u106 Z500 106)⟩,⟨Z1370,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1370,Z1370⟩,⟨(R u36 Z2250 36),Z6154,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6915 u118 118),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z708,(R Z4731 u124 124),(R Z7734 u104 104),Z708⟩,⟨Z1506,(R (R Z5386 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6284,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7048 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7254,(R u1 Z104 1)⟩,⟨Z923,(R (R Z4946 u22 22) u86 86),Z923,Z923⟩,⟨Z1899,(R (R Z5752 u96 96) u124 124),Z1899,Z1899⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6538,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4068,Z7425,(R u79 Z343 79)⟩,⟨Z1282,(R Z5163 u124 124),Z1282,Z1282⟩,⟨(R u36 Z2042 36),Z6050,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3018,(R Z6655 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4408,(R Z7665 u118 118),(R u79 Z555 79)⟩,⟨Z1400,(R Z5309 u84 84),Z1400,Z1400⟩,⟨Z2329,Z6188,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z6981 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4785 u22 22) u86 86),(R (R Z7753 u104 104) u122 122),(R u15 Z727 15)⟩,⟨(R Z1551 u86 86),(R (R Z5412 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2504 u104 104),Z6336,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,(R Z7113 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u84 84) u100 100),Z3765,(R Z7274 u104 104),(R (R (R u68 Z192 68) u84 84) u100 100)⟩,⟨Z972,(R (R Z5010 u96 96) u124 124),Z972,Z972⟩,⟨Z1928,(R Z5812 u124 124),Z1928,Z1928⟩,⟨Z2767,Z6560,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4128 u22 22) u86 86),Z7574,(R u1 Z408 1)⟩,⟨Z1299,(R Z5190 u124 124),Z1299,Z1299⟩,⟨(R Z2108 u42 42),Z6088,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3085,(R (R Z6682 u108 108) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z614 u108 108),Z4589,(R Z7686 u122 122),(R Z614 u108 108)⟩,⟨Z1423,(R (R Z5332 u22 22) u86 86),Z1423,Z1423⟩,⟨Z2357,(R Z6215 u108 108),Z2357,Z2357⟩,⟨(R u63 Z3266 63),Z7001,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4851 u96 96),(R Z7799 u104 104),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6422 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R (R Z7157 u104 104) u122 122),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7217,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4894,(R (R Z7828 u104 104) u118 118),(R u79 Z786 79)⟩,⟨Z1809,Z5583,Z1809,Z1809⟩,⟨(R u113 Z2571 113),Z6470,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z269,Z3848,Z7333,Z269⟩,⟨(R Z1153 u24 24),(R Z5069 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1968,Z5853,Z1968,Z1968⟩,⟨(R u127 Z2852 127),(R Z6603 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4246 u84 84) u124 124),(R (R Z7626 u108 108) u122 122),(R Z482 u42 42)⟩,⟨Z1331,(R Z5227 u84 84),Z1331,Z1331⟩,⟨Z2214,Z6131,Z2214,Z2214⟩,⟨Z3175,(R (R Z6712 u118 118) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z690,Z4684,(R Z7715 u104 104),Z690⟩,⟨Z1491,(R (R Z5362 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u106 Z2386 106),Z6260,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3326,(R (R Z7030 u108 108) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3697,(R Z7236 u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z885 u22 22),(R Z4928 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u36 Z1835 36),(R Z5721 u96 96),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2636 113),Z6510,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3911 u22 22) u86 86),(R Z7380 u104 104),(R u15 Z308 15)⟩,⟨Z1236,(R Z5104 u96 96),Z1236,Z1236⟩,⟨Z2029,(R Z5871 u124 124),Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z6640 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z506,(R (R Z4292 u22 22) u86 86),Z7648,Z506⟩,⟨Z1382,(R Z5282 u84 84),Z1382,Z1382⟩,⟨(R u36 Z2260 36),Z6160,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3229 u118 118) u122 122),Z6929,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z713,Z4754,(R Z7740 u122 122),Z713⟩,⟨Z1513,(R (R Z5391 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6292 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7063 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3745,(R Z7258 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,(R (R (R Z4950 u22 22) u86 86) u124 124),Z935,Z935⟩,⟨Z1906,(R Z5794 u124 124),Z1906,Z1906⟩,⟨(R u49 Z2701 49),(R Z6543 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4088,(R Z7439 u108 108),(R (R Z376 u4 4) u24 24)⟩,⟨Z1287,(R Z5170 u124 124),Z1287,Z1287⟩,⟨Z2046,Z6058,Z2046,Z2046⟩,⟨(R u63 Z3037 63),Z6663,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z581,Z4454,(R Z7669 u104 104),Z581⟩,⟨Z1404,(R (R Z5313 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2340,Z6195,Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R Z6987 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4791 u22 22) u86 86),(R (R Z7761 u108 108) u118 118),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5416 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6344 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R Z7278 u108 108),(R u1 Z201 1)⟩,⟨(R (R Z995 u4 4) u24 24),(R Z5034 u124 124),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1932,(R Z5816 u124 124),Z1932,Z1932⟩,⟨(R Z2777 u22 22),(R Z6566 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z420 1),Z4153,(R Z7581 u104 104),(R u1 Z420 1)⟩,⟨Z1303,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1303,Z1303⟩,⟨(R u106 Z2113 106),(R Z6096 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R (R Z6687 u108 108) u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),Z4604,Z7691,(R u15 Z634 15)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5337 u22 22) u86 86),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2364,Z6222,Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z7009 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4868,(R Z7806 u118 118),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5528,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6432 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3578,(R (R Z7166 u108 108) u122 122),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3601,Z7178,(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R Z4874 u124 124),Z7812,(R u15 Z759 15)⟩,⟨(R Z1737 u42 42),(R (R Z5540 u96 96) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2542 49),(R Z6446 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R (R Z7286 u108 108) u122 122),(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),Z5047,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1937,Z5827,Z1937,Z1937⟩,⟨(R u63 Z2815 63),(R Z6576 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u124 124),(R Z7596 u122 122),(R u65 Z441 65)⟩,⟨Z1308,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1308,Z1308⟩,⟨Z2135,Z6106,Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z6695 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4613 u124 124),(R Z7700 u108 108),(R u79 Z656 79)⟩,⟨Z1464,(R (R Z5343 u22 22) u86 86),Z1464,Z1464⟩,⟨(R Z2374 u42 42),(R Z6230 u122 122),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3292 127),(R Z7016 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7222 u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4900,(R Z7834 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5621,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6482,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z282,Z3861,(R Z7342 u122 122),Z282⟩,⟨(R u88 Z1161 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5858 u124 124),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2884 u24 24),(R Z6612 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z488,(R (R Z4259 u22 22) u86 86),Z7634,Z488⟩,⟨Z1341,(R (R Z5236 u84 84) u96 96),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R Z6143 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,Z6907,Z3196,Z3196⟩⟩,⟨⟨Z696,(R Z4704 u124 124),(R Z7724 u108 108),Z696⟩,⟨Z1496,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1496,Z1496⟩,⟨(R u106 Z2391 106),Z6270,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3378,(R (R Z7036 u118 118) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7245,(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4936 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1879,(R Z5738 u96 96),Z1879,Z1879⟩,⟨Z2665,Z6522,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R (R Z7390 u108 108) u118 118),(R u15 Z320 15)⟩,⟨Z1259,Z5137,Z1259,Z1259⟩,⟨(R u36 Z2035 36),(R Z5951 u122 122),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2978,(R (R Z6646 u104 104) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z7653 u104 104),(R u15 Z531 15)⟩,⟨Z1393,(R Z5299 u84 84),Z1393,Z1393⟩,⟨Z2312,Z6170,Z2312,Z2312⟩,⟨(R u63 Z3238 63),Z6973,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z4767,Z7745,Z718⟩,⟨Z1533,(R (R Z5404 u22 22) u86 86),Z1533,Z1533⟩,⟨Z2469,Z6312,Z2469,Z2469⟩,⟨Z3456,(R Z7100 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7264 u122 122),(R u65 Z130 65)⟩,⟨Z941,Z4975,Z941,Z941⟩,⟨Z1920,(R Z5805 u124 124),Z1920,Z1920⟩,⟨(R u113 Z2738 113),(R Z6550 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4106,(R Z7471 u104 104),(R u88 Z382 88)⟩,⟨Z1292,Z5183,Z1292,Z1292⟩,⟨Z2054,Z6068,Z2054,Z2054⟩,⟨(R u127 Z3063 127),(R Z6672 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4470 u96 96),(R Z7678 u108 108),(R u68 Z593 68)⟩,⟨Z1409,(R (R Z5321 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2345,Z6204,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z6994 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4813,(R Z7775 u122 122),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,(R Z7130 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7184,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4880,(R (R Z7818 u104 104) u108 108),(R u15 Z763 15)⟩,⟨(R Z1761 u100 100),Z5562,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2546 49),Z6454,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7291 u122 122),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1941,Z5831,Z1941,Z1941⟩,⟨(R u127 Z2837 127),(R Z6584 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7611 u122 122),(R u65 Z450 65)⟩,⟨Z1317,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨(R u106 Z2180 106),Z6118,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3152 127),(R Z6702 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R Z7704 u122 122),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5349 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u106 Z2379 106),Z6242,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3317,(R (R Z7020 u104 104) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z7227,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4905 u22 22) u86 86),(R (R Z7846 u108 108) u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1821 36),(R Z5648 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2622 113),Z6494,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3868,(R Z7348 u108 108),(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2002,Z5863,Z2002,Z2002⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6630 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z497,(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7641 u118 118),Z497⟩,⟨Z1364,(R (R Z5259 u84 84) u96 96),Z1364,Z1364⟩,⟨(R u36 Z2247 36),(R Z6150 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3213,Z6911,Z3213,Z3213⟩⟩,⟨⟨Z705,(R Z4716 u124 124),(R Z7730 u118 118),Z705⟩,⟨Z1501,(R (R Z5382 u22 22) u86 86),Z1501,Z1501⟩,⟨Z2398,Z6278,Z2398,Z2398⟩,⟨Z3399,Z7043,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7250 u104 104),(R u65 Z71 65)⟩,⟨(R Z915 u86 86),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1894,(R (R Z5748 u96 96) u124 124),Z1894,Z1894⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6532 u122 122),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R Z7396 u122 122),(R u79 Z335 79)⟩,⟨Z1268,Z5160,Z1268,Z1268⟩,⟨Z2039,Z6036,Z2039,Z2039⟩,⟨(R Z2989 u42 42),(R (R Z6651 u104 104) u122 122),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z545 79),Z4356,(R Z7660 u104 104),(R u79 Z545 79)⟩,⟨Z1397,(R Z5306 u84 84),Z1397,Z1397⟩,⟨Z2326,Z6182,Z2326,Z2326⟩,⟨(R u63 Z3244 63),Z6978,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,(R Z4780 u84 84),(R Z7750 u104 104),Z722⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5409 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6324 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3465,Z7107,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3762,Z7269,(R (R u68 Z189 68) u100 100)⟩,⟨(R Z966 u84 84),(R Z5003 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,(R Z5809 u124 124),Z1925,Z1925⟩,⟨(R u113 Z2745 113),Z6556,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4120,Z7569,(R u88 Z393 88)⟩,⟨Z1296,Z5187,Z1296,Z1296⟩,⟨(R Z2104 u42 42),Z6078,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3075,(R Z6678 u108 108),Z3075,Z3075⟩⟩,⟨⟨Z603,Z4510,Z7682,Z603⟩,⟨Z1413,(R (R Z5328 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨(R u127 Z3263 127),Z6998,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4827 u96 96),(R Z7788 u108 108),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),Z5509,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6412,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3553,(R (R Z7153 u104 104) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7196,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4890,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u15 Z767 15)⟩,⟨Z1783,Z5576,Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z6464,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3843,Z7321,Z247⟩,⟨Z1129,(R Z5065 u84 84),Z1129,Z1129⟩,⟨Z1955,(R Z5835 u124 124),Z1955,Z1955⟩,⟨(R u127 Z2847 127),(R Z6596 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z471,(R Z4234 u84 84),(R Z7622 u122 122),Z471⟩,⟨Z1325,(R Z5223 u84 84),Z1325,Z1325⟩,⟨(R (R u106 Z2187 106) u122 122),Z6126,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3163 127),(R Z6707 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z683,Z4676,(R Z7712 u104 104),Z683⟩,⟨Z1482,(R (R Z5354 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2383,Z6250,Z2383,Z2383⟩,⟨Z3323,(R Z7026 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R Z7233 u108 108),(R u1 Z43 1)⟩,⟨Z864,(R (R (R Z4921 u22 22) u84 84) u86 86),Z864,Z864⟩,⟨(R u36 Z1829 36),(R Z5717 u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2633 113),Z6504,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3881,Z7359,(R Z298 u86 86)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2025 u104 104),(R Z5868 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6635 u104 104) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4280 u22 22) u86 86),(R Z7645 u104 104),(R u106 Z501 106)⟩,⟨Z1371,(R (R Z5267 u84 84) u96 96),Z1371,Z1371⟩,⟨(R u36 Z2251 36),Z6156,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3226 u122 122),Z6920,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z709,(R Z4732 u124 124),(R Z7736 u108 108),Z709⟩,⟨Z1507,(R (R Z5387 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,Z7050,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R Z7255 u118 118),(R u68 (R u65 Z115 65) 68)⟩,⟨Z924,(R (R Z4947 u22 22) u86 86),Z924,Z924⟩,⟨Z1900,Z5791,Z1900,Z1900⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6539,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R Z7427 u104 104),(R u79 Z344 79)⟩,⟨Z1283,Z5164,Z1283,Z1283⟩,⟨(R u36 Z2043 36),Z6052,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3019 63),(R Z6656 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4419,(R Z7666 u122 122),(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5310 u84 84) u124 124),Z1401,Z1401⟩,⟨Z2330,Z6190,Z2330,Z2330⟩,⟨(R u127 Z3250 127),Z6983,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4786 u22 22) u86 86),(R Z7757 u118 118),(R u15 Z728 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5413 u22 22) u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6338,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3493,Z7114,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u84 84) u100 100),Z3769,(R Z7275 u104 104),(R (R (R u68 Z193 68) u84 84) u100 100)⟩,⟨Z974,Z5025,Z974,Z974⟩,⟨Z1929,Z5813,Z1929,Z1929⟩,⟨Z2774,(R Z6562 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z411 1),Z4140,Z7575,(R u1 Z411 1)⟩,⟨Z1300,Z5191,Z1300,Z1300⟩,⟨Z2109,Z6090,Z2109,Z2109⟩,⟨Z3086,(R (R Z6683 u108 108) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z618,Z4592,(R (R Z7687 u118 118) u122 122),Z618⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5334 u22 22) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2358,(R Z6216 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R Z7002 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4855 u96 96),(R Z7800 u104 104),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5519 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6423 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3566,(R Z7163 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7218,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4895,(R (R Z7829 u104 104) u122 122),(R u79 Z788 79)⟩,⟨Z1810,(R Z5599 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2577 113),Z6472,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3849,(R Z7336 u104 104),(R Z270 u22 22)⟩,⟨(R Z1154 u24 24),(R Z5070 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5854,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2855,(R Z6604 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z483 u42 42),(R Z4250 u84 84),Z7627,(R Z483 u42 42)⟩,⟨(R Z1337 u122 122),(R Z5229 u84 84),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨Z3177,(R Z6894 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z691,(R Z4688 u124 124),(R (R Z7716 u104 104) u118 118),Z691⟩,⟨Z1492,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1492,Z1492⟩,⟨(R u106 Z2387 106),Z6262,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3327,Z7031,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3701,(R Z7237 u122 122),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z886 u22 22),(R Z4931 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u36 Z1839 36),(R Z5722 u96 96),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2647,Z6512,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3986 u22 22) u86 86),(R (R Z7381 u104 104) u118 118),(R u15 Z309 15)⟩,⟨Z1241,Z5110,Z1241,Z1241⟩,⟨(R u36 Z2031 36),Z5891,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2955 113),(R Z6641 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R (R Z4294 u22 22) u86 86),Z7649,Z512⟩,⟨Z1388,(R (R Z5283 u84 84) u124 124),Z1388,Z1388⟩,⟨Z2261,(R Z6162 u118 118),Z2261,Z2261⟩,⟨(R u63 Z3232 63),Z6962,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z4757 u96 96),(R Z7741 u104 104),Z714⟩,⟨Z1516,(R (R Z5393 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6300,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z7095,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,Z7259,(R u65 Z126 65)⟩,⟨Z936,(R (R Z4951 u22 22) u86 86),Z936,Z936⟩,⟨Z1911,Z5795,Z1911,Z1911⟩,⟨(R u49 Z2705 49),(R Z6544 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z377 u24 24),Z4092,(R Z7446 u104 104),(R Z377 u24 24)⟩,⟨Z1288,Z5178,Z1288,Z1288⟩,⟨(R u36 Z2047 36),Z6060,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3056 127),Z6664,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z588,Z4456,(R Z7670 u104 104),Z588⟩,⟨Z1405,(R (R Z5314 u22 22) u86 86),Z1405,Z1405⟩,⟨Z2341,Z6196,Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z6989,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4795 u22 22) u86 86),(R Z7764 u118 118),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6346 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R Z7121 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3794,(R Z7282 u122 122),(R u1 Z206 1)⟩,⟨(R (R Z996 u4 4) u24 24),Z5042,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1933,Z5823,Z1933,Z1933⟩,⟨(R Z2778 u22 22),(R Z6567 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z4156,(R Z7587 u122 122),(R u1 Z426 1)⟩,⟨Z1304,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1304,Z1304⟩,⟨(R u106 Z2115 106),(R Z6098 u122 122),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3095,(R (R Z6688 u108 108) u122 122),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z645 79),Z4605,(R Z7692 u108 108),(R u79 Z645 79)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z5338 u22 22) u86 86) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨Z2368,Z6223,Z2368,Z2368⟩,⟨(R u63 Z3271 63),Z7010,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4870,(R Z7807 u122 122),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6434,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,Z7167,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31884 ok31884)
